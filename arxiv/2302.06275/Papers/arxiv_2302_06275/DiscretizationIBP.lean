module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275 (v1),
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.Compactness
public import Papers.arxiv_2302_06275.DiscreteEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete-to-Continuum Integration by Parts and Cell Error Bounds

Measurability of piecewise-grid interpolants, initial-trace identification `w(0, y) = w_0(y)`,
temporal and spatial integration-by-parts identities on the heterogeneous sojourn grid, and
interface/regular cell quadrature error estimates for Section 4.2 (`Theorem 4.1`) of
Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee, *Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **Measurability and test-function support**: `measurable_gridIndexT_ws`,
  `measurable_interpW2_ws`, `measurable_interpDerivTW2_ws`, `measurable_interpDerivYW3_ws`,
  `continuous_deriv_t_ws`, `continuous_deriv_y_ws`, `abs_le_of_notMem_Icc`,
  `exists_box_support_phi`, `bounded_of_box_support`, `integrable_of_bdd_box`.
- **Initial trace and discrete-to-continuum IBP**: `limitW_zero_eq`,
  `integral_interpW2_time_ibp`, `cellAvgPhi`, `weakCellError`, `spatial_ibp_identity`.
- **Cell quadrature error bounds**: `abs_weakCellError_interface_le`,
  `abs_weakCellError_regular_le`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 4.2, lines 494–560).
-/

public noncomputable section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2302_06275

/-- Measurability of the temporal cell index `gridIndexT ε`. -/
lemma measurable_gridIndexT_ws (ε : ℝ) : Measurable (gridIndexT ε) := by
  have h : gridIndexT ε = fun t ↦ Nat.floor (t / (2 * ε ^ 2)) := funext (gridIndexT_def ε)
  rw [h]
  exact (Nat.measurable_floor (R := ℝ)).comp (measurable_id.div_const _)

private lemma measurable_gridIndexY_ws (ε : ℝ) : Measurable (gridIndexY ε) := by
  have h : gridIndexY ε = fun y ↦ if y < 0 then ⌊y / (2 * ε)⌋ else ⌊y / ε⌋ :=
    funext (gridIndexY_def ε)
  rw [h]
  exact Measurable.ite measurableSet_Iio
    ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const _))
    ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const _))

private lemma measurable_cellLambda_ws (ε : ℝ) : Measurable (cellLambda ε) := by
  have h : cellLambda ε =
      fun t ↦ (t - gridTime ε (2 * gridIndexT ε t)) / (2 * ε ^ 2) :=
    funext (cellLambda_def ε)
  rw [h]
  exact (measurable_id.sub
    ((measurable_from_nat (f := fun n : ℕ ↦ gridTime ε (2 * n))).comp
      (measurable_gridIndexT_ws ε))).div_const _

private lemma measurable_gridCell_ws (ε : ℝ) (f : ℕ → ℤ → ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ f (gridIndexT ε p.1) (gridIndexY ε p.2)) :=
  (measurable_of_countable (fun q : ℕ × ℤ ↦ f q.1 q.2)).comp
    ((measurable_gridIndexT_ws ε).comp measurable_fst |>.prodMk
      ((measurable_gridIndexY_ws ε).comp measurable_snd))

/-- Joint space-time measurability of `interpW2 w₀ ε`. -/
lemma measurable_interpW2_ws (w₀ : ℝ → ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ interpW2 w₀ ε p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ interpW2 w₀ ε p.1 p.2) =
      fun p ↦ cellLambda ε p.1 * discreteW w₀ ε (gridIndexT ε p.1 + 1) (gridIndexY ε p.2) +
        (1 - cellLambda ε p.1) * discreteW w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2) := by
    ext p; exact interpW2_def w₀ ε p.1 p.2
  rw [h]
  exact (((measurable_cellLambda_ws ε).comp measurable_fst).mul
      (measurable_gridCell_ws ε fun ℓ j ↦ discreteW w₀ ε (ℓ + 1) j)).add
    ((measurable_const.sub ((measurable_cellLambda_ws ε).comp measurable_fst)).mul
      (measurable_gridCell_ws ε fun ℓ j ↦ discreteW w₀ ε ℓ j))

/-- Joint space-time measurability of `interpDerivTW2 w₀ ε`. -/
lemma measurable_interpDerivTW2_ws (w₀ : ℝ → ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ interpDerivTW2 w₀ ε p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ interpDerivTW2 w₀ ε p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) * diffQuotQ w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2) := by
    ext p; exact interpDerivTW2_def w₀ ε p.1 p.2
  rw [h]
  exact measurable_const.mul (measurable_gridCell_ws ε fun ℓ j ↦ diffQuotQ w₀ ε ℓ j)

/-- Joint space-time measurability of `interpDerivYW3 w₀ ε`. -/
lemma measurable_interpDerivYW3_ws (w₀ : ℝ → ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ interpDerivYW3 w₀ ε p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ interpDerivYW3 w₀ ε p.1 p.2) =
      fun p ↦ diffQuotL w₀ ε (gridIndexT ε p.1) (gridIndexY ε p.2) := by
    ext p; exact interpDerivYW3_def w₀ ε p.1 p.2
  rw [h]
  exact measurable_gridCell_ws ε fun ℓ j ↦ diffQuotL w₀ ε ℓ j

/-- Continuity of the partial time derivative of a `C^1` function on `ℝ × ℝ`. -/
lemma continuous_deriv_t_ws {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ϕ s p.2) p.1) := by
  have hfderiv := hϕ_diff.continuous_fderiv one_ne_zero
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ϕ s p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry ϕ) p (1, 0) := by
    ext p
    have h1 : HasFDerivAt (Function.uncurry ϕ) (fderiv ℝ (Function.uncurry ϕ) p) p :=
      (hϕ_diff.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (h1.comp_hasDerivAt p.1 h2).deriv
  rw [heq]
  exact hfderiv.clm_apply continuous_const

/-- Continuity of the partial space derivative of a `C^1` function on `ℝ × ℝ`. -/
lemma continuous_deriv_y_ws {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) := by
  have hfderiv := hϕ_diff.continuous_fderiv one_ne_zero
  have heq : (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry ϕ) p (0, 1) := by
    ext p
    have h1 : HasFDerivAt (Function.uncurry ϕ) (fderiv ℝ (Function.uncurry ϕ) p) p :=
      (hϕ_diff.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (h1.comp_hasDerivAt p.2 h2).deriv
  rw [heq]
  exact hfderiv.clm_apply continuous_const

/-- Outside `[-R, R]`, the absolute value satisfies `R ≤ |y|`. -/
lemma abs_le_of_notMem_Icc {y R : ℝ} (hy : y ∉ Icc (-R) R) : R ≤ |y| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with hlt | hgt
  · exact (by linarith : R ≤ -y).trans (neg_le_abs y)
  · exact (by linarith : R ≤ y).trans (le_abs_self y)

/-- Box support bounds `[-T, T] × [-R, R]` for a compactly supported `C^1` test function and its
first partial derivatives. -/
lemma exists_box_support_phi {ϕ : ℝ → ℝ → ℝ}
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    ∃ T R : ℝ, 0 < T ∧ 0 < R ∧
      (∀ t y, T ≤ |t| → ϕ t y = 0) ∧ (∀ t y, R ≤ |y| → ϕ t y = 0) ∧
      (∀ t y, T ≤ |t| → deriv (fun s ↦ ϕ s y) t = 0) ∧
      (∀ t y, R ≤ |y| → deriv (fun s ↦ ϕ s y) t = 0) ∧
      (∀ t y, T ≤ |t| → deriv (ϕ t) y = 0) ∧ (∀ t y, R ≤ |y| → deriv (ϕ t) y = 0) := by
  obtain ⟨B, hB⟩ := hϕ_supp.isBounded.subset_closedBall 0
  let M := max B 1 + 1
  have hzero : ∀ t y, M - 1 / 2 < max |t| |y| → ϕ t y = 0 := by
    intro t y hgt
    have hnot : (t, y) ∉ tsupport (Function.uncurry ϕ) := by
      intro hmem
      have hdist := Metric.mem_closedBall.mp (hB hmem)
      simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero] at hdist
      dsimp [M] at hgt
      linarith [le_max_left B 1]
    exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry ϕ) hnot
  refine ⟨M, M, by positivity, by positivity,
    fun t y ht ↦ hzero t y (by linarith [le_max_left |t| |y|]),
    fun t y hy ↦ hzero t y (by linarith [le_max_right |t| |y|]), ?_, ?_, ?_, ?_⟩
  · intro t y ht
    have hnhds : (fun s ↦ ϕ s y) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hs
      have hs_abs : M - 1 / 4 < |s| := by linarith [abs_sub_abs_le_abs_sub t s, (abs_lt.mp hs).2]
      exact hzero s y (by linarith [le_max_left |s| |y|])
    rw [hnhds.deriv_eq, deriv_const]
  · intro t y hy
    have hnhds : (fun s ↦ ϕ s y) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Eventually.of_forall fun s ↦ hzero s y (by linarith [le_max_right |s| |y|])
    rw [hnhds.deriv_eq, deriv_const]
  · intro t y ht
    have hnhds : ϕ t =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Eventually.of_forall fun z ↦ hzero t z (by linarith [le_max_left |t| |z|])
    rw [hnhds.deriv_eq, deriv_const]
  · intro t y hy
    have hnhds : ϕ t =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hz
      have hz_abs : M - 1 / 4 < |z| := by linarith [abs_sub_abs_le_abs_sub y z, (abs_lt.mp hz).2]
      exact hzero t z (by linarith [le_max_right |t| |z|])
    rw [hnhds.deriv_eq, deriv_const]

/-- Global uniform bound for a continuous function vanishing outside `[-T, T] × [-R, R]`. -/
lemma bounded_of_box_support {f : ℝ × ℝ → ℝ} {T R : ℝ} (hf_cont : Continuous f)
    (hft : ∀ t y, T ≤ |t| → f (t, y) = 0) (hfy : ∀ t y, R ≤ |y| → f (t, y) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t y, |f (t, y)| ≤ M := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc (a := -T) (b := T)).prod
      (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t y ↦ ?_⟩
  by_cases hp : (t, y) ∈ Icc (-T) T ×ˢ Icc (-R) R
  · exact (hM (t, y) hp).trans (le_max_left _ _)
  · rw [mem_prod, not_and_or] at hp
    rcases hp with ht | hy
    · rw [hft t y (abs_le_of_notMem_Icc ht), abs_zero]; exact le_max_right _ _
    · rw [hfy t y (abs_le_of_notMem_Icc hy), abs_zero]; exact le_max_right _ _

/-- Global Lebesgue integrability of a bounded measurable function supported on `[-R, R]`. -/
lemma integrable_of_bdd_box {f : ℝ → ℝ} {R M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M)
    (hf_zero : ∀ y, R ≤ |y| → f y = 0) : Integrable f volume := by
  have hind : f = (Icc (-R) R).indicator f := by
    ext y
    by_cases hy : y ∈ Icc (-R) R
    · simp [hy]
    · simp [hy, hf_zero y (abs_le_of_notMem_Icc hy)]
  rw [hind]
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) (μ := volume) (M := M)
    measure_Icc_lt_top.ne hf_meas ?_).integrable_indicator measurableSet_Icc
  exact Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hf_bdd y

/-- Initial trace `w(0, y) = w_0(y)` for the locally uniform limit `w` of `interpW w₀ ε_k`. -/
lemma limitW_zero_eq {w₀ w₀' : ℝ → ℝ} {C₁ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) (y : ℝ) :
    w 0 y = w₀ y := by
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hw₀_lip : ∀ x z, |w₀ x - w₀ z| ≤ C₁ * |x - z| := fun x z ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hw₀' u).hasDerivWithinAt) (fun u _ ↦ hC₁ u) convex_univ trivial trivial
  have hw₀_cont : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦ (hw₀' x).continuousAt
  have h_pt_lim : Tendsto (fun k ↦ interpW w₀ (ε (φ k)) 0 y) atTop (𝓝 (w 0 y)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hsub : ({(0, y)} : Set (ℝ × ℝ)) ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      intro p hp
      rw [mem_singleton_iff] at hp
      rw [hp]
      exact ⟨le_rfl, mem_univ y⟩
    obtain ⟨N, hN⟩ := hw_unif {(0, y)} isCompact_singleton hsub δ hδ
    exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk (0, y) (mem_singleton _)⟩
  have h_init_bound : ∀ {δ : ℝ}, 0 < δ → |interpW w₀ δ 0 y - w₀ y| ≤ 4 * C₁ * δ := by
    intro δ hδ
    let j : ℤ := gridIndexY δ y
    have hj_lo : gridY δ j ≤ y := (gridCellY_step hδ y).1
    have hj_hi : y < gridY δ (j + 1) := (gridCellY_step hδ y).2
    have hcell_avg : ∀ m : ℤ,
        (∀ x ∈ Icc (gridY δ m) (gridY δ (m + 1)), |x - y| ≤ 4 * δ) →
        |discreteW w₀ δ 0 m - w₀ y| ≤ 4 * C₁ * δ := by
      intro m hm
      have hle : gridY δ m ≤ gridY δ (m + 1) := (gridY_lt_succ hδ m).le
      have hpos : 0 < gridY δ (m + 1) - gridY δ m := gridY_succ_sub_pos hδ m
      rw [discreteW_zero, discreteInitW_def]
      have hconst : (gridY δ (m + 1) - gridY δ m)⁻¹ *
          ∫ _ in gridY δ m..gridY δ (m + 1), w₀ y = w₀ y := by
        rw [intervalIntegral.integral_const, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
      rw [← hconst, ← mul_sub,
        ← intervalIntegral.integral_sub (hw₀_cont.intervalIntegrable _ _)
          intervalIntegrable_const,
        abs_mul, abs_of_pos (inv_pos.mpr hpos), ← Real.norm_eq_abs]
      calc
        (gridY δ (m + 1) - gridY δ m)⁻¹ *
            ‖∫ x in gridY δ m..gridY δ (m + 1), (w₀ x - w₀ y)‖
          ≤ (gridY δ (m + 1) - gridY δ m)⁻¹ *
              ((4 * C₁ * δ) * |gridY δ (m + 1) - gridY δ m|) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
            rw [uIoc_of_le hle] at hx
            rw [Real.norm_eq_abs]
            calc
              |w₀ x - w₀ y| ≤ C₁ * |x - y| := hw₀_lip x y
              _ ≤ C₁ * (4 * δ) := mul_le_mul_of_nonneg_left (hm x ⟨hx.1.le, hx.2⟩) hC₁_nonneg
              _ = 4 * C₁ * δ := by ring
        _ = 4 * C₁ * δ := by
            rw [abs_of_pos hpos]
            field_simp [hpos.ne']
    have hw_j : |discreteW w₀ δ 0 j - w₀ y| ≤ 4 * C₁ * δ := by
      refine hcell_avg j fun x hx ↦ ?_
      have hsub := abs_gridY_sub_succ_le δ j
      rw [abs_of_pos (gridY_succ_sub_pos hδ j), abs_of_pos hδ] at hsub
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hw_j1 : |discreteW w₀ δ 0 (j + 1) - w₀ y| ≤ 4 * C₁ * δ := by
      refine hcell_avg (j + 1) fun x hx ↦ ?_
      have hsub0 := abs_gridY_sub_succ_le δ j
      have hsub1 := abs_gridY_sub_succ_le δ (j + 1)
      rw [abs_of_pos (gridY_succ_sub_pos hδ j), abs_of_pos hδ] at hsub0
      rw [abs_of_pos (gridY_succ_sub_pos hδ (j + 1)), abs_of_pos hδ] at hsub1
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hinterp_eq : interpW w₀ δ 0 y =
        cellNu δ y * discreteW w₀ δ 0 (j + 1) +
          (1 - cellNu δ y) * discreteW w₀ δ 0 j := by
      have h0t : gridIndexT δ 0 = 0 := by rw [gridIndexT_def]; simp
      rw [interpW_def, cellLambda_def]
      simp only [h0t, mul_zero, gridTime_zero, sub_self, zero_div, zero_mul, zero_add,
        sub_zero, one_mul, j]
    rw [hinterp_eq]
    have hdecomp :
        cellNu δ y * discreteW w₀ δ 0 (j + 1) +
            (1 - cellNu δ y) * discreteW w₀ δ 0 j - w₀ y =
          cellNu δ y * (discreteW w₀ δ 0 (j + 1) - w₀ y) +
            (1 - cellNu δ y) * (discreteW w₀ δ 0 j - w₀ y) := by ring
    rw [hdecomp]
    calc
      |cellNu δ y * (discreteW w₀ δ 0 (j + 1) - w₀ y) +
          (1 - cellNu δ y) * (discreteW w₀ δ 0 j - w₀ y)|
        ≤ |cellNu δ y * (discreteW w₀ δ 0 (j + 1) - w₀ y)| +
            |(1 - cellNu δ y) * (discreteW w₀ δ 0 j - w₀ y)| := abs_add_le _ _
      _ = cellNu δ y * |discreteW w₀ δ 0 (j + 1) - w₀ y| +
            (1 - cellNu δ y) * |discreteW w₀ δ 0 j - w₀ y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (cellNu_nonneg hδ y),
            abs_of_nonneg (one_sub_cellNu_nonneg hδ y)]
      _ ≤ cellNu δ y * (4 * C₁ * δ) + (1 - cellNu δ y) * (4 * C₁ * δ) :=
          add_le_add (mul_le_mul_of_nonneg_left hw_j1 (cellNu_nonneg hδ y))
            (mul_le_mul_of_nonneg_left hw_j (one_sub_cellNu_nonneg hδ y))
      _ = 4 * C₁ * δ := by ring
  have h_pt_lim' : Tendsto (fun k ↦ interpW w₀ (ε (φ k)) 0 y) atTop (𝓝 (w₀ y)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have h4lim : Tendsto (fun k ↦ 4 * C₁ * ε (φ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 4 * C₁)).mul (hε_lim.comp hφ.tendsto_atTop)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h4lim η hη
    refine ⟨N, fun k hk ↦ ?_⟩
    have hNk := hN k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (hε_pos (φ k)).le)] at hNk
    rw [Real.dist_eq]
    exact (h_init_bound (hε_pos (φ k))).trans_lt hNk
  exact tendsto_nhds_unique h_pt_lim h_pt_lim'

/-- Temporal integration by parts on `[0, T]` for `interpW2` and `interpDerivTW2` when
`ϕ(T, ·) = 0`. -/
lemma integral_interpW2_time_ibp {w₀ w₀' : ℝ → ℝ} {C₀ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {ϕ : ℝ → ℝ → ℝ} (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕT : ∀ y, ϕ T y = 0) (y : ℝ) :
    (∫ t in (0 : ℝ)..T, interpW2 w₀ ε t y * deriv (fun s ↦ ϕ s y) t) +
      interpW2 w₀ ε 0 y * ϕ 0 y =
      - ∫ t in (0 : ℝ)..T, interpDerivTW2 w₀ ε t y * ϕ t y := by
  have hdt_cont : Continuous (fun t ↦ deriv (fun s ↦ ϕ s y) t) :=
    (continuous_deriv_t_ws hϕ_diff).comp (continuous_id.prodMk continuous_const)
  have hϕ_y_diff : ∀ t, DifferentiableAt ℝ (fun s ↦ ϕ s y) t := fun t ↦
    ((hϕ_diff.differentiable one_ne_zero).differentiableAt.comp t
      ((differentiableAt_id).prodMk (differentiableAt_const y)))
  have hϕ_rep : ∀ t ∈ Ioc 0 T,
      ϕ t y = - ∫ u in Ioc 0 T, (Ioi t).indicator (fun s ↦ deriv (fun r ↦ ϕ r y) s) u := by
    intro t ht
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := t) (b := T)
      (fun s _ ↦ hϕ_y_diff s) (hdt_cont.intervalIntegrable t T)
    rw [hϕT y, zero_sub, intervalIntegral.integral_of_le ht.2] at hftc
    have hset : Ioc 0 T ∩ Ioi t = Ioc t T := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ioi, hset, hftc, neg_neg]
  have hwt_meas : Measurable (fun t ↦ interpDerivTW2 w₀ ε t y) :=
    (measurable_interpDerivTW2_ws w₀ ε).comp
      (measurable_id.prodMk (measurable_const (a := y)))
  have hwt_bdd : ∀ t,
      |interpDerivTW2 w₀ ε t y| ≤ (1 / 2 : ℝ) * (|w₀' 0| / (8 * ε) + 3 * C₂) := fun t ↦
    abs_interpDerivTW2_le hε (abs_diffQuotQ_zero_le_of_hasDerivAt hw₀' hC₂ hε) t y
  let μI : Measure ℝ := volume.restrict (Ioc 0 T)
  have hwt_μI : Integrable (fun t ↦ interpDerivTW2 w₀ ε t y) μI :=
    (Measure.integrableOn_of_bounded (M := (1 / 2 : ℝ) * (|w₀' 0| / (8 * ε) + 3 * C₂)) (by simp)
      hwt_meas.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hwt_bdd t)).integrable
  have hdt_μI : Integrable (fun u ↦ deriv (fun s ↦ ϕ s y) u) μI := hdt_cont.integrableOn_Ioc
  have h_eq1 : ∫ t in Ioc 0 T, interpDerivTW2 w₀ ε t y * ϕ t y =
      - ∫ t in Ioc 0 T, ∫ u in Ioc 0 T,
        (if t < u then interpDerivTW2 w₀ ε t y * deriv (fun s ↦ ϕ s y) u else 0) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hϕ_rep t ht, mul_neg, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    by_cases htu : t < u <;> simp [htu]
  have hprod_int :
      Integrable (fun q : ℝ × ℝ ↦
        if q.1 < q.2 then interpDerivTW2 w₀ ε q.1 y * deriv (fun s ↦ ϕ s y) q.2 else 0)
      (μI.prod μI) := by
    refine (hwt_μI.norm.mul_prod hdt_μI.norm).mono' ?_ ?_
    · have hind : (fun q : ℝ × ℝ ↦
          if q.1 < q.2 then interpDerivTW2 w₀ ε q.1 y * deriv (fun s ↦ ϕ s y) q.2 else 0) =
          {q : ℝ × ℝ | q.1 < q.2}.indicator
            (fun q ↦ interpDerivTW2 w₀ ε q.1 y * deriv (fun s ↦ ϕ s y) q.2) := by
        ext q; by_cases hlt : q.1 < q.2 <;> simp [hlt]
      rw [hind]
      exact ((hwt_μI.aestronglyMeasurable.comp_fst).mul
        (hdt_μI.aestronglyMeasurable.comp_snd)).indicator
          (measurableSet_lt measurable_fst measurable_snd)
    · refine Eventually.of_forall fun q ↦ ?_
      by_cases hlt : q.1 < q.2
      · simp only [hlt, ↓reduceIte, Real.norm_eq_abs, abs_mul, le_rfl]
      · simp only [hlt, ↓reduceIte, norm_zero]; positivity
  have hswap := integral_integral_swap
    (f := fun t u ↦ if t < u then interpDerivTW2 w₀ ε t y * deriv (fun s ↦ ϕ s y) u else 0)
    hprod_int
  have h_inner : ∀ u ∈ Ioc 0 T,
      (∫ t in Ioc 0 T,
        (if t < u then interpDerivTW2 w₀ ε t y * deriv (fun s ↦ ϕ s y) u else 0)) =
        (interpW2 w₀ ε u y - interpW2 w₀ ε 0 y) * deriv (fun s ↦ ϕ s y) u := by
    intro u hu
    have hset : Ioc 0 T ∩ Iio u = Ioo 0 u := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hu.2⟩, h.2⟩⟩
    have h_ind : (fun t ↦
        if t < u then interpDerivTW2 w₀ ε t y * deriv (fun s ↦ ϕ s y) u else 0) =
        (Iio u).indicator (fun t ↦ interpDerivTW2 w₀ ε t y * deriv (fun s ↦ ϕ s y) u) := by
      ext t; by_cases htu : t < u <;> simp [htu]
    rw [h_ind, setIntegral_indicator measurableSet_Iio, hset, ← integral_Ioc_eq_integral_Ioo,
      integral_mul_const, ← intervalIntegral.integral_of_le hu.1.le,
      intervalIntegral_interpDerivTW2 w₀ hε le_rfl hu.1.le y]
  have h_eq2 : ∫ u in Ioc 0 T, ∫ t in Ioc 0 T,
      (if t < u then interpDerivTW2 w₀ ε t y * deriv (fun s ↦ ϕ s y) u else 0) =
      ∫ u in Ioc 0 T, (interpW2 w₀ ε u y - interpW2 w₀ ε 0 y) * deriv (fun s ↦ ϕ s y) u :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ h_inner u hu
  have hw2_int : IntegrableOn (fun u ↦ interpW2 w₀ ε u y * deriv (fun s ↦ ϕ s y) u) (Ioc 0 T) := by
    refine (hdt_cont.integrableOn_Ioc.bdd_mul (c := C₀)
      ((measurable_interpW2_ws w₀ ε).comp
        (measurable_id.prodMk (measurable_const (a := y)))).aestronglyMeasurable ?_).congr
      (ae_of_all _ fun _ ↦ rfl)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    exact abs_interpW2_le hε
      (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ hε j) hu.1.le y
  have hconst_int :
      IntegrableOn (fun u ↦ interpW2 w₀ ε 0 y * deriv (fun s ↦ ϕ s y) u) (Ioc 0 T) :=
    hdt_cont.integrableOn_Ioc.const_mul (interpW2 w₀ ε 0 y)
  have hconst_val :
      ∫ u in Ioc 0 T, interpW2 w₀ ε 0 y * deriv (fun s ↦ ϕ s y) u =
        - (interpW2 w₀ ε 0 y * ϕ 0 y) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hϕ_y_diff s)
        (hdt_cont.intervalIntegrable 0 T),
      hϕT y, zero_sub]
    ring
  simp_rw [sub_mul] at h_eq2
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    h_eq1, hswap, h_eq2, integral_sub hw2_int hconst_int, hconst_val]
  ring

/-- Cell average of `ϕ(t, ·)` over `[y_j, y_{j+1}]`. -/
@[expose] def cellAvgPhi (ϕ : ℝ → ℝ → ℝ) (ε t : ℝ) (j : ℤ) : ℝ :=
  (gridY ε (j + 1) - gridY ε j)⁻¹ * ∫ y in gridY ε j..gridY ε (j + 1), ϕ t y

/-- Evaluation formula for `cellAvgPhi`. -/
@[simp] theorem cellAvgPhi_apply (ϕ : ℝ → ℝ → ℝ) (ε t : ℝ) (j : ℤ) :
    cellAvgPhi ϕ ε t j =
      (gridY ε (j + 1) - gridY ε j)⁻¹ * ∫ y in gridY ε j..gridY ε (j + 1), ϕ t y :=
  rfl

/-- Cell quadrature discrepancy `L_j^ℓ ((A_{j+1} - ϕ(t, y_{j+1})) - (A_j - ϕ(t, y_j)))` arising
when comparing discrete summation by parts with the spatial derivative integral. -/
@[expose] def weakCellError (w₀ : ℝ → ℝ) (ϕ : ℝ → ℝ → ℝ) (ε t : ℝ) (j : ℤ) : ℝ :=
  diffQuotL w₀ ε (gridIndexT ε t) j *
    ((cellAvgPhi ϕ ε t (j + 1) - ϕ t (gridY ε (j + 1))) -
      (cellAvgPhi ϕ ε t j - ϕ t (gridY ε j)))

/-- Evaluation formula for `weakCellError`. -/
@[simp] theorem weakCellError_apply (w₀ : ℝ → ℝ) (ϕ : ℝ → ℝ → ℝ) (ε t : ℝ) (j : ℤ) :
    weakCellError w₀ ϕ ε t j =
      diffQuotL w₀ ε (gridIndexT ε t) j *
        ((cellAvgPhi ϕ ε t (j + 1) - ϕ t (gridY ε (j + 1))) -
          (cellAvgPhi ϕ ε t j - ϕ t (gridY ε j))) :=
  rfl

/-- Time-measurability of `weakCellError w₀ ϕ ε · j` for continuous `ϕ`. -/
lemma measurable_weakCellError (w₀ : ℝ → ℝ) {ϕ : ℝ → ℝ → ℝ}
    (hϕ_cont : Continuous (Function.uncurry ϕ)) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    Measurable (fun t ↦ weakCellError w₀ ϕ ε t j) := by
  have h : (fun t ↦ weakCellError w₀ ϕ ε t j) =
      fun t ↦ diffQuotL w₀ ε (gridIndexT ε t) j *
        ((cellAvgPhi ϕ ε t (j + 1) - ϕ t (gridY ε (j + 1))) -
          (cellAvgPhi ϕ ε t j - ϕ t (gridY ε j))) :=
    funext fun t ↦ weakCellError_apply w₀ ϕ ε t j
  rw [h]
  have hL_meas : Measurable (fun t ↦ diffQuotL w₀ ε (gridIndexT ε t) j) :=
    (measurable_of_countable (fun ℓ : ℕ ↦ diffQuotL w₀ ε ℓ j)).comp
      (measurable_gridIndexT_ws ε)
  have hA_meas : ∀ m : ℤ, Measurable (fun t ↦ cellAvgPhi ϕ ε t m) := by
    intro m
    have hm : (fun t ↦ cellAvgPhi ϕ ε t m) =
        fun t ↦ (gridY ε (m + 1) - gridY ε m)⁻¹ * ∫ y in gridY ε m..gridY ε (m + 1), ϕ t y :=
      funext fun t ↦ cellAvgPhi_apply ϕ ε t m
    rw [hm]
    have h_int_meas : StronglyMeasurable
        (fun t ↦ ∫ y in gridY ε m..gridY ε (m + 1), ϕ t y) := by
      simp_rw [intervalIntegral.integral_of_le (gridY_lt_succ hε m).le]
      exact hϕ_cont.stronglyMeasurable.integral_prod_right'
    exact measurable_const.mul h_int_meas.measurable
  exact hL_meas.mul (((hA_meas (j + 1)).sub
    (hϕ_cont.comp (continuous_id.prodMk continuous_const)).measurable).sub
    ((hA_meas j).sub
      (hϕ_cont.comp (continuous_id.prodMk continuous_const)).measurable))

private lemma intervalIntegral_tau_mul_interpDerivTW2_mul_phi (w₀ : ℝ → ℝ) (ϕ : ℝ → ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (j : ℤ) :
    - ∫ y in gridY ε j..gridY ε (j + 1), tauSojourn y * interpDerivTW2 w₀ ε t y * ϕ t y =
      - (1 / 2 : ℝ) *
        ((diffQuotL w₀ ε (gridIndexT ε t) j - diffQuotL w₀ ε (gridIndexT ε t) (j - 1)) *
          cellAvgPhi ϕ ε t j) := by
  have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
  have hcongr :
      ∫ y in gridY ε j..gridY ε (j + 1), tauSojourn y * interpDerivTW2 w₀ ε t y * ϕ t y =
        ∫ y in gridY ε j..gridY ε (j + 1),
          ((1 / 2 : ℝ) *
            ((diffQuotL w₀ ε (gridIndexT ε t) j - diffQuotL w₀ ε (gridIndexT ε t) (j - 1)) *
              (gridY ε (j + 1) - gridY ε j)⁻¹)) * ϕ t y := by
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun y hy ↦ ?_
    have hj : gridIndexY ε y = j := (gridIndexY_eq_iff hε j).mpr ⟨hy.1.le, hy.2⟩
    have hτ_ratio : tauSojourn y / (2 * ε) = (gridY ε (j + 1) - gridY ε j)⁻¹ := by
      by_cases hjneg : j < 0
      · have hyneg : y < 0 := hy.2.trans_le (by
          simpa [gridY_zero] using (strictMono_gridY hε).monotone (by omega : j + 1 ≤ 0))
        rw [tauSojourn_of_neg hyneg, gridY_succ_sub, ite_eq_left_iff.mpr (by omega), one_div]
      · have hjnn : 0 ≤ j := Int.not_lt.mp hjneg
        have hypos : 0 < y := (gridY_nonneg_of_nonneg hε.le hjnn).trans_lt hy.1
        rw [tauSojourn_of_pos hypos, gridY_succ_sub, ite_eq_right_iff.mpr (by omega)]
        field_simp [hε.ne']
    rw [interpDerivTW2_def, hj, diffQuotQ_def]
    calc
      tauSojourn y * ((1 / 2 : ℝ) *
          ((diffQuotL w₀ ε (gridIndexT ε t) j -
              diffQuotL w₀ ε (gridIndexT ε t) (j - 1)) / (2 * ε))) * ϕ t y
        = (1 / 2 : ℝ) * ((diffQuotL w₀ ε (gridIndexT ε t) j -
            diffQuotL w₀ ε (gridIndexT ε t) (j - 1)) * (tauSojourn y / (2 * ε))) * ϕ t y := by
          ring
      _ = ((1 / 2 : ℝ) *
            ((diffQuotL w₀ ε (gridIndexT ε t) j - diffQuotL w₀ ε (gridIndexT ε t) (j - 1)) *
              (gridY ε (j + 1) - gridY ε j)⁻¹)) * ϕ t y := by
          rw [hτ_ratio]
  rw [hcongr, intervalIntegral.integral_const_mul, cellAvgPhi]
  ring

private lemma intervalIntegral_interpDerivYW3_mul_deriv_phi (w₀ : ℝ → ℝ) (ϕ : ℝ → ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ)) (t : ℝ) (j : ℤ) :
    ∫ y in gridY ε j..gridY ε (j + 1), interpDerivYW3 w₀ ε t y * deriv (ϕ t) y =
      diffQuotL w₀ ε (gridIndexT ε t) j * (ϕ t (gridY ε (j + 1)) - ϕ t (gridY ε j)) := by
  have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
  have hcongr :
      ∫ y in gridY ε j..gridY ε (j + 1), interpDerivYW3 w₀ ε t y * deriv (ϕ t) y =
        ∫ y in gridY ε j..gridY ε (j + 1),
          diffQuotL w₀ ε (gridIndexT ε t) j * deriv (ϕ t) y := by
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun y hy ↦ ?_
    have hj : gridIndexY ε y = j := (gridIndexY_eq_iff hε j).mpr ⟨hy.1.le, hy.2⟩
    rw [interpDerivYW3_def, hj]
  have hϕ_t_diff : ∀ y, DifferentiableAt ℝ (ϕ t) y := fun y ↦
    ((hϕ_diff.differentiable one_ne_zero).differentiableAt.comp y
      ((differentiableAt_const t).prodMk differentiableAt_id))
  have hdy_cont : Continuous (deriv (ϕ t)) :=
    (continuous_deriv_y_ws hϕ_diff).comp (continuous_const.prodMk continuous_id)
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ hϕ_t_diff y)
      (hdy_cont.intervalIntegrable _ _)]

private lemma finset_sum_by_parts_Icc (a b : ℤ) (hab : a ≤ b) (L A : ℤ → ℝ)
    (ha : A a = 0) (hb : A (b + 1) = 0) :
    ∑ j ∈ Finset.Icc a b, (L j - L (j - 1)) * A j =
      - ∑ j ∈ Finset.Icc a b, L j * (A (j + 1) - A j) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb_eq : b = a + (n : ℤ) := by omega
  subst hb_eq
  have h_img : Finset.Icc a (a + (n : ℤ)) = (Finset.range (n + 1)).image (fun k : ℕ ↦ a + k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hlo, hhi⟩
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hlo)
      exact ⟨k, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [h_img, Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega),
    Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]
  have htelescope : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), (L (a + k) - L (a + k - 1)) * A (a + k)) +
        (∑ k ∈ Finset.range (m + 1), L (a + k) * (A (a + k + 1) - A (a + k))) =
        L (a + m) * A (a + m + 1) - L (a - 1) * A a := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
      ring
    | succ m ihm =>
      rw [Finset.sum_range_succ (fun k ↦ (L (a + k) - L (a + k - 1)) * A (a + k)),
        Finset.sum_range_succ (fun k ↦ L (a + k) * (A (a + k + 1) - A (a + k)))]
      have hidx : a + (m + 1 : ℕ) - 1 = a + (m : ℤ) := by push_cast; ring
      have hidx2 : a + (m + 1 : ℕ) = a + (m : ℤ) + 1 := by push_cast; ring
      have hterm_eq :
          (L (a + (m + 1 : ℕ)) - L (a + (m + 1 : ℕ) - 1)) * A (a + (m + 1 : ℕ)) =
            (L (a + (m : ℤ) + 1) - L (a + (m : ℤ))) * A (a + (m : ℤ) + 1) := by
        rw [hidx, hidx2]
      rw [hterm_eq, hidx2]
      linear_combination ihm
  have h := htelescope n
  rw [ha, hb, mul_zero, mul_zero, sub_zero] at h
  linarith

private lemma spatial_cell_vanish_of_large {ϕ : ℝ → ℝ → ℝ} {ε R : ℝ} (hε : 0 < ε)
    (hϕ_supp_y : ∀ t y, R ≤ |y| → ϕ t y = 0) (t : ℝ) {j : ℤ}
    (hj : R / ε + 1 ≤ |(j : ℝ)|) :
    (∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), R ≤ |y|) ∧
      cellAvgPhi ϕ ε t j = 0 ∧ ∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), ϕ t y = 0 := by
  have hcell : ∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), R ≤ |y| := by
    intro y hy
    rcases le_or_gt R 0 with hR0 | hRpos
    · exact hR0.trans (abs_nonneg y)
    · rcases le_or_gt 0 j with hjnn | hjneg
      · have hge : R ≤ (j : ℝ) * ε := by
          have h1 : (j : ℝ) = |(j : ℝ)| := (abs_of_nonneg (Int.cast_nonneg hjnn)).symm
          exact (div_le_iff₀ hε).mp (by linarith)
        rw [gridY_of_nonneg hjnn] at hy
        exact (hge.trans hy.1).trans (le_abs_self y)
      · have hjle : (j : ℝ) ≤ -(R / ε + 1) := by
          have h1 : |(j : ℝ)| = -(j : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hjneg)
          linarith
        have hsub := gridY_succ_sub ε j
        rw [ite_eq_left_iff.mpr (by omega), gridY_of_neg hjneg] at hsub
        have hy_le : y ≤ -R := by
          have hmul : (j : ℝ) * ε ≤ -(R / ε + 1) * ε := mul_le_mul_of_nonneg_right hjle hε.le
          have hdiv : R / ε * ε = R := div_mul_cancel₀ R hε.ne'
          have hlin : -(R / ε + 1) * ε = -(R / ε * ε) - ε := by ring
          have hlin2 : 2 * (j : ℝ) * ε = 2 * ((j : ℝ) * ε) := by ring
          linarith [hy.2]
        exact (by linarith : R ≤ -y).trans (neg_le_abs y)
  have hpt : ∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), ϕ t y = 0 :=
    fun y hy ↦ hϕ_supp_y t y (hcell y hy)
  have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
  refine ⟨hcell, ?_, hpt⟩
  rw [cellAvgPhi, intervalIntegral.integral_congr fun y hy ↦ hpt y (uIcc_of_le hle ▸ hy),
    intervalIntegral.integral_zero, mul_zero]

/-- Spatial discrete summation-by-parts identity decomposing
`-\int \tau(y) \partial_t w_2^\varepsilon(t,y) \phi(t,y)\,dy` into
`\frac{1}{2}\int \partial_y w_3^\varepsilon(t,y) \partial_y \phi(t,y)\,dy` plus the finite sum of
`weakCellError` over `[-J-1, J+1]`. -/
lemma spatial_ibp_identity (w₀ : ℝ → ℝ) (ϕ : ℝ → ℝ → ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp_y : ∀ t y, R ≤ |y| → ϕ t y = 0)
    (hdϕ_supp_y : ∀ t y, R ≤ |y| → deriv (ϕ t) y = 0)
    (J : ℕ) (hJ : R / ε + 3 ≤ (J : ℝ)) (t : ℝ) :
    - ∫ y, tauSojourn y * interpDerivTW2 w₀ ε t y * ϕ t y =
      ((1 / 2 : ℝ) * ∫ y, interpDerivYW3 w₀ ε t y * deriv (ϕ t) y) +
        (1 / 2 : ℝ) *
          ∑ j ∈ Finset.Icc (-(J : ℤ) - 1) ((J : ℤ) + 1), weakCellError w₀ ϕ ε t j := by
  have hϕt_cont : Continuous (ϕ t) :=
    hϕ_diff.continuous.comp (continuous_const.prodMk continuous_id)
  have hdϕt_cont : Continuous (deriv (ϕ t)) :=
    (continuous_deriv_y_ws hϕ_diff).comp (continuous_const.prodMk continuous_id)
  let a : ℤ := -(J : ℤ) - 1
  let b : ℤ := (J : ℤ) + 1
  have hab : a ≤ b := by dsimp [a, b]; omega
  have ha_abs : R / ε + 1 ≤ |(a : ℝ)| := by
    have h1 : (a : ℝ) = -(J : ℝ) - 1 := by dsimp [a]; push_cast; ring
    rw [h1, abs_of_neg (by linarith [show (0 : ℝ) ≤ J by positivity])]; linarith
  have hb1_abs : R / ε + 1 ≤ |((b + 1 : ℤ) : ℝ)| := by
    have h1 : ((b + 1 : ℤ) : ℝ) = (J : ℝ) + 2 := by dsimp [b]; push_cast; ring
    rw [h1, abs_of_nonneg (by positivity)]; linarith
  have hvanish_out : ∀ j : ℤ, j ∉ Finset.Icc a b →
      (∫ y in gridY ε j..gridY ε (j + 1), tauSojourn y * interpDerivTW2 w₀ ε t y * ϕ t y) = 0 ∧
      (∫ y in gridY ε j..gridY ε (j + 1), interpDerivYW3 w₀ ε t y * deriv (ϕ t) y) = 0 := by
    intro j hj
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    have hj_abs : R / ε + 1 ≤ |(j : ℝ)| := by
      rcases hj with hlt | hgt
      · have h1 : (j : ℝ) ≤ -(J : ℝ) - 2 := by
          have : j ≤ -(J : ℤ) - 2 := by dsimp [a] at hlt; omega
          exact_mod_cast this
        rw [abs_of_neg (by linarith [show (0 : ℝ) ≤ J by positivity])]; linarith
      · have h1 : (J : ℝ) + 2 ≤ (j : ℝ) := by
          have : (J : ℤ) + 2 ≤ j := by dsimp [b] at hgt; omega
          exact_mod_cast this
        rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ J by positivity])]; linarith
    obtain ⟨hcell, _, hpt⟩ := spatial_cell_vanish_of_large hε hϕ_supp_y t hj_abs
    have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
    refine ⟨?_, ?_⟩
    · rw [intervalIntegral.integral_congr fun y hy ↦ by
        rw [hpt y (uIcc_of_le hle ▸ hy), mul_zero], intervalIntegral.integral_zero]
    · rw [intervalIntegral.integral_congr fun y hy ↦ by
        rw [hdϕ_supp_y t y (hcell y (uIcc_of_le hle ▸ hy)), mul_zero],
        intervalIntegral.integral_zero]
  have h_idx_mem : ∀ y ∈ Icc (-R) R,
      gridIndexY ε y ∈ Finset.Icc (gridIndexY ε (-R)) (gridIndexY ε R) := by
    intro y hy
    rw [Finset.mem_Icc]
    have hlo_y := (gridCellY_step hε (-R)).1
    have hhi_y := (gridCellY_step hε R).2
    have hcur := gridCellY_step hε y
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h1 : gridY ε (gridIndexY ε y + 1) ≤ gridY ε (gridIndexY ε (-R)) :=
        (strictMono_gridY hε).monotone (by omega)
      linarith [hcur.2, hy.1]
    · by_contra hgt; push Not at hgt
      have h1 : gridY ε (gridIndexY ε R + 1) ≤ gridY ε (gridIndexY ε y) :=
        (strictMono_gridY hε).monotone (by omega)
      linarith [hcur.1, hy.2]
  let S_idx := Finset.Icc (gridIndexY ε (-R)) (gridIndexY ε R)
  have hint1 : Integrable (fun y ↦ tauSojourn y * interpDerivTW2 w₀ ε t y * ϕ t y) := by
    obtain ⟨Mϕ, hMϕ⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hϕt_cont.continuousOn
    let MQ : ℝ := ∑ k ∈ S_idx, |diffQuotQ w₀ ε (gridIndexT ε t) k|
    refine integrable_of_bdd_box (R := R)
      (M := 2 * ((1 / 2 : ℝ) * MQ) * max Mϕ 0)
      (((measurable_tauSojourn.mul
        ((measurable_interpDerivTW2_ws w₀ ε).comp
          ((measurable_const (a := t)).prodMk measurable_id))).mul
        hϕt_cont.measurable).aestronglyMeasurable)
      (fun y ↦ by
        by_cases hy : y ∈ Icc (-R) R
        · rw [abs_mul, abs_mul, abs_of_pos (tauSojourn_pos y), interpDerivTW2_def, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
          have hq : |diffQuotQ w₀ ε (gridIndexT ε t) (gridIndexY ε y)| ≤ MQ :=
            Finset.single_le_sum (f := fun k ↦ |diffQuotQ w₀ ε (gridIndexT ε t) k|)
              (fun _ _ ↦ abs_nonneg _) (h_idx_mem y hy)
          have hϕb : |ϕ t y| ≤ max Mϕ 0 := (hMϕ y hy).trans (le_max_left _ _)
          exact mul_le_mul
            (mul_le_mul (tauSojourn_le_two y)
              (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 1 / 2))
              (by positivity) (by positivity))
            hϕb (abs_nonneg _) (by positivity)
        · rw [hϕ_supp_y t y (abs_le_of_notMem_Icc hy), mul_zero, abs_zero]
          have hMQ0 : 0 ≤ MQ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hM0 : 0 ≤ max Mϕ 0 := le_max_right _ _
          positivity)
      (fun y hyR ↦ by rw [hϕ_supp_y t y hyR, mul_zero])
  have hint2 : Integrable (fun y ↦ interpDerivYW3 w₀ ε t y * deriv (ϕ t) y) := by
    obtain ⟨Mdϕ, hMdϕ⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hdϕt_cont.continuousOn
    let ML : ℝ := ∑ k ∈ S_idx, |diffQuotL w₀ ε (gridIndexT ε t) k|
    refine integrable_of_bdd_box (R := R) (M := ML * max Mdϕ 0)
      (((measurable_interpDerivYW3_ws w₀ ε).comp
        ((measurable_const (a := t)).prodMk measurable_id)).mul
        hdϕt_cont.measurable).aestronglyMeasurable
      (fun y ↦ by
        by_cases hy : y ∈ Icc (-R) R
        · rw [abs_mul, interpDerivYW3_def]
          have hl : |diffQuotL w₀ ε (gridIndexT ε t) (gridIndexY ε y)| ≤ ML :=
            Finset.single_le_sum (f := fun k ↦ |diffQuotL w₀ ε (gridIndexT ε t) k|)
              (fun _ _ ↦ abs_nonneg _) (h_idx_mem y hy)
          have hdb : |deriv (ϕ t) y| ≤ max Mdϕ 0 := (hMdϕ y hy).trans (le_max_left _ _)
          exact mul_le_mul hl hdb (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        · rw [hdϕ_supp_y t y (abs_le_of_notMem_Icc hy), mul_zero, abs_zero]
          exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right _ _))
      (fun y hyR ↦ by rw [hdϕ_supp_y t y hyR, mul_zero])
  have hsum1 :
      ∫ y, tauSojourn y * interpDerivTW2 w₀ ε t y * ϕ t y =
        ∑ j ∈ Finset.Icc a b,
          ∫ y in gridY ε j..gridY ε (j + 1),
            tauSojourn y * interpDerivTW2 w₀ ε t y * ϕ t y := by
    rw [← (hasSum_integral_gridY hint1 hε).tsum_eq]
    exact tsum_eq_sum fun j hj ↦ (hvanish_out j hj).1
  have hsum2 :
      ∫ y, interpDerivYW3 w₀ ε t y * deriv (ϕ t) y =
        ∑ j ∈ Finset.Icc a b,
          ∫ y in gridY ε j..gridY ε (j + 1), interpDerivYW3 w₀ ε t y * deriv (ϕ t) y := by
    rw [← (hasSum_integral_gridY hint2 hε).tsum_eq]
    exact tsum_eq_sum fun j hj ↦ (hvanish_out j hj).2
  have hsbp := finset_sum_by_parts_Icc a b hab (diffQuotL w₀ ε (gridIndexT ε t))
    (cellAvgPhi ϕ ε t)
    (spatial_cell_vanish_of_large hε hϕ_supp_y t ha_abs).2.1
    (spatial_cell_vanish_of_large hε hϕ_supp_y t hb1_abs).2.1
  rw [hsum1, hsum2, ← Finset.sum_neg_distrib]
  simp_rw [intervalIntegral_tau_mul_interpDerivTW2_mul_phi w₀ ϕ hε t,
    intervalIntegral_interpDerivYW3_mul_deriv_phi w₀ ϕ hε hϕ_diff t]
  rw [← Finset.mul_sum, hsbp]
  have hterm : ∀ j ∈ Finset.Icc a b,
      diffQuotL w₀ ε (gridIndexT ε t) j * (cellAvgPhi ϕ ε t (j + 1) - cellAvgPhi ϕ ε t j) =
        diffQuotL w₀ ε (gridIndexT ε t) j * (ϕ t (gridY ε (j + 1)) - ϕ t (gridY ε j)) +
          weakCellError w₀ ϕ ε t j := by
    intro j _; rw [weakCellError]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  dsimp [a, b]
  ring

/-- Interface cell quadrature error bound at `j = -1` (where cell widths jump between `2ε` and
`ε`): `|weakCellError w₀ ϕ ε t (-1)| ≤ 4 C_1 M_{d\phi} ε`. -/
lemma abs_weakCellError_interface_le {w₀ w₀' : ℝ → ℝ} {C₁ M_dϕ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ϕ : ℝ → ℝ → ℝ} (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hM_dϕ : ∀ t y, |deriv (ϕ t) y| ≤ M_dϕ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |weakCellError w₀ ϕ ε t (-1)| ≤ 4 * C₁ * M_dϕ * ε := by
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hM_nonneg : 0 ≤ M_dϕ := (abs_nonneg _).trans (hM_dϕ 0 0)
  have hL_le : |diffQuotL w₀ ε (gridIndexT ε t) (-1)| ≤ C₁ :=
    abs_diffQuotL_le hε.ne' (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hε) _ _
  have hcell_err : ∀ k : ℤ, |cellAvgPhi ϕ ε t k - ϕ t (gridY ε k)| ≤ 2 * M_dϕ * ε := by
    intro k
    have hk_pos : 0 < gridY ε (k + 1) - gridY ε k := gridY_succ_sub_pos hε k
    have hk_le : gridY ε (k + 1) - gridY ε k ≤ 2 * ε := by
      have h := abs_gridY_sub_succ_le ε k
      rwa [abs_of_pos hk_pos, abs_of_pos hε] at h
    have hϕt_cont : Continuous (ϕ t) :=
      hϕ_diff.continuous.comp (continuous_const.prodMk continuous_id)
    have hϕt_lip : ∀ x z : ℝ, |ϕ t x - ϕ t z| ≤ M_dϕ * |x - z| := by
      intro x z
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ ((hϕ_diff.differentiable one_ne_zero).differentiableAt.comp u
          ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt.hasDerivWithinAt)
        (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hM_dϕ t u)
        convex_univ (mem_univ z) (mem_univ x)
      rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hsub_int :
        cellAvgPhi ϕ ε t k - ϕ t (gridY ε k) =
          (gridY ε (k + 1) - gridY ε k)⁻¹ *
            ∫ y in gridY ε k..gridY ε (k + 1), (ϕ t y - ϕ t (gridY ε k)) := by
      rw [cellAvgPhi, intervalIntegral.integral_sub (hϕt_cont.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hk_pos.ne']
    rw [hsub_int, abs_mul, abs_of_pos (inv_pos.mpr hk_pos), ← Real.norm_eq_abs]
    have hint_le :
        ‖∫ y in gridY ε k..gridY ε (k + 1), (ϕ t y - ϕ t (gridY ε k))‖ ≤
          (2 * M_dϕ * ε) * (gridY ε (k + 1) - gridY ε k) := by
      calc
        ‖∫ y in gridY ε k..gridY ε (k + 1), (ϕ t y - ϕ t (gridY ε k))‖
          ≤ (2 * M_dϕ * ε) * |gridY ε (k + 1) - gridY ε k| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
              rw [uIoc_of_le (gridY_lt_succ hε k).le] at hy
              rw [Real.norm_eq_abs]
              have hy_dist : |y - gridY ε k| ≤ 2 * ε := by
                rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]; linarith [hy.2]
              calc
                |ϕ t y - ϕ t (gridY ε k)| ≤ M_dϕ * |y - gridY ε k| := hϕt_lip y (gridY ε k)
                _ ≤ M_dϕ * (2 * ε) := mul_le_mul_of_nonneg_left hy_dist hM_nonneg
                _ = 2 * M_dϕ * ε := by ring
        _ = (2 * M_dϕ * ε) * (gridY ε (k + 1) - gridY ε k) := by rw [abs_of_pos hk_pos]
    calc
      (gridY ε (k + 1) - gridY ε k)⁻¹ *
          ‖∫ y in gridY ε k..gridY ε (k + 1), (ϕ t y - ϕ t (gridY ε k))‖
        ≤ (gridY ε (k + 1) - gridY ε k)⁻¹ *
            ((2 * M_dϕ * ε) * (gridY ε (k + 1) - gridY ε k)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hk_pos.le)
      _ = 2 * M_dϕ * ε := by field_simp [hk_pos.ne']
  rw [weakCellError, abs_mul]
  have hdiff_le :
      |(cellAvgPhi ϕ ε t (-1 + 1) - ϕ t (gridY ε (-1 + 1))) -
          (cellAvgPhi ϕ ε t (-1) - ϕ t (gridY ε (-1)))| ≤ 4 * M_dϕ * ε := by
    calc
      |(cellAvgPhi ϕ ε t (-1 + 1) - ϕ t (gridY ε (-1 + 1))) -
          (cellAvgPhi ϕ ε t (-1) - ϕ t (gridY ε (-1)))|
        ≤ |cellAvgPhi ϕ ε t (-1 + 1) - ϕ t (gridY ε (-1 + 1))| +
            |cellAvgPhi ϕ ε t (-1) - ϕ t (gridY ε (-1))| := abs_sub _ _
      _ ≤ 2 * M_dϕ * ε + 2 * M_dϕ * ε := add_le_add (hcell_err _) (hcell_err _)
      _ = 4 * M_dϕ * ε := by ring
  calc
    |diffQuotL w₀ ε (gridIndexT ε t) (-1)| *
        |(cellAvgPhi ϕ ε t (-1 + 1) - ϕ t (gridY ε (-1 + 1))) -
          (cellAvgPhi ϕ ε t (-1) - ϕ t (gridY ε (-1)))|
      ≤ C₁ * (4 * M_dϕ * ε) := mul_le_mul hL_le hdiff_le (abs_nonneg _) hC₁_nonneg
    _ = 4 * C₁ * M_dϕ * ε := by ring

/-- Uniform-cell quadrature error cancellation bound for `j ≠ -1` (where adjacent cells `[y_j,
y_{j+1}]` and `[y_{j+1}, y_{j+2}]` have identical width `h ∈ {ε, 2ε}`):
`|weakCellError w₀ ϕ ε t j| ≤ 2 C_1 η ε`. -/
lemma abs_weakCellError_regular_le {w₀ w₀' : ℝ → ℝ} {C₁ η : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ϕ : ℝ → ℝ → ℝ} (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    {ε : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (h_unif_dϕ : ∀ t y₁ y₂, |y₁ - y₂| ≤ 2 * ε → |deriv (ϕ t) y₁ - deriv (ϕ t) y₂| ≤ η)
    (t : ℝ) {j : ℤ} (hj : j ≠ -1) :
    |weakCellError w₀ ϕ ε t j| ≤ 2 * C₁ * η * ε := by
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hL_le : |diffQuotL w₀ ε (gridIndexT ε t) j| ≤ C₁ :=
    abs_diffQuotL_le hε.ne' (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hε) _ _
  let h := gridY ε (j + 1) - gridY ε j
  have hh_pos : 0 < h := gridY_succ_sub_pos hε j
  have hh_le : h ≤ 2 * ε := by
    have h1 := abs_gridY_sub_succ_le ε j
    rwa [abs_of_pos hh_pos, abs_of_pos hε] at h1
  have hh_next : gridY ε (j + 1 + 1) - gridY ε (j + 1) = h := by
    dsimp [h]
    rw [gridY_succ_sub ε (j + 1), gridY_succ_sub ε j]
    by_cases hjneg : j < 0
    · have hj1 : j + 1 < 0 := by omega
      simp [hjneg, hj1]
    · have hj1 : ¬j + 1 < 0 := by omega
      simp [hjneg, hj1]
  have hϕt_cont : Continuous (ϕ t) :=
    hϕ_diff.continuous.comp (continuous_const.prodMk continuous_id)
  have havg_shift : ∀ k : ℤ, gridY ε (k + 1) - gridY ε k = h →
      cellAvgPhi ϕ ε t k - ϕ t (gridY ε k) =
        h⁻¹ * ∫ u in (0 : ℝ)..h, (ϕ t (gridY ε k + u) - ϕ t (gridY ε k)) := by
    intro k hk
    rw [cellAvgPhi, hk]
    have hcomp :
        ∫ y in gridY ε k..gridY ε (k + 1), ϕ t y =
          ∫ u in (0 : ℝ)..h, ϕ t (gridY ε k + u) := by
      have hend : gridY ε k + h = gridY ε (k + 1) := by linarith
      rw [← hend]
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (ϕ t) (gridY ε k) (a := 0) (b := h)).symm
    have hshift_cont : Continuous (fun u : ℝ ↦ ϕ t (gridY ε k + u)) :=
      hϕt_cont.comp (continuous_const.add continuous_id)
    rw [hcomp, intervalIntegral.integral_sub
      (hshift_cont.intervalIntegrable 0 h)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hh_pos.ne']
    ring
  have hdiff_avg :
      (cellAvgPhi ϕ ε t (j + 1) - ϕ t (gridY ε (j + 1))) -
          (cellAvgPhi ϕ ε t j - ϕ t (gridY ε j)) =
        h⁻¹ * ∫ u in (0 : ℝ)..h,
          ((ϕ t (gridY ε (j + 1) + u) - ϕ t (gridY ε (j + 1))) -
            (ϕ t (gridY ε j + u) - ϕ t (gridY ε j))) := by
    rw [havg_shift (j + 1) hh_next, havg_shift j rfl, ← mul_sub]
    congr 1
    exact (intervalIntegral.integral_sub
      (((hϕt_cont.comp (continuous_const.add continuous_id)).sub
        continuous_const).intervalIntegrable 0 h)
      (((hϕt_cont.comp (continuous_const.add continuous_id)).sub
        continuous_const).intervalIntegrable 0 h)).symm
  have h_inner_le : ∀ u ∈ Icc (0 : ℝ) h,
      |(ϕ t (gridY ε (j + 1) + u) - ϕ t (gridY ε (j + 1))) -
        (ϕ t (gridY ε j + u) - ϕ t (gridY ε j))| ≤ η * h := by
    intro u hu
    let g : ℝ → ℝ := fun s ↦ ϕ t (gridY ε (j + 1) + s) - ϕ t (gridY ε j + s)
    let g' : ℝ → ℝ := fun s ↦ deriv (ϕ t) (gridY ε (j + 1) + s) - deriv (ϕ t) (gridY ε j + s)
    have h_shift_deriv : ∀ c s : ℝ,
        HasDerivAt (fun r ↦ ϕ t (c + r)) (deriv (ϕ t) (c + s)) s := by
      intro c s
      have h1 : HasDerivAt (ϕ t) (deriv (ϕ t) (c + s)) (c + s) :=
        ((hϕ_diff.differentiable one_ne_zero).differentiableAt.comp (c + s)
          ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
      simpa [Function.comp_def] using h1.comp s ((hasDerivAt_id s).const_add c)
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) u, HasDerivWithinAt g (g' s) (Icc 0 u) s :=
      fun s _ ↦ ((h_shift_deriv (gridY ε (j + 1)) s).sub
        (h_shift_deriv (gridY ε j) s)).hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun s _ ↦ by
        rw [Real.norm_eq_abs]
        refine h_unif_dϕ t _ _ ?_
        have hgap : (gridY ε (j + 1) + s) - (gridY ε j + s) = h := by dsimp [h]; ring
        rw [hgap, abs_of_pos hh_pos]
        exact hh_le)
      (convex_Icc 0 u) ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hmvt
    have hg_diff : g u - g 0 =
        (ϕ t (gridY ε (j + 1) + u) - ϕ t (gridY ε (j + 1))) -
          (ϕ t (gridY ε j + u) - ϕ t (gridY ε j)) := by
      dsimp [g]; ring
    rw [← hg_diff]
    exact hmvt.trans (mul_le_mul_of_nonneg_left hu.2 hη)
  rw [weakCellError, abs_mul, hdiff_avg, abs_mul, abs_of_pos (inv_pos.mpr hh_pos),
    ← Real.norm_eq_abs]
  have hint_norm :
      ‖∫ u in (0 : ℝ)..h,
          ((ϕ t (gridY ε (j + 1) + u) - ϕ t (gridY ε (j + 1))) -
            (ϕ t (gridY ε j + u) - ϕ t (gridY ε j)))‖ ≤ (η * h) * h := by
    calc
      ‖∫ u in (0 : ℝ)..h,
          ((ϕ t (gridY ε (j + 1) + u) - ϕ t (gridY ε (j + 1))) -
            (ϕ t (gridY ε j + u) - ϕ t (gridY ε j)))‖
        ≤ (η * h) * |h - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
            rw [uIoc_of_le hh_pos.le] at hu; rw [Real.norm_eq_abs]
            exact h_inner_le u ⟨hu.1.le, hu.2⟩
      _ = (η * h) * h := by rw [sub_zero, abs_of_pos hh_pos]
  calc
    |diffQuotL w₀ ε (gridIndexT ε t) j| *
        (h⁻¹ * ‖∫ u in (0 : ℝ)..h,
          ((ϕ t (gridY ε (j + 1) + u) - ϕ t (gridY ε (j + 1))) -
            (ϕ t (gridY ε j + u) - ϕ t (gridY ε j)))‖)
      ≤ C₁ * (h⁻¹ * ((η * h) * h)) :=
        mul_le_mul hL_le
          (mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hh_pos.le))
          (by positivity) hC₁_nonneg
    _ = C₁ * (η * h) := by field_simp [hh_pos.ne']
    _ ≤ C₁ * (η * (2 * ε)) := by gcongr
    _ = 2 * C₁ * η * ε := by ring

end Papers.arxiv_2302_06275
