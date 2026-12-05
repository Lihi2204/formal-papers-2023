module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.ContinuousHeatLaplace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bulk Jump Laplace Transform and Uniform `L¹` Bounds

This module establishes the Laplace transform identity and uniform `L¹((0, ∞)^N)` norm bound
`laplace_bulkJump_add` for the bulk energy-exchange kernel `bulkJumpIn x y + bulkJumpOut x y`
(`x ≠ y`) evaluated on a product exponential density (`arXiv:2307.02793v2`, Section 5).

## Main declarations

* `laplace_bulkJump_add`: exact Laplace transform
  `prodExponentialMGF m t * (log (exponentialMGF (m x) (t y)) - log (exponentialMGF (m x) (t x)))`
  and uniform `L¹((0, ∞)^N)` bound for bulk nearest-neighbor jumps.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

private def bulkKernelA {N : ℕ} (m t : Fin N → ℝ) (y : Fin N) (cA : ℝ → ℝ)
    (z : Fin N → ℝ) : ℝ :=
  ∫ α in Set.Ioi 0,
    cA α * ∏ k : Fin N, if k = y then phiGt m t y α (z k) else phiBase m t k (z k)

private def bulkKernelB {N : ℕ} (m t : Fin N → ℝ) (u v : Fin N)
    (z : Fin N → ℝ) : ℝ :=
  ∫ α in Set.Ioi 0,
    α⁻¹ * ∏ k : Fin N,
      if k = u then phiLt m t u α (z k)
      else if k = v then phiGt m t v α (z k)
      else phiBase m t k (z k)

private lemma bulkPieceA_eval {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b)
    {t : Fin N → ℝ} (ht : ∀ k, t k ≤ 0) (x y : Fin N) :
    let cA : ℝ → ℝ := fun α ↦ α⁻¹ * (Real.exp (α / m y - α / m x) - 1)
    IntegrableOn (bulkKernelA m t y cA) (posDomain N) volume ∧
    (∫ z in posDomain N, bulkKernelA m t y cA z) =
      prodExponentialMGF m t * Real.log (((m y)⁻¹ - t y) / ((m x)⁻¹ - t y)) ∧
    (∫ z in posDomain N, ‖bulkKernelA m t y cA z‖) ≤ Real.log ((a⁻¹ - t y) / b⁻¹) := by
  intro cA
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k).1
  have hMGF_le : prodExponentialMGF m t ≤ 1 := prodExponentialMGF_le_one hm_pos ht
  let aA : ℝ := (m x)⁻¹ - t y
  let bA : ℝ := (m y)⁻¹ - t y
  have haA : 0 < aA := by linarith [inv_pos.mpr (hm_pos x), ht y]
  have hbA : 0 < bA := by linarith [inv_pos.mpr (hm_pos y), ht y]
  have hcA : Measurable cA :=
    measurable_id.inv.mul ((Real.continuous_exp.measurable.comp
      ((measurable_id.div_const (m y)).sub (measurable_id.div_const (m x)))).sub
        measurable_const)
  have hTA := master_tonelli_frullani_phiGt hm_pos ht cA hcA y haA hbA fun α _ ↦ by
    dsimp only [cA, aA, bA]
    have h1 : Real.exp (α / m y - α / m x) * Real.exp ((t y - (m y)⁻¹) * α) =
        Real.exp (-(((m x)⁻¹ - t y) * α)) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((t y - (m y)⁻¹) * α) = Real.exp (-(((m y)⁻¹ - t y) * α)) := by
      congr 1; ring
    rw [← h2, ← h1, div_eq_mul_inv]; ring
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr (ha.trans_le hab)
  have hmx_lo : b⁻¹ ≤ (m x)⁻¹ := inv_anti₀ (hm_pos x) (hm x).2
  have hmy_lo : b⁻¹ ≤ (m y)⁻¹ := inv_anti₀ (hm_pos y) (hm y).2
  have hmx_hi : (m x)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hm x).1
  have hmy_hi : (m y)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hm y).1
  have hlogA : |Real.log (bA / aA)| ≤ Real.log ((a⁻¹ - t y) / b⁻¹) :=
    abs_log_div_le_of_bounds hb_inv
      (by dsimp [aA]; linarith [ht y]) (by dsimp [aA]; linarith)
      (by dsimp [bA]; linarith [ht y]) (by dsimp [bA]; linarith)
  refine ⟨hTA.1, hTA.2.1, ?_⟩
  exact hTA.2.2.trans ((mul_le_of_le_one_left (abs_nonneg _) hMGF_le).trans hlogA)

private lemma bulkPieceB_eval {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b)
    {t : Fin N → ℝ} (ht : ∀ k, t k ≤ 0) {u v : Fin N} (huv : u ≠ v) :
    IntegrableOn (bulkKernelB m t u v) (posDomain N) volume ∧
    (∫ z in posDomain N, bulkKernelB m t u v z) =
      prodExponentialMGF m t * Real.log (((m u)⁻¹ - t u + (m v)⁻¹ - t v) / ((m v)⁻¹ - t v)) ∧
    (∫ z in posDomain N, ‖bulkKernelB m t u v z‖) ≤
      Real.log ((2 * a⁻¹ - t u - t v) / b⁻¹) := by
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k).1
  have hMGF_le : prodExponentialMGF m t ≤ 1 := prodExponentialMGF_le_one hm_pos ht
  let aB : ℝ := (m v)⁻¹ - t v
  let bB : ℝ := (m u)⁻¹ - t u + (m v)⁻¹ - t v
  have haB : 0 < aB := by linarith [inv_pos.mpr (hm_pos v), ht v]
  have hbB : 0 < bB := by linarith [inv_pos.mpr (hm_pos u), ht u, haB]
  have hTB := master_tonelli_frullani_phiLt_phiGt hm_pos ht
      (fun α : ℝ ↦ α⁻¹) measurable_id.inv huv haB hbB fun α _ ↦ by
    dsimp only [aB, bB]
    have h1 : Real.exp ((t v - (m v)⁻¹) * α) = Real.exp (-(((m v)⁻¹ - t v) * α)) := by
      congr 1; ring
    have h2 : Real.exp ((t u - (m u)⁻¹) * α) * Real.exp ((t v - (m v)⁻¹) * α) =
        Real.exp (-(((m u)⁻¹ - t u + (m v)⁻¹ - t v) * α)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← h2, ← h1, div_eq_mul_inv]; ring
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr (ha.trans_le hab)
  have hmu_lo : b⁻¹ ≤ (m u)⁻¹ := inv_anti₀ (hm_pos u) (hm u).2
  have hmv_lo : b⁻¹ ≤ (m v)⁻¹ := inv_anti₀ (hm_pos v) (hm v).2
  have hmu_hi : (m u)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hm u).1
  have hmv_hi : (m v)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hm v).1
  have hlogB : |Real.log (bB / aB)| ≤ Real.log ((2 * a⁻¹ - t u - t v) / b⁻¹) :=
    abs_log_div_le_of_bounds hb_inv
      (by dsimp [aB]; linarith [ht u, ht v]) (by dsimp [aB]; linarith [ht u])
      (by dsimp [bB]; linarith [ht u, ht v]) (by dsimp [bB]; linarith)
  refine ⟨hTB.1, hTB.2.1, ?_⟩
  exact hTB.2.2.trans ((mul_le_of_le_one_left (abs_nonneg _) hMGF_le).trans hlogB)

private lemma integrableOn_indicator_Ioo_inv {u v : ℝ} (hu : 0 < u) :
    IntegrableOn ((Set.Ioo u v).indicator (fun α : ℝ ↦ α⁻¹)) (Set.Ioi 0) volume := by
  have hsub : Set.Ioo u v ⊆ Set.Ioi 0 := fun _ h ↦ hu.trans h.1
  rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
    Set.inter_eq_left.mpr hsub]
  refine MeasureTheory.Integrable.mono'
    (integrableOn_const (C := u⁻¹) measure_Ioo_lt_top.ne)
    measurable_id.inv.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_)
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hu.trans hα.1)]
  exact (inv_le_inv₀ (hu.trans hα.1) hu).mpr hα.1.le

private lemma integrableOn_indicator_Ioo_cA {N : ℕ} {a b : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) (x y : Fin N) (zy : ℝ) :
    let cA : ℝ → ℝ := fun α ↦ α⁻¹ * (Real.exp (α / m y - α / m x) - 1)
    IntegrableOn ((Set.Ioo 0 zy).indicator cA) (Set.Ioi 0) volume := by
  intro cA
  rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
    Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
  have hsm : AEStronglyMeasurable cA (volume.restrict (Set.Ioo 0 zy)) :=
    (measurable_id.inv.mul ((Real.continuous_exp.measurable.comp
      ((measurable_id.div_const (m y)).sub (measurable_id.div_const (m x)))).sub
        measurable_const)).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono'
    (integrableOn_const (C := a⁻¹ * Real.exp (zy / a)) measure_Ioo_lt_top.ne) hsm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_)
  dsimp only [cA]
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hα.1]
  have hstep := abs_exp_sub_div_sub_one_le ha (hm x).1 (hm y).1 hα.1.le hα.2.le
  calc
    α⁻¹ * |Real.exp (α / m y - α / m x) - 1|
        ≤ α⁻¹ * ((α / a) * Real.exp (zy / a)) :=
      mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hα.1.le)
    _ = a⁻¹ * Real.exp (zy / a) := by field_simp [hα.1.ne']

private lemma bulkJump_scalar_split {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) {x y : Fin N} (hxy : x ≠ y)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    let cA : ℝ → ℝ := fun α ↦ α⁻¹ * (Real.exp (α / m y - α / m x) - 1)
    let g1 : ℝ → ℝ := fun α ↦ α⁻¹ * ((if α ≤ z y then Real.exp (α / m y - α / m x) else 0) - 1)
    let g2 : ℝ → ℝ := fun α ↦ α⁻¹ * (if α ≤ z y then Real.exp (α / m y - α / m x) else 0)
    (∫ α in Set.Ioo 0 (z x), g1 α) + (∫ α in Set.Ioi (z x), g2 α) =
      (∫ α in Set.Ioo 0 (z y), cA α) +
      (∫ α in Set.Ioi 0, (Set.Ioo (z x) (z y)).indicator (fun α : ℝ ↦ α⁻¹) α) -
      (∫ α in Set.Ioi 0, (Set.Ioo (z y) (z x)).indicator (fun α : ℝ ↦ α⁻¹) α) := by
  intro cA g1 g2
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hzy : 0 < z y := mem_posDomain.mp hz y
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k).1
  have hEm_pos : 0 < prodExponentialDensity m z := by
    rw [prodExponentialDensity_def]
    exact Finset.prod_pos fun k _ ↦ exponentialDensity_pos (hm_pos k) (mem_posDomain.mp hz k)
  have hfixed := (integrableOn_bdry_and_bulk_fixed ha hab hm (hm_pos x) x hz).2.2.2.2 y hxy
  have hg1_int : IntegrableOn g1 (Set.Ioo 0 (z x)) volume := by
    have heq : Set.EqOn
        (fun α ↦ (prodExponentialDensity m z)⁻¹ * (α⁻¹ *
          (prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y) -
            prodExponentialDensity m z))) g1 (Set.Ioo 0 (z x)) := by
      intro α hα; dsimp only [g1]
      rw [prodExponentialDensity_add_sub_site m z hxy α hzx.le hzy.le hα.1.le]
      split_ifs
      · rw [show prodExponentialDensity m z * Real.exp (α / m y - α / m x) -
            prodExponentialDensity m z =
            prodExponentialDensity m z * (Real.exp (α / m y - α / m x) - 1) by ring]
        field_simp [hEm_pos.ne']
      · field_simp [hEm_pos.ne']; ring
    have hcm : IntegrableOn
        (fun α ↦ (prodExponentialDensity m z)⁻¹ * (α⁻¹ *
          (prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y) -
            prodExponentialDensity m z))) (Set.Ioo 0 (z x)) volume :=
      hfixed.1.const_mul (prodExponentialDensity m z)⁻¹
    exact hcm.congr_fun heq measurableSet_Ioo
  have hg2_int : IntegrableOn g2 (Set.Ioi (z x)) volume := by
    have heq : Set.EqOn
        (fun α ↦ (prodExponentialDensity m z)⁻¹ * (α⁻¹ *
          prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y)))
        g2 (Set.Ioi (z x)) := by
      intro α hα; dsimp only [g2]
      rw [prodExponentialDensity_add_sub_site m z hxy α hzx.le hzy.le (hzx.trans hα).le]
      split_ifs
      · field_simp [hEm_pos.ne']
      · simp
    have hcm : IntegrableOn
        (fun α ↦ (prodExponentialDensity m z)⁻¹ * (α⁻¹ *
          prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y)))
        (Set.Ioi (z x)) volume := hfixed.2.const_mul (prodExponentialDensity m z)⁻¹
    exact hcm.congr_fun heq measurableSet_Ioi
  have hint_cA := integrableOn_indicator_Ioo_cA ha hm x y (z y)
  have hint_cB_xy := integrableOn_indicator_Ioo_inv (v := z y) hzx
  have hint_cB_yx := integrableOn_indicator_Ioo_inv (v := z x) hzy
  have hint_g1 : IntegrableOn ((Set.Ioo 0 (z x)).indicator g1) (Set.Ioi 0) volume := by
    rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact hg1_int
  have hint_g2 : IntegrableOn ((Set.Ioi (z x)).indicator g2) (Set.Ioi 0) volume := by
    rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hzx.le)]
    exact hg2_int
  have hae_eq :
      (fun α ↦ (Set.Ioo 0 (z x)).indicator g1 α + (Set.Ioi (z x)).indicator g2 α) =ᵐ[
        volume.restrict (Set.Ioi 0)]
      fun α ↦ (Set.Ioo 0 (z y)).indicator cA α +
        (Set.Ioo (z x) (z y)).indicator (fun α : ℝ ↦ α⁻¹) α -
        (Set.Ioo (z y) (z x)).indicator (fun α : ℝ ↦ α⁻¹) α := by
    have hnull : volume ({z x, z y} : Set ℝ) = 0 :=
      (Set.toFinite ({z x, z y} : Set ℝ)).measure_zero volume
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with α hα_ne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hα_ne
    rcases hα_ne with ⟨hne_x, hne_y⟩
    by_cases hα0 : 0 < α
    · rcases lt_or_gt_of_ne hne_x with hαx | hαx <;> rcases lt_or_gt_of_ne hne_y with hαy | hαy
      · simp [g1, g2, cA, hα0, hαx, hαy, hαy.le, not_lt_of_gt hαx, not_lt_of_gt hαy]
      · have hnoty : ¬ α ≤ z y := not_le.mpr hαy
        simp [g1, g2, cA, hα0, hαx, hαy, hnoty, not_lt_of_gt hαx, not_lt_of_gt hαy]
      · have hnotx : ¬ α < z x := not_lt.mpr hαx.le
        simp [g1, g2, cA, hα0, hαx, hαy, hαy.le, hnotx, not_lt_of_gt hαy]; ring
      · have hnotx : ¬ α < z x := not_lt.mpr hαx.le
        have hnoty : ¬ α ≤ z y := not_le.mpr hαy
        simp [g1, g2, cA, hα0, hαx, hαy, hnotx, hnoty, not_lt_of_gt hαy]
    · have hnotx : ¬ z x < α := fun h ↦ hα0 (hzx.trans h)
      have hnoty : ¬ z y < α := fun h ↦ hα0 (hzy.trans h)
      simp [hα0, hnotx, hnoty]
  have hL :
      (∫ α in Set.Ioo 0 (z x), g1 α) + (∫ α in Set.Ioi (z x), g2 α) =
        ∫ α in Set.Ioi 0,
          ((Set.Ioo 0 (z x)).indicator g1 α + (Set.Ioi (z x)).indicator g2 α) := by
    rw [integral_add hint_g1 hint_g2, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hzx.le)]
  have hint_c12 : IntegrableOn (fun α ↦ (Set.Ioo 0 (z y)).indicator cA α +
      (Set.Ioo (z x) (z y)).indicator (fun α : ℝ ↦ α⁻¹) α) (Set.Ioi 0) volume :=
    hint_cA.add hint_cB_xy
  have hR :
      (∫ α in Set.Ioo 0 (z y), cA α) +
      (∫ α in Set.Ioi 0, (Set.Ioo (z x) (z y)).indicator (fun α : ℝ ↦ α⁻¹) α) -
      (∫ α in Set.Ioi 0, (Set.Ioo (z y) (z x)).indicator (fun α : ℝ ↦ α⁻¹) α) =
        ∫ α in Set.Ioi 0, ((Set.Ioo 0 (z y)).indicator cA α +
          (Set.Ioo (z x) (z y)).indicator (fun α : ℝ ↦ α⁻¹) α -
          (Set.Ioo (z y) (z x)).indicator (fun α : ℝ ↦ α⁻¹) α) := by
    have hcA_eq : (∫ α in Set.Ioo 0 (z y), cA α) =
        ∫ α in Set.Ioi 0, (Set.Ioo 0 (z y)).indicator cA α := by
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    rw [hcA_eq, ← integral_add hint_cA hint_cB_xy, ← integral_sub hint_c12 hint_cB_yx]
  rw [hL, hR]
  exact integral_congr_ae hae_eq

private lemma bulkJump_eq_kernel_decomp {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) (t : Fin N → ℝ) {x y : Fin N}
    (hxy : x ≠ y) :
    let cA : ℝ → ℝ := fun α ↦ α⁻¹ * (Real.exp (α / m y - α / m x) - 1)
    Set.EqOn
      (fun z ↦ expWeight t z * (bulkJumpIn x y (prodExponentialDensity m) z +
        bulkJumpOut x y (prodExponentialDensity m) z))
      (fun z ↦ bulkKernelA m t y cA z + bulkKernelB m t x y z - bulkKernelB m t y x z)
      (posDomain N) := by
  intro cA z hz
  dsimp only [bulkKernelA, bulkKernelB]
  rw [bulkJumpIn_prodExponentialDensity m hxy hz, bulkJumpOut_prodExponentialDensity m hxy hz,
    ← integral_Ioo_mul_prod_eq_phiGt m t y cA hz,
    ← integral_Ioo_pair_mul_prod_eq_phiLt_phiGt m t hxy (fun α : ℝ ↦ α⁻¹) hz,
    ← integral_Ioo_pair_mul_prod_eq_phiLt_phiGt m t hxy.symm (fun α : ℝ ↦ α⁻¹) hz]
  have hfactor :
      expWeight t z *
        (prodExponentialDensity m z * (∫ α in Set.Ioo 0 (z x),
          α⁻¹ * ((if α ≤ z y then Real.exp (α / m y - α / m x) else 0) - 1)) +
         prodExponentialDensity m z * (∫ α in Set.Ioi (z x),
          α⁻¹ * (if α ≤ z y then Real.exp (α / m y - α / m x) else 0))) =
      ((∫ α in Set.Ioo 0 (z x),
          α⁻¹ * ((if α ≤ z y then Real.exp (α / m y - α / m x) else 0) - 1)) +
       (∫ α in Set.Ioi (z x),
          α⁻¹ * (if α ≤ z y then Real.exp (α / m y - α / m x) else 0))) *
        (prodExponentialDensity m z * expWeight t z) := by ring
  rw [hfactor, bulkJump_scalar_split ha hab hm hxy hz]
  ring

/-- Laplace transform of the bulk jump contribution `bulkJumpIn x y + bulkJumpOut x y` (`x ≠ y`)
for a product exponential density, together with a uniform `L¹((0, ∞)^N)` norm bound. -/
lemma laplace_bulkJump_add {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b)
    {t : Fin N → ℝ} (ht : ∀ k, t k ≤ 0) {x y : Fin N} (hxy : x ≠ y) :
    IntegrableOn (fun z ↦ (∏ k : Fin N, Real.exp (t k * z k)) *
        (bulkJumpIn x y (prodExponentialDensity m) z +
          bulkJumpOut x y (prodExponentialDensity m) z))
      (posDomain N) volume ∧
    (∫ z in posDomain N, (∏ k : Fin N, Real.exp (t k * z k)) *
        (bulkJumpIn x y (prodExponentialDensity m) z +
          bulkJumpOut x y (prodExponentialDensity m) z)) =
      prodExponentialMGF m t *
        (Real.log (exponentialMGF (m x) (t y)) - Real.log (exponentialMGF (m x) (t x))) ∧
    (∫ z in posDomain N, ‖(∏ k : Fin N, Real.exp (t k * z k)) *
        (bulkJumpIn x y (prodExponentialDensity m) z +
          bulkJumpOut x y (prodExponentialDensity m) z)‖) ≤
      Real.log ((a⁻¹ - t y) / b⁻¹) + 2 * Real.log ((2 * a⁻¹ - t x - t y) / b⁻¹) := by
  simp_rw [← expWeight_apply]
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k).1
  let cA : ℝ → ℝ := fun α ↦ α⁻¹ * (Real.exp (α / m y - α / m x) - 1)
  have hTA := bulkPieceA_eval ha hab hm ht x y
  have hTB1 := bulkPieceB_eval ha hab hm ht hxy
  have hTB2 := bulkPieceB_eval ha hab hm ht hxy.symm
  have hcongr := bulkJump_eq_kernel_decomp ha hab hm t hxy
  have hint_bulk : IntegrableOn
      (fun z ↦ expWeight t z *
        (bulkJumpIn x y (prodExponentialDensity m) z +
          bulkJumpOut x y (prodExponentialDensity m) z))
      (posDomain N) volume :=
    ((hTA.1.add hTB1.1).sub hTB2.1).congr_fun hcongr.symm (measurableSet_posDomain N)
  refine ⟨hint_bulk, ?_, ?_⟩
  · have h12 : IntegrableOn (fun z ↦ bulkKernelA m t y cA z + bulkKernelB m t x y z)
        (posDomain N) volume := hTA.1.add hTB1.1
    have hlin : (∫ z in posDomain N, bulkKernelA m t y cA z + bulkKernelB m t x y z -
        bulkKernelB m t y x z) =
        (∫ z in posDomain N, bulkKernelA m t y cA z) +
        (∫ z in posDomain N, bulkKernelB m t x y z) -
        (∫ z in posDomain N, bulkKernelB m t y x z) := by
      rw [integral_sub h12 hTB2.1, integral_add hTA.1 hTB1.1]
    have haA : 0 < (m x)⁻¹ - t y := by linarith [inv_pos.mpr (hm_pos x), ht y]
    have hbA : 0 < (m y)⁻¹ - t y := by linarith [inv_pos.mpr (hm_pos y), ht y]
    have haB2 : 0 < (m x)⁻¹ - t x := by linarith [inv_pos.mpr (hm_pos x), ht x]
    have hbB : 0 < (m x)⁻¹ - t x + (m y)⁻¹ - t y := by linarith
    have hmx_inv : 0 < (m x)⁻¹ := inv_pos.mpr (hm_pos x)
    rw [setIntegral_congr_fun (measurableSet_posDomain N) hcongr, hlin,
      hTA.2.1, hTB1.2.1, hTB2.2.1, ← mul_add, ← mul_sub, add_sub_assoc]
    have hlogB :
        Real.log (((m x)⁻¹ - t x + (m y)⁻¹ - t y) / ((m y)⁻¹ - t y)) -
          Real.log (((m y)⁻¹ - t y + (m x)⁻¹ - t x) / ((m x)⁻¹ - t x)) =
        Real.log (((m x)⁻¹ - t x) / ((m y)⁻¹ - t y)) := by
      rw [show (m y)⁻¹ - t y + (m x)⁻¹ - t x = (m x)⁻¹ - t x + (m y)⁻¹ - t y by ring]
      exact log_div_sub_log_div hbA haB2 hbB
    rw [hlogB,
      show Real.log (((m y)⁻¹ - t y) / ((m x)⁻¹ - t y)) +
        Real.log (((m x)⁻¹ - t x) / ((m y)⁻¹ - t y)) =
        Real.log ((m x)⁻¹ / ((m x)⁻¹ - t y)) - Real.log ((m x)⁻¹ / ((m x)⁻¹ - t x)) by
        rw [log_div_sub_log_div haA haB2 hmx_inv, Real.log_div hbA.ne' haA.ne',
          Real.log_div haB2.ne' hbA.ne', Real.log_div haB2.ne' haA.ne']; ring,
      log_exponentialMGF_eq_log_div (hm_pos x) (ht y),
      log_exponentialMGF_eq_log_div (hm_pos x) (ht x)]
  · rw [setIntegral_congr_fun (measurableSet_posDomain N) fun z hz ↦
      congr_arg norm (hcongr hz)]
    have hn12 : IntegrableOn (fun z ↦ ‖bulkKernelA m t y cA z‖ + ‖bulkKernelB m t x y z‖)
        (posDomain N) volume := hTA.1.norm.add hTB1.1.norm
    have hmono :
        (∫ z in posDomain N, ‖bulkKernelA m t y cA z + bulkKernelB m t x y z -
          bulkKernelB m t y x z‖) ≤
        ∫ z in posDomain N, (‖bulkKernelA m t y cA z‖ + ‖bulkKernelB m t x y z‖ +
          ‖bulkKernelB m t y x z‖) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ norm_nonneg _)
        (hn12.add hTB2.1.norm) (ae_of_all _ fun z ↦ ?_)
      dsimp only
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hsum :
        (∫ z in posDomain N, (‖bulkKernelA m t y cA z‖ + ‖bulkKernelB m t x y z‖ +
          ‖bulkKernelB m t y x z‖)) =
        (∫ z in posDomain N, ‖bulkKernelA m t y cA z‖) +
        (∫ z in posDomain N, ‖bulkKernelB m t x y z‖) +
        (∫ z in posDomain N, ‖bulkKernelB m t y x z‖) := by
      rw [integral_add hn12 hTB2.1.norm, integral_add hTA.1.norm hTB1.1.norm]
    have hB2_bd : (∫ z in posDomain N, ‖bulkKernelB m t y x z‖) ≤
        Real.log ((2 * a⁻¹ - t x - t y) / b⁻¹) := by
      simpa only [sub_eq_add_neg, add_assoc, add_comm (-t y) (-t x)] using hTB2.2.2
    have hA_bd : (∫ z in posDomain N, ‖bulkKernelA m t y cA z‖) ≤ Real.log ((a⁻¹ - t y) / b⁻¹) :=
      hTA.2.2
    have hB1_bd : (∫ z in posDomain N, ‖bulkKernelB m t x y z‖) ≤
        Real.log ((2 * a⁻¹ - t x - t y) / b⁻¹) := hTB1.2.2
    have hle := hmono.trans_eq hsum
    linarith [hA_bd, hB1_bd, hB2_bd]

end Papers.arxiv_2307_02793
