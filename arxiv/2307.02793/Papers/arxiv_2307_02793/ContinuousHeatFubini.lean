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

public import Papers.arxiv_2307_02793.ContinuousHeatBulkLaplace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positivity, Integrability, and Fubini Interchange for the Continuous Invariant Density

This module proves positivity (`heatInvariantDensity_pos`), convergence of all boundary and bulk
stationarity integrals (`heatInvariantDensity_isHeatStationaryIntegrable`), and Fubini interchange
(`heatStationaryResidual_heatInvariantDensity_eq_integral`) on `orderSimplex N TA TB` for the
continuous integrable heat conduction model (`arXiv:2307.02793v2`, Sections 4–5).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

/-- Positivity of Lebesgue volume `volume.real (orderSimplex N TA TB)` when `TA < TB`. -/
lemma orderSimplex_vol_pos (N : ℕ) {TA TB : ℝ} (hAB : TA < TB) :
    0 < MeasureTheory.volume.real (orderSimplex N TA TB) := by
  rw [volume_real_orderSimplex N hAB.le]
  positivity

/-- Positivity of `heatInvariantDensity N TA TB z` on `(0, ∞)^N` when `0 < TA < TB`. -/
theorem heatInvariantDensity_pos {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    0 < heatInvariantDensity N TA TB z := by
  have hvol_pos : 0 < MeasureTheory.volume.real (orderSimplex N TA TB) :=
    orderSimplex_vol_pos N hAB
  rw [heatInvariantDensity_def]
  refine mul_pos (inv_pos.mpr hvol_pos) ?_
  have hint := integrableOn_orderSimplex_prodExponentialDensity (N := N) (TB := TB) hTA z
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_orderSimplex N TA TB) fun m hm ↦
      prodExponentialDensity_nonneg (fun k ↦ hTA.trans_le (hm.2 k).1) z) hint]
  have hsub : orderSimplex N TA TB ⊆
      Function.support (fun m ↦ prodExponentialDensity m z) ∩ orderSimplex N TA TB := by
    intro m hm
    refine ⟨?_, hm⟩
    rw [Function.mem_support, prodExponentialDensity_def]
    exact (Finset.prod_pos fun k _ ↦
      exponentialDensity_pos (hTA.trans_le (hm.2 k).1) (mem_posDomain.mp hz k)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [volume_orderSimplex N hAB.le, ENNReal.ofReal_pos, ← volume_real_orderSimplex N hAB.le]
  exact hvol_pos

private lemma measurable_prodExponentialDensity_shift {N : ℕ} (v z : Fin N → ℝ) :
    Measurable (fun p : (Fin N → ℝ) × ℝ ↦ prodExponentialDensity p.1 (z + p.2 • v)) :=
  (measurable_prodExponentialDensity_uncurry N).comp
    (measurable_fst.prodMk (measurable_const.add (measurable_snd.smul_const v)))

private lemma fubini_shift_sub_swap {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    (w : ℝ → ℝ) (hw : Measurable w) (v z : Fin N → ℝ) (b C : ℝ)
    (hf_bd : ∀ m ∈ orderSimplex N TA TB, ∀ α ∈ Set.Ioo 0 b,
      ‖w α * (prodExponentialDensity m (z + α • v) - prodExponentialDensity m z)‖ ≤ C) :
    IntegrableOn
      (fun α ↦ w α * (heatInvariantDensity N TA TB (z + α • v) - heatInvariantDensity N TA TB z))
      (Set.Ioo 0 b) volume ∧
    IntegrableOn
      (fun m ↦ ∫ α in Set.Ioo 0 b,
        w α * (prodExponentialDensity m (z + α • v) - prodExponentialDensity m z))
      (orderSimplex N TA TB) volume ∧
    (∫ α in Set.Ioo 0 b,
      w α * (heatInvariantDensity N TA TB (z + α • v) - heatInvariantDensity N TA TB z)) =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, ∫ α in Set.Ioo 0 b,
          w α * (prodExponentialDensity m (z + α • v) - prodExponentialDensity m z) := by
  let f : (Fin N → ℝ) → ℝ → ℝ := fun m α ↦
    w α * (prodExponentialDensity m (z + α • v) - prodExponentialDensity m z)
  have hf_meas : Measurable (fun p : (Fin N → ℝ) × ℝ ↦ f p.1 p.2) :=
    (hw.comp measurable_snd).mul
      ((measurable_prodExponentialDensity_shift v z).sub
        ((measurable_prodExponentialDensity_uncurry N).comp
          (measurable_fst.prodMk measurable_const)))
  have hΔ_lt : volume (orderSimplex N TA TB) < ⊤ := (isCompact_orderSimplex N TA TB).measure_lt_top
  have hmeas_prod : (volume.prod volume) (orderSimplex N TA TB ×ˢ Set.Ioo 0 b) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hΔ_lt.ne measure_Ioo_lt_top.ne
  have hf_int : Integrable (fun p : (Fin N → ℝ) × ℝ ↦ f p.1 p.2)
      ((volume.restrict (orderSimplex N TA TB)).prod (volume.restrict (Set.Ioo 0 b))) := by
    rw [Measure.prod_restrict]
    exact (integrableOn_const (C := C) hmeas_prod).mono' hf_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem ((measurableSet_orderSimplex N TA TB).prod measurableSet_Ioo)
        fun p hp ↦ hf_bd p.1 hp.1 p.2 hp.2)
  have houter : (fun α ↦ w α *
      (heatInvariantDensity N TA TB (z + α • v) - heatInvariantDensity N TA TB z)) =
      fun α ↦ (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, f m α := by
    ext α
    have h1 := integrableOn_orderSimplex_prodExponentialDensity (N := N) (TB := TB) hTA (z + α • v)
    have h2 := integrableOn_orderSimplex_prodExponentialDensity (N := N) (TB := TB) hTA z
    rw [heatInvariantDensity_def, heatInvariantDensity_def, ← mul_sub, ← integral_sub h1 h2]
    dsimp only [f]
    rw [mul_left_comm, ← integral_const_mul]
  rw [houter]
  refine ⟨hf_int.integral_prod_right.const_mul _, hf_int.integral_prod_left, ?_⟩
  rw [integral_const_mul]
  congr 1
  exact (integral_prod_symm _ hf_int).symm.trans (integral_prod _ hf_int)

private lemma fubini_tail_swap {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (v z : Fin N → ℝ) (x : Fin N) (hvx : v x = 1) (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (z + α • v))
      (Set.Ioi (z x)) volume ∧
    IntegrableOn (fun m ↦ ∫ α in Set.Ioi (z x), α⁻¹ * prodExponentialDensity m (z + α • v))
      (orderSimplex N TA TB) volume ∧
    (∫ α in Set.Ioi (z x), α⁻¹ * heatInvariantDensity N TA TB (z + α • v)) =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB,
          ∫ α in Set.Ioi (z x), α⁻¹ * prodExponentialDensity m (z + α • v) := by
  let f : (Fin N → ℝ) → ℝ → ℝ := fun m α ↦ α⁻¹ * prodExponentialDensity m (z + α • v)
  have hf_meas : Measurable (fun p : (Fin N → ℝ) × ℝ ↦ f p.1 p.2) :=
    (measurable_id.inv.comp measurable_snd).mul (measurable_prodExponentialDensity_shift v z)
  have hTB : 0 < TB := hTA.trans hAB
  let ρΔ : Measure (Fin N → ℝ) := volume.restrict (orderSimplex N TA TB)
  let νc : Measure ℝ := volume.restrict (Set.Ioi (z x))
  have hΔ_lt : volume (orderSimplex N TA TB) < ⊤ := (isCompact_orderSimplex N TA TB).measure_lt_top
  have : IsFiniteMeasure ρΔ := ⟨by simpa [ρΔ] using hΔ_lt⟩
  have h2 : Integrable (fun α : ℝ ↦ (z x)⁻¹ * (TA⁻¹ ^ N * Real.exp (-α / TB))) νc := by
    have hexp : Integrable (fun α : ℝ ↦ Real.exp (-TB⁻¹ * α)) νc :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hTB)) (z x)
    exact (hexp.const_mul ((z x)⁻¹ * TA⁻¹ ^ N)).congr (ae_of_all _ fun α ↦ by dsimp only; ring_nf)
  have hf_int : Integrable (fun p : (Fin N → ℝ) × ℝ ↦ f p.1 p.2) (ρΔ.prod νc) := by
    refine (h2.comp_snd (μ := ρΔ)).mono' hf_meas.aestronglyMeasurable ?_
    change ∀ᵐ p ∂(ρΔ.prod νc), ‖f p.1 p.2‖ ≤ (z x)⁻¹ * (TA⁻¹ ^ N * Real.exp (-p.2 / TB))
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem ((measurableSet_orderSimplex N TA TB).prod measurableSet_Ioi)
      fun p hp ↦ ?_
    have hα_pos : 0 < p.2 := (mem_posDomain.mp hz x).trans (Set.mem_Ioi.mp hp.2)
    have hbd := norm_inv_mul_prodExponentialDensity_tail_le hTA hAB.le (fun k ↦ hp.1.2 k)
      hz x v hvx (Set.mem_Ioi.mp hp.2)
    dsimp only [f]
    rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα_pos]
    exact hbd
  have houter : (fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (z + α • v)) =
      fun α ↦ (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, f m α := by
    ext α
    rw [heatInvariantDensity_def]
    dsimp only [f]
    rw [mul_left_comm, ← integral_const_mul]
  rw [houter]
  refine ⟨hf_int.integral_prod_right.const_mul _, hf_int.integral_prod_left, ?_⟩
  rw [integral_const_mul]
  congr 1
  exact (integral_prod_symm _ hf_int).symm.trans (integral_prod _ hf_int)

/-- Fubini interchange on `orderSimplex N TA TB × Set.Ioo 0 (z x)` for `bdryGainIn`. -/
lemma fubini_bdryGainIn {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    (T : ℝ) (hT : 0 < T) (x : Fin N) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn
      (fun α ↦ α⁻¹ * Real.exp (-α / T) *
        (heatInvariantDensity N TA TB (z - α • energyDelta x) - heatInvariantDensity N TA TB z))
      (Set.Ioo 0 (z x)) volume ∧
    IntegrableOn (fun m ↦ bdryGainIn T x (prodExponentialDensity m) z)
      (orderSimplex N TA TB) volume ∧
    bdryGainIn T x (heatInvariantDensity N TA TB) z =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, bdryGainIn T x (prodExponentialDensity m) z := by
  have hw : Measurable (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / T)) :=
    measurable_id.inv.mul (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const T))
  have hsub := fubini_shift_sub_swap (TB := TB) hTA (fun α ↦ α⁻¹ * Real.exp (-α / T)) hw
    (-energyDelta x) z (z x) (TA⁻¹ ^ N * TA⁻¹ * Real.exp (z x / TA)) fun m hm α hα ↦ by
      have hexp : Real.exp (-α / T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.1.le) hT.le)
      have hbd := norm_prodExponentialDensity_sub_site_sub_le hTA (fun k ↦ (hm.2 k).1) hz x
        hα.1 hα.2.le
      have heq_sub : z + α • (-energyDelta x) = z - α • energyDelta x := by
        ext k; simp [sub_eq_add_neg]
      rw [heq_sub]
      calc
        ‖α⁻¹ * Real.exp (-α / T) *
            (prodExponentialDensity m (z - α • energyDelta x) - prodExponentialDensity m z)‖
            = Real.exp (-α / T) * (α⁻¹ *
                ‖prodExponentialDensity m (z - α • energyDelta x) -
                  prodExponentialDensity m z‖) := by
              rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
                abs_inv, abs_of_pos hα.1]
              ring
        _ ≤ 1 * (TA⁻¹ ^ N * TA⁻¹ * Real.exp (z x / TA)) :=
          mul_le_mul hexp hbd (mul_nonneg (inv_nonneg.mpr hα.1.le) (norm_nonneg _)) zero_le_one
        _ = TA⁻¹ ^ N * TA⁻¹ * Real.exp (z x / TA) := one_mul _
  have heq_fn : (fun α ↦ α⁻¹ * Real.exp (-α / T) *
      (heatInvariantDensity N TA TB (z - α • energyDelta x) - heatInvariantDensity N TA TB z)) =
      fun α ↦ α⁻¹ * Real.exp (-α / T) *
        (heatInvariantDensity N TA TB (z + α • (-energyDelta x)) -
          heatInvariantDensity N TA TB z) := by
    ext α; congr 3; ext k; simp [sub_eq_add_neg]
  have heq_m : (fun m ↦ bdryGainIn T x (prodExponentialDensity m) z) =
      fun m ↦ ∫ α in Set.Ioo 0 (z x), α⁻¹ * Real.exp (-α / T) *
        (prodExponentialDensity m (z + α • (-energyDelta x)) - prodExponentialDensity m z) := by
    ext m; rw [bdryGainIn_def]; congr 1; ext α; congr 3; ext k; simp [sub_eq_add_neg]
  refine ⟨heq_fn ▸ hsub.1, heq_m ▸ hsub.2.1, ?_⟩
  rw [bdryGainIn_def, heq_fn, hsub.2.2, heq_m]

/-- Factorization of `bdryGainOut` on `heatInvariantDensity` over `orderSimplex N TA TB`. -/
lemma fubini_bdryGainOut {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    (T : ℝ) (hT : 0 < T) (x : Fin N) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / T)) (Set.Ioi (z x)) volume ∧
    IntegrableOn (fun m ↦ bdryGainOut T x (prodExponentialDensity m) z)
      (orderSimplex N TA TB) volume ∧
    bdryGainOut T x (heatInvariantDensity N TA TB) z =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, bdryGainOut T x (prodExponentialDensity m) z := by
  have hint_α : IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / T)) (Set.Ioi (z x)) volume := by
    simpa only [one_mul] using
      integrableOn_inv_mul_exp_neg_Ioi (C := (1 : ℝ)) (mem_posDomain.mp hz x) hT
  have heq_m : (fun m ↦ bdryGainOut T x (prodExponentialDensity m) z) =
      fun m ↦ prodExponentialDensity m z * ∫ α in Set.Ioi (z x), α⁻¹ * Real.exp (-α / T) := by
    ext m; exact bdryGainOut_def T x (prodExponentialDensity m) z
  refine ⟨hint_α, ?_, ?_⟩
  · rw [heq_m]
    exact (integrableOn_orderSimplex_prodExponentialDensity hTA z).mul_const _
  · rw [bdryGainOut_def, heatInvariantDensity_def, heq_m, integral_mul_const]
    ring

/-- Fubini interchange on `orderSimplex N TA TB × Set.Ioo 0 (z x)` for `bdryLossIn`. -/
lemma fubini_bdryLossIn {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    (x : Fin N) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn
      (fun α ↦ α⁻¹ *
        (heatInvariantDensity N TA TB (z + α • energyDelta x) - heatInvariantDensity N TA TB z))
      (Set.Ioo 0 (z x)) volume ∧
    IntegrableOn (fun m ↦ bdryLossIn x (prodExponentialDensity m) z)
      (orderSimplex N TA TB) volume ∧
    bdryLossIn x (heatInvariantDensity N TA TB) z =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, bdryLossIn x (prodExponentialDensity m) z := by
  have hsub := fubini_shift_sub_swap (TB := TB) hTA (fun α : ℝ ↦ α⁻¹) measurable_id.inv
    (energyDelta x) z (z x) (TA⁻¹ ^ N * TA⁻¹) fun m hm α hα ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα.1]
      exact norm_prodExponentialDensity_add_site_sub_le hTA (fun k ↦ (hm.2 k).1) hz x hα.1
  refine ⟨hsub.1, ?_, ?_⟩
  · simpa only [bdryLossIn_def] using hsub.2.1
  · rw [bdryLossIn_def, hsub.2.2]; simp only [bdryLossIn_def]

/-- Fubini interchange on `orderSimplex N TA TB × Set.Ioi (z x)` for `bdryLossOut`. -/
lemma fubini_bdryLossOut {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (x : Fin N) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (z + α • energyDelta x))
      (Set.Ioi (z x)) volume ∧
    IntegrableOn (fun m ↦ bdryLossOut x (prodExponentialDensity m) z)
      (orderSimplex N TA TB) volume ∧
    bdryLossOut x (heatInvariantDensity N TA TB) z =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, bdryLossOut x (prodExponentialDensity m) z := by
  have htail := fubini_tail_swap hTA hAB (energyDelta x) z x (by simp) hz
  refine ⟨htail.1, ?_, ?_⟩
  · simpa only [bdryLossOut_def] using htail.2.1
  · rw [bdryLossOut_def, htail.2.2]; simp only [bdryLossOut_def]

/-- Fubini interchange on `orderSimplex N TA TB × Set.Ioo 0 (z x)` for `bulkJumpIn`. -/
lemma fubini_bulkJumpIn {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    {x y : Fin N} (hxy : x ≠ y) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn
      (fun α ↦ α⁻¹ *
        (heatInvariantDensity N TA TB (z + α • energyDelta x - α • energyDelta y) -
          heatInvariantDensity N TA TB z))
      (Set.Ioo 0 (z x)) volume ∧
    IntegrableOn (fun m ↦ bulkJumpIn x y (prodExponentialDensity m) z)
      (orderSimplex N TA TB) volume ∧
    bulkJumpIn x y (heatInvariantDensity N TA TB) z =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, bulkJumpIn x y (prodExponentialDensity m) z := by
  let C := max (TA⁻¹ ^ N * (TA⁻¹ * Real.exp (z y / TA))) ((z y)⁻¹ * TA⁻¹ ^ N)
  have hsub := fubini_shift_sub_swap (TB := TB) hTA (fun α : ℝ ↦ α⁻¹) measurable_id.inv
    (energyDelta x - energyDelta y) z (z x) C fun m hm α hα ↦ by
      have heq : z + α • (energyDelta x - energyDelta y) =
          z + α • energyDelta x - α • energyDelta y := by
        ext k; simp [smul_sub]; ring
      rw [heq, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα.1]
      exact norm_prodExponentialDensity_add_sub_site_sub_le hTA (fun k ↦ (hm.2 k).1) hz hxy hα.1
  have heq_fn : (fun α ↦ α⁻¹ *
      (heatInvariantDensity N TA TB (z + α • energyDelta x - α • energyDelta y) -
        heatInvariantDensity N TA TB z)) =
      fun α ↦ α⁻¹ *
        (heatInvariantDensity N TA TB (z + α • (energyDelta x - energyDelta y)) -
          heatInvariantDensity N TA TB z) := by
    ext α; congr 3; ext k; simp [smul_sub]; ring
  have heq_m : (fun m ↦ bulkJumpIn x y (prodExponentialDensity m) z) =
      fun m ↦ ∫ α in Set.Ioo 0 (z x), α⁻¹ *
        (prodExponentialDensity m (z + α • (energyDelta x - energyDelta y)) -
          prodExponentialDensity m z) := by
    ext m; rw [bulkJumpIn_def]; congr 1; ext α; congr 3; ext k; simp [smul_sub]; ring
  refine ⟨heq_fn ▸ hsub.1, heq_m ▸ hsub.2.1, ?_⟩
  rw [bulkJumpIn_def, heq_fn, hsub.2.2, heq_m]

/-- Fubini interchange on `orderSimplex N TA TB × Set.Ioi (z x)` for `bulkJumpOut`. -/
lemma fubini_bulkJumpOut {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    {x y : Fin N} (hxy : x ≠ y) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn
      (fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (z + α • energyDelta x - α • energyDelta y))
      (Set.Ioi (z x)) volume ∧
    IntegrableOn (fun m ↦ bulkJumpOut x y (prodExponentialDensity m) z)
      (orderSimplex N TA TB) volume ∧
    bulkJumpOut x y (heatInvariantDensity N TA TB) z =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, bulkJumpOut x y (prodExponentialDensity m) z := by
  have htail := fubini_tail_swap hTA hAB (energyDelta x - energyDelta y) z x (by simp [hxy]) hz
  have heq_fn : (fun α ↦ α⁻¹ *
      heatInvariantDensity N TA TB (z + α • energyDelta x - α • energyDelta y)) =
      fun α ↦ α⁻¹ * heatInvariantDensity N TA TB (z + α • (energyDelta x - energyDelta y)) := by
    ext α; congr 2; ext k; simp [smul_sub]; ring
  have heq_m : (fun m ↦ bulkJumpOut x y (prodExponentialDensity m) z) =
      fun m ↦ ∫ α in Set.Ioi (z x), α⁻¹ *
        prodExponentialDensity m (z + α • (energyDelta x - energyDelta y)) := by
    ext m; rw [bulkJumpOut_def]; congr 1; ext α; congr 2; ext k; simp [smul_sub]; ring
  refine ⟨heq_fn ▸ htail.1, heq_m ▸ htail.2.1, ?_⟩
  rw [bulkJumpOut_def, heq_fn, htail.2.2, heq_m]

private lemma fubini_bdry_site {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    (T : ℝ) (hT : 0 < T) (x : Fin N) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun m ↦
      (bdryGainIn T x (prodExponentialDensity m) z -
        bdryGainOut T x (prodExponentialDensity m) z) +
      (bdryLossIn x (prodExponentialDensity m) z +
        bdryLossOut x (prodExponentialDensity m) z)) (orderSimplex N TA TB) volume ∧
    ((bdryGainIn T x (heatInvariantDensity N TA TB) z -
        bdryGainOut T x (heatInvariantDensity N TA TB) z) +
      (bdryLossIn x (heatInvariantDensity N TA TB) z +
        bdryLossOut x (heatInvariantDensity N TA TB) z)) =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB,
          ((bdryGainIn T x (prodExponentialDensity m) z -
              bdryGainOut T x (prodExponentialDensity m) z) +
            (bdryLossIn x (prodExponentialDensity m) z +
              bdryLossOut x (prodExponentialDensity m) z)) := by
  have hgi := fubini_bdryGainIn (TB := TB) hTA T hT x hz
  have hgo := fubini_bdryGainOut (TB := TB) hTA T hT x hz
  have hli := fubini_bdryLossIn (TB := TB) hTA x hz
  have hlo := fubini_bdryLossOut hTA hAB x hz
  refine ⟨(hgi.2.1.sub hgo.2.1).add (hli.2.1.add hlo.2.1), ?_⟩
  rw [hgi.2.2, hgo.2.2, hli.2.2, hlo.2.2, ← mul_sub, ← mul_add, ← mul_add]
  congr 1
  rw [← integral_sub hgi.2.1 hgo.2.1, ← integral_add hli.2.1 hlo.2.1]
  exact (integral_add (hgi.2.1.sub hgo.2.1) (hli.2.1.add hlo.2.1)).symm

/-- Convergence of all constituent integrals in `heatStationaryResidual` for `heatInvariantDensity`
on `(0, ∞)^N` when `0 < TA < TB`. -/
theorem heatInvariantDensity_isHeatStationaryIntegrable {N : ℕ} (hN : 0 < N) {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA < TB) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IsHeatStationaryIntegrable N hN TA TB (heatInvariantDensity N TA TB) z := by
  have hTB : 0 < TB := hTA.trans hAB
  rw [isHeatStationaryIntegrable_def]
  exact ⟨(fubini_bdryGainIn (TB := TB) hTA TA hTA (leftSite hN) hz).1,
    (fubini_bdryGainOut (TB := TB) hTA TA hTA (leftSite hN) hz).1,
    (fubini_bdryLossIn (TB := TB) hTA (leftSite hN) hz).1,
    (fubini_bdryLossOut hTA hAB (leftSite hN) hz).1,
    (fubini_bdryGainIn (TB := TB) hTA TB hTB (rightSite hN) hz).1,
    (fubini_bdryGainOut (TB := TB) hTA TB hTB (rightSite hN) hz).1,
    (fubini_bdryLossIn (TB := TB) hTA (rightSite hN) hz).1,
    (fubini_bdryLossOut hTA hAB (rightSite hN) hz).1,
    fun x y hadj ↦ ⟨(fubini_bulkJumpIn (TB := TB) hTA (adjacentSites_ne hadj) hz).1,
      (fubini_bulkJumpOut hTA hAB (adjacentSites_ne hadj) hz).1⟩⟩

/-- Fubini interchange expressing `heatStationaryResidual ... (heatInvariantDensity N TA TB) z` as
the `orderSimplex N TA TB` average of `heatStationaryResidual ... (prodExponentialDensity m) z`. -/
theorem heatStationaryResidual_heatInvariantDensity_eq_integral {N : ℕ} (hN : 0 < N)
    {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB) z =
      (MeasureTheory.volume.real (MeasureTheory.orderSimplex N TA TB))⁻¹ *
        ∫ m in MeasureTheory.orderSimplex N TA TB,
          heatStationaryResidual N hN TA TB (prodExponentialDensity m) z := by
  have hTB : 0 < TB := hTA.trans hAB
  have hL := fubini_bdry_site hTA hAB TA hTA (leftSite hN) hz
  have hR := fubini_bdry_site hTA hAB TB hTB (rightSite hN) hz
  have hbulk_int (x y : Fin N) :
      IntegrableOn (fun m ↦ if adjacentSites x y then
        bulkJumpIn x y (prodExponentialDensity m) z + bulkJumpOut x y (prodExponentialDensity m) z
        else 0) (orderSimplex N TA TB) volume := by
    by_cases hadj : adjacentSites x y
    · simp only [hadj, ↓reduceIte]
      have hne := adjacentSites_ne hadj
      exact (fubini_bulkJumpIn (TB := TB) hTA hne hz).2.1.add
        (fubini_bulkJumpOut hTA hAB hne hz).2.1
    · simp only [hadj, ↓reduceIte]
      exact integrableOn_zero
  have hbulk_eq :
      (∑ x : Fin N, ∑ y : Fin N,
        if adjacentSites x y then
          bulkJumpIn x y (heatInvariantDensity N TA TB) z +
            bulkJumpOut x y (heatInvariantDensity N TA TB) z
        else 0) =
      (MeasureTheory.volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ m in orderSimplex N TA TB, ∑ x : Fin N, ∑ y : Fin N,
          if adjacentSites x y then
            bulkJumpIn x y (prodExponentialDensity m) z +
              bulkJumpOut x y (prodExponentialDensity m) z
          else 0 := by
    rw [integral_finsetSum Finset.univ fun x _ ↦
      integrable_finsetSum Finset.univ fun y _ ↦ hbulk_int x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun y _ ↦ hbulk_int x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : adjacentSites x y
    · simp only [hadj, ↓reduceIte]
      have hne := adjacentSites_ne hadj
      have hi := fubini_bulkJumpIn (TB := TB) hTA hne hz
      have ho := fubini_bulkJumpOut hTA hAB hne hz
      rw [hi.2.2, ho.2.2, ← mul_add, integral_add hi.2.1 ho.2.1]
    · simp [hadj]
  have hsumB_int : IntegrableOn (fun m ↦ ∑ x : Fin N, ∑ y : Fin N,
      if adjacentSites x y then
        bulkJumpIn x y (prodExponentialDensity m) z + bulkJumpOut x y (prodExponentialDensity m) z
      else 0) (orderSimplex N TA TB) volume :=
    integrable_finsetSum Finset.univ fun x _ ↦
      integrable_finsetSum Finset.univ fun y _ ↦ hbulk_int x y
  let fL : (Fin N → ℝ) → ℝ := fun m ↦
    (bdryGainIn TA (leftSite hN) (prodExponentialDensity m) z -
      bdryGainOut TA (leftSite hN) (prodExponentialDensity m) z) +
    (bdryLossIn (leftSite hN) (prodExponentialDensity m) z +
      bdryLossOut (leftSite hN) (prodExponentialDensity m) z)
  let fR : (Fin N → ℝ) → ℝ := fun m ↦
    (bdryGainIn TB (rightSite hN) (prodExponentialDensity m) z -
      bdryGainOut TB (rightSite hN) (prodExponentialDensity m) z) +
    (bdryLossIn (rightSite hN) (prodExponentialDensity m) z +
      bdryLossOut (rightSite hN) (prodExponentialDensity m) z)
  let fB : (Fin N → ℝ) → ℝ := fun m ↦ ∑ x : Fin N, ∑ y : Fin N,
    if adjacentSites x y then
      bulkJumpIn x y (prodExponentialDensity m) z + bulkJumpOut x y (prodExponentialDensity m) z
    else 0
  have hint_tot : (∫ m in orderSimplex N TA TB,
      heatStationaryResidual N hN TA TB (prodExponentialDensity m) z) =
      (∫ m in orderSimplex N TA TB, fL m) + (∫ m in orderSimplex N TA TB, fR m) +
        ∫ m in orderSimplex N TA TB, fB m := by
    have hsplit : (fun m ↦ heatStationaryResidual N hN TA TB (prodExponentialDensity m) z) =
        fun m ↦ (fL + fR + fB) m := by
      ext m; dsimp only [fL, fR, fB, Pi.add_apply]; rw [heatStationaryResidual_def]; ring
    have hfL : IntegrableOn fL (orderSimplex N TA TB) volume := hL.1
    have hfR : IntegrableOn fR (orderSimplex N TA TB) volume := hR.1
    have hfB : IntegrableOn fB (orderSimplex N TA TB) volume := hsumB_int
    rw [hsplit]
    exact (integral_add (hfL.add hfR) hfB).trans (congrArg (· + _) (integral_add hfL hfR))
  rw [hint_tot, mul_add, mul_add, ← hL.2, ← hR.2]
  dsimp only [fB]
  rw [← hbulk_eq, heatStationaryResidual_def]
  ring

end Papers.arxiv_2307_02793
