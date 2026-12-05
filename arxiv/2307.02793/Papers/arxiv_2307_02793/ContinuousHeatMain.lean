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

public import Papers.arxiv_2307_02793.ContinuousHeatContinuity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Log.ERealExp
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# Main Theorems for the Continuous Integrable Heat Conduction Model (`s = 1/2`)

This module proves the general-`N` Laplace-transform vanishing theorem
(`laplace_heatStationaryResidual_eq_zero`), the pointwise stationarity theorem for all `N > 0`
(`heatInvariantDensity_isHeatStationary`, Theorem 4.1 / `\label{ilth2-levy}`), and its `N = 1`
specialization (`heatInvariantDensity_isHeatStationary_one`) for `arXiv:2307.02793v2`, Sections 4–5.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

/-! ### Section 1: Joint Measurability and Tonelli Lifting on `posDomain × orderSimplex` -/

private lemma aesm_setIntegral_Ioo {N : ℕ} (TA TB : ℝ) (x : Fin N)
    (g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (hg : Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ∫ α in Set.Ioo 0 (p.1 x), g p.1 p.2 α)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
  have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ∫ α in Set.Ioo 0 (p.1 x), g p.1 p.2 α) =
      fun p ↦ ∫ α in Set.Ioi 0, if α < p.1 x then g p.1 p.2 α else 0 := by
    ext p
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio (p.1 x) = Set.Ioo 0 (p.1 x) := by ext α; simp
    have hind : (fun α : ℝ ↦ if α < p.1 x then g p.1 p.2 α else 0) =
        (Set.Iio (p.1 x)).indicator (g p.1 p.2) := by ext α; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Iio, hinter]
  rw [heq]
  have hsm_q : StronglyMeasurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ ↦
      if q.2 < q.1.1 x then g q.1.1 q.1.2 q.2 else 0) :=
    (Measurable.ite
      (measurableSet_lt measurable_snd
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst)))
      hg measurable_const).stronglyMeasurable
  exact (hsm_q.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).aestronglyMeasurable

private lemma aesm_setIntegral_Ioi {N : ℕ} (TA TB : ℝ) (x : Fin N)
    (g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (hg : Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ∫ α in Set.Ioi (p.1 x), g p.1 p.2 α)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
  have hsm_q : StronglyMeasurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ ↦
      if q.1.1 x < q.2 then g q.1.1 q.1.2 q.2 else 0) :=
    (Measurable.ite
      (measurableSet_lt
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst)) measurable_snd)
      hg measurable_const).stronglyMeasurable
  refine (hsm_q.integral_prod_right' (ν := volume.restrict (Set.Ioi 0)))
    |>.aestronglyMeasurable.congr ?_
  rw [Measure.prod_restrict]
  refine ae_restrict_of_forall_mem
    ((measurableSet_posDomain N).prod (measurableSet_orderSimplex N TA TB)) fun p hp ↦ ?_
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi (p.1 x) = Set.Ioi (p.1 x) :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (mem_posDomain.mp hp.1 x).le)
  have hind : (fun α : ℝ ↦ if p.1 x < α then g p.1 p.2 α else 0) =
      (Set.Ioi (p.1 x)).indicator (g p.1 p.2) := by ext α; simp [Set.indicator]
  dsimp only
  rw [hind, setIntegral_indicator measurableSet_Ioi, hinter]

private lemma measurable_joint_shift {N : ℕ} (v : Fin N → ℝ) :
    Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ ↦
      prodExponentialDensity q.1.2 (q.1.1 + q.2 • v)) :=
  (measurable_prodExponentialDensity_uncurry N).comp
    ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).add (measurable_snd.smul_const v)))

private lemma measurable_joint_base {N : ℕ} :
    Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ ↦ prodExponentialDensity q.1.2 q.1.1) :=
  (measurable_prodExponentialDensity_uncurry N).comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))

private lemma measurable_expWeight_fst {N : ℕ} (t : Fin N → ℝ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ expWeight t p.1) := by
  have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ expWeight t p.1) =
      fun p ↦ ∏ k : Fin N, Real.exp (t k * p.1 k) := by ext p; exact expWeight_apply t p.1
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun k _ ↦ Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_pi_apply k).comp measurable_fst))

private lemma aesm_expWeight_bdryGain_sub {N : ℕ} (TA TB T : ℝ) (t : Fin N → ℝ) (x : Fin N) :
    AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      expWeight t p.1 * (bdryGainIn T x (prodExponentialDensity p.2) p.1 -
        bdryGainOut T x (prodExponentialDensity p.2) p.1))
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
  let gI : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ := fun z m α ↦
    α⁻¹ * Real.exp (-α / T) *
      (prodExponentialDensity m (z + α • (-energyDelta x)) - prodExponentialDensity m z)
  have hgi : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      bdryGainIn T x (prodExponentialDensity p.2) p.1)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
    have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        bdryGainIn T x (prodExponentialDensity p.2) p.1) =
        fun p ↦ ∫ α in Set.Ioo 0 (p.1 x), gI p.1 p.2 α := by
      ext p; rw [bdryGainIn_def]; refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
      dsimp only [gI]; have h1 : p.1 + α • (-energyDelta x) = p.1 - α • energyDelta x := by
        ext k; simp [sub_eq_add_neg]
      rw [h1]
    rw [heq]
    refine aesm_setIntegral_Ioo TA TB x gI ?_
    exact ((measurable_id.inv.comp measurable_snd).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.neg.div_const T))).mul
      ((measurable_joint_shift (-energyDelta x)).sub measurable_joint_base)
  let gO : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ := fun _ _ α ↦ α⁻¹ * Real.exp (-α / T)
  have hgo : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      bdryGainOut T x (prodExponentialDensity p.2) p.1)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
    have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        bdryGainOut T x (prodExponentialDensity p.2) p.1) =
        fun p ↦ prodExponentialDensity p.2 p.1 * ∫ α in Set.Ioi (p.1 x), gO p.1 p.2 α := by
      ext p; exact bdryGainOut_def T x (prodExponentialDensity p.2) p.1
    rw [heq]
    have hm1 : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        prodExponentialDensity p.2 p.1)
        ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) :=
      ((measurable_prodExponentialDensity_uncurry N).comp measurable_swap).aestronglyMeasurable
    refine hm1.mul (aesm_setIntegral_Ioi TA TB x gO ?_)
    exact (measurable_id.inv.comp measurable_snd).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.neg.div_const T))
  exact (measurable_expWeight_fst t).aestronglyMeasurable.mul (hgi.sub hgo)

private lemma aesm_expWeight_bdryLoss_add {N : ℕ} (TA TB : ℝ) (t : Fin N → ℝ) (x : Fin N) :
    AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      expWeight t p.1 * (bdryLossIn x (prodExponentialDensity p.2) p.1 +
        bdryLossOut x (prodExponentialDensity p.2) p.1))
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
  let gI : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ := fun z m α ↦
    α⁻¹ * (prodExponentialDensity m (z + α • energyDelta x) - prodExponentialDensity m z)
  have hli : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      bdryLossIn x (prodExponentialDensity p.2) p.1)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
    have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        bdryLossIn x (prodExponentialDensity p.2) p.1) =
        fun p ↦ ∫ α in Set.Ioo 0 (p.1 x), gI p.1 p.2 α := by
      ext p; exact bdryLossIn_def x (prodExponentialDensity p.2) p.1
    rw [heq]
    refine aesm_setIntegral_Ioo TA TB x gI ?_
    exact (measurable_id.inv.comp measurable_snd).mul
      ((measurable_joint_shift (energyDelta x)).sub measurable_joint_base)
  let gO : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ := fun z m α ↦
    α⁻¹ * prodExponentialDensity m (z + α • energyDelta x)
  have hlo : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      bdryLossOut x (prodExponentialDensity p.2) p.1)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
    have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        bdryLossOut x (prodExponentialDensity p.2) p.1) =
        fun p ↦ ∫ α in Set.Ioi (p.1 x), gO p.1 p.2 α := by
      ext p; exact bdryLossOut_def x (prodExponentialDensity p.2) p.1
    rw [heq]
    refine aesm_setIntegral_Ioi TA TB x gO ?_
    exact (measurable_id.inv.comp measurable_snd).mul (measurable_joint_shift (energyDelta x))
  exact (measurable_expWeight_fst t).aestronglyMeasurable.mul (hli.add hlo)

private lemma aesm_expWeight_bulkJump_add {N : ℕ} (TA TB : ℝ) (t : Fin N → ℝ) (x y : Fin N) :
    AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      expWeight t p.1 * (bulkJumpIn x y (prodExponentialDensity p.2) p.1 +
        bulkJumpOut x y (prodExponentialDensity p.2) p.1))
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
  let gI : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ := fun z m α ↦
    α⁻¹ * (prodExponentialDensity m (z + α • (energyDelta x - energyDelta y)) -
      prodExponentialDensity m z)
  have hbi : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      bulkJumpIn x y (prodExponentialDensity p.2) p.1)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
    have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        bulkJumpIn x y (prodExponentialDensity p.2) p.1) =
        fun p ↦ ∫ α in Set.Ioo 0 (p.1 x), gI p.1 p.2 α := by
      ext p; rw [bulkJumpIn_def]; refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
      dsimp only [gI]
      have h1 : p.1 + α • energyDelta x - α • energyDelta y =
          p.1 + α • (energyDelta x - energyDelta y) := by ext k; simp [smul_sub]; ring
      rw [h1]
    rw [heq]
    refine aesm_setIntegral_Ioo TA TB x gI ?_
    exact (measurable_id.inv.comp measurable_snd).mul
      ((measurable_joint_shift (energyDelta x - energyDelta y)).sub measurable_joint_base)
  let gO : (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ := fun z m α ↦
    α⁻¹ * prodExponentialDensity m (z + α • (energyDelta x - energyDelta y))
  have hbo : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      bulkJumpOut x y (prodExponentialDensity p.2) p.1)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) := by
    have heq : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        bulkJumpOut x y (prodExponentialDensity p.2) p.1) =
        fun p ↦ ∫ α in Set.Ioi (p.1 x), gO p.1 p.2 α := by
      ext p; rw [bulkJumpOut_def]; refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_
      dsimp only [gO]
      have h1 : p.1 + α • energyDelta x - α • energyDelta y =
          p.1 + α • (energyDelta x - energyDelta y) := by ext k; simp [smul_sub]; ring
      rw [h1]
    rw [heq]
    refine aesm_setIntegral_Ioi TA TB x gO ?_
    exact (measurable_id.inv.comp measurable_snd).mul
      (measurable_joint_shift (energyDelta x - energyDelta y))
  exact (measurable_expWeight_fst t).aestronglyMeasurable.mul (hbi.add hbo)

private lemma tonelli_lift_posDomain_orderSimplex {N : ℕ} {TA TB : ℝ}
    (F : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hF_asm : AEStronglyMeasurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ F p.1 p.2)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))))
    (C : ℝ)
    (hF_int : ∀ m ∈ orderSimplex N TA TB, IntegrableOn (fun z ↦ F z m) (posDomain N) volume)
    (hF_bd : ∀ m ∈ orderSimplex N TA TB, (∫ z in posDomain N, ‖F z m‖) ≤ C) :
    Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ F p.1 p.2)
      ((volume.restrict (posDomain N)).prod (volume.restrict (orderSimplex N TA TB))) ∧
    IntegrableOn (fun z ↦ ∫ m in orderSimplex N TA TB, F z m) (posDomain N) volume ∧
    (∫ z in posDomain N, ∫ m in orderSimplex N TA TB, F z m) =
      ∫ m in orderSimplex N TA TB, ∫ z in posDomain N, F z m := by
  let ρpos : Measure (Fin N → ℝ) := volume.restrict (posDomain N)
  let ρΔ : Measure (Fin N → ℝ) := volume.restrict (orderSimplex N TA TB)
  have hΔ_lt : volume (orderSimplex N TA TB) < ⊤ := (isCompact_orderSimplex N TA TB).measure_lt_top
  have hfin_enorm :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), ‖F p.1 p.2‖ₑ ∂(ρpos.prod ρΔ)) < ⊤ := by
    rw [lintegral_prod_symm (fun p ↦ ‖F p.1 p.2‖ₑ) hF_asm.eNorm]
    have hmono :
        (∫⁻ m : Fin N → ℝ, (∫⁻ z : Fin N → ℝ, ‖F z m‖ₑ ∂ρpos) ∂ρΔ) ≤
          ∫⁻ _ : Fin N → ℝ, ENNReal.ofReal C ∂ρΔ := by
      refine lintegral_mono_ae
        (ae_restrict_of_forall_mem (measurableSet_orderSimplex N TA TB) fun m hm ↦ ?_)
      have hnorm_int := (hF_int m hm).norm
      have heq_z : (fun z ↦ ‖F z m‖ₑ) = fun z ↦ ENNReal.ofReal ‖F z m‖ := by
        ext z; rw [← ofReal_norm]
      rw [heq_z,
        ← ofReal_integral_eq_lintegral_ofReal hnorm_int (ae_of_all _ fun z ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hF_bd m hm)
    refine hmono.trans_lt ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΔ_lt
  have hint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ F p.1 p.2) (ρpos.prod ρΔ) :=
    ⟨hF_asm, hfin_enorm⟩
  refine ⟨hint, hint.integral_prod_left, ?_⟩
  exact (integral_prod _ hint).symm.trans (integral_prod_symm _ hint)

/-! ### Section 2: Nearest-Neighbor Combinatorics, Slice Identities, and Laplace Vanishing -/

private lemma sum_adjacentSites_eq {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), if adjacentSites x y then g x y else 0) =
      (∑ i : Fin n, g i.castSucc i.succ) + (∑ i : Fin n, g i.succ i.castSucc) := by
  have hsplit (x y : Fin (n + 1)) :
      (if adjacentSites x y then g x y else 0) =
        (if x.val + 1 = y.val then g x y else 0) + (if y.val + 1 = x.val then g x y else 0) := by
    by_cases hadj : adjacentSites x y
    · simp only [hadj, ↓reduceIte]
      rcases (adjacentSites_def x y).mp hadj with h1 | h1
      · have h2 : ¬ y.val + 1 = x.val := by omega
        simp [h1, h2]
      · have h2 : ¬ x.val + 1 = y.val := by omega
        simp [h1, h2]
    · have h12 := not_or.mp (mt (adjacentSites_def x y).mpr hadj)
      simp [hadj, h12.1, h12.2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    have hlast : (∑ y : Fin (n + 1),
        if (Fin.last n).val + 1 = y.val then g (Fin.last n) y else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h; omega
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (∑ y : Fin (n + 1), if i.castSucc.val + 1 = y.val then g i.castSucc y else 0) =
        ∑ y : Fin (n + 1), if y = i.succ then g i.castSucc y else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hiff : i.castSucc.val + 1 = y.val ↔ y = i.succ := by
        rw [Fin.ext_iff]; simp; omega
      simp only [hiff]
    rw [heq]; simp
  · rw [Fin.sum_univ_succ]
    have hzero : (∑ y : Fin (n + 1),
        if y.val + 1 = (0 : Fin (n + 1)).val then g 0 y else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (∑ y : Fin (n + 1), if y.val + 1 = i.succ.val then g i.succ y else 0) =
        ∑ y : Fin (n + 1), if y = i.castSucc then g i.succ y else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hiff : y.val + 1 = i.succ.val ↔ y = i.castSucc := by
        rw [Fin.ext_iff]; simp
      simp only [hiff]
    rw [heq]; simp

private def leftTemp {n : ℕ} (TA : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin (n + 1)) : ℝ :=
  if h : x.val = 0 then TA else m ⟨x.val - 1, by omega⟩

private def rightTemp {n : ℕ} (TB : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin (n + 1)) : ℝ :=
  if h : x.val = n then TB else m ⟨x.val + 1, by omega⟩

private lemma leftTemp_zero {n : ℕ} (TA : ℝ) (m : Fin (n + 1) → ℝ) :
    leftTemp TA m 0 = TA := by
  simp [leftTemp]

private lemma leftTemp_succ {n : ℕ} (TA : ℝ) (m : Fin (n + 1) → ℝ) (i : Fin n) :
    leftTemp TA m i.succ = m i.castSucc := by
  simp [leftTemp]; rfl

private lemma rightTemp_last {n : ℕ} (TB : ℝ) (m : Fin (n + 1) → ℝ) :
    rightTemp TB m (Fin.last n) = TB := by
  simp [rightTemp]

private lemma rightTemp_castSucc {n : ℕ} (TB : ℝ) (m : Fin (n + 1) → ℝ) (i : Fin n) :
    rightTemp TB m i.castSucc = m i.succ := by
  simp [rightTemp, Nat.ne_of_lt i.isLt]; rfl

private lemma leftTemp_insertNth {n : ℕ} (TA : ℝ) (x : Fin (n + 1)) (u : ℝ) (m' : Fin n → ℝ) :
    leftTemp TA (x.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) u m') x =
      orderSimplexLowerBound TA m' x := by
  by_cases hx0 : x.val = 0
  · have hx_eq : x = 0 := Fin.ext hx0
    rw [hx_eq, leftTemp_zero, orderSimplexLowerBound_zero]
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero hx0
    rw [orderSimplexLowerBound_of_pos TA m' x hpos]
    unfold leftTemp
    split_ifs
    let j : Fin n := ⟨x.val - 1, by omega⟩
    have hs : x.succAbove j = ⟨x.val - 1, by omega⟩ := by
      ext
      rw [Fin.succAbove_of_castSucc_lt x j
        (Fin.lt_def.mpr (by change x.val - 1 < x.val; omega))]
      rfl
    rw [← hs, Fin.insertNth_apply_succAbove]

private lemma rightTemp_insertNth {n : ℕ} (TB : ℝ) (x : Fin (n + 1)) (u : ℝ) (m' : Fin n → ℝ) :
    rightTemp TB (x.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) u m') x =
      orderSimplexUpperBound TB m' x := by
  by_cases hxn : x.val = n
  · have hx_eq : x = Fin.last n := Fin.ext hxn
    rw [hx_eq, rightTemp_last, orderSimplexUpperBound_last]
  · have hlt : x.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) hxn
    rw [orderSimplexUpperBound_of_lt TB m' x hlt]
    unfold rightTemp
    split_ifs
    let j : Fin n := ⟨x.val, hlt⟩
    have hs : x.succAbove j = ⟨x.val + 1, by omega⟩ := by
      ext
      rw [Fin.succAbove_of_le_castSucc x j
        (Fin.le_def.mpr (by change x.val ≤ x.val; exact le_rfl))]
      rfl
    rw [← hs, Fin.insertNth_apply_succAbove]

private lemma prodExponentialMGF_insertNth {n : ℕ} (x : Fin (n + 1)) (u : ℝ) (m' : Fin n → ℝ)
    (t : Fin (n + 1) → ℝ) :
    prodExponentialMGF (x.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) u m') t =
      (∏ j : Fin n, exponentialMGF (m' j) (t (x.succAbove j))) * exponentialMGF u (t x) := by
  rw [prodExponentialMGF_def, Fin.prod_univ_succAbove _ x, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]
  ring

private lemma continuous_leftTemp {n : ℕ} (TA : ℝ) (x : Fin (n + 1)) :
    Continuous (fun m : Fin (n + 1) → ℝ ↦ leftTemp TA m x) := by
  unfold leftTemp
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

private lemma continuous_rightTemp {n : ℕ} (TB : ℝ) (x : Fin (n + 1)) :
    Continuous (fun m : Fin (n + 1) → ℝ ↦ rightTemp TB m x) := by
  unfold rightTemp
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

private lemma continuousOn_log_exponentialMGF_comp {N : ℕ} {TA : ℝ} (hTA : 0 < TA)
    {Δ : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_ge : ∀ m ∈ Δ, TA ≤ f m) {s : ℝ} (hs : s ≤ 0) :
    ContinuousOn (fun m ↦ Real.log (exponentialMGF (f m) s)) Δ := by
  have hpos : ∀ m ∈ Δ, 0 < 1 - s * f m := fun m hm ↦ by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (hTA.trans_le (hf_ge m hm)).le]
  have heq : (fun m ↦ exponentialMGF (f m) s) = fun m ↦ (1 - s * f m)⁻¹ := by
    ext m; exact exponentialMGF_def _ _
  have hcont_mgf : ContinuousOn (fun m ↦ exponentialMGF (f m) s) Δ := by
    rw [heq]
    intro m hm
    exact ((continuousAt_const.sub (continuousAt_const.mul hf_cont.continuousAt)).inv₀
      (hpos m hm).ne').continuousWithinAt
  exact hcont_mgf.log fun m hm ↦ by rw [exponentialMGF_def]; exact inv_ne_zero (hpos m hm).ne'

private lemma continuousOn_prodExponentialMGF_simplex {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    {t : Fin N → ℝ} (ht : ∀ k, t k ≤ 0) :
    ContinuousOn (fun m : Fin N → ℝ ↦ prodExponentialMGF m t) (orderSimplex N TA TB) := by
  have heq_prod : (fun m : Fin N → ℝ ↦ prodExponentialMGF m t) =
      fun m ↦ ∏ k : Fin N, exponentialMGF (m k) (t k) := by
    ext m; exact prodExponentialMGF_def m t
  rw [heq_prod]
  refine continuousOn_finsetProd Finset.univ fun k _ ↦ ?_
  have heq : (fun m : Fin N → ℝ ↦ exponentialMGF (m k) (t k)) =
      fun m ↦ (1 - t k * m k)⁻¹ := by ext m; exact exponentialMGF_def _ _
  rw [heq]
  intro m hm
  have hpos : 0 < 1 - t k * m k := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (ht k) (hTA.trans_le (hm.2 k).1).le]
  exact ((continuousAt_const.sub
    (continuousAt_const.mul (continuous_apply k).continuousAt)).inv₀ hpos.ne').continuousWithinAt

private lemma algebraic_laplace_sum_eq {n : ℕ} (TA TB : ℝ) (m t : Fin (n + 1) → ℝ) :
    prodExponentialMGF m t * Real.log (exponentialMGF TA (t 0)) +
      -(prodExponentialMGF m t * Real.log (exponentialMGF (m 0) (t 0))) +
      prodExponentialMGF m t * Real.log (exponentialMGF TB (t (Fin.last n))) +
      -(prodExponentialMGF m t * Real.log (exponentialMGF (m (Fin.last n)) (t (Fin.last n)))) +
      ((∑ i : Fin n, prodExponentialMGF m t *
          (Real.log (exponentialMGF (m i.castSucc) (t i.succ)) -
            Real.log (exponentialMGF (m i.castSucc) (t i.castSucc)))) +
       (∑ i : Fin n, prodExponentialMGF m t *
          (Real.log (exponentialMGF (m i.succ) (t i.castSucc)) -
            Real.log (exponentialMGF (m i.succ) (t i.succ))))) =
    ∑ x : Fin (n + 1),
      (Real.log (exponentialMGF (leftTemp TA m x) (t x)) -
        2 * Real.log (exponentialMGF (m x) (t x)) +
        Real.log (exponentialMGF (rightTemp TB m x) (t x))) * prodExponentialMGF m t := by
  let L : ℝ → ℝ → ℝ := fun u v ↦ Real.log (exponentialMGF u v)
  let M : ℝ := prodExponentialMGF m t
  change M * L TA (t 0) + -(M * L (m 0) (t 0)) + M * L TB (t (Fin.last n)) +
      -(M * L (m (Fin.last n)) (t (Fin.last n))) +
      ((∑ i : Fin n, M * (L (m i.castSucc) (t i.succ) - L (m i.castSucc) (t i.castSucc))) +
       (∑ i : Fin n, M * (L (m i.succ) (t i.castSucc) - L (m i.succ) (t i.succ)))) =
    ∑ x : Fin (n + 1),
      (L (leftTemp TA m x) (t x) - 2 * L (m x) (t x) + L (rightTemp TB m x) (t x)) * M
  have hR_split :
      (∑ x : Fin (n + 1),
        (L (leftTemp TA m x) (t x) - 2 * L (m x) (t x) + L (rightTemp TB m x) (t x)) * M) =
      M * ((∑ x : Fin (n + 1), L (leftTemp TA m x) (t x)) -
        (∑ x : Fin (n + 1), L (m x) (t x)) - (∑ x : Fin (n + 1), L (m x) (t x)) +
        (∑ x : Fin (n + 1), L (rightTemp TB m x) (t x))) := by
    have hsum :
        (∑ x : Fin (n + 1), L (leftTemp TA m x) (t x)) -
          (∑ x : Fin (n + 1), L (m x) (t x)) - (∑ x : Fin (n + 1), L (m x) (t x)) +
          (∑ x : Fin (n + 1), L (rightTemp TB m x) (t x)) =
        ∑ x : Fin (n + 1),
          (L (leftTemp TA m x) (t x) - 2 * L (m x) (t x) + L (rightTemp TB m x) (t x)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have h1 : (∑ x : Fin (n + 1), L (leftTemp TA m x) (t x)) =
      L TA (t 0) + ∑ i : Fin n, L (m i.castSucc) (t i.succ) := by
    rw [Fin.sum_univ_succ, leftTemp_zero]
    simp_rw [leftTemp_succ]
  have h2 : (∑ x : Fin (n + 1), L (rightTemp TB m x) (t x)) =
      (∑ i : Fin n, L (m i.succ) (t i.castSucc)) + L TB (t (Fin.last n)) := by
    rw [Fin.sum_univ_castSucc, rightTemp_last]
    simp_rw [rightTemp_castSucc]
  have h3 : (∑ x : Fin (n + 1), L (m x) (t x)) =
      L (m 0) (t 0) + ∑ i : Fin n, L (m i.succ) (t i.succ) :=
    Fin.sum_univ_succ _
  have h4 : (∑ x : Fin (n + 1), L (m x) (t x)) =
      (∑ i : Fin n, L (m i.castSucc) (t i.castSucc)) + L (m (Fin.last n)) (t (Fin.last n)) :=
    Fin.sum_univ_castSucc _
  rw [hR_split, h1, h2]
  conv_rhs => arg 2; arg 1; arg 1; arg 2; rw [h3]
  conv_rhs => arg 2; arg 1; arg 2; rw [h4]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Vanishing of the Laplace transform of `heatStationaryResidual` for `heatInvariantDensity`
on `(0, ∞)^N` for all `N > 0`, `0 < TA < TB`, and nonpositive parameter vectors `t ≤ 0`. -/
theorem laplace_heatStationaryResidual_eq_zero {N : ℕ} (hN : 0 < N) {TA TB : ℝ} (hTA : 0 < TA)
    (hAB : TA < TB) {t : Fin N → ℝ} (ht : ∀ k, t k ≤ 0) :
    IntegrableOn (fun z ↦ (∏ k : Fin N, Real.exp (t k * z k)) *
        heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB) z)
      (posDomain N) volume ∧
    (∫ z in posDomain N, (∏ k : Fin N, Real.exp (t k * z k)) *
        heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB) z) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let Δ := orderSimplex (n + 1) TA TB
  let F_A : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z m ↦
    expWeight t z * (bdryGainIn TA 0 (prodExponentialDensity m) z -
      bdryGainOut TA 0 (prodExponentialDensity m) z)
  let F_LA : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z m ↦
    expWeight t z * (bdryLossIn 0 (prodExponentialDensity m) z +
      bdryLossOut 0 (prodExponentialDensity m) z)
  let F_B : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z m ↦
    expWeight t z * (bdryGainIn TB (Fin.last n) (prodExponentialDensity m) z -
      bdryGainOut TB (Fin.last n) (prodExponentialDensity m) z)
  let F_LB : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z m ↦
    expWeight t z * (bdryLossIn (Fin.last n) (prodExponentialDensity m) z +
      bdryLossOut (Fin.last n) (prodExponentialDensity m) z)
  let F_bulk : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ :=
    fun x y z m ↦
      if adjacentSites x y then
        expWeight t z * (bulkJumpIn x y (prodExponentialDensity m) z +
          bulkJumpOut x y (prodExponentialDensity m) z)
      else 0
  let F_bulk_sum : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z m ↦
    ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), F_bulk x y z m
  have hA_bd := tonelli_lift_posDomain_orderSimplex F_A (aesm_expWeight_bdryGain_sub TA TB TA t 0)
    (2 * Real.log ((2 * TA⁻¹ - t 0) / TB⁻¹))
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryGain_sub hTA hAB.le (fun k ↦ hm.2 k) le_rfl hAB.le ht 0).1)
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryGain_sub hTA hAB.le (fun k ↦ hm.2 k) le_rfl hAB.le ht 0).2.2)
  have hLA_bd := tonelli_lift_posDomain_orderSimplex F_LA (aesm_expWeight_bdryLoss_add TA TB t 0)
    (2 * Real.log ((2 * TA⁻¹ - t 0) / TB⁻¹))
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryLoss_add hTA hAB.le (fun k ↦ hm.2 k) ht 0).1)
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryLoss_add hTA hAB.le (fun k ↦ hm.2 k) ht 0).2.2)
  have hB_bd := tonelli_lift_posDomain_orderSimplex F_B
    (aesm_expWeight_bdryGain_sub TA TB TB t (Fin.last n))
    (2 * Real.log ((2 * TA⁻¹ - t (Fin.last n)) / TB⁻¹))
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryGain_sub hTA hAB.le (fun k ↦ hm.2 k) hAB.le le_rfl ht (Fin.last n)).1)
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryGain_sub hTA hAB.le (fun k ↦ hm.2 k) hAB.le le_rfl ht (Fin.last n)).2.2)
  have hLB_bd := tonelli_lift_posDomain_orderSimplex F_LB
    (aesm_expWeight_bdryLoss_add TA TB t (Fin.last n))
    (2 * Real.log ((2 * TA⁻¹ - t (Fin.last n)) / TB⁻¹))
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryLoss_add hTA hAB.le (fun k ↦ hm.2 k) ht (Fin.last n)).1)
    (fun m hm ↦ by
      simpa only [← expWeight_apply] using
        (laplace_bdryLoss_add hTA hAB.le (fun k ↦ hm.2 k) ht (Fin.last n)).2.2)
  have hbulk_pair_int (x y : Fin (n + 1)) :
      Integrable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ F_bulk x y p.1 p.2)
        ((volume.restrict (posDomain (n + 1))).prod (volume.restrict Δ)) := by
    by_cases hadj : adjacentSites x y
    · have hne : x ≠ y := adjacentSites_ne hadj
      have heq : (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ F_bulk x y p.1 p.2) =
          fun p ↦ expWeight t p.1 * (bulkJumpIn x y (prodExponentialDensity p.2) p.1 +
            bulkJumpOut x y (prodExponentialDensity p.2) p.1) := by
        ext p; simp [F_bulk, hadj]
      rw [heq]
      refine (tonelli_lift_posDomain_orderSimplex _
        (aesm_expWeight_bulkJump_add TA TB t x y)
        (Real.log ((TA⁻¹ - t y) / TB⁻¹) + 2 * Real.log ((2 * TA⁻¹ - t x - t y) / TB⁻¹))
        (fun m hm ↦ by
          simpa only [← expWeight_apply] using
            (laplace_bulkJump_add hTA hAB.le (fun k ↦ hm.2 k) ht hne).1)
        (fun m hm ↦ by
          simpa only [← expWeight_apply] using
            (laplace_bulkJump_add hTA hAB.le (fun k ↦ hm.2 k) ht hne).2.2)).1
    · have heq : (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ F_bulk x y p.1 p.2) =
          fun _ ↦ 0 := by
        ext p; simp [F_bulk, hadj]
      rw [heq]
      exact integrable_zero _ _ _
  have hbulk_sum_int :
      Integrable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ F_bulk_sum p.1 p.2)
        ((volume.restrict (posDomain (n + 1))).prod (volume.restrict Δ)) :=
    integrable_finsetSum Finset.univ fun x _ ↦
      integrable_finsetSum Finset.univ fun y _ ↦ hbulk_pair_int x y
  let F_tot : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun z m ↦
    F_A z m + F_LA z m + F_B z m + F_LB z m + F_bulk_sum z m
  have htot_int : Integrable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ F_tot p.1 p.2)
      ((volume.restrict (posDomain (n + 1))).prod (volume.restrict Δ)) :=
    (((hA_bd.1.add hLA_bd.1).add hB_bd.1).add hLB_bd.1).add hbulk_sum_int
  have hleft_eq : leftSite hN = 0 := by ext; simp
  have hright_eq : rightSite hN = Fin.last n := by ext; simp
  have hcongr : Set.EqOn
      (fun z ↦ (∏ k : Fin (n + 1), Real.exp (t k * z k)) *
        heatStationaryResidual (n + 1) hN TA TB (heatInvariantDensity (n + 1) TA TB) z)
      (fun z ↦ (MeasureTheory.volume.real Δ)⁻¹ * ∫ m in Δ, F_tot z m)
      (posDomain (n + 1)) := by
    intro z hz; dsimp only
    rw [heatStationaryResidual_heatInvariantDensity_eq_integral hN hTA hAB hz,
      ← expWeight_apply, mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun (measurableSet_orderSimplex (n + 1) TA TB) fun m _ ↦ ?_
    rw [heatStationaryResidual_def, hleft_eq, hright_eq]
    dsimp only [F_tot, F_A, F_LA, F_B, F_LB, F_bulk_sum, F_bulk]
    rw [mul_add, mul_add, mul_add, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  have hint_pos : IntegrableOn
      (fun z ↦ (∏ k : Fin (n + 1), Real.exp (t k * z k)) *
        heatStationaryResidual (n + 1) hN TA TB (heatInvariantDensity (n + 1) TA TB) z)
      (posDomain (n + 1)) volume :=
    (htot_int.integral_prod_left.const_mul _).congr
      (ae_restrict_of_forall_mem (measurableSet_posDomain (n + 1)) fun z hz ↦ (hcongr hz).symm)
  refine ⟨hint_pos, ?_⟩
  rw [setIntegral_congr_fun (measurableSet_posDomain (n + 1)) hcongr, integral_const_mul,
    (integral_prod _ htot_int).symm.trans (integral_prod_symm _ htot_int)]
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun x m ↦
    (Real.log (exponentialMGF (leftTemp TA m x) (t x)) -
      2 * Real.log (exponentialMGF (m x) (t x)) +
      Real.log (exponentialMGF (rightTemp TB m x) (t x))) * prodExponentialMGF m t
  have hm_eval : Set.EqOn
      (fun m ↦ ∫ z in posDomain (n + 1), F_tot z m)
      (fun m ↦ ∑ x : Fin (n + 1), g x m) Δ := by
    intro m hm; dsimp only
    have hA := laplace_bdryGain_sub hTA hAB.le (fun k ↦ hm.2 k) le_rfl hAB.le ht 0
    have hLA := laplace_bdryLoss_add hTA hAB.le (fun k ↦ hm.2 k) ht 0
    have hB := laplace_bdryGain_sub hTA hAB.le (fun k ↦ hm.2 k) hAB.le le_rfl ht (Fin.last n)
    have hLB := laplace_bdryLoss_add hTA hAB.le (fun k ↦ hm.2 k) ht (Fin.last n)
    simp only [← expWeight_apply] at hA hLA hB hLB
    have hA' : IntegrableOn (fun z ↦ F_A z m) (posDomain (n + 1)) volume := hA.1
    have hLA' : IntegrableOn (fun z ↦ F_LA z m) (posDomain (n + 1)) volume := hLA.1
    have hB' : IntegrableOn (fun z ↦ F_B z m) (posDomain (n + 1)) volume := hB.1
    have hLB' : IntegrableOn (fun z ↦ F_LB z m) (posDomain (n + 1)) volume := hLB.1
    have hbulk_m (x y : Fin (n + 1)) :
        IntegrableOn (fun z ↦ F_bulk x y z m) (posDomain (n + 1)) volume := by
      by_cases hadj : adjacentSites x y
      · simpa only [F_bulk, hadj, ↓reduceIte, ← expWeight_apply] using
          (laplace_bulkJump_add hTA hAB.le (fun k ↦ hm.2 k) ht (adjacentSites_ne hadj)).1
      · simpa only [F_bulk, hadj, ↓reduceIte] using integrableOn_zero
    have hbulk_sum_m : IntegrableOn (fun z ↦ F_bulk_sum z m) (posDomain (n + 1)) volume :=
      integrable_finsetSum Finset.univ fun x _ ↦
        integrable_finsetSum Finset.univ fun y _ ↦ hbulk_m x y
    have hsplit : (∫ z in posDomain (n + 1), F_tot z m) =
        (∫ z in posDomain (n + 1), F_A z m) + (∫ z in posDomain (n + 1), F_LA z m) +
          (∫ z in posDomain (n + 1), F_B z m) + (∫ z in posDomain (n + 1), F_LB z m) +
          ∫ z in posDomain (n + 1), F_bulk_sum z m := by
      have hF : (fun z ↦ F_tot z m) =
          fun z ↦ ((((fun w ↦ F_A w m) + fun w ↦ F_LA w m) + fun w ↦ F_B w m) +
            fun w ↦ F_LB w m) z + F_bulk_sum z m := by
        ext z; dsimp only [F_tot, Pi.add_apply]
      rw [hF]
      exact (integral_add (((hA'.add hLA').add hB').add hLB') hbulk_sum_m).trans
        (congrArg (· + _)
          ((integral_add ((hA'.add hLA').add hB') hLB').trans
            (congrArg (· + _)
              ((integral_add (hA'.add hLA') hB').trans
                (congrArg (· + _) (integral_add hA' hLA'))))))
    have hbulk_eval : (∫ z in posDomain (n + 1), F_bulk_sum z m) =
        (∑ i : Fin n, prodExponentialMGF m t *
          (Real.log (exponentialMGF (m i.castSucc) (t i.succ)) -
            Real.log (exponentialMGF (m i.castSucc) (t i.castSucc)))) +
        (∑ i : Fin n, prodExponentialMGF m t *
          (Real.log (exponentialMGF (m i.succ) (t i.castSucc)) -
            Real.log (exponentialMGF (m i.succ) (t i.succ)))) := by
      dsimp only [F_bulk_sum]
      rw [integral_finsetSum Finset.univ fun x _ ↦
        integrable_finsetSum Finset.univ fun y _ ↦ hbulk_m x y]
      have heq_xy : (∑ x : Fin (n + 1), ∫ z in posDomain (n + 1),
          ∑ y : Fin (n + 1), F_bulk x y z m) =
          ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
            if adjacentSites x y then
              prodExponentialMGF m t *
                (Real.log (exponentialMGF (m x) (t y)) - Real.log (exponentialMGF (m x) (t x)))
            else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun y _ ↦ hbulk_m x y]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hadj : adjacentSites x y
        · simp only [F_bulk, hadj, ↓reduceIte]
          simpa only [← expWeight_apply] using
            (laplace_bulkJump_add hTA hAB.le (fun k ↦ hm.2 k) ht (adjacentSites_ne hadj)).2.1
        · simp only [F_bulk, hadj, ↓reduceIte, integral_zero]
      rw [heq_xy]
      exact sum_adjacentSites_eq fun x y ↦ prodExponentialMGF m t *
        (Real.log (exponentialMGF (m x) (t y)) - Real.log (exponentialMGF (m x) (t x)))
    rw [hsplit, hA.2.1, hLA.2.1, hB.2.1, hLB.2.1, hbulk_eval]
    exact algebraic_laplace_sum_eq TA TB m t
  rw [setIntegral_congr_fun (measurableSet_orderSimplex (n + 1) TA TB) hm_eval]
  have hg_int (x : Fin (n + 1)) : IntegrableOn (g x) Δ volume := by
    have hL := continuousOn_log_exponentialMGF_comp (Δ := Δ) hTA (continuous_leftTemp TA x)
      (fun m hm ↦ by unfold leftTemp; split_ifs <;> [exact le_rfl; exact (hm.2 _).1]) (ht x)
    have hM := continuousOn_log_exponentialMGF_comp (Δ := Δ) hTA (continuous_apply x)
      (fun m hm ↦ (hm.2 x).1) (ht x)
    have hR := continuousOn_log_exponentialMGF_comp (Δ := Δ) hTA (continuous_rightTemp TB x)
      (fun m hm ↦ by unfold rightTemp; split_ifs <;> [exact hAB.le; exact (hm.2 _).1]) (ht x)
    have hP := continuousOn_prodExponentialMGF_simplex (TB := TB) hTA ht
    have hcont : ContinuousOn (g x) Δ :=
      ((hL.sub (continuousOn_const.mul hM)).add hR).mul hP
    exact hcont.integrableOn_compact (μ := volume) (isCompact_orderSimplex (n + 1) TA TB)
  rw [integral_finsetSum Finset.univ fun x _ ↦ hg_int x]
  have hcoord (x : Fin (n + 1)) : ∫ m in Δ, g x m = 0 := by
    rw [setIntegral_orderSimplex_succ x (hg_int x)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun m' hm' ↦ ?_
    let a' := orderSimplexLowerBound TA m' x
    let b' := orderSimplexUpperBound TB m' x
    have ha'_pos : 0 < a' := by
      dsimp only [a']
      by_cases hx0 : x.val = 0
      · have hx_eq : x = 0 := Fin.ext hx0
        rw [hx_eq, orderSimplexLowerBound_zero]
        exact hTA
      · rw [orderSimplexLowerBound_of_pos TA m' x (Nat.pos_of_ne_zero hx0)]
        exact hTA.trans_le (hm'.2 _).1
    have hab' : a' ≤ b' := orderSimplexLowerBound_le_upperBound hAB.le hm' x
    have heq_u :
        (fun u : ℝ ↦ g x (x.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) u m')) =
        fun u : ℝ ↦
          ((Real.log (exponentialMGF a' (t x)) - 2 * Real.log (exponentialMGF u (t x)) +
              Real.log (exponentialMGF b' (t x))) * exponentialMGF u (t x)) *
            ∏ j : Fin n, exponentialMGF (m' j) (t (x.succAbove j)) := by
      ext u
      dsimp only [g, a', b']
      rw [leftTemp_insertNth, rightTemp_insertNth, Fin.insertNth_apply_same,
        prodExponentialMGF_insertNth]
      ring
    rw [heq_u, integral_mul_const, integral_Icc_log_telescoping ha'_pos hab' (ht x), zero_mul]
  simp_rw [hcoord, Finset.sum_const_zero, mul_zero]

/-! ### Section 3: Laplace Determinacy and Pointwise Stationarity (`N > 0` and `N = 1`) -/

private lemma ae_eq_zero_of_laplace_eq_zero {N : ℕ} (R : (Fin N → ℝ) → ℝ)
    (hR_int : IntegrableOn R (posDomain N) volume)
    (hR_lap : ∀ t : Fin N → ℝ, (∀ k, t k ≤ 0) →
      ∫ z in posDomain N, (∏ k : Fin N, Real.exp (t k * z k)) * R z = 0) :
    R =ᵐ[volume.restrict (posDomain N)] 0 := by
  let ρ : Measure (Fin N → ℝ) := volume.restrict (posDomain N)
  let Rp : (Fin N → ℝ) → ℝ := fun z ↦ max (R z) 0
  let Rn : (Fin N → ℝ) → ℝ := fun z ↦ max (-R z) 0
  have hRp_int : Integrable Rp ρ := by
    refine hR_int.norm.mono' (hR_int.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hRn_int : Integrable Rn ρ := by
    refine hR_int.norm.mono' (hR_int.aestronglyMeasurable.neg.sup aestronglyMeasurable_const)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  let μpos : Measure (Fin N → ℝ) := ρ.withDensity (fun z ↦ ENNReal.ofReal (Rp z))
  let μneg : Measure (Fin N → ℝ) := ρ.withDensity (fun z ↦ ENNReal.ofReal (Rn z))
  have _ : IsFiniteMeasure μpos := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlt : ∫⁻ z, ‖Rp z‖ₑ ∂ρ < ⊤ := hRp_int.hasFiniteIntegral
    have heq : (fun z ↦ ENNReal.ofReal (Rp z)) = fun z ↦ ‖Rp z‖ₑ := by
      ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    rwa [heq]⟩
  have _ : IsFiniteMeasure μneg := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlt : ∫⁻ z, ‖Rn z‖ₑ ∂ρ < ⊤ := hRn_int.hasFiniteIntegral
    have heq : (fun z ↦ ENNReal.ofReal (Rn z)) = fun z ↦ ‖Rn z‖ₑ := by
      ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    rwa [heq]⟩
  let φ : (Fin N → ℝ) → (Fin N → ℝ≥0∞) := fun z i ↦ ENNReal.ofReal (z i)
  let ψ : (Fin N → ℝ≥0∞) → (Fin N → ℝ) := fun y i ↦ (y i).toReal
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).ennreal_ofReal
  have hψ_meas : Measurable ψ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).ennreal_toReal
  have hmap_eq : μpos.map φ = μneg.map φ := by
    refine TauCeti.Measure.ext_of_forall_lintegral_exp_sum_eq fun n ↦ ?_
    have htest_meas : Measurable (fun y : Fin N → ℝ≥0∞ ↦
        EReal.exp (∑ i : Fin N, (n i : EReal) * -(y i : EReal))) := by fun_prop
    rw [lintegral_map htest_meas hφ_meas, lintegral_map htest_meas hφ_meas]
    let t : Fin N → ℝ := fun i ↦ -(n i : ℝ)
    have ht : ∀ i, t i ≤ 0 := fun i ↦ neg_nonpos.mpr (Nat.cast_nonneg _)
    have hexp_eq : ∀ z ∈ posDomain N,
        EReal.exp (∑ i : Fin N, (n i : EReal) * -(φ z i : EReal)) =
          ENNReal.ofReal (∏ i : Fin N, Real.exp (t i * z i)) := by
      intro z hz
      have hterm (i : Fin N) : (n i : EReal) * -(φ z i : EReal) = ((t i * z i : ℝ) : EReal) := by
        have hcoe : (φ z i : EReal) = ((z i : ℝ) : EReal) := by
          simp [φ, EReal.coe_ennreal_ofReal, (mem_posDomain.mp hz i).le]
        rw [hcoe, ← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_mul]
        congr 1; dsimp only [t]; ring
      have hsum : (∑ i : Fin N, (n i : EReal) * -(φ z i : EReal)) =
          ((∑ i : Fin N, t i * z i : ℝ) : EReal) := by
        simp_rw [hterm]
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp_rw [Finset.sum_insert ha, ih, ← EReal.coe_add]
      rw [hsum, EReal.exp_coe, Real.exp_sum]
    have hwt_cont : Continuous (fun z : Fin N → ℝ ↦ ∏ i : Fin N, Real.exp (t i * z i)) :=
      continuous_finsetProd Finset.univ fun i _ ↦
        Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))
    have hwt_le : ∀ z ∈ posDomain N, (∏ i : Fin N, Real.exp (t i * z i)) ≤ 1 := by
      intro z hz
      have hone : (1 : ℝ) = ∏ _i : Fin N, 1 := by simp
      rw [hone]
      exact finset_prod_le_prod_nonneg Finset.univ _ _ (fun i _ ↦ (Real.exp_pos _).le)
        fun i _ ↦ Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (ht i) (mem_posDomain.mp hz i).le)
    have hRp_wt : Integrable (fun z ↦ (∏ i : Fin N, Real.exp (t i * z i)) * Rp z) ρ := by
      refine hRp_int.mono' (hwt_cont.aestronglyMeasurable.mul hRp_int.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem (measurableSet_posDomain N) fun z hz ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le),
        Real.norm_of_nonneg (le_max_right _ _)]
      exact mul_le_of_le_one_left (le_max_right _ _) (hwt_le z hz)
    have hRn_wt : Integrable (fun z ↦ (∏ i : Fin N, Real.exp (t i * z i)) * Rn z) ρ := by
      refine hRn_int.mono' (hwt_cont.aestronglyMeasurable.mul hRn_int.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem (measurableSet_posDomain N) fun z hz ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le),
        Real.norm_of_nonneg (le_max_right _ _)]
      exact mul_le_of_le_one_left (le_max_right _ _) (hwt_le z hz)
    have hsub_eq : (fun z ↦ (∏ i : Fin N, Real.exp (t i * z i)) * R z) =
        fun z ↦ (∏ i : Fin N, Real.exp (t i * z i)) * Rp z -
          (∏ i : Fin N, Real.exp (t i * z i)) * Rn z := by
      ext z
      have hR : R z = Rp z - Rn z := by
        dsimp only [Rp, Rn]
        rcases le_total (R z) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      rw [hR]; ring
    have hint_eq : (∫ z in posDomain N, (∏ i : Fin N, Real.exp (t i * z i)) * Rp z) =
        ∫ z in posDomain N, (∏ i : Fin N, Real.exp (t i * z i)) * Rn z := by
      have h0 := hR_lap t ht
      rw [hsub_eq, integral_sub hRp_wt hRn_wt] at h0
      exact sub_eq_zero.mp h0
    have hwd (Q : (Fin N → ℝ) → ℝ) (hQ_int : Integrable Q ρ)
        (hQ_wt : Integrable (fun z ↦ (∏ i : Fin N, Real.exp (t i * z i)) * Q z) ρ)
        (hQ_nn : ∀ z, 0 ≤ Q z) :
        (∫⁻ z, EReal.exp (∑ i : Fin N, (n i : EReal) * -(φ z i : EReal))
            ∂(ρ.withDensity (fun z ↦ ENNReal.ofReal (Q z)))) =
          ENNReal.ofReal (∫ z in posDomain N, (∏ i : Fin N, Real.exp (t i * z i)) * Q z) := by
      have heq1 : (fun z ↦ EReal.exp (∑ i : Fin N, (n i : EReal) * -(φ z i : EReal))) =ᵐ[
            ρ.withDensity (fun z ↦ ENNReal.ofReal (Q z))]
          fun z ↦ ENNReal.ofReal (∏ i : Fin N, Real.exp (t i * z i)) := by
        filter_upwards [withDensity_absolutelyContinuous ρ _
          (ae_restrict_mem (measurableSet_posDomain N))] with z hz
        exact hexp_eq z hz
      rw [lintegral_congr_ae heq1, lintegral_withDensity_eq_lintegral_mul₀
        hQ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        hwt_cont.measurable.ennreal_ofReal.aemeasurable]
      have heq2 : (fun z ↦ ENNReal.ofReal (Q z) *
            ENNReal.ofReal (∏ i : Fin N, Real.exp (t i * z i))) =
          fun z ↦ ENNReal.ofReal ((∏ i : Fin N, Real.exp (t i * z i)) * Q z) := by
        ext z; rw [← ENNReal.ofReal_mul (hQ_nn z), mul_comm]
      change (∫⁻ z, ENNReal.ofReal (Q z) *
          ENNReal.ofReal (∏ i : Fin N, Real.exp (t i * z i)) ∂ρ) = _
      rw [heq2, ← ofReal_integral_eq_lintegral_ofReal hQ_wt
        (ae_of_all _ fun z ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le)
          (hQ_nn z))]
    rw [hwd Rp hRp_int hRp_wt (fun _ ↦ le_max_right _ _),
      hwd Rn hRn_int hRn_wt (fun _ ↦ le_max_right _ _), hint_eq]
  have hμ_eq : μpos = μneg := by
    have hmap2 := congrArg (Measure.map ψ) hmap_eq
    rw [Measure.map_map hψ_meas hφ_meas, Measure.map_map hψ_meas hφ_meas] at hmap2
    have hae_pos : (ψ ∘ φ) =ᵐ[μpos] id := by
      filter_upwards [withDensity_absolutelyContinuous ρ _
        (ae_restrict_mem (measurableSet_posDomain N))] with z hz
      ext i; exact ENNReal.toReal_ofReal (mem_posDomain.mp hz i).le
    have hae_neg : (ψ ∘ φ) =ᵐ[μneg] id := by
      filter_upwards [withDensity_absolutelyContinuous ρ _
        (ae_restrict_mem (measurableSet_posDomain N))] with z hz
      ext i; exact ENNReal.toReal_ofReal (mem_posDomain.mp hz i).le
    rwa [Measure.map_congr hae_pos, Measure.map_congr hae_neg, Measure.map_id, Measure.map_id]
      at hmap2
  have hd_eq : (fun z ↦ ENNReal.ofReal (Rp z)) =ᵐ[ρ] fun z ↦ ENNReal.ofReal (Rn z) := by
    rw [← MeasureTheory.withDensity_eq_iff_of_sigmaFinite
      hRp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hRn_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    exact hμ_eq
  filter_upwards [hd_eq] with z hz
  change R z = 0
  have hz' := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hz
  change max (R z) 0 = max (-R z) 0 at hz'
  rcases le_total (R z) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)] at hz'; linarith
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)] at hz'; linarith

private lemma eq_zero_on_of_continuousOn_of_ae_eq_zero {N : ℕ} (R : (Fin N → ℝ) → ℝ)
    (hR_cont : ContinuousOn R (posDomain N))
    (hR_ae : R =ᵐ[volume.restrict (posDomain N)] 0) :
    ∀ z ∈ posDomain N, R z = 0 := by
  intro z hz
  by_contra hne
  have hcont_at : ContinuousAt R z :=
    (hR_cont z hz).continuousAt ((isOpen_posDomain N).mem_nhds hz)
  have hnhds : ({w : Fin N → ℝ | R w ≠ 0} ∩ posDomain N) ∈ 𝓝 z :=
    Filter.inter_mem (hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
      ((isOpen_posDomain N).mem_nhds hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hnull : volume ({a : Fin N → ℝ | R a ≠ 0} ∩ posDomain N) = 0 := by
    have h1 := ae_iff.mp hR_ae
    rw [Measure.restrict_apply' (measurableSet_posDomain N)] at h1
    simpa only [Pi.zero_apply] using h1
  have hpos : 0 < volume (Metric.ball z ε) := Metric.measure_ball_pos volume z hε
  have hsub : Metric.ball z ε ⊆ {a : Fin N → ℝ | R a ≠ 0} ∩ posDomain N := fun w hw ↦
    ⟨(hball hw).1, (hball hw).2⟩
  exact hpos.ne' (measure_mono_null hsub hnull)

/-- Pointwise stationarity of the ordered-simplex exponential mixture `heatInvariantDensity` on the
open positive orthant `(0, ∞)^N` for all `N > 0` and `0 < TA < TB`. -/
theorem heatInvariantDensity_isHeatStationary {N : ℕ} (hN : 0 < N) {TA TB : ℝ} (hTA : 0 < TA)
    (hAB : TA < TB) :
    IsHeatStationary N hN TA TB (heatInvariantDensity N TA TB) := by
  rw [isHeatStationary_def]
  intro z hz_pos
  have hcont := continuousOn_heatStationaryResidual_heatInvariantDensity hN hTA hAB
  have h0 := (laplace_heatStationaryResidual_eq_zero hN hTA hAB (t := 0) (fun _ ↦ le_rfl)).1
  have h0' : IntegrableOn
      (heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB))
      (posDomain N) volume := by
    simpa only [Pi.zero_apply, zero_mul, Real.exp_zero, Finset.prod_const_one, one_mul] using h0
  have hae := ae_eq_zero_of_laplace_eq_zero
    (heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB))
    h0' (fun _ ht ↦ (laplace_heatStationaryResidual_eq_zero hN hTA hAB ht).2)
  exact eq_zero_on_of_continuousOn_of_ae_eq_zero _ hcont hae z (mem_posDomain.mpr hz_pos)

/-- Pointwise stationarity of `heatInvariantDensity` for `N = 1` site and `0 < TA < TB`. -/
theorem heatInvariantDensity_isHeatStationary_one {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB) :
    IsHeatStationary 1 Nat.one_pos TA TB (heatInvariantDensity 1 TA TB) :=
  heatInvariantDensity_isHeatStationary Nat.one_pos hTA hAB

end Papers.arxiv_2307_02793
