module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Disturbance.Basic
public import PaperLib.Optimization.Control.Disturbance.Envelope
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCBias
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.BanditGPCRegret
public import Papers.arxiv_2305_17552.BanditGPCSmoothness
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing
import PaperLib.Optimization.FirstOrder.DelayedGradient.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Untuned Master Expected Regret Bounds for Bandit GPC

Formalization of the unoptimized-parameter (`η`, `δ`) convex and `L`-smooth expected regret bounds
for Bandit GPC against `sInf` over the scaled DAC comparator set `dacComparatorSetScaled`, from
Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic Model-Free Reinforcement Learning*,
arXiv:2305.17552v1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.frobEquiv_dacComparatorSet_props`: nonemptiness, closedness, and
  convexity of the Frobenius image of `dacComparatorSetScaled`.
- `Papers.arxiv_2305_17552.banditGpcBiasBound`: conditional gradient bias upper bound for
  untuned Bandit GPC.
- `Papers.arxiv_2305_17552.banditGpc_regret_convex_of_params`: master untuned expected regret
  bound for convex stage costs against `sInf` over `dacComparatorSetScaled`.
- `Papers.arxiv_2305_17552.banditGpc_regret_smooth_of_params`: master untuned expected regret
  bound for `L`-smooth convex stage costs against `sInf` over `dacComparatorSetScaled`.

## Source correspondence

- `proofs.tex`: `\label{thm:34}` proof (lines 155--195).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`) (Items 2, 3, and 4).
-/

public section

namespace Papers.arxiv_2305_17552

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Master Untuned Expected Regret Bounds -/

section UntunedMasterRegret

private lemma integrable_finset_sum_fun'' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun'' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_fun'' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Nonemptiness, closedness, and convexity of `frobEquiv h du dx '' dacComparatorSetScaled`
under `1 ≤ κ`, `α ≤ 1`, and `0 ≤ R`. -/
theorem frobEquiv_dacComparatorSet_props (h du dx : ℕ) {κ α R : ℝ}
    (hκ : 1 ≤ κ) (hα : α ≤ 1) (hR : 0 ≤ R) :
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K :=
  frobEquiv_image_props h du dx (by linarith) (sub_nonneg.mpr hα) hR

/-- Conditional gradient bias tolerance in the untuned Bandit GPC regret bound (`lem:smooth`). -/
@[expose] noncomputable def banditGpcBiasBound (T du h : ℕ) (W C G D_xu κ η δ : ℝ) : ℝ :=
  (4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
    (G * D_xu ^ 2 / (T : ℝ) +
      η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ)

/-- Definitional unfolding of `banditGpcBiasBound`. -/
theorem banditGpcBiasBound_def (T du h : ℕ) (W C G D_xu κ η δ : ℝ) :
    banditGpcBiasBound T du h W C G D_xu κ η δ =
      (4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
        (G * D_xu ^ 2 / (T : ℝ) +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ) := rfl

private lemma integrable_smoothedIdealCost {T dx du h : ℕ} [NeZero du]
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_cont : ∀ s,
      Continuous (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ s x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x u - c s x v| ≤ G * D_xu * ‖u - v‖)
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (t : ℕ) :
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    Integrable
      (fun ω ↦ smoothedIdealCost plant h c w δ t
        (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
      (banditMeasure T h du) := by
  intro hK K
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hM_meas : Measurable (fun ω : BanditSampleSpace T du ↦ frobEquiv h du dx
      (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)) :=
    (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2 M₀ η δ
      t).1.mono (banditFiltration_le T h du t) le_rfl
  by_cases hh0 : h = 0
  · subst hh0
    have huniq : ∀ ω, banditGpcPolicy T dx du 0 plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω =
        (fun i : Fin 0 ↦ Fin.elim0 i) := fun _ ↦ funext fun i ↦ Fin.elim0 i
    exact (integrable_const
      (smoothedIdealCost plant 0 c w δ t (fun i : Fin 0 ↦ Fin.elim0 i))).congr
      (ae_of_all _ fun ω ↦ by dsimp only; rw [huniq ω])
  · have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
    have hs_cont : Continuous (fun v : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) ↦
        smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm v)) :=
      continuous_iff_continuousAt.mpr fun v ↦
        (hasGradientAt_smoothedIdealCost plant hh c w hδ t
          (hc_cd t) v).differentiableAt.continuousAt
    have hmeas : Measurable (fun ω : BanditSampleSpace T du ↦
        smoothedIdealCost plant h c w δ t
          (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)) := by
      rw [show (fun ω : BanditSampleSpace T du ↦ smoothedIdealCost plant h c w δ t
          (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)) =
          fun ω ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm
            (frobEquiv h du dx
              (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))) from
        funext fun ω ↦ by simp [(frobEquiv h du dx).symm_apply_apply]]
      exact hs_cont.measurable.comp hM_meas
    have hXD_box : κ ^ 2 * (κ * (2 * R * κ ^ 4 * W / α + |δ|) + W) / α ≤ D_xu := by
      rw [abs_of_pos hδ, ← controlEnvelope_def]
      exact (le_max_left _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD)
    have hXD_zero : κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) / α ≤ D_xu := by
      have hmono := stateEnvelope_mono_delta (W := W) (R := R) hκ hα_pos hδ.le
      exact (le_max_left _ 1).trans ((stateEnvelope_def κ α W 0 R).symm ▸ (hmono.trans hXD))
    have hM_mem : ∀ ω, banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω ∈
        dacComparatorSetScaled h dx du κ α R := fun ω ↦ by
      rcases Optimization.delayedOGDTraj_mem K hK.1 hK.2.1 hK.2.2 M₀ hM₀ η h
        (fun s ↦ banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω) t with
        ⟨M', hM', hEq⟩
      have hMEq : banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω = M' := by
        rw [banditGpcPolicy_def, ← hEq, (frobEquiv h du dx).symm_apply_apply]
      exact hMEq ▸ hM'
    let B_s : ℝ := C * D_xu ^ 2 + δ * (h : ℝ) * G * D_xu * κ ^ 3
    refine Integrable.of_bound hmeas.aestronglyMeasurable B_s (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    let M_t := banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω
    have hsmooth := abs_smoothedIdealCost_sub_windowCostEval_le plant c w δ t hA hα_pos hα_le
      hκ_one hB hw hR (hM_mem ω) hG hXD_box (hcx t) (hcu t)
    rw [abs_of_pos hδ] at hsmooth
    have hw_eval_bdd : |windowCostEval plant h c w t (dacWindow h w t M_t)| ≤ C * D_xu ^ 2 := by
      have hu_box : ∀ k : Fin h, ‖dacWindow h w t M_t k‖ ≤ controlEnvelope κ α W 0 R := fun k ↦ by
        rw [controlEnvelope_def, add_zero, dacWindow_apply]
        exact norm_dacControl_scaled_le (hM_mem ω) hw hR hκ hα_pos hα_le hW _
      have hU_nn : 0 ≤ controlEnvelope κ α W 0 R := by
        rw [controlEnvelope_def, add_zero]; positivity
      have hU_le_D : controlEnvelope κ α W 0 R ≤ D_xu := by
        have hκ_sq : 1 ≤ κ ^ 2 := by nlinarith
        have hκU : controlEnvelope κ α W 0 R ≤ κ * controlEnvelope κ α W 0 R := by nlinarith
        calc controlEnvelope κ α W 0 R
            = 1 * (1 * controlEnvelope κ α W 0 R + 0) / 1 := by ring
          _ ≤ κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) / α := by gcongr
          _ ≤ D_xu := hXD_zero
      rw [windowCostEval_apply plant hh]
      have hx_le : ‖∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
          (Optimization.matMulVecEuc plant.B (dacWindow h w t M_t ⟨h - 2 - j.1, by omega⟩) +
            w ((t : ℤ) - 1 - j.1))‖ ≤ D_xu := by
        have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
        calc _ ≤ ∑ j : Fin (h - 1), ‖Optimization.matMulVecEuc (plant.A ^ j.1)
                (Optimization.matMulVecEuc plant.B
                  (dacWindow h w t M_t ⟨h - 2 - j.1, by omega⟩) +
                  w ((t : ℤ) - 1 - j.1))‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin (h - 1), (κ ^ 2 * (1 - α) ^ j.1) *
                (κ * controlEnvelope κ α W 0 R + W) := Finset.sum_le_sum fun j _ ↦ by
              refine (Optimization.norm_matMulVecEuc_le _ _).trans (mul_le_mul
                (hA.norm_pow_le hκ hsub_nn j.1) ?_ (norm_nonneg _) (by positivity))
              calc _ ≤ ‖Optimization.matMulVecEuc plant.B _‖ + ‖w _‖ := norm_add_le _ _
                _ ≤ ‖plant.B‖ * ‖dacWindow h w t M_t _‖ + W :=
                    add_le_add (Optimization.norm_matMulVecEuc_le _ _) (hw _)
                _ ≤ κ * controlEnvelope κ α W 0 R + W :=
                    add_le_add (mul_le_mul hB (hu_box _) (norm_nonneg _) hκ) le_rfl
          _ = κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) *
                ∑ k ∈ Finset.range (h - 1), (1 - α) ^ k := by
              rw [Fin.sum_univ_eq_sum_range (fun k ↦ (κ ^ 2 * (1 - α) ^ k) *
                (κ * controlEnvelope κ α W 0 R + W)) (h - 1), Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) * (1 / α) :=
              mul_le_mul_of_nonneg_left (Optimization.sum_one_sub_pow_le (h - 1) hα_pos hα_le)
                (by positivity)
          _ = κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) / α := by ring
          _ ≤ D_xu := hXD_zero
      exact hc_bound t _ _ hx_le ((hu_box ⟨h - 1, by omega⟩).trans hU_le_D)
    have htr : |smoothedIdealCost plant h c w δ t M_t| ≤
        |smoothedIdealCost plant h c w δ t M_t -
            windowCostEval plant h c w t (dacWindow h w t M_t)| +
          |windowCostEval plant h c w t (dacWindow h w t M_t)| := by
      have h0 := abs_sub_le (smoothedIdealCost plant h c w δ t M_t)
        (windowCostEval plant h c w t (dacWindow h w t M_t)) 0
      rwa [sub_zero, sub_zero] at h0
    linarith

private lemma banditGpc_regret_convex_against_Mstar {T dx du h : ℕ} [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ s x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x u - c s x v| ≤ G * D_xu * ‖u - v‖)
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 < η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hK_eq : K = frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (hM₀ : M₀ ∈ K)
    {Mstar : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hMstar : Mstar ∈ dacComparatorSetScaled h dx du κ α R) :
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω))
        ∂banditMeasure T h du) -
      ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) +
          2 * ((h - 1 : ℕ) : ℝ) * frobRadius h du dx R κ * banditGradBound du h W C D_xu δ) +
        (2 * G * D_xu ^ 2 +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ * (T : ℝ) +
          3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ)) +
        (2 * banditGpcBiasBound T du h W C G D_xu κ η δ * frobRadius h du dx R κ * (T : ℝ) +
          2 * (frobRadius h du dx R κ) ^ 2 / η +
          η * ((h : ℝ) + 1 / 2) * (banditGradBound du h W C D_xu δ) ^ 2 * (T : ℝ)) := by
  subst hK_eq
  let Ghat : ℝ := banditGradBound du h W C D_xu δ
  let ε : ℝ := banditGpcBiasBound T du h W C G D_xu κ η δ
  let Rf : ℝ := frobRadius h du dx R κ
  let P := banditMeasure T h du
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hXD0 : stateEnvelope κ α W 0 R ≤ D_xu :=
    (stateEnvelope_mono_delta hκ hα_pos hδ.le).trans hXD
  have hc_cont : ∀ s, Continuous
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2) :=
    fun s ↦ continuousOn_univ.mp ((hc_conv s).continuousOn isOpen_univ)
  have hK : (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R).Nonempty ∧
      IsClosed (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) ∧
      Convex ℝ (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) := ⟨hKne, hKc, hKconv⟩
  let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
  let Ghat : ℝ := banditGradBound du h W C D_xu δ
  let ε : ℝ := banditGpcBiasBound T du h W C G D_xu κ η δ
  let Rf : ℝ := frobRadius h du dx R κ
  let P := banditMeasure T h du
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hXD0 : stateEnvelope κ α W 0 R ≤ D_xu :=
    (stateEnvelope_mono_delta hκ hα_pos hδ.le).trans hXD
  have hc_cont : ∀ s, Continuous
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2) :=
    fun s ↦ continuousOn_univ.mp ((hc_conv s).continuousOn isOpen_univ)
  let M_fn := banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let g_fn := banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let x_fn := banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let u_fn := banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  have hGhat_nn : 0 ≤ Ghat := by dsimp only [Ghat]; rw [banditGradBound_def]; positivity
  have hε_nn : 0 ≤ ε := by dsimp only [ε, banditGpcBiasBound_def, banditGradBound_def]; positivity
  have hRf_nn : 0 ≤ Rf := by dsimp only [Rf]; rw [frobRadius_def]; positivity
  have hw_c : ∀ t ∈ Finset.range (h - 1), ∀ ω : BanditSampleSpace T du,
      c t (x_fn t ω) (u_fn t ω) ≤ C * D_xu ^ 2 := fun t _ ω ↦ by
    obtain ⟨hu_b, hx_b, hUX⟩ := norm_ldsTraj_scaled_le (plant := plant) hA hα_pos hα_le hκ_one hB
      hw (fun s ↦ norm_banditNoise_le_one T du s ω) hδ.le hR
      (fun s ↦ by
        rcases Optimization.delayedOGDTraj_mem K hK.1 hK.2.1 hK.2.2 M₀ hM₀ η h
          (fun r ↦ g_fn r ω) s with ⟨M', hM', hEq⟩
        have hMeq : banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω = M' := by
          rw [banditGpcPolicy_def, ← hEq, (frobEquiv h du dx).symm_apply_apply]
        exact hMeq ▸ hM')
      (u := fun s ↦ u_fn s ω) (fun s ↦ banditGpcControl_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ω)
    dsimp only [x_fn]; rw [banditGpcState_def]
    exact (le_abs_self _).trans (hc_bound t _ _ ((hx_b t).trans hXD)
      ((hu_b t).trans (hUX.trans hXD)))
  have hw_star : ∀ t ∈ Finset.range (h - 1),
      -(C * D_xu ^ 2) ≤
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) := by
    intro t _
    obtain ⟨hu_b, hx_b, hUX⟩ := norm_ldsTraj_scaled_le (plant := plant) hA hα_pos hα_le hκ_one hB
      hw (n := 0) (fun _ ↦ by simp) le_rfl hR (M := fun _ ↦ Mstar) (fun _ ↦ hMstar)
      (u := fun s ↦ Optimization.dacControl h Mstar w s) (fun _ ↦ by simp)
    rw [Optimization.dacTraj_def]
    exact neg_le_of_abs_le (hc_bound t _ _ ((hx_b t).trans hXD0)
      ((hu_b t).trans (hUX.trans hXD0)))
  have hwarm_int : ∀ ω : BanditSampleSpace T du,
      ∑ t ∈ Finset.range (h - 1),
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ≤
        2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) := fun ω ↦ by
    calc _ ≤ ∑ _ ∈ Finset.range (h - 1), (2 * (C * D_xu ^ 2)) :=
          Finset.sum_le_sum fun t ht ↦ by linarith [hw_c t ht ω, hw_star t ht]
      _ = 2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have htail_track1 : ∀ t ∈ Finset.Ico (h - 1) T, ∀ ω : BanditSampleSpace T du,
      c t (x_fn t ω) (u_fn t ω) - smoothedIdealCost plant h c w δ t (M_fn t ω) ≤
        G * D_xu ^ 2 / (T : ℝ) +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat +
          2 * δ * (h : ℝ) * G * D_xu * κ ^ 3 := fun t ht ω ↦
    (le_abs_self _).trans (abs_banditGpc_cost_sub_smoothedIdealCost_le hT hh plant c w hA
      hα_pos hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound hcx hcu hexp hη.le M₀ hM₀
      (Finset.mem_Ico.mp ht).1 ω)
  have htail_track2 : ∀ t ∈ Finset.Ico (h - 1) T,
      smoothedIdealCost plant h c w δ t Mstar -
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) ≤
        G * D_xu ^ 2 / (T : ℝ) + δ * (h : ℝ) * G * D_xu * κ ^ 3 := fun t ht ↦ by
    have htr2 := abs_dacTraj_cost_sub_smoothedIdealCost_le plant hh c w hA hα_pos hα_le hκ_one hB hw
      hδ.le hR hG hMstar hXD (Finset.mem_Ico.mp ht).1 (hcx t) (hcu t) hT_pos hexp
    rw [abs_sub_comm] at htr2
    exact (le_abs_self _).trans htr2
  have hg_int : ∀ t : ℕ, Integrable (g_fn t) P := fun t ↦ by
    have hg_meas : Measurable (g_fn t) :=
      (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2 M₀ η δ
        t).2.mono (banditFiltration_le T h du (t + h)) le_rfl
    exact Integrable.of_bound hg_meas.aestronglyMeasurable Ghat (Eventually.of_forall fun ω ↦
      norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR hC hXD
        hc_bound M₀ hM₀ t ω)
  have hg_bdd : ∀ t ω, ‖g_fn t ω‖ ≤ Ghat := fun t ω ↦
    norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR hC hXD
      hc_bound M₀ hM₀ t ω
  have hK_bdd : ∀ v ∈ K, ‖v‖ ≤ Rf := by
    rintro v ⟨M, hM, rfl⟩
    exact norm_frobEquiv_le_of_mem_dacComparatorSetScaled hR hκ hα_pos hα_le hM
  let f_s : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) → ℝ :=
    fun t v ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm v)
  let gradf_s : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) →
      EuclideanSpace ℝ (Fin h × Fin du × Fin dx) :=
    fun t v ↦ smoothedIdealCostGrad plant h c w δ t ((frobEquiv h du dx).symm v)
  have hogd := integral_sum_Ico_sub_delayedOGDTraj_le P (banditFiltration T h du)
    (banditFiltration_le T h du) K hK.1 hK.2.1 hK.2.2 f_s gradf_s hhT
    (fun t _ ↦ convexOn_smoothedIdealCost plant h c w δ t (hc_conv t))
    (fun t _ v ↦ hasGradientAt_smoothedIdealCost plant hh c w hδ t (hc_cd t) v)
    M₀ hM₀ η hη h g_fn hg_int hg_bdd hK_bdd (frobEquiv h du dx Mstar) ⟨Mstar, hMstar, rfl⟩
    hε_nn
    (fun t ht ↦ by
      have ht_mem := Finset.mem_Ico.mp ht
      have hb := condExp_banditGpcGrad_sub_smoothedIdealCostGrad_ae_le hh ht_mem.1 ht_mem.2
        plant c hc_conv w hA hα_pos hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound hcx hexp hη.le
        M₀ hM₀
      filter_upwards [hb] with ω hω
      simpa only [f_s, gradf_s, M_fn, g_fn, banditGpcPolicy_def,
        (frobEquiv h du dx).symm_apply_apply, ε, banditGpcBiasBound_def] using hω)
    (fun t _ ↦ (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2
      M₀ η δ t).1.stronglyMeasurable)
  have hsum_on_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, c t (x_fn t ω) (u_fn t ω)) P :=
    integrable_sum_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
      hc_bound M₀ hM₀
  have hsum_warm_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range (h - 1),
      (c t (x_fn t ω) (u_fn t ω) -
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t))) P :=
    integrable_finset_sum_fun'' (Finset.range (h - 1)) fun t _ ↦
      (integrable_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
        hc_bound M₀ hM₀ t).sub (integrable_const _)
  have hsum_tail_int : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico (h - 1) T,
      (c t (x_fn t ω) (u_fn t ω) -
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t))) P :=
    integrable_finset_sum_fun'' (Finset.Ico (h - 1) T) fun t _ ↦
      (integrable_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
        hc_bound M₀ hM₀ t).sub (integrable_const _)
  have hsum_id_int : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico (h - 1) T,
      (f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
        f_s t (frobEquiv h du dx Mstar))) P :=
    integrable_finset_sum_fun'' (Finset.Ico (h - 1) T) fun t _ ↦ by
      have hid := integrable_smoothedIdealCost (T := T) (η := η) plant c hc_cont w hA hα_pos hα_le
        hκ_one hB hw hδ hR hG hXD hc_bound hcx hcu hc_cd M₀ hM₀ t
      exact hid.sub (integrable_const _)
  have htail_pt : ∀ ω : BanditSampleSpace T du,
      ∑ t ∈ Finset.Ico (h - 1) T,
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ≤
        ∑ t ∈ Finset.Ico (h - 1) T,
            (f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
              f_s t (frobEquiv h du dx Mstar)) +
          (2 * G * D_xu ^ 2 +
            η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
            3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ)) := fun ω ↦ by
    let Δ := G * D_xu ^ 2 / (T : ℝ) + η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat +
      2 * δ * (h : ℝ) * G * D_xu * κ ^ 3 + (G * D_xu ^ 2 / (T : ℝ) + δ * (h : ℝ) * G * D_xu * κ ^ 3)
    have hΔ_nn : 0 ≤ Δ := by positivity
    have hsum_le : ∑ t ∈ Finset.Ico (h - 1) T,
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ≤
        ∑ t ∈ Finset.Ico (h - 1) T,
          ((f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
            f_s t (frobEquiv h du dx Mstar)) + Δ) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have h1 := htail_track1 t ht ω
      have h2 := htail_track2 t ht
      dsimp only [f_s, Δ]
      have hMt_eq : (frobEquiv h du dx).symm
          (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) = M_fn t ω := rfl
      have hMs_eq : (frobEquiv h du dx).symm (frobEquiv h du dx Mstar) = Mstar :=
        (frobEquiv h du dx).symm_apply_apply Mstar
      rw [hMt_eq, hMs_eq]
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
    have hcard : ((T - (h - 1) : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T (h - 1)
    have hΔ_mul : ((T - (h - 1) : ℕ) : ℝ) * Δ ≤ (T : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right hcard hΔ_nn
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hTΔ : (T : ℝ) * Δ = 2 * G * D_xu ^ 2 +
        η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
        3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ) := by
      dsimp only [Δ]; field_simp; ring
    linarith
  have hreg_split :
      (∫ ω, (∑ t ∈ Finset.range T, c t (x_fn t ω) (u_fn t ω)) ∂P) -
        ∑ t ∈ Finset.range T,
          c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) =
      (∫ ω, ∑ t ∈ Finset.range (h - 1),
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t)
              (Optimization.dacControl h Mstar w t)) ∂P) +
        ∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t)
              (Optimization.dacControl h Mstar w t)) ∂P := by
    let Cstar : ℝ := ∑ t ∈ Finset.range T,
      c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)
    have hconst : Cstar = ∫ _ : BanditSampleSpace T du, Cstar ∂P := by simp
    rw [show ∑ t ∈ Finset.range T, c t (Optimization.dacTraj plant h Mstar w t)
        (Optimization.dacControl h Mstar w t) = Cstar from rfl]
    conv_lhs => rhs; rw [hconst]
    rw [← integral_sub hsum_on_int (integrable_const Cstar)]
    have hpt_eq : (fun ω ↦ (∑ t ∈ Finset.range T, c t (x_fn t ω) (u_fn t ω)) - Cstar) =
        fun ω ↦ (∑ t ∈ Finset.range (h - 1),
            (c t (x_fn t ω) (u_fn t ω) -
              c t (Optimization.dacTraj plant h Mstar w t)
                (Optimization.dacControl h Mstar w t))) +
          ∑ t ∈ Finset.Ico (h - 1) T,
            (c t (x_fn t ω) (u_fn t ω) -
              c t (Optimization.dacTraj plant h Mstar w t)
                (Optimization.dacControl h Mstar w t)) := funext fun ω ↦ by
      dsimp only [Cstar]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ hhT]
    rw [hpt_eq]
    exact integral_add hsum_warm_int hsum_tail_int
  have hwarm_int_le :
      ∫ ω, ∑ t ∈ Finset.range (h - 1),
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ∂P ≤
        2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) :=
    (integral_mono hsum_warm_int (integrable_const _) hwarm_int).trans_eq (by simp)
  have htail_int_le :
      ∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ∂P ≤
        (∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
            (f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
              f_s t (frobEquiv h du dx Mstar)) ∂P) +
          (2 * G * D_xu ^ 2 +
            η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
            3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ)) := by
    let Ctail : ℝ := 2 * G * D_xu ^ 2 +
      η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
      3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ)
    have hr := integral_mono hsum_tail_int (hsum_id_int.add (integrable_const Ctail)) htail_pt
    have hadd := integral_add hsum_id_int (integrable_const Ctail)
    simp only [integral_const, probReal_univ, one_smul] at hadd
    exact hr.trans_eq hadd
  rw [hreg_split]
  linarith

private lemma banditGpc_sInf_regret_of_forall {T dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    {E_on B_reg : ℝ}
    (h_all : ∀ Mstar ∈ dacComparatorSetScaled h dx du κ α R,
      E_on - ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) ≤
        B_reg) :
    E_on - sInf ((fun M ↦ ∑ t ∈ Finset.range T,
      c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
      dacComparatorSetScaled h dx du κ α R) ≤ B_reg := by
  have hXD0 : stateEnvelope κ α W 0 R ≤ D_xu :=
    (stateEnvelope_mono_delta (by linarith) hα_pos hδ).trans hXD
  obtain ⟨⟨M_wit, hM_wit⟩, _⟩ :=
    bddBelow_sum_dacTraj_cost (T := T) plant c w hA hα_pos hα_le hκ_one hB hw hR hXD0 hc_bound
  have h_le_inf : E_on - B_reg ≤ sInf ((fun M ↦ ∑ t ∈ Finset.range T,
      c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
      dacComparatorSetScaled h dx du κ α R) :=
    le_csInf ⟨_, ⟨M_wit, hM_wit, rfl⟩⟩ (by
      rintro _ ⟨Mstar, hMstar, rfl⟩
      exact sub_le_iff_le_add.mpr
        (by rw [add_comm]; exact sub_le_iff_le_add.mp (h_all Mstar hMstar)))
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact sub_le_iff_le_add.mp h_le_inf)

/-- **Master untuned convex Bandit GPC expected regret bound (`thm:34` part 1, unoptimized)**:
against the infimum cumulative cost over `dacComparatorSetScaled h dx du κ α R`. -/
theorem banditGpc_regret_convex_of_params {T dx du h : ℕ} [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ s x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x u - c s x v| ≤ G * D_xu * ‖u - v‖)
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 < η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    let Ghat : ℝ := banditGradBound du h W C D_xu δ
    let ε : ℝ := banditGpcBiasBound T du h W C G D_xu κ η δ
    let Rf : ℝ := frobRadius h du dx R κ
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
        ∂banditMeasure T h du) -
      sInf ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
        dacComparatorSetScaled h dx du κ α R) ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) + 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat) +
        (2 * G * D_xu ^ 2 +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
          3 * δ * (h : ℝ) * G * D_xu * κ ^ 3 * (T : ℝ)) +
        (2 * ε * Rf * (T : ℝ) + 2 * Rf ^ 2 / η + η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ)) :=
  let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
  banditGpc_sInf_regret_of_forall plant c w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD hc_bound
    fun _ hMstar ↦ banditGpc_regret_convex_against_Mstar hT hh hhT plant c hc_conv hc_cd w hA
      hα_pos hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound hcx hcu hexp hη M₀ _ hK.1 hK.2.1 hK.2.2
      rfl hM₀ hMstar

private lemma banditGpc_regret_smooth_against_Mstar {T dx du h : ℕ} [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G L D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c s z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 < η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hK_eq : K = frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (hM₀ : M₀ ∈ K)
    {Mstar : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hMstar : Mstar ∈ dacComparatorSetScaled h dx du κ α R) :
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω))
        ∂banditMeasure T h du) -
      ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) +
          2 * ((h - 1 : ℕ) : ℝ) * frobRadius h du dx R κ * banditGradBound du h W C D_xu δ) +
        (2 * G * D_xu ^ 2 +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ * (T : ℝ) +
          3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α) +
        (2 * banditGpcBiasBound T du h W C G D_xu κ η δ * frobRadius h du dx R κ * (T : ℝ) +
          2 * (frobRadius h du dx R κ) ^ 2 / η +
          η * ((h : ℝ) + 1 / 2) * (banditGradBound du h W C D_xu δ) ^ 2 * (T : ℝ)) := by
  subst hK_eq
  have hK : (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R).Nonempty ∧
      IsClosed (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) ∧
      Convex ℝ (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) := ⟨hKne, hKc, hKconv⟩
  let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
  let Ghat : ℝ := banditGradBound du h W C D_xu δ
  let ε : ℝ := banditGpcBiasBound T du h W C G D_xu κ η δ
  let Rf : ℝ := frobRadius h du dx R κ
  let P := banditMeasure T h du
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hXD0 : stateEnvelope κ α W 0 R ≤ D_xu :=
    (stateEnvelope_mono_delta hκ hα_pos hδ.le).trans hXD
  have hL_nn : 0 ≤ L := by
    let e : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
      (0, EuclideanSpace.single ⟨0, NeZero.pos du⟩ (1 : ℝ))
    have he1 : ‖e.1 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).1‖ ^ 2 +
        ‖e.2 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).2‖ ^ 2 = 1 := by
      simp [e]
    have he2 : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 = 1 := by simp [e]
    have htest := hc_lip 0 e 0 e
    rw [he1, he2, Real.sqrt_one, mul_one, mul_one] at htest
    exact (abs_nonneg _).trans htest
  have hc_cont : ∀ s, Continuous
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2) :=
    fun s ↦ (hc_diff s).continuous
  have hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2) :=
    fun s ↦ contDiff_one_of_l2_grad_lipschitz (hc_diff s) (hc_lip s)
  let M_fn := banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let g_fn := banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let x_fn := banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let u_fn := banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  have hGhat_nn : 0 ≤ Ghat := by dsimp only [Ghat]; rw [banditGradBound_def]; positivity
  have hε_nn : 0 ≤ ε := by dsimp only [ε, banditGpcBiasBound_def, banditGradBound_def]; positivity
  have hRf_nn : 0 ≤ Rf := by dsimp only [Rf]; rw [frobRadius_def]; positivity
  have hM_mem : ∀ s ω, M_fn s ω ∈ dacComparatorSetScaled h dx du κ α R := fun s ω ↦ by
    rcases Optimization.delayedOGDTraj_mem K hK.1 hK.2.1 hK.2.2 M₀ hM₀ η h
      (fun r ↦ g_fn r ω) s with ⟨M', hM', hEq⟩
    exact (by
      dsimp only [M_fn]
      rw [banditGpcPolicy_def, ← hEq, (frobEquiv h du dx).symm_apply_apply] :
      M_fn s ω = M') ▸ hM'
  have hw_c : ∀ t ∈ Finset.range (h - 1), ∀ ω : BanditSampleSpace T du,
      c t (x_fn t ω) (u_fn t ω) ≤ C * D_xu ^ 2 := fun t _ ω ↦ by
    obtain ⟨hu_b, hx_b, hUX⟩ := norm_ldsTraj_scaled_le (plant := plant) hA hα_pos hα_le hκ_one hB
      hw (fun s ↦ norm_banditNoise_le_one T du s ω) hδ.le hR (fun s ↦ hM_mem s ω)
      (u := fun s ↦ u_fn s ω) (fun s ↦ banditGpcControl_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ω)
    dsimp only [x_fn]; rw [banditGpcState_def]
    exact (le_abs_self _).trans (hc_bound t _ _ ((hx_b t).trans hXD)
      ((hu_b t).trans (hUX.trans hXD)))
  have hw_star : ∀ t ∈ Finset.range (h - 1),
      -(C * D_xu ^ 2) ≤
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) := by
    intro t _
    obtain ⟨hu_b, hx_b, hUX⟩ := norm_ldsTraj_scaled_le (plant := plant) hA hα_pos hα_le hκ_one hB
      hw (n := 0) (fun _ ↦ by simp) le_rfl hR (M := fun _ ↦ Mstar) (fun _ ↦ hMstar)
      (u := fun s ↦ Optimization.dacControl h Mstar w s) (fun _ ↦ by simp)
    rw [Optimization.dacTraj_def]
    exact neg_le_of_abs_le (hc_bound t _ _ ((hx_b t).trans hXD0)
      ((hu_b t).trans (hUX.trans hXD0)))
  have hwarm_int : ∀ ω : BanditSampleSpace T du,
      ∑ t ∈ Finset.range (h - 1),
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ≤
        2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) := fun ω ↦ by
    calc _ ≤ ∑ _ ∈ Finset.range (h - 1), (2 * (C * D_xu ^ 2)) :=
          Finset.sum_le_sum fun t ht ↦ by linarith [hw_c t ht ω, hw_star t ht]
      _ = 2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hs_id_int : ∀ t : ℕ, Integrable
      (fun ω ↦ smoothedIdealCost plant h c w δ t (M_fn t ω)) P := fun t ↦ by
    have hM_meas : Measurable (fun ω : BanditSampleSpace T du ↦ frobEquiv h du dx (M_fn t ω)) :=
      (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2 M₀ η δ
        t).1.mono (banditFiltration_le T h du t) le_rfl
    have hs_cont : Continuous (fun v : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) ↦
        smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm v)) :=
      continuous_iff_continuousAt.mpr fun v ↦
        (hasGradientAt_smoothedIdealCost plant hh c w hδ t
          (hc_cd t) v).differentiableAt.continuousAt
    have hs_meas : Measurable (fun ω ↦ smoothedIdealCost plant h c w δ t (M_fn t ω)) := by
      rw [show (fun ω ↦ smoothedIdealCost plant h c w δ t (M_fn t ω)) =
          fun ω ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm
            (frobEquiv h du dx (M_fn t ω))) from
        funext fun ω ↦ by simp [(frobEquiv h du dx).symm_apply_apply]]
      exact hs_cont.measurable.comp hM_meas
    refine Integrable.of_bound hs_meas.aestronglyMeasurable
      (C * D_xu ^ 2 + L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_smoothedIdealCost_sub_windowCostEval_le_of_smooth plant h c w δ t hA hα_pos
      hα_le hκ_one hB (hc_diff t) (hc_lip t) (M_fn t ω)
    have hXD_zero : κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) / α ≤ D_xu :=
      (le_max_left _ 1).trans ((stateEnvelope_def κ α W 0 R).symm ▸ hXD0)
    have hu_box : ∀ k : Fin h, ‖dacWindow h w t (M_fn t ω) k‖ ≤ controlEnvelope κ α W 0 R :=
      fun k ↦ by
        rw [controlEnvelope_def, add_zero, dacWindow_apply]
        exact norm_dacControl_scaled_le (hM_mem t ω) hw hR hκ hα_pos hα_le hW _
    have hU_nn : 0 ≤ controlEnvelope κ α W 0 R := by
      rw [controlEnvelope_def, add_zero]; positivity
    have hU_le_D : controlEnvelope κ α W 0 R ≤ D_xu := by
      have hκ_sq : 1 ≤ κ ^ 2 := by nlinarith
      have hκU : controlEnvelope κ α W 0 R ≤ κ * controlEnvelope κ α W 0 R := by nlinarith
      calc controlEnvelope κ α W 0 R
          = 1 * (1 * controlEnvelope κ α W 0 R + 0) / 1 := by ring
        _ ≤ κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) / α := by gcongr
        _ ≤ D_xu := hXD_zero
    have hw_eval_bdd : |windowCostEval plant h c w t (dacWindow h w t (M_fn t ω))| ≤
        C * D_xu ^ 2 := by
      rw [windowCostEval_apply plant hh]
      have hx_le : ‖∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
          (Optimization.matMulVecEuc plant.B
            (dacWindow h w t (M_fn t ω) ⟨h - 2 - j.1, by omega⟩) +
            w ((t : ℤ) - 1 - j.1))‖ ≤ D_xu := by
        have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
        calc _ ≤ ∑ j : Fin (h - 1), ‖Optimization.matMulVecEuc (plant.A ^ j.1)
                (Optimization.matMulVecEuc plant.B
                  (dacWindow h w t (M_fn t ω) ⟨h - 2 - j.1, by omega⟩) +
                  w ((t : ℤ) - 1 - j.1))‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin (h - 1), (κ ^ 2 * (1 - α) ^ j.1) *
                (κ * controlEnvelope κ α W 0 R + W) := Finset.sum_le_sum fun j _ ↦ by
              refine (Optimization.norm_matMulVecEuc_le _ _).trans (mul_le_mul
                (hA.norm_pow_le hκ hsub_nn j.1) ?_ (norm_nonneg _) (by positivity))
              calc _ ≤ ‖Optimization.matMulVecEuc plant.B _‖ + ‖w _‖ := norm_add_le _ _
                _ ≤ ‖plant.B‖ * ‖dacWindow h w t (M_fn t ω) _‖ + W :=
                    add_le_add (Optimization.norm_matMulVecEuc_le _ _) (hw _)
                _ ≤ κ * controlEnvelope κ α W 0 R + W :=
                    add_le_add (mul_le_mul hB (hu_box _) (norm_nonneg _) hκ) le_rfl
          _ = κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) *
                ∑ k ∈ Finset.range (h - 1), (1 - α) ^ k := by
              rw [Fin.sum_univ_eq_sum_range (fun k ↦ (κ ^ 2 * (1 - α) ^ k) *
                (κ * controlEnvelope κ α W 0 R + W)) (h - 1), Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) * (1 / α) :=
              mul_le_mul_of_nonneg_left (Optimization.sum_one_sub_pow_le (h - 1) hα_pos hα_le)
                (mul_nonneg (sq_nonneg κ) (add_nonneg (mul_nonneg hκ hU_nn) hW))
          _ = κ ^ 2 * (κ * controlEnvelope κ α W 0 R + W) / α := by ring
          _ ≤ D_xu := hXD_zero
      exact hc_bound t _ _ hx_le ((hu_box ⟨h - 1, by omega⟩).trans hU_le_D)
    have htr : |smoothedIdealCost plant h c w δ t (M_fn t ω)| ≤
        |smoothedIdealCost plant h c w δ t (M_fn t ω) -
            windowCostEval plant h c w t (dacWindow h w t (M_fn t ω))| +
          |windowCostEval plant h c w t (dacWindow h w t (M_fn t ω))| := by
      have h0 := abs_sub_le (smoothedIdealCost plant h c w δ t (M_fn t ω))
        (windowCostEval plant h c w t (dacWindow h w t (M_fn t ω))) 0
      rwa [sub_zero, sub_zero] at h0
    exact htr.trans ((add_le_add h1 hw_eval_bdd).trans_eq (add_comm _ _))
  have hg_int : ∀ t : ℕ, Integrable (g_fn t) P := fun t ↦ by
    have hg_meas : Measurable (g_fn t) :=
      (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2 M₀ η δ
        t).2.mono (banditFiltration_le T h du (t + h)) le_rfl
    exact Integrable.of_bound hg_meas.aestronglyMeasurable Ghat (Eventually.of_forall fun ω ↦
      norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR hC hXD
        hc_bound M₀ hM₀ t ω)
  have hg_bdd : ∀ t ω, ‖g_fn t ω‖ ≤ Ghat := fun t ω ↦
    norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR hC hXD
      hc_bound M₀ hM₀ t ω
  have hK_bdd : ∀ v ∈ K, ‖v‖ ≤ Rf := by
    rintro v ⟨M, hM, rfl⟩
    exact norm_frobEquiv_le_of_mem_dacComparatorSetScaled hR hκ hα_pos hα_le hM
  let f_s : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) → ℝ :=
    fun t v ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm v)
  let gradf_s : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) →
      EuclideanSpace ℝ (Fin h × Fin du × Fin dx) :=
    fun t v ↦ smoothedIdealCostGrad plant h c w δ t ((frobEquiv h du dx).symm v)
  have hogd := integral_sum_Ico_sub_delayedOGDTraj_le P (banditFiltration T h du)
    (banditFiltration_le T h du) K hK.1 hK.2.1 hK.2.2 f_s gradf_s hhT
    (fun t _ ↦ convexOn_smoothedIdealCost plant h c w δ t (hc_conv t))
    (fun t _ v ↦ hasGradientAt_smoothedIdealCost plant hh c w hδ t (hc_cd t) v)
    M₀ hM₀ η hη h g_fn hg_int hg_bdd hK_bdd (frobEquiv h du dx Mstar) ⟨Mstar, hMstar, rfl⟩
    hε_nn
    (fun t ht ↦ by
      have ht_mem := Finset.mem_Ico.mp ht
      have hb := condExp_banditGpcGrad_sub_smoothedIdealCostGrad_ae_le hh ht_mem.1 ht_mem.2
        plant c hc_conv w hA hα_pos hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound hcx hexp hη.le
        M₀ hM₀
      filter_upwards [hb] with ω hω
      simpa only [f_s, gradf_s, M_fn, g_fn, banditGpcPolicy_def,
        (frobEquiv h du dx).symm_apply_apply, ε, banditGpcBiasBound_def] using hω)
    (fun t _ ↦ (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2
      M₀ η δ t).1.stronglyMeasurable)
  have hsum_on_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, c t (x_fn t ω) (u_fn t ω)) P :=
    integrable_sum_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
      hc_bound M₀ hM₀
  have hsum_warm_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range (h - 1),
      (c t (x_fn t ω) (u_fn t ω) -
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t))) P :=
    integrable_finset_sum_fun'' (Finset.range (h - 1)) fun t _ ↦
      (integrable_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
        hc_bound M₀ hM₀ t).sub (integrable_const _)
  have hsum_tail_int : Integrable (fun ω ↦ ∑ t ∈ Finset.Ico (h - 1) T,
      (c t (x_fn t ω) (u_fn t ω) -
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t))) P :=
    integrable_finset_sum_fun'' (Finset.Ico (h - 1) T) fun t _ ↦
      (integrable_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
        hc_bound M₀ hM₀ t).sub (integrable_const _)
  have hreg_split :
      (∫ ω, (∑ t ∈ Finset.range T, c t (x_fn t ω) (u_fn t ω)) ∂P) -
        ∑ t ∈ Finset.range T,
          c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) =
      (∫ ω, ∑ t ∈ Finset.range (h - 1),
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t)
              (Optimization.dacControl h Mstar w t)) ∂P) +
        ∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t)
              (Optimization.dacControl h Mstar w t)) ∂P := by
    let Cstar : ℝ := ∑ t ∈ Finset.range T,
      c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)
    have hconst : Cstar = ∫ _ : BanditSampleSpace T du, Cstar ∂P := by simp
    rw [show ∑ t ∈ Finset.range T, c t (Optimization.dacTraj plant h Mstar w t)
        (Optimization.dacControl h Mstar w t) = Cstar from rfl]
    conv_lhs => rhs; rw [hconst]
    rw [← integral_sub hsum_on_int (integrable_const Cstar)]
    have hpt_eq : (fun ω ↦ (∑ t ∈ Finset.range T, c t (x_fn t ω) (u_fn t ω)) - Cstar) =
        fun ω ↦ (∑ t ∈ Finset.range (h - 1),
            (c t (x_fn t ω) (u_fn t ω) -
              c t (Optimization.dacTraj plant h Mstar w t)
                (Optimization.dacControl h Mstar w t))) +
          ∑ t ∈ Finset.Ico (h - 1) T,
            (c t (x_fn t ω) (u_fn t ω) -
              c t (Optimization.dacTraj plant h Mstar w t)
                (Optimization.dacControl h Mstar w t)) := funext fun ω ↦ by
      dsimp only [Cstar]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ hhT]
    rw [hpt_eq]
    exact integral_add hsum_warm_int hsum_tail_int
  have hwarm_int_le :
      ∫ ω, ∑ t ∈ Finset.range (h - 1),
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ∂P ≤
        2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) :=
    (integral_mono hsum_warm_int (integrable_const _) hwarm_int).trans_eq (by simp)
  have htail_track1_int : ∀ t ∈ Finset.Ico (h - 1) T,
      ∫ ω, (c t (x_fn t ω) (u_fn t ω) -
          smoothedIdealCost plant h c w δ t (M_fn t ω)) ∂P ≤
        G * D_xu ^ 2 / (T : ℝ) +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat +
          2 * (L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α) := fun t ht ↦ by
    have ht_mem := Finset.mem_Ico.mp ht
    exact integral_banditGpc_cost_sub_smoothedIdealCost_le_of_smooth hh ht_mem.1 ht_mem.2
      plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound (fun s ↦ hcx s)
      (hc_diff t) (hc_lip t) hexp hη.le M₀ hM₀
  have htail_track2 : ∀ t ∈ Finset.Ico (h - 1) T,
      smoothedIdealCost plant h c w δ t Mstar -
        c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) ≤
        G * D_xu ^ 2 / (T : ℝ) + L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α := fun t ht ↦ by
    have htr2 := abs_dacTraj_cost_sub_smoothedIdealCost_le_of_smooth plant hh c w δ hA hα_pos
      hα_le hκ_one hB hw hR hG hMstar hXD0 (Finset.mem_Ico.mp ht).1 (hcx t) (hc_diff t)
      (hc_lip t) hT_pos hexp
    rw [abs_sub_comm] at htr2
    exact (le_abs_self _).trans htr2
  have htail_eq :
      ∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t)
              (Optimization.dacControl h Mstar w t)) ∂P =
        (∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
            (f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
              f_s t (frobEquiv h du dx Mstar)) ∂P) +
          ∑ t ∈ Finset.Ico (h - 1) T,
            ((∫ ω, (c t (x_fn t ω) (u_fn t ω) -
                smoothedIdealCost plant h c w δ t (M_fn t ω)) ∂P) +
              (smoothedIdealCost plant h c w δ t Mstar -
                c t (Optimization.dacTraj plant h Mstar w t)
                  (Optimization.dacControl h Mstar w t))) := by
    have hsum1 : ∑ t ∈ Finset.Ico (h - 1) T,
        ∫ ω, (c t (x_fn t ω) (u_fn t ω) -
          c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ∂P =
        ∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t)
              (Optimization.dacControl h Mstar w t)) ∂P :=
      (integral_finset_sum_fun'' (Finset.Ico (h - 1) T) fun t _ ↦
        (integrable_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
          hc_bound M₀ hM₀ t).sub (integrable_const _)).symm
    have hsum2 : ∑ t ∈ Finset.Ico (h - 1) T,
        ∫ ω, (f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
          f_s t (frobEquiv h du dx Mstar)) ∂P =
        ∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
          (f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
            f_s t (frobEquiv h du dx Mstar)) ∂P :=
      (integral_finset_sum_fun'' (Finset.Ico (h - 1) T) fun t _ ↦
        (hs_id_int t).sub (integrable_const _)).symm
    rw [← hsum1, ← hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc_int := integrable_banditGpc_cost (T := T) (η := η) plant c hc_cont w hA hα_pos hα_le
      hκ_one hB hw hδ.le hR hXD hc_bound M₀ hM₀ t
    have hid_int := hs_id_int t
    have hf_eq1 : ∀ ω, f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) =
        smoothedIdealCost plant h c w δ t (M_fn t ω) := fun _ ↦ rfl
    have hf_eq2 : f_s t (frobEquiv h du dx Mstar) = smoothedIdealCost plant h c w δ t Mstar := by
      dsimp only [f_s]; rw [(frobEquiv h du dx).symm_apply_apply]
    have hsplit_int :
        ∫ ω, (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t)) ∂P =
          (∫ ω, (smoothedIdealCost plant h c w δ t (M_fn t ω) -
              smoothedIdealCost plant h c w δ t Mstar) ∂P) +
            (∫ ω, (c t (x_fn t ω) (u_fn t ω) -
                smoothedIdealCost plant h c w δ t (M_fn t ω)) ∂P +
              (smoothedIdealCost plant h c w δ t Mstar -
                c t (Optimization.dacTraj plant h Mstar w t)
                  (Optimization.dacControl h Mstar w t))) := by
      rw [integral_sub hc_int (integrable_const _),
        integral_sub hid_int (integrable_const _),
        integral_sub hc_int hid_int,
        integral_const, integral_const, probReal_univ, one_smul]
      ring
    simp_rw [hf_eq1, hf_eq2]; exact hsplit_int
  let Δ := 2 * G * D_xu ^ 2 / (T : ℝ) +
    η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat +
    3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α
  have hΔ_nn : 0 ≤ Δ := by positivity
  have htail_rem_le :
      ∑ t ∈ Finset.Ico (h - 1) T,
          ((∫ ω, (c t (x_fn t ω) (u_fn t ω) -
              smoothedIdealCost plant h c w δ t (M_fn t ω)) ∂P) +
            (smoothedIdealCost plant h c w δ t Mstar -
              c t (Optimization.dacTraj plant h Mstar w t)
                (Optimization.dacControl h Mstar w t))) ≤
        2 * G * D_xu ^ 2 +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
          3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α := by
    calc _ ≤ ∑ _t ∈ Finset.Ico (h - 1) T, Δ := Finset.sum_le_sum fun t ht ↦ by
            have h1 := htail_track1_int t ht
            have h2 := htail_track2 t ht
            have h3l : 2 * (L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α) +
                L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α =
                3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α := by ring
            have h2g : G * D_xu ^ 2 / (T : ℝ) + G * D_xu ^ 2 / (T : ℝ) =
                2 * G * D_xu ^ 2 / (T : ℝ) := by ring
            dsimp only [Δ]; linarith [add_le_add h1 h2]
      _ = ((T - (h - 1) : ℕ) : ℝ) * Δ := by simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (T : ℝ) * Δ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.sub_le T (h - 1)) hΔ_nn
      _ = 2 * G * D_xu ^ 2 +
            η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
            3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α := by
          have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
          dsimp only [Δ]; field_simp
  have h_sum := add_le_add hwarm_int_le (add_le_add hogd htail_rem_le)
  have h_eq :
      (∫ ω, ∑ t ∈ Finset.range T,
          c t (x_fn t ω) (u_fn t ω) ∂P) -
        ∑ t ∈ Finset.range T,
          c t (Optimization.dacTraj plant h Mstar w t) (Optimization.dacControl h Mstar w t) =
      (∫ ω, ∑ t ∈ Finset.range (h - 1),
          (c t (x_fn t ω) (u_fn t ω) -
            c t (Optimization.dacTraj plant h Mstar w t)
              (Optimization.dacControl h Mstar w t)) ∂P) +
        ((∫ ω, ∑ t ∈ Finset.Ico (h - 1) T,
            (f_s t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g_fn s ω) t) -
              f_s t (frobEquiv h du dx Mstar)) ∂P) +
          ∑ t ∈ Finset.Ico (h - 1) T,
            ((∫ ω, (c t (x_fn t ω) (u_fn t ω) -
                smoothedIdealCost plant h c w δ t (M_fn t ω)) ∂P) +
              (smoothedIdealCost plant h c w δ t Mstar -
                c t (Optimization.dacTraj plant h Mstar w t)
                  (Optimization.dacControl h Mstar w t)))) := by
    rw [hreg_split, htail_eq]
  rw [h_eq]
  refine h_sum.trans_eq (by
    dsimp only [f_s, gradf_s, M_fn, g_fn, x_fn, u_fn, P, K, Ghat, ε, Rf]; ring)

/-- **Master untuned `L`-smooth Bandit GPC expected regret bound (`thm:34` part 2, unoptimized)**:
against the infimum cumulative cost over `dacComparatorSetScaled h dx du κ α R`. -/
theorem banditGpc_regret_smooth_of_params {T dx du h : ℕ} [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G L D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c s z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 < η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    let Ghat : ℝ := banditGradBound du h W C D_xu δ
    let ε : ℝ := banditGpcBiasBound T du h W C G D_xu κ η δ
    let Rf : ℝ := frobRadius h du dx R κ
    (∫ ω, (∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
        ∂banditMeasure T h du) -
      sInf ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
        dacComparatorSetScaled h dx du κ α R) ≤
      (2 * ((h - 1 : ℕ) : ℝ) * (C * D_xu ^ 2) + 2 * ((h - 1 : ℕ) : ℝ) * Rf * Ghat) +
        (2 * G * D_xu ^ 2 +
          η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat * (T : ℝ) +
          3 * L * κ ^ 6 * (h : ℝ) * δ ^ 2 * (T : ℝ) / α) +
        (2 * ε * Rf * (T : ℝ) + 2 * Rf ^ 2 / η + η * ((h : ℝ) + 1 / 2) * Ghat ^ 2 * (T : ℝ)) :=
  let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le hR
  banditGpc_sInf_regret_of_forall plant c w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD hc_bound
    fun _ hMstar ↦ banditGpc_regret_smooth_against_Mstar hT hh hhT plant c hc_conv w hA hα_pos
      hα_le hκ_one hB hw hδ hR hC hG hXD hc_bound hcx hc_diff hc_lip hexp hη M₀ _
      hK.1 hK.2.1 hK.2.2 rfl hM₀ hMstar

end UntunedMasterRegret

end Papers.arxiv_2305_17552
