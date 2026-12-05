module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01781.SteepestDescentSelector

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Superdifferential Steepest Descent Direction (`arXiv:2305.01781v1`, Section 7)

The steepest descent direction $G(x, z) = -\overline w / \|\overline w\|_{L^2}$, inner-product
minimization over $\overline\partial I(x, z)$, and strict
descent `exists_pos_lt_totalGeneral_steepestDescent` (`\label{5.2}`, `template.tex:701–716`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

private lemma norm_mkPhasePair_le {n : ℕ} (x z : PhaseVec n) : ‖mkPhasePair x z‖ ≤ ‖x‖ + ‖z‖ := by
  have h := norm_sq_phasePair (mkPhasePair x z)
  rw [phaseFst_mkPhasePair, phaseSnd_mkPhasePair] at h
  nlinarith [norm_nonneg (mkPhasePair x z), norm_nonneg x, norm_nonneg z,
    mul_nonneg (norm_nonneg x) (norm_nonneg z)]

private lemma norm_phaseFst_le {n : ℕ} (p : PhasePair n) : ‖phaseFst p‖ ≤ ‖p‖ := by
  have h := norm_sq_phasePair p
  nlinarith [norm_nonneg p, norm_nonneg (phaseFst p), sq_nonneg ‖phaseSnd p‖]

private lemma norm_phaseSnd_le {n : ℕ} (p : PhasePair n) : ‖phaseSnd p‖ ≤ ‖p‖ := by
  have h := norm_sq_phasePair p
  nlinarith [norm_nonneg p, norm_nonneg (phaseSnd p), sq_nonneg ‖phaseFst p‖]

private lemma bdd_closedBall {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [SeminormedAddCommGroup F] {g : E → F} (hg : Continuous g) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall (0 : E) R, ‖g y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp
    ((isCompact_closedBall (0 : E) R).image hg).isBounded
  exact ⟨max C 0, le_max_right _ _, fun y hy ↦
    (mem_closedBall_zero_iff.mp (hC ⟨y, hy, rfl⟩)).trans (le_max_left _ _)⟩

private lemma c1_lip_closedBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ 1 g) (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y₁ ∈ closedBall (0 : E) R,
      ∀ y₂ ∈ closedBall (0 : E) R, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  obtain ⟨C, hC₀, hC⟩ := bdd_closedBall (hg.continuous_fderiv one_ne_zero) R
  exact ⟨C, hC₀, fun _ h₁ _ h₂ ↦ Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hg.differentiable one_ne_zero y) hC (convex_closedBall 0 R) h₂ h₁⟩

private lemma ii_of_meas_bdd {E : Type*} [NormedAddCommGroup E]
    {T M : ℝ} {f : ℝ → E}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hM : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable f volume a b := by
  have hint : IntegrableOn f (Icc 0 T) volume :=
    (memLp_top_of_bound hf_m M (ae_restrict_of_forall_mem measurableSet_Icc hM)).integrable le_top
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hint.mono_set (Icc_subset_Icc ha.1 hb.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hint.mono_set (Icc_subset_Icc hb.1 ha.2))).symm

private lemma ii_inner_memLp {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → PhasePair n}
    (hu : MemLp u 2 (volume.restrict (Icc 0 T))) (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun t ↦ ⟪u t, v t⟫) volume 0 T := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)
  have hae : (fun t ↦ ⟪(hu.toLp u) t, (hv.toLp v) t⟫) =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ ⟪u t, v t⟫ := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with t h1 h2; rw [h1, h2]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (IntegrableOn.mono_set (hint.congr hae) Ioc_subset_Icc_self)

private lemma ii_inner_bdd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T M₁ M₂ : ℝ} (hT : 0 ≤ T)
    (hM₁ : 0 ≤ M₁) {f g : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hbf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M₁) (hbg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ M₂) :
    IntervalIntegrable (fun t ↦ ⟪f t, g t⟫) volume 0 T :=
  ii_of_meas_bdd (hf.inner hg) (fun t ht ↦ (norm_inner_le_norm (f t) (g t)).trans
    (mul_le_mul (hbf t ht) (hbg t ht) (norm_nonneg _) hM₁)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩

private lemma norm_prim_zero_le {n : ℕ} {T M : ℝ} (hM₀ : 0 ≤ M) {g : ℝ → PhaseVec n}
    (hM : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ T * M := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M)
    fun τ hτ ↦ by rw [uIoc_of_le ht.1] at hτ; exact hM τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
  rw [sub_zero, abs_of_nonneg ht.1] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left ht.2 hM₀).trans_eq (mul_comm M T))


private lemma measurable_of_isPiecewiseContinuousOn_loc {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) :
    ∃ g : ℝ → E, Measurable g ∧ ∀ t ∈ Icc a b, g t = f t := by
  classical
  rcases hf.exists_finset_continuousOn with ⟨S, hfc⟩
  let D : Set ℝ := Icc a b \ (S : Set ℝ)
  have hD : MeasurableSet D := measurableSet_Icc.diff S.measurableSet
  let g₀ : ℝ → E := D.piecewise f 0
  have hg₀ : Measurable g₀ := measurable_of_isOpen fun U hU ↦ by
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp (hU.preimage hfc.domRestrict)
    have hDE : D ∩ f ⁻¹' U = D ∩ V := by
      ext t; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      · exact show (⟨t, h1⟩ : D) ∈ Subtype.val ⁻¹' V from hVeq ▸ h2
      · exact show (⟨t, h1⟩ : D) ∈ (Subtype.val ⁻¹' (f ⁻¹' U) : Set D) from hVeq.symm ▸ h2
    have hsub : g₀ ⁻¹' U = (D ∩ f ⁻¹' U) ∪ (if (0 : E) ∈ U then Dᶜ else ∅) := by
      ext t; by_cases ht : t ∈ D <;> by_cases h0 : (0 : E) ∈ U <;> simp [g₀, ht, h0]
    rw [hsub, hDE]; refine (hD.inter hVopen.measurableSet).union ?_
    by_cases h0 : (0 : E) ∈ U <;> simp [h0, hD.compl]
  refine ⟨fun t ↦ if t ∈ S then f t else g₀ t, fun U hU ↦ ?_, fun t ht ↦ ?_⟩
  · have hpre : (fun t ↦ if t ∈ S then f t else g₀ t) ⁻¹' U =
        ((S : Set ℝ) ∩ f ⁻¹' U) ∪ (((S : Set ℝ))ᶜ ∩ g₀ ⁻¹' U) := by
      ext t; by_cases ht : t ∈ S <;> simp [ht]
    rw [hpre]; exact (S.finite_toSet.subset inter_subset_left).measurableSet.union
      (S.measurableSet.compl.inter (hg₀ hU))
  · by_cases htS : t ∈ S <;> simp [htS, g₀, D, ht]

private lemma contOn_prim_zero_loc {n : ℕ} {T : ℝ} {f : ℝ → PhaseVec n}
    (hf : IsPiecewiseContinuousOn f 0 T) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hTlt | hT; · simp [Icc_eq_empty (not_le.mpr hTlt)]
  obtain ⟨M, hM₀, hM⟩ := hf.exists_norm_le
  have hii : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable f volume a b :=
    fun ha hb ↦ ii_of_meas_bdd hf.aestronglyMeasurable hM ha hb
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M) fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
  rw [Real.coe_toNNReal M hM₀, dist_eq_norm, Real.dist_eq]
  have hdiff : (∫ τ in (0 : ℝ)..t₁, f τ) - (∫ τ in (0 : ℝ)..t₂, f τ) =
      -(∫ τ in t₁..t₂, f τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii ⟨le_rfl, hT⟩ ht₁) (hii ht₁ ht₂)]
    abel
  rw [hdiff, norm_neg, abs_sub_comm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hM τ ?_
  rcases le_total t₁ t₂ with hle | hge
  · rw [uIoc_of_le hle] at hτ; exact ⟨ht₁.1.trans hτ.1.le, hτ.2.trans ht₂.2⟩
  · rw [uIoc_of_ge hge] at hτ; exact ⟨ht₂.1.trans hτ.1.le, hτ.2.trans ht₁.2⟩

private lemma continuousOn_totalSmoothGradCurve {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    ContinuousOn (totalSmoothGradCurve T x₀ J xT s x z) (Icc 0 T) := by
  have homega : ContinuousOn (omegaGradCurve s x) (Icc 0 T) := by
    rw [omegaGradCurve_def]; exact (WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
      ((continuousOn_finsetSum Finset.univ fun i _ ↦ ((hs i).continuous.comp_continuousOn hx).smul
        ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.comp_continuousOn
          (((hs i).continuous_fderiv one_ne_zero).comp_continuousOn hx))).prodMk continuousOn_const)
  have hr_cont : ContinuousOn (fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ) (Icc 0 T) :=
    (hx.sub continuousOn_const).sub (contOn_prim_zero_loc hz)
  have hr_pc := isPiecewiseContinuousOn_of_continuousOn hr_cont
  have hu_right : ContinuousOn
      (fun t ↦ -(∫ τ in t..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ))) (Icc 0 T) := by
    refine ((contOn_prim_zero_loc hr_pc).sub
      (continuousOn_const (c := ∫ τ in (0 : ℝ)..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ)))).congr
      fun t ht ↦ ?_
    have hint := hr_pc.intervalIntegrable hT
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht)))
      (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hT ▸ ht)))
    dsimp only [Pi.sub_apply]; rw [← hsplit, sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [totalSmoothGradCurve_def, chiGradCurve_def, upsilonGradCurve_def]
  exact (continuousOn_const.add homega).add
    ((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn (hr_cont.prodMk hu_right))

private lemma continuous_ellGeneral_loc {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (i : Fin n) (ψ : ℝ) :
    Continuous fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p) := by
  have hfst : Continuous fun y : PhasePair n ↦ phaseFst y :=
    (ContinuousLinearMap.fst ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  have hsnd : Continuous fun y : PhasePair n ↦ phaseSnd y :=
    (ContinuousLinearMap.snd ℝ _ _).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous
  rw [show (fun y : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst y) (phaseSnd y)) =
      fun y ↦ phaseSnd y i * ψ - ψ * ⟪matrixRowVec A i, phaseFst y⟫ -
        ∑ j : Fin r, aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst y) * ψ by
    ext y; simp only [ellGeneral_def, generalSupportCoord_def, inner_matrixRowVec]; ring]
  exact ((((EuclideanSpace.proj i).continuous.comp hsnd).mul continuous_const).sub
    (continuous_const.mul (continuous_const.inner hfst))).sub
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun q _ ↦
        ((hf i j q).continuous.comp hfst).mul continuous_const))

private lemma continuous_hGeneralCoord_loc {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (i : Fin n) :
    Continuous fun p : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) := by
  rw [show (fun p : PhasePair n ↦ hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p)) =
      fun p ↦ max 0 (max (ellGeneral A k aBar f i 1 (phaseFst p) (phaseSnd p))
        (ellGeneral A k aBar f i (-1) (phaseFst p) (phaseSnd p))) by
    ext p; simp [hGeneralCoord_def]]
  exact continuous_const.max ((continuous_ellGeneral_loc A k aBar hf i 1).max
    (continuous_ellGeneral_loc A k aBar hf i (-1)))


private lemma max_norm_selectorL2_of_pointwise {n : ℕ} {T : ℝ} {P : ℝ → Set (PhasePair n)}
    {S : Set (IntervalL2 n T)}
    (hS : S = {w : IntervalL2 n T | ∀ᵐ t ∂volume.restrict (Icc 0 T), w t ∈ P t})
    {w : ℝ → PhasePair n} (hw_m : Measurable w) {M : ℝ} (hM : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ M)
    (hw_mem : ∀ t ∈ Icc 0 T, w t ∈ P t)
    (hw_max : ∀ t ∈ Icc 0 T, IsMaxOn (fun u : PhasePair n ↦ ‖u‖ ^ 2) (P t) (w t)) :
    ∃ hw_lp : MemLp w 2 (volume.restrict (Icc 0 T)),
      hw_lp.toLp w ∈ S ∧ IsMaxOn (fun u : IntervalL2 n T ↦ ‖u‖ ^ 2) S (hw_lp.toLp w) := by
  have hw_lp : MemLp w 2 (volume.restrict (Icc 0 T)) :=
    (memLp_top_of_bound hw_m.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Icc hM)).mono_exponent le_top
  refine ⟨hw_lp, ?_, fun u hu ↦ ?_⟩
  · rw [hS]; filter_upwards [hw_lp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t hwt ht
    rw [hwt]; exact hw_mem t ht
  · have hsq : ∀ v : IntervalL2 n T, ‖v‖ ^ 2 = ∫ t, ‖v t‖ ^ 2 ∂(volume.restrict (Icc 0 T)) :=
      fun v ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
    have hint : ∀ v : IntervalL2 n T, Integrable (fun t ↦ ‖v t‖ ^ 2) (volume.restrict (Icc 0 T)) :=
      fun v ↦ by simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
    change ‖u‖ ^ 2 ≤ ‖hw_lp.toLp w‖ ^ 2; rw [hsq u, hsq (hw_lp.toLp w)]
    refine integral_mono_ae (hint u) (hint (hw_lp.toLp w)) ?_; rw [hS] at hu
    filter_upwards [hu, hw_lp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t hut hwt ht
    rw [hwt]; exact hw_max t ht hut

/-- Section 7: superdifferential steepest descent direction
$G(x, z) = -\overline{w} / \|\overline{w}\|_{L^2}$ in `IntervalL2 n T`. -/
noncomputable def steepestDescentDirL2 {n : ℕ} {T : ℝ} (wBar : IntervalL2 n T) : IntervalL2 n T :=
  -(‖wBar‖⁻¹) • wBar

theorem steepestDescentDirL2_def {n : ℕ} {T : ℝ} (wBar : IntervalL2 n T) :
    steepestDescentDirL2 wBar = -(‖wBar‖⁻¹) • wBar := by rfl

@[simp]
theorem inner_steepestDescentDirL2 {n : ℕ} {T : ℝ} (u wBar : IntervalL2 n T) :
    ⟪u, steepestDescentDirL2 wBar⟫ = -(‖wBar‖⁻¹) * ⟪u, wBar⟫ := by
  rw [steepestDescentDirL2_def, real_inner_smul_right]

/-- Section 7 (`template.tex:708–709`): the steepest descent direction minimizes the $L^2$ pairing
over any set $S$ on which $\overline w$ maximizes the norm, attaining $-\|\overline w\|_{L^2}$. -/
theorem isLeast_inner_steepestDescent {n : ℕ} {T : ℝ} {S : Set (IntervalL2 n T)}
    {wBar : IntervalL2 n T} (hw_mem : wBar ∈ S)
    (hw_max : IsMaxOn (fun w : IntervalL2 n T ↦ ‖w‖ ^ 2) S wBar) (hw_ne : wBar ≠ 0) :
    IsLeast ((fun w : IntervalL2 n T ↦ ⟪w, steepestDescentDirL2 wBar⟫) '' S) (-‖wBar‖) := by
  have hpos : 0 < ‖wBar‖ := norm_pos_iff.mpr hw_ne
  refine ⟨⟨wBar, hw_mem, by
      dsimp only; rw [inner_steepestDescentDirL2, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [inner_steepestDescentDirL2]
  have hsq : ‖w‖ ^ 2 ≤ ‖wBar‖ ^ 2 := hw_max hw
  have hnorm : ‖w‖ ≤ ‖wBar‖ := by nlinarith [hsq, norm_nonneg w, hpos]
  have hcs : ⟪w, wBar⟫ ≤ ‖wBar‖ ^ 2 := (real_inner_le_norm w wBar).trans (by nlinarith [hpos])
  calc -‖wBar‖ = -(‖wBar‖⁻¹) * ‖wBar‖ ^ 2 := by field_simp [hpos.ne']
    _ ≤ -(‖wBar‖⁻¹) * ⟪w, wBar⟫ := by
        linarith [mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos.le)]

private lemma intervalIntegral_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  suffices h : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    obtain ⟨hs_ii, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi := hf i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert his]
    exact ⟨hi.add hs_ii, by rw [intervalIntegral.integral_add hi hs_ii, hs_eq]⟩

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs fun q ↦ |f q - g q| := by
  rw [abs_sub_le_iff]; refine ⟨sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_),
    sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun q hq ↦ ?_)⟩
  · linarith [Finset.le_sup' (f := fun q ↦ |f q - g q|) hq, Finset.le_sup' g hq,
      le_abs_self (f q - g q)]
  · linarith [Finset.le_sup' (f := fun q ↦ |f q - g q|) hq, Finset.le_sup' f hq,
      neg_le_abs (f q - g q)]

private lemma lipschitz_halfHGeneralVec_sq_add_omega {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) :
    let Q : PhasePair n → ℝ := fun p ↦
      2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2 +
      2⁻¹ * ‖s (phaseFst p)‖ ^ 2
    Continuous Q ∧ ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ p₁ ∈ closedBall (0 : PhasePair n) R,
      ∀ p₂ ∈ closedBall (0 : PhasePair n) R, |Q p₁ - Q p₂| ≤ L * ‖p₁ - p₂‖ := by
  let Q_φ : PhasePair n → ℝ := fun p ↦
    2⁻¹ * ∑ i : Fin n, hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2
  let Q_ω : PhasePair n → ℝ := fun p ↦ 2⁻¹ * ‖s (phaseFst p)‖ ^ 2
  have hQ_φ_eq : ∀ p : PhasePair n,
      2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2 = Q_φ p := fun p ↦ by
    simp [Q_φ, hGeneralVec_def, EuclideanSpace.norm_sq_eq]
  let hfst : PhasePair n →L[ℝ] PhaseVec n := (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).toContinuousLinearMap
  have hQ_ω_c1 : ContDiff ℝ 1 Q_ω := by
    rw [show Q_ω = (fun y : PhaseVec n ↦ ∑ i : Fin m, 2⁻¹ * s y i ^ 2) ∘ hfst by
      ext p; simp [Q_ω, EuclideanSpace.norm_sq_eq, Finset.mul_sum, hfst]; rfl]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul ((hs i).pow 2)).comp hfst.contDiff
  refine ⟨by
    rw [show (fun p : PhasePair n ↦ 2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2 +
        2⁻¹ * ‖s (phaseFst p)‖ ^ 2) = fun p ↦ Q_φ p + Q_ω p by ext p; rw [hQ_φ_eq p]]
    exact (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      (continuous_hGeneralCoord_loc A k aBar hf i).pow 2)).add hQ_ω_c1.continuous, fun R _ ↦ ?_⟩
  obtain ⟨Lw, hLw₀, hLw⟩ := c1_lip_closedBall hQ_ω_c1 R
  choose Cf hCf₀ hCf using fun i j (q : Fin (k j)) ↦ c1_lip_closedBall (hf i j q) R
  choose Mh hMh₀ hMh using fun i : Fin n ↦
    bdd_closedBall (continuous_hGeneralCoord_loc A k aBar hf i) R
  let Lc : Fin n → ℝ := fun i ↦ 1 + ‖matrixRowVec A i‖ + ∑ j : Fin r, |aBar i j| *
    Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ Cf i j q
  have hLc₀ : ∀ i, 0 ≤ Lc i := fun i ↦ add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (abs_nonneg _) ((hCf₀ i j 0).trans
      (Finset.le_sup' (f := fun q ↦ Cf i j q) (Finset.mem_univ 0))))
  refine ⟨Lw + ∑ i : Fin n, Mh i * Lc i,
    add_nonneg hLw₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hMh₀ i) (hLc₀ i)),
    fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  dsimp only; rw [hQ_φ_eq p₁, hQ_φ_eq p₂]
  have hfb : ∀ p ∈ closedBall (0 : PhasePair n) R, phaseFst p ∈ closedBall (0 : PhaseVec n) R :=
    fun p hp ↦
      mem_closedBall_zero_iff.mpr ((norm_phaseFst_le p).trans (mem_closedBall_zero_iff.mp hp))
  have hfl : ‖phaseFst p₁ - phaseFst p₂‖ ≤ ‖p₁ - p₂‖ := by
    simpa only [phaseFst_sub] using norm_phaseFst_le (p₁ - p₂)
  have hsl : ∀ i, |phaseSnd p₁ i - phaseSnd p₂ i| ≤ ‖p₁ - p₂‖ := fun i ↦ by
    have h1 : |phaseSnd p₁ i - phaseSnd p₂ i| ≤ ‖phaseSnd p₁ - phaseSnd p₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (phaseSnd p₁ - phaseSnd p₂) i
    exact h1.trans (by simpa only [phaseSnd_sub] using norm_phaseSnd_le (p₁ - p₂))
  have hφ_lip : |Q_φ p₁ - Q_φ p₂| ≤ (∑ i : Fin n, Mh i * Lc i) * ‖p₁ - p₂‖ := by
    have hQe : ∀ p,
        Q_φ p = ∑ i : Fin n, 2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p) (phaseSnd p) ^ 2 :=
      fun p ↦ by simp [Q_φ, Finset.mul_sum]
    rw [hQe p₁, hQe p₂, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hell : ∀ ψ : ℝ, |ψ| = 1 → |ellGeneral A k aBar f i ψ (phaseFst p₁) (phaseSnd p₁) -
        ellGeneral A k aBar f i ψ (phaseFst p₂) (phaseSnd p₂)| ≤ Lc i * ‖p₁ - p₂‖ := fun ψ hψ ↦ by
      rw [show ellGeneral A k aBar f i ψ (phaseFst p₁) (phaseSnd p₁) -
          ellGeneral A k aBar f i ψ (phaseFst p₂) (phaseSnd p₂) =
          (phaseSnd p₁ i - phaseSnd p₂ i) * ψ - ψ * ⟪matrixRowVec A i, phaseFst p₁ - phaseFst p₂⟫ -
            ∑ j : Fin r, aBar i j *
              ((Finset.univ.sup' Finset.univ_nonempty
                  fun q : Fin (k j) ↦ f i j q (phaseFst p₁) * ψ) -
                Finset.univ.sup' Finset.univ_nonempty
                  fun q : Fin (k j) ↦ f i j q (phaseFst p₂) * ψ) by
        simp only [ellGeneral_def, generalSupportCoord_def, inner_sub_right, inner_matrixRowVec,
          mul_sub, Finset.sum_sub_distrib]; ring]
      have ht1 : |(phaseSnd p₁ i - phaseSnd p₂ i) * ψ| ≤ ‖p₁ - p₂‖ := by
        rw [abs_mul, hψ, mul_one]; exact hsl i
      have ht2 : |ψ * ⟪matrixRowVec A i, phaseFst p₁ - phaseFst p₂⟫| ≤
          ‖matrixRowVec A i‖ * ‖p₁ - p₂‖ := by
        rw [abs_mul, hψ, one_mul, ← Real.norm_eq_abs]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfl (norm_nonneg _))
      have ht3 : |∑ j : Fin r, aBar i j *
          ((Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ f i j q (phaseFst p₁) * ψ) -
            Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦ f i j q (phaseFst p₂) * ψ)| ≤
          (∑ j : Fin r, |aBar i j| * Finset.univ.sup' Finset.univ_nonempty fun q : Fin (k j) ↦
            Cf i j q) * ‖p₁ - p₂‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((abs_sup'_sub_sup'_le _ _ _ _).trans
          (Finset.sup'_le _ _ fun q _ ↦ ?_)) (abs_nonneg _)
        rw [← sub_mul, abs_mul, hψ, mul_one]
        have hcf : |f i j q (phaseFst p₁) - f i j q (phaseFst p₂)| ≤
            Cf i j q * ‖phaseFst p₁ - phaseFst p₂‖ := by
          simpa [Real.norm_eq_abs] using hCf i j q _ (hfb p₁ hp₁) _ (hfb p₂ hp₂)
        exact hcf.trans (mul_le_mul
          (Finset.le_sup' (f := fun r ↦ Cf i j r) (Finset.mem_univ q)) hfl (norm_nonneg _)
          ((hCf₀ i j q).trans (Finset.le_sup' (f := fun r ↦ Cf i j r) (Finset.mem_univ q))))
      exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)).trans
        (by dsimp [Lc]; linarith)
    have hh_lip : |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) -
        hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| ≤ Lc i * ‖p₁ - p₂‖ := by
      rw [hGeneralCoord_def, hGeneralCoord_def]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        (by rw [sub_self, abs_zero]; exact mul_nonneg (hLc₀ i) (norm_nonneg _))
        ((abs_max_sub_max_le_max _ _ _ _).trans
          (max_le (hell 1 (by norm_num)) (hell (-1) (by norm_num)))))
    have hdiff : |2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) ^ 2 -
        2⁻¹ * hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂) ^ 2| =
        2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
          hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| *
        |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) -
          hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), sq_sub_sq, abs_mul]; ring
    have hhalf : 2⁻¹ * |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁) +
        hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| ≤ Mh i := by
      have h1 : |hGeneralCoord A k aBar f i (phaseFst p₁) (phaseSnd p₁)| ≤ Mh i := by
        simpa [Real.norm_eq_abs] using hMh i p₁ hp₁
      have h2 : |hGeneralCoord A k aBar f i (phaseFst p₂) (phaseSnd p₂)| ≤ Mh i := by
        simpa [Real.norm_eq_abs] using hMh i p₂ hp₂
      linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
    rw [hdiff]; exact (mul_le_mul hhalf hh_lip (abs_nonneg _) (hMh₀ i)).trans_eq (by ring)
  have hω_lip : |Q_ω p₁ - Q_ω p₂| ≤ Lw * ‖p₁ - p₂‖ := by
    simpa [Real.norm_eq_abs] using hLw p₁ hp₁ p₂ hp₂
  calc |(Q_φ p₁ + Q_ω p₁) - (Q_φ p₂ + Q_ω p₂)|
      = |(Q_φ p₁ - Q_φ p₂) + (Q_ω p₁ - Q_ω p₂)| := by ring_nf
    _ ≤ |Q_φ p₁ - Q_φ p₂| + |Q_ω p₁ - Q_ω p₂| := abs_add_le _ _
    _ ≤ (Lw + ∑ i : Fin n, Mh i * Lc i) * ‖p₁ - p₂‖ := by linarith

private lemma fubini_inner_prim_bdd {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {r g₂ : ℝ → PhaseVec n} (hr_m : Measurable r) (hg_m : Measurable g₂)
    {Mr Mg : ℝ} (hMr₀ : 0 ≤ Mr) (hMg₀ : 0 ≤ Mg)
    (hMr : ∀ t ∈ Icc 0 T, ‖r t‖ ≤ Mr) (hMg : ∀ t ∈ Icc 0 T, ‖g₂ t‖ ≤ Mg) :
    IntervalIntegrable (fun t ↦ ⟪∫ τ in t..T, r τ, g₂ t⟫) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, ⟪r t, ∫ τ in (0 : ℝ)..t, g₂ τ⟫) =
        ∫ t in (0 : ℝ)..T, ⟪∫ τ in t..T, r τ, g₂ t⟫ := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let K : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} fun p ↦ ⟪r p.1, g₂ p.2⟫
  have hK_int : Integrable K (μ.prod μ) := by
    have hm := AEStronglyMeasurable.inner (𝕜 := ℝ)
      (hr_m.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)))
      (hg_m.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)))
    refine (memLp_top_of_bound (hm.indicator (measurableSet_le measurable_snd measurable_fst))
      (Mr * Mg) ?_).integrable le_top
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
        (ae_restrict_mem measurableSet_Icc),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
        (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
    by_cases hle : p.2 ≤ p.1
    · rw [Set.indicator_of_mem hle]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hMr p.1 hp1) (hMg p.2 hp2) (norm_nonneg _) hMr₀)
    · rw [Set.indicator_of_notMem hle, norm_zero]; exact mul_nonneg hMr₀ hMg₀
  have hae_l : (fun t ↦ ∫ τ, K (t, τ) ∂μ) =ᵐ[μ] fun t ↦ ⟪r t, ∫ τ in (0 : ℝ)..t, g₂ τ⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hset : Iic t ∩ Icc 0 T = Icc 0 t := by
      ext τ; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    change (∫ τ, Set.indicator (Iic t) (fun τ ↦ ⟪r t, g₂ τ⟫) τ ∂μ) = _
    rw [MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hset,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le ht.1]
    exact (InnerProductSpace.toDual ℝ (PhaseVec n) (r t)).intervalIntegral_comp_comm
      (ii_of_meas_bdd hg_m.aestronglyMeasurable hMg ⟨le_rfl, hT⟩ ht)
  have hae_r : (fun τ ↦ ∫ t, K (t, τ) ∂μ) =ᵐ[μ] fun τ ↦ ⟪∫ t in τ..T, r t, g₂ τ⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hset : Ici τ ∩ Icc 0 T = Icc τ T := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hτ.1.trans h.1, h.2⟩⟩
    change (∫ t, Set.indicator (Ici τ) (fun t ↦ ⟪r t, g₂ τ⟫) t ∂μ) = _
    rw [MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hset,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hτ.2]
    have hcomm := (InnerProductSpace.toDual ℝ (PhaseVec n) (g₂ τ)).intervalIntegral_comp_comm
      (ii_of_meas_bdd hr_m.aestronglyMeasurable hMr hτ ⟨hT, le_rfl⟩)
    simp only [InnerProductSpace.toDual_apply_apply] at hcomm
    simpa [real_inner_comm] using hcomm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (IntegrableOn.mono_set (hK_int.integral_prod_right.congr hae_r) Ioc_subset_Icc_self), ?_⟩
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_congr_ae hae_l,
    ← integral_congr_ae hae_r]
  exact (MeasureTheory.integral_prod K hK_int).symm.trans
    (MeasureTheory.integral_prod_symm K hK_int)

private lemma hasRightDirDerivAt_integral_lip_bdd {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Q : PhasePair n → ℝ} (hQ_c : Continuous Q)
    (hQ_lip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ p₁ ∈ closedBall (0 : PhasePair n) R,
      ∀ p₂ ∈ closedBall (0 : PhasePair n) R, |Q p₁ - Q p₂| ≤ L * ‖p₁ - p₂‖)
    {p₀ G : ℝ → PhasePair n} (hp_m : Measurable p₀) (hG_m : Measurable G)
    {Mp Mg : ℝ} (hMp₀ : 0 ≤ Mp) (hMg₀ : 0 ≤ Mg)
    (hMp : ∀ t ∈ Icc 0 T, ‖p₀ t‖ ≤ Mp) (hMg : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ Mg)
    {v : ℝ → ℝ} (hdir : ∀ t ∈ Icc 0 T, HasRightDirDerivAt Q (p₀ t) (G t) (v t)) :
    Tendsto (fun α : ℝ ↦ α⁻¹ * ((∫ t in (0 : ℝ)..T, Q (p₀ t + α • G t)) -
        ∫ t in (0 : ℝ)..T, Q (p₀ t))) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, v t)) := by
  obtain ⟨L, hL₀, hL⟩ := hQ_lip (Mp + Mg) (add_nonneg hMp₀ hMg₀)
  have hQ_ii : ∀ α : ℝ, IntervalIntegrable (fun t ↦ Q (p₀ t + α • G t)) volume 0 T := fun α ↦ by
    obtain ⟨B, _, hB⟩ := bdd_closedBall hQ_c (Mp + |α| * Mg)
    refine ii_of_meas_bdd (hQ_c.measurable.comp (hp_m.add (hG_m.const_smul α))).aestronglyMeasurable
      (fun t ht ↦ hB _ (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by
        dsimp only [Pi.add_apply, Pi.smul_apply]
        rw [norm_smul, Real.norm_eq_abs]; gcongr <;> [exact hMp t ht; exact hMg t ht]))))
      ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  have hQ0_ii : IntervalIntegrable (fun t ↦ Q (p₀ t)) volume 0 T := by simpa using hQ_ii 0
  have hev : (fun α : ℝ ↦ α⁻¹ * ((∫ t in (0 : ℝ)..T, Q (p₀ t + α • G t)) -
      ∫ t in (0 : ℝ)..T, Q (p₀ t))) =ᶠ[𝓝[>] 0]
      fun α : ℝ ↦ ∫ t in (0 : ℝ)..T, α⁻¹ * (Q (p₀ t + α • G t) - Q (p₀ t)) := by
    filter_upwards [self_mem_nhdsWithin] with α _
    rw [← intervalIntegral.integral_sub (hQ_ii α) hQ0_ii, ← intervalIntegral.integral_const_mul α⁻¹]
  rw [tendsto_congr' hev]
  simp only [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L * Mg)
    (Eventually.of_forall fun α ↦ (((hQ_c.measurable.comp
      (hp_m.add (hG_m.const_smul α))).aestronglyMeasurable.sub
      (hQ_c.measurable.comp hp_m).aestronglyMeasurable).const_mul α⁻¹))
    ?_ (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hpa : p₀ t + α • G t ∈ closedBall 0 (Mp + Mg) := mem_closedBall_zero_iff.mpr (by
      calc ‖p₀ t + α • G t‖ ≤ ‖p₀ t‖ + ‖α • G t‖ := norm_add_le _ _
        _ = ‖p₀ t‖ + α * ‖G t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα.1]
        _ ≤ Mp + 1 * Mg := add_le_add (hMp t ht)
            (mul_le_mul hα.2.le (hMg t ht) (norm_nonneg _) zero_le_one)
        _ = Mp + Mg := by ring)
    have hlip := hL _ hpa _ (mem_closedBall_zero_iff.mpr (by linarith [hMp t ht]))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs α, abs_of_pos hα.1] at hlip
    rw [norm_mul, Real.norm_eq_abs α⁻¹, abs_of_pos (inv_pos.mpr hα.1), Real.norm_eq_abs]
    calc α⁻¹ * |Q (p₀ t + α • G t) - Q (p₀ t)|
        ≤ α⁻¹ * (L * (α * ‖G t‖)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hα.1.le)
      _ = L * ‖G t‖ := by field_simp [hα.1.ne']
      _ ≤ L * Mg := mul_le_mul_of_nonneg_left (hMg t ht) hL₀
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hasRightDirDerivAt_def _ _ _ _).mp (hdir t ht)

/-- Section 7 (`\label{5.2}`, `template.tex:701–716`): at any $(x, z)$ violating the minimum
condition of Theorem 6.2 ($\overline\partial I(x, z) \neq \{0\}$), the steepest descent direction
$G = -\overline w / \|\overline w\|_{L^2}$ yields strict descent
$I(x + \alpha G_1, z + \alpha G_2) < I(x, z)$ for all sufficiently small $\alpha > 0$. -/
theorem exists_pos_lt_totalGeneral_steepestDescent {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T)
    (hnotmin : totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s x z ≠ {0}) :
    ∃ (wBar : ℝ → PhasePair n) (wBarLp : IntervalL2 n T), Measurable wBar ∧
      wBarLp ∈ totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s x z ∧
      IsMaxOn (fun w : IntervalL2 n T ↦ ‖w‖ ^ 2)
        (totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s x z) wBarLp ∧
      0 < ‖wBarLp‖ ∧
      let G : ℝ → PhasePair n := fun t ↦ -(‖wBarLp‖⁻¹) • wBar t
      HasRightDirDerivAt (fun p : (ℝ → PhaseVec n) × (ℝ → PhaseVec n) ↦
          totalGeneral T A k aBar f x₀ J xT s p.1 p.2)
        (x, z) (fun t ↦ phaseFst (G t), fun t ↦ phaseSnd (G t)) (-‖wBarLp‖) ∧
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Ioo 0 α₀, totalGeneral T A k aBar f x₀ J xT s
        (fun t ↦ x t + α • phaseFst (G t)) (fun t ↦ z t + α • phaseSnd (G t)) <
        totalGeneral T A k aBar f x₀ J xT s x z := by
  obtain ⟨wBar, hw_m, ⟨Mw, hMw₀, hMw⟩, hw_mem, hw_max⟩ :=
    exists_max_norm_pointwiseTotalGeneralSuperdiff hT A k hf x₀ J xT hs hx hz
  obtain ⟨hw_lp, hwLp_mem, hwLp_max⟩ := max_norm_selectorL2_of_pointwise
    (totalGeneralSelectorSetL2_def _ _ _ _ _ _ _ _ _ _ _) hw_m hMw hw_mem hw_max
  let wBarLp : IntervalL2 n T := hw_lp.toLp wBar
  have hwLp_ne : wBarLp ≠ 0 := fun h0 ↦ hnotmin (by
    ext w; simp only [mem_singleton_iff]
    refine ⟨fun hw ↦ norm_eq_zero.mp (by
      have hsq : ‖w‖ ^ 2 ≤ ‖wBarLp‖ ^ 2 := hwLp_max hw
      rw [h0, norm_zero] at hsq; nlinarith [norm_nonneg w]), by rintro rfl; exact h0 ▸ hwLp_mem⟩)
  have hnorm_pos : 0 < ‖wBarLp‖ := norm_pos_iff.mpr hwLp_ne
  let G : ℝ → PhasePair n := fun t ↦ -(‖wBarLp‖⁻¹) • wBar t
  let G₁ : ℝ → PhaseVec n := fun t ↦ phaseFst (G t)
  let G₂ : ℝ → PhaseVec n := fun t ↦ phaseSnd (G t)
  have hG_m : Measurable G := hw_m.const_smul (-(‖wBarLp‖⁻¹))
  have hG1_m : Measurable G₁ := ((ContinuousLinearMap.fst ℝ (PhaseVec n) (PhaseVec n)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n)
      (PhaseVec n)).toContinuousLinearMap).continuous.measurable.comp hG_m
  have hG2_m : Measurable G₂ := ((ContinuousLinearMap.snd ℝ (PhaseVec n) (PhaseVec n)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n)
      (PhaseVec n)).toContinuousLinearMap).continuous.measurable.comp hG_m
  let Mg : ℝ := ‖wBarLp‖⁻¹ * Mw
  have hMg₀ : 0 ≤ Mg := mul_nonneg (inv_nonneg.mpr hnorm_pos.le) hMw₀
  have hG_bdd : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ Mg := fun t ht ↦ by
    dsimp only [G, Mg]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    exact mul_le_mul_of_nonneg_left (hMw t ht) (inv_nonneg.mpr hnorm_pos.le)
  have hG12_bdd : ∀ t ∈ Icc 0 T, ‖G₁ t‖ ≤ Mg ∧ ‖G₂ t‖ ≤ Mg := fun t ht ↦
    ⟨(norm_phaseFst_le (G t)).trans (hG_bdd t ht), (norm_phaseSnd_le (G t)).trans (hG_bdd t ht)⟩
  obtain ⟨xm, hxm_m, hxm_eq⟩ :=
    measurable_of_isPiecewiseContinuousOn_loc (isPiecewiseContinuousOn_of_continuousOn hx)
  obtain ⟨zm, hzm_m, hzm_eq⟩ := measurable_of_isPiecewiseContinuousOn_loc hz
  obtain ⟨Mx, hMx₀, hMx⟩ := (isPiecewiseContinuousOn_of_continuousOn hx).exists_norm_le
  obtain ⟨Mz, hMz₀, hMz⟩ := hz.exists_norm_le
  let p₀ : ℝ → PhasePair n := fun t ↦ mkPhasePair (xm t) (zm t)
  have hp_m : Measurable p₀ :=
    (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hxm_m.prodMk hzm_m)
  have hp_bdd : ∀ t ∈ Icc 0 T, ‖p₀ t‖ ≤ Mx + Mz := fun t ht ↦
    (norm_mkPhasePair_le _ _).trans (add_le_add (hxm_eq t ht ▸ hMx t ht) (hzm_eq t ht ▸ hMz t ht))
  let uBar : ℝ → PhasePair n := fun t ↦ wBar t - totalSmoothGradCurve T x₀ J xT s x z t
  have huBar_min : ∀ t ∈ Icc 0 T,
      IsLeast ((fun u : PhasePair n ↦ ⟪u, G t⟫) '' halfHGeneralVecSuperdiff A k aBar f (x t) (z t))
        ⟪uBar t, G t⟫ := fun t ht ↦ by
    have hw_pt := hw_mem t ht; rw [pointwiseTotalGeneralSuperdiff_def, Set.mem_add] at hw_pt
    rcases hw_pt with ⟨uh, huh, _, rfl, heq⟩
    refine ⟨⟨uBar t, (show uBar t = uh by dsimp [uBar]; rw [← heq]; abel) ▸ huh, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩; dsimp only
    let c := totalSmoothGradCurve T x₀ J xT s x z t
    have hsq : ‖u + c‖ ^ 2 ≤ ‖wBar t‖ ^ 2 := hw_max t ht
      (by rw [pointwiseTotalGeneralSuperdiff_def]; exact Set.add_mem_add hu (mem_singleton c))
    have hle_norm : ‖u + c‖ ≤ ‖wBar t‖ := by nlinarith [norm_nonneg (wBar t), norm_nonneg (u + c)]
    have hcs : ⟪u + c, wBar t⟫ ≤ ⟪wBar t, wBar t⟫ := by
      rw [real_inner_self_eq_norm_sq, sq]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle_norm (norm_nonneg _))
    have hsub : ⟪u, wBar t⟫ ≤ ⟪uBar t, wBar t⟫ := by
      have h1 : ⟪u + c, wBar t⟫ = ⟪u, wBar t⟫ + ⟪c, wBar t⟫ := inner_add_left _ _ _
      have h2 : ⟪wBar t, wBar t⟫ = ⟪uBar t, wBar t⟫ + ⟪c, wBar t⟫ := by
        rw [show wBar t = uBar t + c by dsimp [uBar, c]; abel, inner_add_left]
      linarith
    change ⟪uBar t, -(‖wBarLp‖⁻¹) • wBar t⟫ ≤ ⟪u, -(‖wBarLp‖⁻¹) • wBar t⟫
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonpos_left hsub (neg_nonpos.mpr (inv_nonneg.mpr hnorm_pos.le))
  -- 1. φ + ω directional derivative
  let Q_ω : PhasePair n → ℝ := fun p ↦ 2⁻¹ * ‖s (phaseFst p)‖ ^ 2
  let Q : PhasePair n → ℝ := fun p ↦
    2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2 + Q_ω p
  obtain ⟨hQ_c, hQ_lip⟩ := lipschitz_halfHGeneralVec_sq_add_omega A k aBar hf hs
  let hfst : PhasePair n →L[ℝ] PhaseVec n := (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).toContinuousLinearMap
  have hQ_dir : ∀ t ∈ Icc 0 T, HasRightDirDerivAt Q (p₀ t) (G t)
      (⟪uBar t, G t⟫ + ⟪omegaGradCurve s x t, G t⟫) := fun t ht ↦ by
    have hsup := hasSuperdiffAt_half_hGeneralVec_sq A k ha
      (fun i j q ↦ (hf i j q).differentiable one_ne_zero (x t)) (z := z t)
    rw [hasSuperdiffAt_def] at hsup; obtain ⟨v₁, hd₁, hl₁⟩ := hsup.2.2.2 (G t)
    have hd₁' : HasRightDirDerivAt (fun p ↦
        2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2)
        (p₀ t) (G t) ⟪uBar t, G t⟫ := by
      simpa [p₀, hxm_eq t ht, hzm_eq t ht, ← (huBar_min t ht).unique hl₁] using hd₁
    have hω_fd : HasFDerivAt Q_ω
        ((∑ i : Fin m, s (x t) i • fderiv ℝ (fun y ↦ s y i) (x t)).comp hfst) (p₀ t) := by
      have hpt : hfst (p₀ t) = x t := by simp [hfst, p₀, hxm_eq t ht]; rfl
      have hqf : HasFDerivAt (fun y : PhaseVec n ↦ ∑ i : Fin m, (2 : ℝ)⁻¹ * s y i ^ 2)
          (∑ i : Fin m, s (x t) i • fderiv ℝ (fun y ↦ s y i) (x t)) (hfst (p₀ t)) := by
        rw [hpt]; exact (HasFDerivAt.sum fun i _ ↦ by
          have hfd :=
            (((hs i).differentiable one_ne_zero (x t)).hasFDerivAt.pow 2).const_mul (2 : ℝ)⁻¹
          convert hfd using 1; ext v; simp; ring).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by simp)
      rw [show Q_ω = (fun y : PhaseVec n ↦ ∑ i : Fin m, (2 : ℝ)⁻¹ * s y i ^ 2) ∘ hfst by
        ext p; simp [Q_ω, EuclideanSpace.norm_sq_eq, Finset.mul_sum, hfst]; rfl]
      exact hqf.comp (p₀ t) hfst.hasFDerivAt
    have hsup2 := hasSuperdiffAt_of_hasFDerivAt hω_fd; rw [hasSuperdiffAt_def] at hsup2
    obtain ⟨v₂, hd₂, hl₂⟩ := hsup2.2.2.2 (G t)
    have hv₂ : v₂ = ⟪omegaGradCurve s x t, G t⟫ := by
      rcases hl₂ with ⟨⟨_, rfl, rfl⟩, _⟩; dsimp only; rw [InnerProductSpace.toDual_symm_apply]
      change (∑ i : Fin m, s (x t) i • fderiv ℝ (fun y ↦ s y i) (x t)) (G₁ t) = _
      rw [omegaGradCurve_apply, inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair,
        inner_zero_left, add_zero, sum_inner]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        real_inner_smul_left, InnerProductSpace.toDual_symm_apply]; rfl
    exact hd₁'.add (hv₂ ▸ hd₂)
  have hQ_tend : Tendsto (fun α : ℝ ↦ α⁻¹ *
      ((phiGeneral T A k aBar f (fun t ↦ x t + α • G₁ t) (fun t ↦ z t + α • G₂ t) +
          omegaFunctional T s (fun t ↦ x t + α • G₁ t)) -
        (phiGeneral T A k aBar f x z + omegaFunctional T s x)))
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, (⟪uBar t, G t⟫ + ⟪omegaGradCurve s x t, G t⟫))) := by
    have hs_c : Continuous s := (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (hs i).continuous)
    have hQφ_c : Continuous fun p : PhasePair n ↦
        2⁻¹ * ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2 := by
      simp_rw [hGeneralVec_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_hGeneralCoord_loc A k aBar hf i).pow 2)
    have hQω_c : Continuous Q_ω :=
      continuous_const.mul ((continuous_norm.pow 2).comp (hs_c.comp hfst.continuous))
    have hcongr : ∀ α : ℝ, (∫ t in (0 : ℝ)..T, Q (p₀ t + α • G t)) =
        phiGeneral T A k aBar f (fun t ↦ x t + α • G₁ t) (fun t ↦ z t + α • G₂ t) +
          omegaFunctional T s (fun t ↦ x t + α • G₁ t) := fun α ↦ by
      have mk_ii : ∀ {F : PhasePair n → ℝ}, Continuous F →
          IntervalIntegrable (fun t ↦ F (p₀ t + α • G t)) volume 0 T := fun {F} hF ↦ by
        obtain ⟨B, _, hB⟩ := bdd_closedBall hF (Mx + Mz + |α| * Mg)
        exact ii_of_meas_bdd
          (hF.measurable.comp (hp_m.add (hG_m.const_smul α))).aestronglyMeasurable
          (fun t ht ↦ hB _ (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by
            dsimp only [Pi.add_apply, Pi.smul_apply]
            rw [norm_smul, Real.norm_eq_abs]; gcongr <;> [exact hp_bdd t ht; exact hG_bdd t ht]))))
          ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
      rw [intervalIntegral.integral_add (mk_ii hQφ_c) (mk_ii hQω_c), phiGeneral_def,
        omegaFunctional_def, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      congr 1 <;> refine intervalIntegral.integral_congr fun t ht ↦ ?_ <;> rw [uIcc_of_le hT] at ht
      · simp [p₀, G₁, G₂, hxm_eq t ht, hzm_eq t ht]
      · simp [Q_ω, p₀, G₁, hxm_eq t ht]
    exact (hasRightDirDerivAt_integral_lip_bdd hT hQ_c hQ_lip hp_m hG_m
      (add_nonneg hMx₀ hMz₀) hMg₀ hp_bdd hG_bdd hQ_dir).congr fun α ↦ by
        rw [hcongr α, show (∫ t in (0 : ℝ)..T, Q (p₀ t)) = _ by simpa using hcongr 0]
  -- 2. χ directional derivative
  have hG2_ii : IntervalIntegrable G₂ volume 0 T := ii_of_meas_bdd
    hG2_m.aestronglyMeasurable (fun t ht ↦ (hG12_bdd t ht).2) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  have hz_ii := hz.intervalIntegrable hT
  have hχ_tend : Tendsto (fun α : ℝ ↦ α⁻¹ *
      (chiFunctional T x₀ J xT (fun t ↦ z t + α • G₂ t) - chiFunctional T x₀ J xT z))
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, ⟪chiGradCurve T x₀ J xT z t, G t⟫)) := by
    let Sχ := ∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j) * (∫ t in (0 : ℝ)..T, G₂ t j)
    let Qχ := 2⁻¹ * ∑ j ∈ J, (∫ t in (0 : ℝ)..T, G₂ t j) ^ 2
    have hpj : ∀ j : Fin n, IntervalIntegrable (fun t ↦ G₂ t j) volume 0 T := fun j ↦
      ⟨(EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).integrable_comp hG2_ii.1,
        (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).integrable_comp hG2_ii.2⟩
    have hev : (fun α : ℝ ↦ α⁻¹ * (chiFunctional T x₀ J xT (fun t ↦ z t + α • G₂ t) -
        chiFunctional T x₀ J xT z)) =ᶠ[𝓝[>] 0] fun α ↦ Sχ + α * Qχ := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hc : ∀ j : Fin n, (∫ t in (0 : ℝ)..T, (z t + α • G₂ t) j) =
          (∫ t in (0 : ℝ)..T, z t j) + α * ∫ t in (0 : ℝ)..T, G₂ t j := fun j ↦ by
        have hiz : IntervalIntegrable (fun t ↦ z t j) volume 0 T :=
          ⟨(EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).integrable_comp hz_ii.1,
            (EuclideanSpace.proj j : PhaseVec n →L[ℝ] ℝ).integrable_comp hz_ii.2⟩
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          (intervalIntegral.integral_add hiz ((hpj j).const_mul α)).trans
            (by rw [intervalIntegral.integral_const_mul])
      have hq : chiFunctional T x₀ J xT (fun t ↦ z t + α • G₂ t) - chiFunctional T x₀ J xT z =
          α * Sχ + α ^ 2 * Qχ := by
        simp only [chiFunctional_def, hc, Sχ, Qχ, ← mul_sub, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hq]; field_simp [ne_of_gt hα]
    have hval : (∫ t in (0 : ℝ)..T, ⟪chiGradCurve T x₀ J xT z t, G t⟫) = Sχ := by
      have h1 : ∀ t, ⟪chiGradCurve T x₀ J xT z t, G t⟫ =
          ∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) * G₂ t j := fun t ↦ by
        rw [chiGradCurve_apply, inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair,
          inner_zero_left, zero_add, sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, inner_phaseBasis_left]
      rw [intervalIntegral.integral_congr fun t _ ↦ h1 t,
        intervalIntegral_finset_sum_loc J fun j _ ↦ (hpj j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    rw [tendsto_congr' hev, hval]
    simpa using tendsto_const_nhds.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const Qχ)
  -- 3. υ directional derivative via Fubini
  have hz₀_int : Integrable (Set.indicator (Icc 0 T) zm) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((memLp_top_of_bound
      hzm_m.aestronglyMeasurable Mz (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        hzm_eq t ht ▸ hMz t ht)).integrable le_top)
  have hG20_int : Integrable (Set.indicator (Icc 0 T) G₂) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((memLp_top_of_bound
      hG2_m.aestronglyMeasurable Mg (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        (hG12_bdd t ht).2)).integrable le_top)
  let r₀ : ℝ → PhaseVec n := fun t ↦ xm t - x₀ - ∫ τ in (0 : ℝ)..t, Set.indicator (Icc 0 T) zm τ
  let d₀ : ℝ → PhaseVec n := fun t ↦ G₁ t - ∫ τ in (0 : ℝ)..t, Set.indicator (Icc 0 T) G₂ τ
  have hr₀_m : Measurable r₀ :=
    (hxm_m.sub measurable_const).sub (hz₀_int.continuous_primitive 0).measurable
  have hd₀_m : Measurable d₀ := hG1_m.sub (hG20_int.continuous_primitive 0).measurable
  have hzp : ∀ t ∈ Icc 0 T, (∫ τ in (0 : ℝ)..t, Set.indicator (Icc 0 T) zm τ) =
      ∫ τ in (0 : ℝ)..t, zm τ := fun t ht ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [uIcc_of_le ht.1] at hτ
    exact Set.indicator_of_mem (show τ ∈ Icc 0 T from ⟨hτ.1, hτ.2.trans ht.2⟩) zm
  have hG2p : ∀ t ∈ Icc 0 T, (∫ τ in (0 : ℝ)..t, Set.indicator (Icc 0 T) G₂ τ) =
      ∫ τ in (0 : ℝ)..t, G₂ τ := fun t ht ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [uIcc_of_le ht.1] at hτ
    exact Set.indicator_of_mem (show τ ∈ Icc 0 T from ⟨hτ.1, hτ.2.trans ht.2⟩) G₂
  have hr₀_eq : ∀ t ∈ Icc 0 T, r₀ t = x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ := fun t ht ↦ by
    have hz_i : (∫ τ in (0 : ℝ)..t, zm τ) = ∫ τ in (0 : ℝ)..t, z τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ; exact hzm_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩
    dsimp [r₀]; rw [hxm_eq t ht, hzp t ht, hz_i]
  have hd₀_eq : ∀ t ∈ Icc 0 T, d₀ t = G₁ t - ∫ τ in (0 : ℝ)..t, G₂ τ := fun t ht ↦ by
    dsimp [d₀]; rw [hG2p t ht]
  let Mr : ℝ := Mx + ‖x₀‖ + T * Mz; let Md : ℝ := Mg + T * Mg
  have hMr₀ : 0 ≤ Mr := by positivity
  have hr₀_bdd : ∀ t ∈ Icc 0 T, ‖r₀ t‖ ≤ Mr := fun t ht ↦ by
    rw [hr₀_eq t ht]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (hMx t ht) le_rfl) (norm_prim_zero_le hMz₀ hMz ht))
  have hd₀_bdd : ∀ t ∈ Icc 0 T, ‖d₀ t‖ ≤ Md := fun t ht ↦ by
    rw [hd₀_eq t ht]; exact (norm_sub_le _ _).trans
      (add_le_add (hG12_bdd t ht).1 (norm_prim_zero_le hMg₀ (fun τ hτ ↦ (hG12_bdd τ hτ).2) ht))
  have hυ_tend : Tendsto (fun α : ℝ ↦ α⁻¹ *
      (upsilonFunctional T x₀ (fun t ↦ x t + α • G₁ t) (fun t ↦ z t + α • G₂ t) -
        upsilonFunctional T x₀ x z))
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, ⟪upsilonGradCurve T x₀ x z t, G t⟫)) := by
    let Sυ := ∫ t in (0 : ℝ)..T, ⟪r₀ t, d₀ t⟫; let Qυ := 2⁻¹ * ∫ t in (0 : ℝ)..T, ‖d₀ t‖ ^ 2
    have hi_rd := ii_inner_bdd hT hMr₀ hr₀_m.aestronglyMeasurable hd₀_m.aestronglyMeasurable
      hr₀_bdd hd₀_bdd
    have hi_dd : IntervalIntegrable (fun t ↦ ‖d₀ t‖ ^ 2) volume 0 T :=
      ii_of_meas_bdd ((continuous_norm.pow 2).measurable.comp hd₀_m).aestronglyMeasurable
        (fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hd₀_bdd t ht) 2)
        ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
    have hev : (fun α : ℝ ↦ α⁻¹ * (upsilonFunctional T x₀ (fun t ↦ x t + α • G₁ t)
        (fun t ↦ z t + α • G₂ t) - upsilonFunctional T x₀ x z)) =ᶠ[𝓝[>] 0] fun α ↦ Sυ + α * Qυ := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hi_a : IntervalIntegrable (fun t ↦ ‖r₀ t + α • d₀ t‖ ^ 2) volume 0 T :=
        ii_of_meas_bdd (M := (Mr + |α| * Md) ^ 2)
          ((continuous_norm.pow 2).measurable.comp
            (hr₀_m.add (hd₀_m.const_smul α))).aestronglyMeasurable
          (fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
            change ‖r₀ t‖ + ‖α • d₀ t‖ ≤ Mr + |α| * Md
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (hr₀_bdd t ht)
              (mul_le_mul_of_nonneg_left (hd₀_bdd t ht) (abs_nonneg _)))
          ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
      have hi_b : IntervalIntegrable (fun t ↦ ‖r₀ t‖ ^ 2) volume 0 T :=
        ii_of_meas_bdd ((continuous_norm.pow 2).measurable.comp hr₀_m).aestronglyMeasurable
          (fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hr₀_bdd t ht) 2)
          ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
      have hc1 : (∫ t in (0 : ℝ)..T,
          ‖(x t + α • G₁ t) - x₀ - ∫ τ in (0 : ℝ)..t, (z τ + α • G₂ τ)‖ ^ 2) =
          ∫ t in (0 : ℝ)..T, ‖r₀ t + α • d₀ t‖ ^ 2 := intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        have hi_add : (∫ τ in (0 : ℝ)..t, (z τ + α • G₂ τ)) =
            (∫ τ in (0 : ℝ)..t, z τ) + α • ∫ τ in (0 : ℝ)..t, G₂ τ :=
          (intervalIntegral.integral_add
            (hz_ii.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht)))
            ((hG2_ii.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht))).smul α)).trans
            (by simp only [Pi.smul_apply, intervalIntegral.integral_smul])
        rw [show (x t + α • G₁ t) - x₀ - ∫ τ in (0 : ℝ)..t, (z τ + α • G₂ τ) = r₀ t + α • d₀ t by
          rw [hi_add, hr₀_eq t ht, hd₀_eq t ht, smul_sub]; abel]
      have hc2 : (∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2) =
          ∫ t in (0 : ℝ)..T, ‖r₀ t‖ ^ 2 := intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; rw [hr₀_eq t ht]
      have heq1 : (∫ t in (0 : ℝ)..T,
          ‖(x t + α • G₁ t) - x₀ - ∫ τ in (0 : ℝ)..t, (z τ + α • G₂ τ)‖ ^ 2) -
          (∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2) =
          ∫ t in (0 : ℝ)..T, ((2 * α) * ⟪r₀ t, d₀ t⟫ + α ^ 2 * ‖d₀ t‖ ^ 2) := by
        rw [hc1, hc2, ← intervalIntegral.integral_sub hi_a hi_b]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hq : upsilonFunctional T x₀ (fun t ↦ x t + α • G₁ t) (fun t ↦ z t + α • G₂ t) -
          upsilonFunctional T x₀ x z = α * Sυ + α ^ 2 * Qυ := by
        rw [upsilonFunctional_def, upsilonFunctional_def, ← mul_sub, heq1,
          intervalIntegral.integral_add (hi_rd.const_mul (2 * α)) (hi_dd.const_mul (α ^ 2)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp only [Sυ, Qυ]; ring
      rw [hq]; field_simp [ne_of_gt hα]
    have hval : (∫ t in (0 : ℝ)..T, ⟪upsilonGradCurve T x₀ x z t, G t⟫) = Sυ := by
      obtain ⟨hi3, hfub⟩ := fubini_inner_prim_bdd hT hr₀_m hG2_m hMr₀ hMg₀ hr₀_bdd
        fun t ht ↦ (hG12_bdd t ht).2
      have hi1 := ii_inner_bdd hT hMr₀ hr₀_m.aestronglyMeasurable hG1_m.aestronglyMeasurable
        hr₀_bdd fun t ht ↦ (hG12_bdd t ht).1
      have hi2 := ii_inner_bdd hT hMr₀ hr₀_m.aestronglyMeasurable
        (hG20_int.continuous_primitive 0).aestronglyMeasurable hr₀_bdd fun t ht ↦ by
          rw [hG2p t ht]; exact norm_prim_zero_le hMg₀ (fun τ hτ ↦ (hG12_bdd τ hτ).2) ht
      have hS : Sυ = (∫ t in (0 : ℝ)..T, ⟪r₀ t, G₁ t⟫) -
          ∫ t in (0 : ℝ)..T, ⟪∫ τ in t..T, r₀ τ, G₂ t⟫ := by
        rw [show Sυ = ∫ t in (0 : ℝ)..T,
              (⟪r₀ t, G₁ t⟫ - ⟪r₀ t, ∫ τ in (0 : ℝ)..t, Set.indicator (Icc 0 T) G₂ τ⟫) by
            exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [d₀]; rw [inner_sub_right],
          intervalIntegral.integral_sub hi1 hi2, ← hfub]
        congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT] at ht; rw [hG2p t ht]
      have h1 : ∀ t ∈ Icc 0 T, ⟪upsilonGradCurve T x₀ x z t, G t⟫ =
          ⟪r₀ t, G₁ t⟫ - ⟪∫ τ in t..T, r₀ τ, G₂ t⟫ := fun t ht ↦ by
        rw [upsilonGradCurve_apply, inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair,
          inner_neg_left, hr₀_eq t ht, show (∫ τ in t..T, r₀ τ) =
            ∫ τ in t..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ) from
            intervalIntegral.integral_congr fun τ hτ ↦ by
              rw [uIcc_of_le ht.2] at hτ; exact hr₀_eq τ ⟨ht.1.trans hτ.1, hτ.2⟩]
        dsimp only [G₁, G₂]; ring
      rw [intervalIntegral.integral_congr fun t ht ↦ h1 t (uIcc_of_le hT ▸ ht),
        intervalIntegral.integral_sub hi1 hi3, ← hS]
    rw [tendsto_congr' hev, hval]
    simpa using tendsto_const_nhds.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const Qυ)
  -- 4. Combine and finish
  have hsm_c := continuousOn_totalSmoothGradCurve hT x₀ J xT hs hx hz
  obtain ⟨gm, hgm_m, hgm_eq⟩ :=
    measurable_of_isPiecewiseContinuousOn_loc (isPiecewiseContinuousOn_of_continuousOn hsm_c)
  obtain ⟨Msm, hMsm₀, hMsm⟩ := (isPiecewiseContinuousOn_of_continuousOn hsm_c).exists_norm_le
  have hG_lp : MemLp G 2 (volume.restrict (Icc 0 T)) :=
    (memLp_top_of_bound hG_m.aestronglyMeasurable Mg
      (ae_restrict_of_forall_mem measurableSet_Icc hG_bdd)).mono_exponent le_top
  have hu_ii : IntervalIntegrable (fun t ↦ ⟪uBar t, G t⟫) volume 0 T := IntervalIntegrable.congr
    (fun t ht ↦ by rw [uIoc_of_le hT] at ht; simp [uBar, hgm_eq t ⟨ht.1.le, ht.2⟩])
    (ii_inner_bdd hT (add_nonneg hMw₀ hMsm₀) (hw_m.sub hgm_m).aestronglyMeasurable
      hG_m.aestronglyMeasurable
      (fun t ht ↦ (norm_sub_le _ _).trans (add_le_add (hMw t ht) (hgm_eq t ht ▸ hMsm t ht)))
      hG_bdd)
  have hx_pc := isPiecewiseContinuousOn_of_continuousOn hx
  have hsum_eq : ((∫ t in (0 : ℝ)..T, (⟪uBar t, G t⟫ + ⟪omegaGradCurve s x t, G t⟫)) +
        ∫ t in (0 : ℝ)..T, ⟪chiGradCurve T x₀ J xT z t, G t⟫) +
        ∫ t in (0 : ℝ)..T, ⟪upsilonGradCurve T x₀ x z t, G t⟫ = -‖wBarLp‖ := by
    rw [← intervalIntegral.integral_add
        (hu_ii.add (ii_inner_memLp hT (memLp_omegaGradCurve hs hx_pc) hG_lp))
        (ii_inner_memLp hT (memLp_chiGradCurve T x₀ J xT z) hG_lp),
      ← intervalIntegral.integral_add
        ((hu_ii.add (ii_inner_memLp hT (memLp_omegaGradCurve hs hx_pc) hG_lp)).add
          (ii_inner_memLp hT (memLp_chiGradCurve T x₀ J xT z) hG_lp))
        (ii_inner_memLp hT (memLp_upsilonGradCurve x₀ hx_pc hz) hG_lp),
      intervalIntegral.integral_congr fun t _ ↦ by
        have hw_s : uBar t + omegaGradCurve s x t + chiGradCurve T x₀ J xT z t +
            upsilonGradCurve T x₀ x z t = wBar t := by
          dsimp [uBar]; rw [totalSmoothGradCurve_apply]; abel
        calc ((⟪uBar t, G t⟫ + ⟪omegaGradCurve s x t, G t⟫) + ⟪chiGradCurve T x₀ J xT z t, G t⟫) +
              ⟪upsilonGradCurve T x₀ x z t, G t⟫
            = ⟪wBar t, G t⟫ := by rw [← inner_add_left, ← inner_add_left, ← inner_add_left, hw_s]
          _ = -(‖wBarLp‖⁻¹) * ‖wBar t‖ ^ 2 := by
              rw [show G t = -(‖wBarLp‖⁻¹) • wBar t from rfl,
                real_inner_smul_right (wBar t) (wBar t) (-(‖wBarLp‖⁻¹)),
                real_inner_self_eq_norm_sq (wBar t)],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hnorm_eq : ∫ t in Icc 0 T, ‖wBar t‖ ^ 2 = ‖wBarLp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [hw_lp.coeFn_toLp] with t hwt
      rw [hwt, real_inner_self_eq_norm_sq]
    rw [hnorm_eq]; field_simp [hnorm_pos.ne']
  have hdir_tot : HasRightDirDerivAt
      (fun p : (ℝ → PhaseVec n) × (ℝ → PhaseVec n) ↦
        totalGeneral T A k aBar f x₀ J xT s p.1 p.2) (x, z) (G₁, G₂) (-‖wBarLp‖) := by
    rw [hasRightDirDerivAt_def, ← hsum_eq]
    refine ((hQ_tend.add hχ_tend).add hυ_tend).congr fun α ↦ ?_
    have hf1 : x + α • G₁ = fun t ↦ x t + α • G₁ t := rfl
    have hf2 : z + α • G₂ = fun t ↦ z t + α • G₂ t := rfl
    simp only [totalGeneral_def, Prod.smul_mk, Prod.mk_add_mk, hf1, hf2]; ring
  obtain ⟨α₀, hα₀, hlt⟩ :=
    exists_pos_lt_of_hasRightDirDerivAt_neg hdir_tot (neg_lt_zero.mpr hnorm_pos)
  exact ⟨wBar, wBarLp, hw_m, hwLp_mem, hwLp_max, hnorm_pos, hdir_tot, α₀, hα₀, fun α hα ↦ hlt α hα⟩


end Papers.arxiv_2305_01781
