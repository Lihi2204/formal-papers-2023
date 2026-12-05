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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2305_01781.InclusionProblem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Penalty Functional Superdifferentials (`arXiv:2305.01781v1`, Section 5)

Gâteaux derivatives and singleton weak$^*$ functional superdifferentials of the smooth penalty
functionals $\chi$, $\omega$, and $\upsilon$,
together with piecewise-continuous trajectory and dominated-convergence helpers shared with
`Superdifferential.lean`.

## Main declarations

* `Papers.arxiv_2305_01781.chiGradCurve`, `Papers.arxiv_2305_01781.omegaGradCurve`,
  `Papers.arxiv_2305_01781.upsilonGradCurve`: $L^2$ gradient curves of $\chi$, $\omega$,
  and $\upsilon$.
* `Papers.arxiv_2305_01781.hasFunctionalSuperdiffAt_chi`,
  `Papers.arxiv_2305_01781.hasFunctionalSuperdiffAt_omega`,
  `Papers.arxiv_2305_01781.hasFunctionalSuperdiffAt_upsilon`: singleton functional
  superdifferentials.

## Source correspondence & errata

* `template.tex:347–382`. Source discrepancies: None in
  this module.
-/
public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Smooth penalty gradient curves and functional superdifferentials -/

private lemma pc_prodMk {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {f : ℝ → E₁} {g : ℝ → E₂} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseContinuousOn g a b) :
    IsPiecewiseContinuousOn (fun t ↦ (f t, g t)) a b :=
  hf.prodMk hg

private lemma pc_comp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [ProperSpace E₁]
    [SeminormedAddCommGroup E₂] {F : E₁ → E₂} (hF : Continuous F) {f : ℝ → E₁} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) : IsPiecewiseContinuousOn (fun t ↦ F (f t)) a b :=
  hf.comp_continuous hF

theorem isPiecewiseContinuousOn_mkPhasePair {n : ℕ} {f g : ℝ → PhaseVec n} {a b : ℝ}
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseContinuousOn g a b) :
    IsPiecewiseContinuousOn (fun t ↦ mkPhasePair (f t) (g t)) a b :=
  pc_comp (WithLp.prod_continuous_toLp 2 _ _) (pc_prodMk hf hg)

private lemma pc_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f g : ℝ → E} {a b : ℝ} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseContinuousOn g a b) : IsPiecewiseContinuousOn (fun t ↦ ⟪f t, g t⟫) a b :=
  pc_comp (F := fun p : E × E ↦ ⟪p.1, p.2⟫) continuous_inner (pc_prodMk hf hg)

private lemma ii_sub {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : ℝ → E} {T a b : ℝ} (hf : IsPiecewiseContinuousOn f 0 T)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : IntervalIntegrable f volume a b := by
  have hint : IntegrableOn f (Icc 0 T) volume := hf.memLp_top.integrable le_top
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hint.mono_set (Icc_subset_Icc ha.1 hb.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hint.mono_set (Icc_subset_Icc hb.1 ha.2))).symm

private lemma contOn_prim_zero {n : ℕ} {T : ℝ} {f : ℝ → PhaseVec n}
    (hf : IsPiecewiseContinuousOn f 0 T) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hTlt | hT
  · simp [Icc_eq_empty (not_le.mpr hTlt)]
  · obtain ⟨M, hM₀, hM⟩ := hf.exists_norm_le
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M)
      fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
    rw [Real.coe_toNNReal M hM₀, dist_eq_norm, Real.dist_eq]
    have hdiff : (∫ τ in (0 : ℝ)..t₁, f τ) - (∫ τ in (0 : ℝ)..t₂, f τ) =
        -(∫ τ in t₁..t₂, f τ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_sub hf ⟨le_rfl, hT⟩ ht₁)
        (ii_sub hf ht₁ ht₂)]; abel
    rw [hdiff, norm_neg, abs_sub_comm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := M)
      fun τ hτ ↦ hM τ ?_
    rcases le_total t₁ t₂ with hle | hge
    · rw [uIoc_of_le hle] at hτ; exact ⟨ht₁.1.trans hτ.1.le, hτ.2.trans ht₂.2⟩
    · rw [uIoc_of_ge hge] at hτ; exact ⟨ht₂.1.trans hτ.1.le, hτ.2.trans ht₁.2⟩

private lemma contOn_prim_right {n : ℕ} {T : ℝ} {f : ℝ → PhaseVec n}
    (hf : IsPiecewiseContinuousOn f 0 T) :
    ContinuousOn (fun t ↦ ∫ τ in t..T, f τ) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hTlt | hT
  · simp [Icc_eq_empty (not_le.mpr hTlt)]
  · refine ((continuousOn_const (c := ∫ τ in (0 : ℝ)..T, f τ)).sub
      (contOn_prim_zero hf)).congr fun t ht ↦ ?_
    change (∫ τ in t..T, f τ) = (∫ τ in (0 : ℝ)..T, f τ) - ∫ τ in (0 : ℝ)..t, f τ
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_sub hf ⟨le_rfl, hT⟩ ht)
      (ii_sub hf ht ⟨hT, le_rfl⟩)]; abel

private lemma fubini_inner_prim {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {r g₂ : ℝ → PhaseVec n} (hr : IsPiecewiseContinuousOn r 0 T)
    (hg₂ : IsPiecewiseContinuousOn g₂ 0 T) :
    (∫ t in (0 : ℝ)..T, ⟪r t, ∫ τ in (0 : ℝ)..t, g₂ τ⟫) =
      ∫ t in (0 : ℝ)..T, ⟪∫ τ in t..T, r τ, g₂ t⟫ := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let K : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} fun p ↦ ⟪r p.1, g₂ p.2⟫
  obtain ⟨Mr, hMr₀, hMr⟩ := hr.exists_norm_le
  obtain ⟨Mg, hMg₀, hMg⟩ := hg₂.exists_norm_le
  have hmeas_base : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ⟪r p.1, g₂ p.2⟫) (μ.prod μ) :=
    (hr.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).inner
      (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hK_int : Integrable K (μ.prod μ) := by
    refine (memLp_top_of_bound (hmeas_base.indicator (measurableSet_le measurable_snd
      measurable_fst)) (Mr * Mg) ?_).integrable le_top
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
    by_cases hle : p.2 ≤ p.1
    · rw [Set.indicator_of_mem hle]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hMr p.1 hp1) (hMg p.2 hp2) (norm_nonneg _) hMr₀)
    · rw [Set.indicator_of_notMem hle, norm_zero]; exact mul_nonneg hMr₀ hMg₀
  have hfub : (∫ t, (∫ τ, K (t, τ) ∂μ) ∂μ) = ∫ τ, (∫ t, K (t, τ) ∂μ) ∂μ :=
    (MeasureTheory.integral_prod K hK_int).symm.trans (MeasureTheory.integral_prod_symm K hK_int)
  have hlhs : (∫ t, (∫ τ, K (t, τ) ∂μ) ∂μ) =
      ∫ t in (0 : ℝ)..T, ⟪r t, ∫ τ in (0 : ℝ)..t, g₂ τ⟫ := by
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hset : Iic t ∩ Icc 0 T = Icc 0 t := by
      ext τ; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    change (∫ τ, Set.indicator (Iic t) (fun τ ↦ ⟪r t, g₂ τ⟫) τ ∂μ) = _
    rw [MeasureTheory.integral_indicator measurableSet_Iic, Measure.restrict_restrict
      measurableSet_Iic, hset, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le ht.1]
    exact (InnerProductSpace.toDual ℝ (PhaseVec n) (r t)).intervalIntegral_comp_comm
      (ii_sub hg₂ ⟨le_rfl, hT⟩ ht)
  have hrhs : (∫ τ, (∫ t, K (t, τ) ∂μ) ∂μ) =
      ∫ τ in (0 : ℝ)..T, ⟪∫ t in τ..T, r t, g₂ τ⟫ := by
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hset : Ici τ ∩ Icc 0 T = Icc τ T := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hτ.1.trans h.1, h.2⟩⟩
    change (∫ t, Set.indicator (Ici τ) (fun t ↦ ⟪r t, g₂ τ⟫) t ∂μ) = _
    rw [MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict
      measurableSet_Ici, hset, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hτ.2]
    have hcomm := (InnerProductSpace.toDual ℝ (PhaseVec n) (g₂ τ)).intervalIntegral_comp_comm
      (ii_sub hr hτ ⟨hT, le_rfl⟩)
    simp only [InnerProductSpace.toDual_apply_apply] at hcomm
    simpa [real_inner_comm] using hcomm
  exact hlhs.symm.trans (hfub.trans hrhs)

theorem hasRightDirDerivAt_integral_lip {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Q : PhasePair n → ℝ} (hQ_cont : Continuous Q)
    (hQ_lip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ p₁ ∈ closedBall (0 : PhasePair n) R, ∀ p₂ ∈ closedBall (0 : PhasePair n) R,
        |Q p₁ - Q p₂| ≤ L * ‖p₁ - p₂‖)
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) (g : PiecewisePairSpace n T)
    {v : ℝ → ℝ}
    (hdir : ∀ t ∈ Icc 0 T,
      HasRightDirDerivAt Q (mkPhasePair (x t) (z t)) (mkPhasePair (g.fst t) (g.snd t)) (v t)) :
    HasRightDirDerivAt
      (fun u : PiecewisePairSpace n T ↦
        ∫ t in (0 : ℝ)..T, Q (mkPhasePair (x t + u.fst t) (z t + u.snd t)))
      0 g (∫ t in (0 : ℝ)..T, v t) := by
  let p₀ : ℝ → PhasePair n := fun t ↦ mkPhasePair (x t) (z t)
  let dg : ℝ → PhasePair n := fun t ↦ mkPhasePair (g.fst t) (g.snd t)
  have hp₀ : IsPiecewiseContinuousOn p₀ 0 T := isPiecewiseContinuousOn_mkPhasePair hx hz
  have hdg : IsPiecewiseContinuousOn dg 0 T :=
    isPiecewiseContinuousOn_mkPhasePair g.isPiecewiseContinuousOn_fst g.isPiecewiseContinuousOn_snd
  obtain ⟨Mp, hMp₀, hMp⟩ := hp₀.exists_norm_le
  obtain ⟨Mg, hMg₀, hMg⟩ := hdg.exists_norm_le
  obtain ⟨L, hL₀, hL⟩ := hQ_lip (Mp + Mg) (add_nonneg hMp₀ hMg₀)
  have hQ_int : ∀ α : ℝ, IntervalIntegrable (fun t ↦ Q (p₀ t + α • dg t)) volume 0 T := fun α ↦
    (pc_comp hQ_cont (hp₀.add (hdg.smul α))).intervalIntegrable hT
  have hQ_int0 : IntervalIntegrable (fun t ↦ Q (p₀ t)) volume 0 T := by simpa using hQ_int 0
  rw [hasRightDirDerivAt_def]
  have hev : (fun α : ℝ ↦ α⁻¹ *
      ((∫ t in (0 : ℝ)..T, Q (mkPhasePair (x t + (0 + α • g).fst t) (z t + (0 + α • g).snd t))) -
        ∫ t in (0 : ℝ)..T,
          Q (mkPhasePair (x t + (0 : PiecewisePairSpace n T).fst t)
            (z t + (0 : PiecewisePairSpace n T).snd t)))) =ᶠ[𝓝[>] 0]
      fun α : ℝ ↦ ∫ t in (0 : ℝ)..T, α⁻¹ * (Q (p₀ t + α • dg t) - Q (p₀ t)) := by
    filter_upwards [self_mem_nhdsWithin] with α _
    simp only [zero_add, PiecewisePairSpace.fst_zero, PiecewisePairSpace.snd_zero, Pi.zero_apply,
      add_zero, PiecewisePairSpace.fst_smul, PiecewisePairSpace.snd_smul, Pi.smul_apply]
    have hfun : (fun t ↦ Q (mkPhasePair (x t + α • g.fst t) (z t + α • g.snd t))) =
        fun t ↦ Q (p₀ t + α • dg t) := by ext t; rfl
    rw [hfun, ← intervalIntegral.integral_sub (hQ_int α) hQ_int0,
      ← intervalIntegral.integral_const_mul α⁻¹]
  rw [tendsto_congr' hev]
  simp only [intervalIntegral.integral_of_le hT]
  have hae_oc : (Ioc (0 : ℝ) T : Set ℝ) =ᵐ[volume] Icc 0 T := Ioc_ae_eq_Icc
  simp only [Measure.restrict_congr_set hae_oc]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L * Mg) ?_ ?_
    (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun α ↦ ?_
    have hm := ((hQ_int α).1.aestronglyMeasurable.sub hQ_int0.1.aestronglyMeasurable).const_mul α⁻¹
    rwa [Measure.restrict_congr_set hae_oc] at hm
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hpB : p₀ t ∈ closedBall 0 (Mp + Mg) := by
      rw [mem_closedBall_zero_iff]; linarith [hMp t ht]
    have hpaB : p₀ t + α • dg t ∈ closedBall 0 (Mp + Mg) := by
      rw [mem_closedBall_zero_iff]
      calc ‖p₀ t + α • dg t‖ ≤ ‖p₀ t‖ + ‖α • dg t‖ := norm_add_le _ _
        _ = ‖p₀ t‖ + α * ‖dg t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα.1]
        _ ≤ Mp + 1 * Mg := add_le_add (hMp t ht)
            (mul_le_mul hα.2.le (hMg t ht) (norm_nonneg _) zero_le_one)
        _ = Mp + Mg := by ring
    have hlip := hL _ hpaB _ hpB
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs α, abs_of_pos hα.1] at hlip
    rw [norm_mul, Real.norm_eq_abs α⁻¹, abs_of_pos (inv_pos.mpr hα.1), Real.norm_eq_abs]
    calc α⁻¹ * |Q (p₀ t + α • dg t) - Q (p₀ t)|
        ≤ α⁻¹ * (L * (α * ‖dg t‖)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hα.1.le)
      _ = L * ‖dg t‖ := by field_simp [hα.1.ne']
      _ ≤ L * Mg := mul_le_mul_of_nonneg_left (hMg t ht) hL₀
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hasRightDirDerivAt_def _ _ _ _).mp (hdir t ht)

private lemma hasFunctionalSuperdiffAt_of_piecewiseDirDeriv {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ} {x z : ℝ → PhaseVec n}
    {w : ℝ → PhasePair n} (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hdir : ∀ g : PiecewisePairSpace n T,
      HasRightDirDerivAt
        (fun u : PiecewisePairSpace n T ↦ I (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
        0 g (∫ t in (0 : ℝ)..T, (⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫))) :
    HasFunctionalSuperdiffAt I x z {l2ToWeakDual (hw.toLp w)} := by
  set φ := l2ToWeakDual (hw.toLp w)
  rw [hasFunctionalSuperdiffAt_def]
  refine ⟨singleton_nonempty φ, convex_singleton φ, isCompact_singleton, fun g ↦ ?_⟩
  let gp : PiecewisePairSpace n T :=
    PiecewisePairSpace.mkPair g.fst g.snd
      (isPiecewiseContinuousOn_of_continuousOn g.continuousOn_fst) g.isPiecewiseContinuousOn_snd
  have hg := hdir gp
  rw [hasRightDirDerivAt_def] at hg
  have hval : (∫ t in (0 : ℝ)..T, (⟪phaseFst (w t), gp.fst t⟫ + ⟪phaseSnd (w t), gp.snd t⟫)) =
      φ g := by simp [gp, φ, l2ToWeakDual_apply_integral hT hw g]
  refine ⟨φ g, ?_, by simp [IsLeast, lowerBounds]⟩
  rw [hasRightDirDerivAt_def, ← hval]; simpa [gp] using hg

/-- Pointwise gradient curve of the right-endpoint penalty $\chi(z)$ in
$\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def chiGradCurve {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (z : ℝ → PhaseVec n) : ℝ → PhasePair n :=
  fun _ ↦ mkPhasePair 0
    (∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j) • phaseBasis j)

theorem chiGradCurve_def {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (z : ℝ → PhaseVec n) :
    chiGradCurve T x₀ J xT z = fun _ ↦ mkPhasePair 0
      (∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j) • phaseBasis j) := by rfl

@[simp]
theorem chiGradCurve_apply {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (z : ℝ → PhaseVec n) (t : ℝ) :
    chiGradCurve T x₀ J xT z t = mkPhasePair 0
      (∑ j ∈ J, (x₀ j + (∫ τ in (0 : ℝ)..T, z τ j) - xT j) • phaseBasis j) := by rfl

/-- Pointwise gradient curve of the surface constraint penalty $\omega(x)$ in
$\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def omegaGradCurve {n m : ℕ} (s : PhaseVec n → PhaseVec m)
    (x : ℝ → PhaseVec n) : ℝ → PhasePair n :=
  fun t ↦ mkPhasePair
    (∑ i : Fin m, s (x t) i •
      (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (fun y ↦ s y i) (x t))) 0

theorem omegaGradCurve_def {n m : ℕ} (s : PhaseVec n → PhaseVec m) (x : ℝ → PhaseVec n) :
    omegaGradCurve s x = fun t ↦ mkPhasePair
      (∑ i : Fin m, s (x t) i •
        (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (fun y ↦ s y i) (x t))) 0 := by rfl

@[simp]
theorem omegaGradCurve_apply {n m : ℕ} (s : PhaseVec n → PhaseVec m) (x : ℝ → PhaseVec n)
    (t : ℝ) :
    omegaGradCurve s x t = mkPhasePair
      (∑ i : Fin m, s (x t) i •
        (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (fun y ↦ s y i) (x t))) 0 := by rfl

/-- Pointwise gradient curve of the integral coupling penalty $\upsilon(x, z)$ in
$\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def upsilonGradCurve {n : ℕ} (T : ℝ) (x₀ : PhaseVec n)
    (x z : ℝ → PhaseVec n) : ℝ → PhasePair n :=
  fun t ↦ mkPhasePair (x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ)
    (-(∫ τ in t..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ)))

theorem upsilonGradCurve_def {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (x z : ℝ → PhaseVec n) :
    upsilonGradCurve T x₀ x z = fun t ↦ mkPhasePair (x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ)
      (-(∫ τ in t..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ))) := by rfl

@[simp]
theorem upsilonGradCurve_apply {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (x z : ℝ → PhaseVec n)
    (t : ℝ) :
    upsilonGradCurve T x₀ x z t = mkPhasePair (x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ)
      (-(∫ τ in t..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ))) := by rfl

private lemma continuous_finset_sum_aux {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi := hf i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert his]
    exact ⟨hi.add hs_int, by rw [intervalIntegral.integral_add hi hs_int, hs_eq]⟩

/-- The constant curve `chiGradCurve` belongs to $L^2$ on $[0, T]$. -/
theorem memLp_chiGradCurve {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (z : ℝ → PhaseVec n) :
    MemLp (chiGradCurve T x₀ J xT z) 2 (volume.restrict (Icc 0 T)) :=
  (isPiecewiseContinuousOn_const _ 0 T).memLp_two

private lemma isPiecewiseContinuousOn_omegaGradCurve {n m : ℕ} {T : ℝ}
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T) :
    IsPiecewiseContinuousOn (omegaGradCurve s x) 0 T := by
  let F : PhaseVec n → PhasePair n := fun y ↦ mkPhasePair
    (∑ i : Fin m, s y i •
      (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (fun w ↦ s w i) y)) 0
  have hF : Continuous F :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_finset_sum_aux Finset.univ fun i _ ↦
        (hs i).continuous.smul ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.comp
          ((hs i).continuous_fderiv one_ne_zero))).prodMk continuous_const)
  have heq : omegaGradCurve s x = fun t ↦ F (x t) := by ext1 t; rfl
  rw [heq]
  exact pc_comp hF hx

/-- Under $C^1$ smoothness of $s$ and piecewise continuity of $x$, `omegaGradCurve s x`
belongs to $L^2$ on $[0, T]$. -/
theorem memLp_omegaGradCurve {n m : ℕ} {T : ℝ}
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T) :
    MemLp (omegaGradCurve s x) 2 (volume.restrict (Icc 0 T)) :=
  (isPiecewiseContinuousOn_omegaGradCurve hs hx).memLp_two

/-- Under piecewise continuity of $x$ and $z$, `upsilonGradCurve T x₀ x z` belongs to $L^2$
on $[0, T]$. -/
theorem memLp_upsilonGradCurve {n : ℕ} {T : ℝ} (x₀ : PhaseVec n) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T) :
    MemLp (upsilonGradCurve T x₀ x z) 2 (volume.restrict (Icc 0 T)) := by
  have hr : IsPiecewiseContinuousOn (fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ) 0 T :=
    (hx.sub (isPiecewiseContinuousOn_const x₀ 0 T)).sub
      (isPiecewiseContinuousOn_of_continuousOn (contOn_prim_zero hz))
  have hr_right : IsPiecewiseContinuousOn
      (fun t ↦ -(∫ τ in t..T, (x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ))) 0 T :=
    (isPiecewiseContinuousOn_of_continuousOn (contOn_prim_right hr)).neg
  exact (isPiecewiseContinuousOn_mkPhasePair hr hr_right).memLp_two

/-- Right-hand directional derivative of $\chi(z)$ on $P_n[0, T] \times P_n[0, T]$. -/
theorem hasRightDirDerivAt_chi_piecewise {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {z : ℝ → PhaseVec n} (hz : IsPiecewiseContinuousOn z 0 T)
    (g : PiecewisePairSpace n T) :
    HasRightDirDerivAt
      (fun u : PiecewisePairSpace n T ↦ chiFunctional T x₀ J xT (fun t ↦ z t + u.snd t))
      0 g (∫ t in (0 : ℝ)..T,
        (⟪phaseFst (chiGradCurve T x₀ J xT z t), g.fst t⟫ +
          ⟪phaseSnd (chiGradCurve T x₀ J xT z t), g.snd t⟫)) := by
  let c : Fin n → ℝ := fun j ↦ x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j
  let d : Fin n → ℝ := fun j ↦ ∫ t in (0 : ℝ)..T, g.snd t j
  have hz_j : ∀ j : Fin n, IntervalIntegrable (fun t ↦ z t j) volume 0 T := fun j ↦
    (pc_comp (EuclideanSpace.proj j).continuous hz).intervalIntegrable hT
  have hg_j : ∀ j : Fin n, IntervalIntegrable (fun t ↦ g.snd t j) volume 0 T := fun j ↦
    (pc_comp (EuclideanSpace.proj j).continuous g.isPiecewiseContinuousOn_snd).intervalIntegrable hT
  have hint_eq : (∫ t in (0 : ℝ)..T,
      (⟪phaseFst (chiGradCurve T x₀ J xT z t), g.fst t⟫ +
        ⟪phaseSnd (chiGradCurve T x₀ J xT z t), g.snd t⟫)) = ∑ j ∈ J, c j * d j := by
    have hcongr : (fun t ↦ ⟪phaseFst (chiGradCurve T x₀ J xT z t), g.fst t⟫ +
        ⟪phaseSnd (chiGradCurve T x₀ J xT z t), g.snd t⟫) =
        fun t ↦ ∑ j ∈ J, c j * g.snd t j := by
      ext t; simp [chiGradCurve_apply, sum_inner, real_inner_smul_left, c]
    rw [hcongr, (intervalIntegral_finset_sum_aux J fun j _ ↦ (hg_j j).const_mul (c j)).2]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul (c j) _
  rw [hint_eq, hasRightDirDerivAt_def]
  have hev : (fun α : ℝ ↦ α⁻¹ *
      (chiFunctional T x₀ J xT (fun t ↦ z t + (0 + α • g).snd t) -
        chiFunctional T x₀ J xT (fun t ↦ z t + (0 : PiecewisePairSpace n T).snd t))) =ᶠ[𝓝[>] 0]
      fun α : ℝ ↦ (∑ j ∈ J, c j * d j) + α * (2⁻¹ * ∑ j ∈ J, d j ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp only [chiFunctional_def, zero_add, PiecewisePairSpace.snd_zero, Pi.zero_apply, add_zero,
      PiecewisePairSpace.snd_smul, Pi.smul_apply]
    have hsum : ∀ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, (z t + α • g.snd t) j) - xT j) ^ 2 =
        (c j + α * d j) ^ 2 := by
      intro j _
      have hlin : (fun t ↦ (z t + α • g.snd t) j) = fun t ↦ z t j + α * g.snd t j := by
        ext t; simp
      rw [hlin, intervalIntegral.integral_add (hz_j j) ((hg_j j).const_mul α),
        intervalIntegral.integral_const_mul]; dsimp [c, d]; ring
    rw [Finset.sum_congr rfl hsum]
    change α⁻¹ * (2⁻¹ * ∑ j ∈ J, (c j + α * d j) ^ 2 - 2⁻¹ * ∑ j ∈ J, c j ^ 2) = _
    have hring : ∀ j ∈ J, (c j + α * d j) ^ 2 - c j ^ 2 = 2 * α * (c j * d j) + α ^ 2 * d j ^ 2 :=
      fun _ _ ↦ by ring
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hring, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp [hα.ne']
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.add
    ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const _)

/-- Singleton functional superdifferential of the right-endpoint penalty $\chi(z)$. -/
theorem hasFunctionalSuperdiffAt_chi {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {x z : ℝ → PhaseVec n} (hz : IsPiecewiseContinuousOn z 0 T) :
    HasFunctionalSuperdiffAt (fun _ w ↦ chiFunctional T x₀ J xT w) x z
      {l2ToWeakDual ((memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z))} :=
  hasFunctionalSuperdiffAt_of_piecewiseDirDeriv hT (memLp_chiGradCurve T x₀ J xT z)
    (hasRightDirDerivAt_chi_piecewise hT x₀ J xT hz)

/-- Right-hand directional derivative of $\omega(x)$ on $P_n[0, T] \times P_n[0, T]$. -/
theorem hasRightDirDerivAt_omega_piecewise {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (g : PiecewisePairSpace n T) :
    HasRightDirDerivAt
      (fun u : PiecewisePairSpace n T ↦ omegaFunctional T s (fun t ↦ x t + u.fst t))
      0 g (∫ t in (0 : ℝ)..T,
        (⟪phaseFst (omegaGradCurve s x t), g.fst t⟫ +
          ⟪phaseSnd (omegaGradCurve s x t), g.snd t⟫)) := by
  let q : PhaseVec n → ℝ := fun y ↦ 2⁻¹ * ‖s y‖ ^ 2
  have hq_eq : ∀ y, q y = ∑ i : Fin m, 2⁻¹ * (s y i) ^ 2 := fun y ↦ by
    simp [q, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hq_fderiv : ∀ y, HasFDerivAt q (∑ i : Fin m, s y i • fderiv ℝ (fun w ↦ s w i) y) y := by
    intro y
    have hterm : ∀ i : Fin m,
        HasFDerivAt (fun w ↦ 2⁻¹ * (s w i) ^ 2) (s y i • fderiv ℝ (fun w ↦ s w i) y) y := by
      intro i
      have hfd := (((hs i).differentiable one_ne_zero y).hasFDerivAt.pow 2).const_mul (2⁻¹ : ℝ)
      convert hfd using 1
      ext v; simp; ring
    have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hterm i
    have hfn : (∑ i : Fin m, fun w ↦ 2⁻¹ * (s w i) ^ 2) = q := by
      ext w; simp [hq_eq w]
    rwa [hfn] at hsum
  have hq_c1 : ContDiff ℝ 1 q := by
    rw [funext hq_eq]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((hs i).pow 2)
  let hfst_clm : PhasePair n →L[ℝ] PhaseVec n := ContinuousLinearMap.fst ℝ _ _ |>.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).toContinuousLinearMap
  have hfst_apply : ∀ p : PhasePair n, hfst_clm p = phaseFst p := fun _ ↦ rfl
  have hfst_eq : (fun p : PhasePair n ↦ phaseFst p) = hfst_clm := funext fun p ↦ (hfst_apply p).symm
  have hQ_c1 : ContDiff ℝ 1 (fun p : PhasePair n ↦ q (phaseFst p)) := by
    change ContDiff ℝ 1 (q ∘ fun p : PhasePair n ↦ phaseFst p)
    rw [hfst_eq]; exact hq_c1.comp hfst_clm.contDiff
  have hlip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ p₁ ∈ closedBall (0 : PhasePair n) R, ∀ p₂ ∈ closedBall (0 : PhasePair n) R,
        |q (phaseFst p₁) - q (phaseFst p₂)| ≤ L * ‖p₁ - p₂‖ := by
    intro R _
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhasePair n →L[ℝ] ℝ)).mp
      ((isCompact_closedBall (0 : PhasePair n) R).image
        (hQ_c1.continuous_fderiv one_ne_zero)).isBounded
    refine ⟨max C 0, le_max_right C 0, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ hQ_c1.differentiable one_ne_zero p)
      (fun p hp ↦ (mem_closedBall_zero_iff.mp (hC ⟨p, hp, rfl⟩)).trans (le_max_left C 0))
      (convex_closedBall 0 R) hp₂ hp₁
  have hmain := hasRightDirDerivAt_integral_lip hT hQ_c1.continuous hlip hx
    (isPiecewiseContinuousOn_const 0 0 T) g fun t _ ↦ by
      have hf' : HasFDerivAt (fun p : PhasePair n ↦ q (phaseFst p))
          ((∑ i : Fin m, s (x t) i • fderiv ℝ (fun w ↦ s w i) (x t)).comp hfst_clm)
          (mkPhasePair (x t) 0) := by
        change HasFDerivAt (q ∘ fun p : PhasePair n ↦ phaseFst p) _ _
        rw [hfst_eq]
        have hpt : hfst_clm (mkPhasePair (x t) 0) = x t := by rw [hfst_apply]; rfl
        have hq0 := hq_fderiv (hfst_clm (mkPhasePair (x t) 0))
        rw [hpt] at hq0
        exact hq0.comp (mkPhasePair (x t) 0) hfst_clm.hasFDerivAt
      have hsup := hasSuperdiffAt_of_hasFDerivAt hf'
      rw [hasSuperdiffAt_def] at hsup
      obtain ⟨v, hd, hl⟩ := hsup.2.2.2 (mkPhasePair (g.fst t) (g.snd t))
      have hv_eq : v = ⟪phaseFst (omegaGradCurve s x t), g.fst t⟫ +
          ⟪phaseSnd (omegaGradCurve s x t), g.snd t⟫ := by
        rcases hl with ⟨⟨_, rfl, rfl⟩, _⟩
        simp [hfst_apply, omegaGradCurve_apply, sum_inner, real_inner_smul_left]
      exact hv_eq ▸ hd
  rw [hasRightDirDerivAt_def] at hmain ⊢
  refine hmain.congr fun α ↦ ?_
  simp only [omegaFunctional_def, zero_add, PiecewisePairSpace.fst_zero, Pi.zero_apply, add_zero,
    PiecewisePairSpace.fst_smul, Pi.smul_apply, q]
  rw [← intervalIntegral.integral_const_mul (2⁻¹ : ℝ),
    ← intervalIntegral.integral_const_mul (2⁻¹ : ℝ)]; rfl

/-- Singleton functional superdifferential of the surface constraint penalty $\omega(x)$. -/
theorem hasFunctionalSuperdiffAt_omega {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T) :
    HasFunctionalSuperdiffAt (fun y _ ↦ omegaFunctional T s y) x z
      {l2ToWeakDual ((memLp_omegaGradCurve hs hx).toLp (omegaGradCurve s x))} :=
  hasFunctionalSuperdiffAt_of_piecewiseDirDeriv hT (memLp_omegaGradCurve hs hx)
    (hasRightDirDerivAt_omega_piecewise hT hs hx)

/-- Right-hand directional derivative of $\upsilon(x, z)$ on $P_n[0, T] \times P_n[0, T]$. -/
theorem hasRightDirDerivAt_upsilon_piecewise {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ : PhaseVec n) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T)
    (g : PiecewisePairSpace n T) :
    HasRightDirDerivAt
      (fun u : PiecewisePairSpace n T ↦
        upsilonFunctional T x₀ (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
      0 g (∫ t in (0 : ℝ)..T,
        (⟪phaseFst (upsilonGradCurve T x₀ x z t), g.fst t⟫ +
          ⟪phaseSnd (upsilonGradCurve T x₀ x z t), g.snd t⟫)) := by
  let r : ℝ → PhaseVec n := fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ
  let δ : ℝ → PhaseVec n := fun t ↦ g.fst t - ∫ τ in (0 : ℝ)..t, g.snd τ
  have hr : IsPiecewiseContinuousOn r 0 T :=
    (hx.sub (isPiecewiseContinuousOn_const x₀ 0 T)).sub
      (isPiecewiseContinuousOn_of_continuousOn (contOn_prim_zero hz))
  have hδ : IsPiecewiseContinuousOn δ 0 T :=
    g.isPiecewiseContinuousOn_fst.sub
      (isPiecewiseContinuousOn_of_continuousOn (contOn_prim_zero g.isPiecewiseContinuousOn_snd))
  have hr2_int := (pc_comp (F := fun v : PhaseVec n ↦ ‖v‖ ^ 2)
    (continuous_norm.pow 2) hr).intervalIntegrable hT
  have hδ2_int := (pc_comp (F := fun v : PhaseVec n ↦ ‖v‖ ^ 2)
    (continuous_norm.pow 2) hδ).intervalIntegrable hT
  have hrδ_int := (pc_inner hr hδ).intervalIntegrable hT
  have hrg₁_int := (pc_inner hr g.isPiecewiseContinuousOn_fst).intervalIntegrable hT
  have hrprim_int := (pc_inner hr (isPiecewiseContinuousOn_of_continuousOn
    (contOn_prim_zero g.isPiecewiseContinuousOn_snd))).intervalIntegrable hT
  have hprimg₂_int := (pc_inner (isPiecewiseContinuousOn_of_continuousOn (contOn_prim_right hr))
    g.isPiecewiseContinuousOn_snd).intervalIntegrable hT
  have hint_eq : (∫ t in (0 : ℝ)..T, ⟪r t, δ t⟫) = ∫ t in (0 : ℝ)..T,
      (⟪phaseFst (upsilonGradCurve T x₀ x z t), g.fst t⟫ +
        ⟪phaseSnd (upsilonGradCurve T x₀ x z t), g.snd t⟫) := by
    have hsub : (fun t ↦ ⟪r t, δ t⟫) =
        fun t ↦ ⟪r t, g.fst t⟫ - ⟪r t, ∫ τ in (0 : ℝ)..t, g.snd τ⟫ := by
      ext t; exact inner_sub_right (r t) (g.fst t) _
    rw [hsub, intervalIntegral.integral_sub hrg₁_int hrprim_int,
      fubini_inner_prim hT hr g.isPiecewiseContinuousOn_snd,
      ← intervalIntegral.integral_sub hrg₁_int hprimg₂_int]
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ by
      simp [upsilonGradCurve_apply, r, sub_eq_add_neg])
  rw [← hint_eq, hasRightDirDerivAt_def]
  have hev : (fun α : ℝ ↦ α⁻¹ *
      (upsilonFunctional T x₀ (fun t ↦ x t + (0 + α • g).fst t)
          (fun t ↦ z t + (0 + α • g).snd t) -
        upsilonFunctional T x₀ (fun t ↦ x t + (0 : PiecewisePairSpace n T).fst t)
          (fun t ↦ z t + (0 : PiecewisePairSpace n T).snd t))) =ᶠ[𝓝[>] 0]
      fun α : ℝ ↦ (∫ t in (0 : ℝ)..T, ⟪r t, δ t⟫) + α * (2⁻¹ * ∫ t in (0 : ℝ)..T, ‖δ t‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp only [upsilonFunctional_def, zero_add, PiecewisePairSpace.fst_zero,
      PiecewisePairSpace.snd_zero, Pi.zero_apply, add_zero, PiecewisePairSpace.fst_smul,
      PiecewisePairSpace.snd_smul, Pi.smul_apply]
    have hae : ∀ t ∈ uIoc 0 T,
        ‖x t + α • g.fst t - x₀ - ∫ τ in (0 : ℝ)..t, (z τ + α • g.snd τ)‖ ^ 2 =
          ‖r t‖ ^ 2 + (2 * α) * ⟪r t, δ t⟫ + α ^ 2 * ‖δ t‖ ^ 2 := by
      intro t ht; rw [uIoc_of_le hT] at ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      have hga_t : IntervalIntegrable (fun τ ↦ α • g.snd τ) volume 0 t :=
        (ii_sub g.isPiecewiseContinuousOn_snd ⟨le_rfl, hT⟩ ht').smul α
      rw [intervalIntegral.integral_add (ii_sub hz ⟨le_rfl, hT⟩ ht') hga_t,
        intervalIntegral.integral_smul]
      have hvec : x t + α • g.fst t - x₀ -
          ((∫ τ in (0 : ℝ)..t, z τ) + α • ∫ τ in (0 : ℝ)..t, g.snd τ) = r t + α • δ t := by
        dsimp [r, δ]; module
      rw [hvec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hα, inner_smul_right]
      ring
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae),
      intervalIntegral.integral_add (hr2_int.add (hrδ_int.const_mul (2 * α)))
        (hδ2_int.const_mul (α ^ 2)),
      intervalIntegral.integral_add hr2_int (hrδ_int.const_mul (2 * α)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change α⁻¹ * (2⁻¹ * (((∫ t in (0 : ℝ)..T, ‖r t‖ ^ 2) +
        (2 * α) * ∫ t in (0 : ℝ)..T, ⟪r t, δ t⟫) + α ^ 2 * ∫ t in (0 : ℝ)..T, ‖δ t‖ ^ 2) -
      2⁻¹ * ∫ t in (0 : ℝ)..T, ‖r t‖ ^ 2) = _
    field_simp [hα.ne']; ring
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.add
    ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const _)

/-- Singleton functional superdifferential of the integral coupling penalty $\upsilon(x, z)$. -/
theorem hasFunctionalSuperdiffAt_upsilon {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ : PhaseVec n) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T) :
    HasFunctionalSuperdiffAt (upsilonFunctional T x₀) x z
      {l2ToWeakDual ((memLp_upsilonGradCurve x₀ hx hz).toLp (upsilonGradCurve T x₀ x z))} :=
  hasFunctionalSuperdiffAt_of_piecewiseDirDeriv hT (memLp_upsilonGradCurve x₀ hx hz)
    (hasRightDirDerivAt_upsilon_piecewise hT x₀ hx hz)


end Papers.arxiv_2305_01781
