module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Ning, Fuqun Han, Jun Zou, "A
   direct sampling-based deep learning approach for inverse medium scattering problems",
   arXiv:2305.00250, https://arxiv.org/abs/2305.00250, DOI:
   https://doi.org/10.1088/1361-6420/ad0dba. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00250.Defs

import Papers.arxiv_2305_00250.HankelDerivatives
import Papers.arxiv_2305_00250.Injectivity
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Inhomogeneous Small-Contrast Lippmann–Schwinger Scattering Witness

Constructs a concrete, non-degenerate, inhomogeneous 2D small-contrast scatterer
`ε_r = 1 + δ · 1_{Ω₀}` supported on an off-center disk `Ω₀ = B(c₀, r₀) ⊂ B(0, 1)`
(`c₀ = (1/2, 1/4)`), proving:

* Uniform `L¹(B̄(0, 1))` integrability and bound `sup_x ∫_{B̄(0, 1)} ‖G₂(x, y)‖ dy ≤ M₀` for the
  2D Helmholtz Green's kernel `freeSpaceGreen 2 1`.
* Unconditional global Lippmann–Schwinger uniqueness across all `v₁, v₂ : Euc 2 → ℂ` for every
  measurable perturbation `Tε` supported in `B̄(0, 1)` with `‖Tε - 1‖_∞ ≤ δ` (where `δ * M₀ ≤ 1/5`),
  via `x_* = (2, 0)` observability and `ENNReal` Tonelli contraction.
* Continuous bounded scattered-field existence via Banach's fixed point theorem on
  `BoundedContinuousFunction (Euc 2) ℂ`.
* Non-vanishing of `u^s(x_*)` on `∂B(0, 2)` and non-vanishing of `nearFieldIndex` inside `B(0, 1)`
  (via `theorem1_dsmOperator_injective`), together with non-invariance of `ε_r` under
  `reflectOp`, `rotationOp (π / 3)`, and `rotationOp (discreteRotationAngle 4 2)`.

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`):
  * Section 1, Eq. (3): Lippmann–Schwinger forward scattering problem.
  * Section 3.1.1–3.1.2, Theorem 2 & Eq. (26): joint
    non-vacuity witness on a genuine inhomogeneous asymmetric scatterer.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_00250

/-! ### Uniform `L¹` integrability and bound for `freeSpaceGreen 2 1` -/

private lemma freeSpaceGreen_two_one_eq_zero_sub (x y : Euc 2) :
    freeSpaceGreen 2 1 x y = freeSpaceGreen 2 1 0 (y - x) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : (0 : Euc 2) ≠ y - x := fun h ↦ hxy (sub_eq_zero.mp h.symm).symm
    have hnorm : ‖x - y‖ = ‖(0 : Euc 2) - (y - x)‖ := by
      rw [zero_sub, norm_neg, norm_sub_rev]
    simp [freeSpaceGreen_def, hxy, hyx, hnorm]

private lemma freeSpaceGreen_two_one_zero_ae_eq :
    freeSpaceGreen 2 1 (0 : Euc 2) =ᵐ[volume]
      fun z : Euc 2 ↦ (Complex.I / 4) * Complex.hankelH1Int 0 ‖z‖ := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc 2))] with z hz
  have hz' : (0 : Euc 2) ≠ z := Ne.symm hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [freeSpaceGreen_two hz', zero_sub, norm_neg, one_mul,
    show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
    Complex.hankelH1_intCast_ofReal 0 hnorm_pos]

private lemma measurable_freeSpaceGreen_two_one_zero :
    Measurable (freeSpaceGreen 2 1 (0 : Euc 2)) := by
  refine measurable_of_continuousOn_compl_singleton (0 : Euc 2) ?_
  have heq : Set.EqOn (freeSpaceGreen 2 1 (0 : Euc 2))
      (fun z : Euc 2 ↦ (Complex.I / 4) * Complex.hankelH1 0 ((‖z‖ : ℝ) : ℂ)) {(0 : Euc 2)}ᶜ := by
    intro z hz
    have hz' : (0 : Euc 2) ≠ z := Ne.symm hz
    rw [freeSpaceGreen_two hz', zero_sub, norm_neg, one_mul]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul ?_
  have hg : Continuous (fun z : Euc 2 ↦ ((‖z‖ : ℝ) : ℂ)) := by fun_prop
  refine (Complex.analyticOnNhd_hankelH1 0).continuousOn.comp hg.continuousOn fun z hz ↦ ?_
  rw [Complex.mem_slitPlane_iff]
  exact Or.inl (by simpa using norm_pos_iff.mpr hz)

private lemma measurable_freeSpaceGreen_two_one_uncurry :
    Measurable (fun p : Euc 2 × Euc 2 ↦ freeSpaceGreen 2 1 p.1 p.2) := by
  have heq : (fun p : Euc 2 × Euc 2 ↦ freeSpaceGreen 2 1 p.1 p.2) =
      fun p : Euc 2 × Euc 2 ↦ freeSpaceGreen 2 1 0 (p.2 - p.1) := by
    ext p; exact freeSpaceGreen_two_one_eq_zero_sub p.1 p.2
  rw [heq]
  exact measurable_freeSpaceGreen_two_one_zero.comp (continuous_snd.sub continuous_fst).measurable

private lemma integrableOn_freeSpaceGreen_two_one_zero_closedBall (R : ℝ) :
    IntegrableOn (freeSpaceGreen 2 1 (0 : Euc 2)) (Metric.closedBall (0 : Euc 2) R) := by
  have hhankel : IntegrableOn (fun z : Euc 2 ↦ (Complex.I / 4) * Complex.hankelH1Int 0 ‖z‖)
      (Metric.closedBall (0 : Euc 2) R) :=
    MeasureTheory.Integrable.const_mul (Complex.integrableOn_hankelH1Int_zero_closedBall R)
      (Complex.I / 4)
  exact MeasureTheory.Integrable.congr hhankel
    (ae_restrict_of_ae freeSpaceGreen_two_one_zero_ae_eq.symm)

private lemma integrableOn_freeSpaceGreen_two_one_closedBall (x : Euc 2) (R : ℝ) :
    IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y) (Metric.closedBall (0 : Euc 2) R) := by
  have hpre : IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 (0 : Euc 2) (y - x))
      ((Homeomorph.subRight x) ⁻¹' Metric.closedBall (0 : Euc 2) (R + ‖x‖)) :=
    ((measurePreserving_sub_right (volume : Measure (Euc 2)) x).integrableOn_comp_preimage
      (Homeomorph.subRight x).measurableEmbedding).mpr
      (integrableOn_freeSpaceGreen_two_one_zero_closedBall (R + ‖x‖))
  refine MeasureTheory.IntegrableOn.congr_fun
    (MeasureTheory.IntegrableOn.mono_set hpre fun y hy ↦ ?_) (fun y _ ↦ ?_)
    measurableSet_closedBall
  · simp only [Set.mem_preimage, Homeomorph.subRight_apply, Metric.mem_closedBall,
      dist_zero_right] at hy ⊢
    exact (norm_sub_le y x).trans (by linarith)
  · exact (freeSpaceGreen_two_one_eq_zero_sub x y).symm

private lemma exists_uniform_L1_bound_freeSpaceGreen_two_one :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ x : Euc 2,
      ∫ y in Metric.closedBall (0 : Euc 2) 1, ‖freeSpaceGreen 2 1 x y‖ ≤ M₀ := by
  obtain ⟨C₁, hC₁, hbd⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  let I₃ : ℝ := ∫ z in Metric.closedBall (0 : Euc 2) 3, ‖freeSpaceGreen 2 1 (0 : Euc 2) z‖
  let V₁ : ℝ := (volume : Measure (Euc 2)).real (Metric.closedBall (0 : Euc 2) 1)
  let M₀ : ℝ := max 1 (max I₃ ((1 / 4) * C₁ * V₁))
  refine ⟨M₀, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · have hint_pre :
        IntegrableOn (fun y : Euc 2 ↦ ‖freeSpaceGreen 2 1 (0 : Euc 2) (y - x)‖)
          ((Homeomorph.subRight x) ⁻¹' Metric.closedBall (0 : Euc 2) 3) :=
      MeasureTheory.Integrable.norm
        (((measurePreserving_sub_right (volume : Measure (Euc 2)) x).integrableOn_comp_preimage
          (Homeomorph.subRight x).measurableEmbedding).mpr
          (integrableOn_freeSpaceGreen_two_one_zero_closedBall 3))
    have hset : Metric.closedBall (0 : Euc 2) 1 ⊆
        (Homeomorph.subRight x) ⁻¹' Metric.closedBall (0 : Euc 2) 3 := fun y hy ↦ by
      simp only [Set.mem_preimage, Homeomorph.subRight_apply, Metric.mem_closedBall,
        dist_zero_right] at hy ⊢
      exact (norm_sub_le y x).trans (by linarith)
    have hcongr : ∫ y in Metric.closedBall (0 : Euc 2) 1, ‖freeSpaceGreen 2 1 x y‖ =
        ∫ y in Metric.closedBall (0 : Euc 2) 1, ‖freeSpaceGreen 2 1 (0 : Euc 2) (y - x)‖ :=
      setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by
        rw [freeSpaceGreen_two_one_eq_zero_sub]
    have hmono :
        ∫ y in Metric.closedBall (0 : Euc 2) 1, ‖freeSpaceGreen 2 1 (0 : Euc 2) (y - x)‖ ≤
          ∫ y in (Homeomorph.subRight x) ⁻¹' Metric.closedBall (0 : Euc 2) 3,
            ‖freeSpaceGreen 2 1 (0 : Euc 2) (y - x)‖ :=
      setIntegral_mono_set hint_pre (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ h ↦ hset h)
    have hchg :
        ∫ y in (Homeomorph.subRight x) ⁻¹' Metric.closedBall (0 : Euc 2) 3,
            ‖freeSpaceGreen 2 1 (0 : Euc 2) (y - x)‖ = I₃ :=
      (measurePreserving_sub_right (volume : Measure (Euc 2)) x).setIntegral_preimage_emb
        (Homeomorph.subRight x).measurableEmbedding
        (fun z ↦ ‖freeSpaceGreen 2 1 (0 : Euc 2) z‖) (Metric.closedBall (0 : Euc 2) 3)
    rw [hcongr]
    exact (hmono.trans_eq hchg).trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hx
    have hpt : ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        ‖freeSpaceGreen 2 1 x y‖ ≤ (1 / 4) * C₁ := fun y hy ↦ by
      have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hge1 : 1 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      have hne : x ≠ y := fun h ↦ by subst h; simp at hge1; linarith
      have hpos : 0 < ‖x - y‖ := by linarith
      rw [freeSpaceGreen_two hne, one_mul,
        show (0 : ℂ) = ((0 : ℤ) : ℂ) from Int.cast_zero.symm,
        Complex.hankelH1_intCast_ofReal 0 hpos, norm_mul,
        show ‖Complex.I / 4‖ = (1 / 4 : ℝ) by simp]
      have hpow : ‖x - y‖ ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
      calc (1 / 4 : ℝ) * ‖Complex.hankelH1Int 0 ‖x - y‖‖
          ≤ (1 / 4) * (C₁ * ‖x - y‖ ^ (-(1 / 2 : ℝ))) := by gcongr; exact hbd _ hge1
        _ ≤ (1 / 4) * (C₁ * 1) := by gcongr
        _ = (1 / 4) * C₁ := by ring
    have hle : ∫ y in Metric.closedBall (0 : Euc 2) 1, ‖freeSpaceGreen 2 1 x y‖ ≤
        ∫ _ in Metric.closedBall (0 : Euc 2) 1, ((1 / 4) * C₁ : ℝ) :=
      setIntegral_mono_on
        (MeasureTheory.Integrable.norm (integrableOn_freeSpaceGreen_two_one_closedBall x 1))
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        measurableSet_closedBall hpt
    have hconst :
        ∫ _ in Metric.closedBall (0 : Euc 2) 1, ((1 / 4) * C₁ : ℝ) = (1 / 4) * C₁ * V₁ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (hle.trans_eq hconst).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### Global Lippmann–Schwinger uniqueness under small contrast on `B̄(0, 1)` -/

private lemma exists_pos_lower_bound_freeSpaceGreen_two_one_obs :
    ∃ cStar : ℝ, 0 < cStar ∧ ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
      cStar ≤ ‖freeSpaceGreen 2 1 (!₂[2, 0] : Euc 2) y‖ := by
  let f : ℝ → ℝ := fun t ↦ ‖(Complex.I / 4) * Complex.hankelH1 0 (t : ℂ)‖
  have hf_cont : ContinuousOn f (Icc (1 : ℝ) 3) := by
    refine ContinuousOn.norm (continuousOn_const.mul ?_)
    have hg : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    exact (Complex.analyticOnNhd_hankelH1 0).continuousOn.comp hg.continuousOn fun t ht ↦ by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl (by simpa using (by linarith [ht.1] : 0 < t))
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num, by norm_num⟩ hf_cont
  have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
  have hf_pos : 0 < f t₀ := by
    refine norm_pos_iff.mpr (mul_ne_zero ?_ ?_)
    · simp [div_eq_mul_inv, Complex.I_ne_zero]
    · exact hankelH1_ne_zero_of_pos 0 ht₀_pos
  refine ⟨f t₀, hf_pos, fun y hy ↦ ?_⟩
  have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hx0_norm : ‖(!₂[2, 0] : Euc 2)‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hlo : 1 ≤ ‖(!₂[2, 0] : Euc 2) - y‖ := by
    have := norm_sub_norm_le (!₂[2, 0] : Euc 2) y
    linarith
  have hhi : ‖(!₂[2, 0] : Euc 2) - y‖ ≤ 3 := by
    have := norm_sub_le (!₂[2, 0] : Euc 2) y
    linarith
  have hne : (!₂[2, 0] : Euc 2) ≠ y := fun h ↦ by subst h; simp at hlo; linarith
  rw [freeSpaceGreen_two hne, one_mul]
  exact hmin ⟨hlo, hhi⟩

private lemma uniqueness_of_small_contrast_supported_closedBall
    {M₀ δ : ℝ} (_hM₀ : 0 < M₀) (hδ_nonneg : 0 ≤ δ) (hδM : δ * M₀ ≤ 1 / 5)
    (hL1 : ∀ x : Euc 2,
      ∫ y in Metric.closedBall (0 : Euc 2) 1, ‖freeSpaceGreen 2 1 x y‖ ≤ M₀)
    {Tε : Euc 2 → ℝ} (_hTε_meas : Measurable Tε)
    (hTε_supp : ∀ y ∉ Metric.closedBall (0 : Euc 2) 1, Tε y = 1)
    (hTε_bd : ∀ y : Euc 2, |Tε y - 1| ≤ δ)
    (ui v₁ v₂ : Euc 2 → ℂ)
    (hv₁ : IsLippmannSchwingerSolution 1 Tε ui v₁)
    (hv₂ : IsLippmannSchwingerSolution 1 Tε ui v₂) :
    v₁ = v₂ := by
  let B : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  let w : Euc 2 → ℂ := v₁ - v₂
  let Iw : Euc 2 → ℂ := fun y ↦ ((Tε y - 1 : ℝ) : ℂ) * w y
  have hw_eq : ∀ z : Euc 2,
      IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 z y * Iw y) B ∧
      w z = ∫ y in B, freeSpaceGreen 2 1 z y * Iw y := by
    intro z
    obtain ⟨hint1, heq1⟩ := (isLippmannSchwingerSolution_def 1 Tε ui v₁).mp hv₁ z
    obtain ⟨hint2, heq2⟩ := (isLippmannSchwingerSolution_def 1 Tε ui v₂).mp hv₂ z
    have hint_diff : Integrable (fun y : Euc 2 ↦ freeSpaceGreen 2 1 z y * Iw y) volume := by
      have heq_fun : (fun y : Euc 2 ↦ freeSpaceGreen 2 1 z y * Iw y) =
          fun y ↦
            freeSpaceGreen 2 1 z y * inducedCurrentDensity Tε (ui + v₁) y -
              freeSpaceGreen 2 1 z y * inducedCurrentDensity Tε (ui + v₂) y := by
        ext y
        simp only [Iw, w, inducedCurrentDensity_def, Pi.add_apply, Pi.sub_apply]
        ring
      rw [heq_fun]
      exact MeasureTheory.Integrable.sub hint1 hint2
    refine ⟨MeasureTheory.Integrable.integrableOn hint_diff, ?_⟩
    have hsub_int : w z =
        ∫ y : Euc 2, freeSpaceGreen 2 1 z y * Iw y := by
      dsimp only [w, Pi.sub_apply]
      rw [heq1, heq2, show ((1 ^ 2 : ℝ) : ℂ) = 1 by norm_num, one_mul, one_mul,
        ← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [Iw, w, inducedCurrentDensity_def, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hsub_int]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp [Iw, hTε_supp y hy]
  obtain ⟨cStar, hcStar, hcStar_le⟩ := exists_pos_lower_bound_freeSpaceGreen_two_one_obs
  have hIw_int : IntegrableOn Iw B := by
    have hobs := (hw_eq (!₂[2, 0] : Euc 2)).1
    have hg_cont : ContinuousOn
        (fun y : Euc 2 ↦ (freeSpaceGreen 2 1 (!₂[2, 0] : Euc 2) y)⁻¹) B := by
      refine ContinuousOn.inv₀ ?_ fun y hy ↦ by
        exact norm_pos_iff.mp (lt_of_lt_of_le hcStar (hcStar_le y hy))
      have heq : Set.EqOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 (!₂[2, 0] : Euc 2) y)
          (fun y : Euc 2 ↦
            (Complex.I / 4) * Complex.hankelH1 0 ((‖(!₂[2, 0] : Euc 2) - y‖ : ℝ) : ℂ)) B := by
        intro y hy
        have hpos : 0 < ‖(!₂[2, 0] : Euc 2) - y‖ := by
          by_contra h0
          push Not at h0
          have heq0 : (!₂[2, 0] : Euc 2) = y := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0
            (norm_nonneg _)))
          have := hcStar_le y hy
          rw [← heq0, freeSpaceGreen_self, norm_zero] at this
          linarith
        have hne : (!₂[2, 0] : Euc 2) ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hpos)
        dsimp only
        rw [freeSpaceGreen_two hne, one_mul]
      refine ContinuousOn.congr ?_ heq
      refine continuousOn_const.mul ?_
      have hg : Continuous (fun y : Euc 2 ↦ ((‖(!₂[2, 0] : Euc 2) - y‖ : ℝ) : ℂ)) := by fun_prop
      refine (Complex.analyticOnNhd_hankelH1 0).continuousOn.comp hg.continuousOn fun y hy ↦ ?_
      rw [Complex.mem_slitPlane_iff]
      refine Or.inl ?_
      simpa using norm_pos_iff.mpr (fun h0 ↦ by
        have heq0 : (!₂[2, 0] : Euc 2) = y := sub_eq_zero.mp h0
        have := hcStar_le y hy
        rw [← heq0, freeSpaceGreen_self, norm_zero] at this
        linarith)
    have hmul := MeasureTheory.Integrable.bdd_mul hobs
      (hg_cont.aestronglyMeasurable measurableSet_closedBall)
      ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall fun y hy ↦ by
        rw [norm_inv]
        exact inv_anti₀ hcStar (hcStar_le y hy)))
    refine MeasureTheory.Integrable.congr hmul ((ae_restrict_iff' measurableSet_closedBall).mpr
      (Eventually.of_forall fun y hy ↦ ?_))
    have hne0 : freeSpaceGreen 2 1 (!₂[2, 0] : Euc 2) y ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hcStar (hcStar_le y hy))
    simp [inv_mul_cancel_left₀ hne0]
  let μB : Measure (Euc 2) := (volume : Measure (Euc 2)).restrict B
  let J : ℝ≥0∞ := ∫⁻ y : Euc 2, ‖Iw y‖ₑ ∂μB
  have hJ_lt_top : J < ⊤ := hIw_int.2
  have hIw_meas : AEStronglyMeasurable Iw μB := hIw_int.1
  have hpt_enorm : ∀ z : Euc 2,
      ‖Iw z‖ₑ ≤ ENNReal.ofReal δ * ∫⁻ y : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ * ‖Iw y‖ₑ ∂μB := by
    intro z
    have hbd_z : ‖Iw z‖ₑ ≤ ENNReal.ofReal δ * ‖w z‖ₑ := by
      have h1 : ‖Iw z‖ ≤ δ * ‖w z‖ := by
        dsimp only [Iw]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hTε_bd z) (norm_nonneg _)
      calc ‖Iw z‖ₑ = ENNReal.ofReal ‖Iw z‖ := (ofReal_norm (Iw z)).symm
        _ ≤ ENNReal.ofReal (δ * ‖w z‖) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal δ * ENNReal.ofReal ‖w z‖ := ENNReal.ofReal_mul hδ_nonneg
        _ = ENNReal.ofReal δ * ‖w z‖ₑ := by rw [ofReal_norm]
    have hw_z : ‖w z‖ₑ ≤ ∫⁻ y : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ * ‖Iw y‖ₑ ∂μB := by
      have h1 : ‖w z‖ ≤ ∫ y : Euc 2, ‖freeSpaceGreen 2 1 z y * Iw y‖ ∂μB := by
        rw [(hw_eq z).2]
        exact norm_integral_le_integral_norm _
      calc ‖w z‖ₑ = ENNReal.ofReal ‖w z‖ := (ofReal_norm (w z)).symm
        _ ≤ ENNReal.ofReal (∫ y : Euc 2, ‖freeSpaceGreen 2 1 z y * Iw y‖ ∂μB) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ∫⁻ y : Euc 2, ‖freeSpaceGreen 2 1 z y * Iw y‖ₑ ∂μB :=
            ofReal_integral_norm_eq_lintegral_eNorm (hw_eq z).1
        _ = ∫⁻ y : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ * ‖Iw y‖ₑ ∂μB := by
            refine lintegral_congr fun y ↦ ?_
            rw [eNorm_mul]
    exact hbd_z.trans (mul_le_mul_of_nonneg_left hw_z bot_le)
  have hmeas_prod :
      AEMeasurable (fun p : Euc 2 × Euc 2 ↦ ‖freeSpaceGreen 2 1 p.1 p.2‖ₑ * ‖Iw p.2‖ₑ)
        (μB.prod μB) := by
    have h1 : Measurable (fun p : Euc 2 × Euc 2 ↦ ‖freeSpaceGreen 2 1 p.1 p.2‖ₑ) :=
      measurable_freeSpaceGreen_two_one_uncurry.eNorm
    have h2 : AEMeasurable (fun p : Euc 2 × Euc 2 ↦ ‖Iw p.2‖ₑ) (μB.prod μB) :=
      hIw_meas.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact h1.aemeasurable.mul h2
  have hJ_le : J ≤ ENNReal.ofReal (1 / 5) * J := by
    calc J = ∫⁻ z : Euc 2, ‖Iw z‖ₑ ∂μB := rfl
      _ ≤ ∫⁻ z : Euc 2,
            ENNReal.ofReal δ * ∫⁻ y : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ * ‖Iw y‖ₑ ∂μB ∂μB :=
          lintegral_mono hpt_enorm
      _ = ENNReal.ofReal δ *
            ∫⁻ z : Euc 2, ∫⁻ y : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ * ‖Iw y‖ₑ ∂μB ∂μB :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal δ *
            ∫⁻ y : Euc 2, ∫⁻ z : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ * ‖Iw y‖ₑ ∂μB ∂μB := by
          rw [lintegral_lintegral_swap hmeas_prod]
      _ = ENNReal.ofReal δ *
            ∫⁻ y : Euc 2, (∫⁻ z : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ ∂μB) * ‖Iw y‖ₑ ∂μB := by
          congr 1
          refine lintegral_congr fun y ↦ ?_
          exact lintegral_mul_const' _ _ eNorm_ne_top
      _ ≤ ENNReal.ofReal δ * ∫⁻ y : Euc 2, ENNReal.ofReal M₀ * ‖Iw y‖ₑ ∂μB := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono fun y ↦ ?_) bot_le
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          have hcomm :
              (∫⁻ z : Euc 2, ‖freeSpaceGreen 2 1 z y‖ₑ ∂μB) =
                ∫⁻ z : Euc 2, ‖freeSpaceGreen 2 1 y z‖ₑ ∂μB := by
            refine lintegral_congr fun z ↦ ?_
            rw [freeSpaceGreen_comm]
          rw [hcomm, ← ofReal_integral_norm_eq_lintegral_eNorm
            (integrableOn_freeSpaceGreen_two_one_closedBall y 1)]
          exact ENNReal.ofReal_le_ofReal (hL1 y)
      _ = ENNReal.ofReal δ * (ENNReal.ofReal M₀ * J) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (δ * M₀) * J := by
          rw [← mul_assoc, ENNReal.ofReal_mul hδ_nonneg]
      _ ≤ ENNReal.ofReal (1 / 5) * J :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hδM) bot_le
  have hJ_zero : J = 0 := by
    have htoReal : J.toReal ≤ (ENNReal.ofReal (1 / 5) * J).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ_lt_top.ne) hJ_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htoReal
    have hzeroR : J.toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff J).mp hzeroR |>.resolve_right hJ_lt_top.ne
  have hIw_ae0 : Iw =ᵐ[μB] 0 := by
    have h0 : ∀ᵐ y ∂μB, ‖Iw y‖ₑ = 0 := (lintegral_eq_zero_iff' hIw_meas.eNorm).mp hJ_zero
    filter_upwards [h0] with y hy
    simpa [eNorm_eq_zero] using hy
  ext z
  have hz0 : w z = 0 := by
    rw [(hw_eq z).2]
    change ∫ y : Euc 2, freeSpaceGreen 2 1 z y * Iw y ∂μB = 0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hIw_ae0] with y hy
    simp only [Pi.zero_apply] at hy ⊢
    rw [hy, mul_zero]
  exact sub_eq_zero.mp hz0

/-! ### Continuous fixed-point scattered field existence -/

private lemma integrable_freeSpaceGreen_two_one_mul_bdd
    {Tε : Euc 2 → ℝ} (hTε_meas : Measurable Tε)
    (hTε_supp : ∀ y ∉ Metric.closedBall (0 : Euc 2) 1, Tε y = 1)
    {ui g : Euc 2 → ℂ} (hui_meas : Measurable ui) (hg_meas : Measurable g)
    {C : ℝ} (hbd : ∀ y : Euc 2, ‖((Tε y - 1 : ℝ) : ℂ) * (ui y + g y)‖ ≤ C)
    (x : Euc 2) :
    Integrable
      (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + g y)))
      volume := by
  have hintB :
      IntegrableOn
        (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + g y)))
        (Metric.closedBall (0 : Euc 2) 1) := by
    have hF_meas : Measurable (fun y : Euc 2 ↦ ((Tε y - 1 : ℝ) : ℂ) * (ui y + g y)) :=
      (Complex.continuous_ofReal.measurable.comp (hTε_meas.sub measurable_const)).mul
        (hui_meas.add hg_meas)
    have hmul := MeasureTheory.Integrable.bdd_mul
      (integrableOn_freeSpaceGreen_two_one_closedBall x 1)
      hF_meas.aestronglyMeasurable (Eventually.of_forall hbd)
    exact MeasureTheory.IntegrableOn.congr_fun hmul (fun y _ ↦ mul_comm _ _)
      measurableSet_closedBall
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hintB
  intro y hy
  by_contra hyB
  simp [hTε_supp y hyB] at hy

private lemma continuous_lippmannSchwingerMapFun
    {Tε : Euc 2 → ℝ} (hTε_meas : Measurable Tε)
    {ui : Euc 2 → ℂ} (hui_cont : Continuous ui) (hui_bd : ∀ y : Euc 2, ‖ui y‖ ≤ 1)
    {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hTε_bd : ∀ y : Euc 2, |Tε y - 1| ≤ δ)
    (f : BoundedContinuousFunction (Euc 2) ℂ) :
    Continuous (fun x : Euc 2 ↦
      ∫ y in Metric.closedBall (0 : Euc 2) 1,
        freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + f y))) := by
  let B : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  let F : Euc 2 → ℂ := fun y ↦ ((Tε y - 1 : ℝ) : ℂ) * (ui y + f y)
  have hF_meas : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp (hTε_meas.sub measurable_const)).mul
      (hui_cont.measurable.add f.continuous.measurable)
  have hF_bd : ∀ y : Euc 2, ‖F y‖ ≤ δ * (1 + ‖f‖) := fun y ↦ by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hTε_bd y) ((norm_add_le _ _).trans (add_le_add (hui_bd y)
      (f.norm_coe_le_norm y))) (norm_nonneg _) hδ_nonneg
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := ‖x₀‖ + 3
  let Kloc : Euc 2 → ℂ :=
    (Metric.closedBall (0 : Euc 2) R).indicator (freeSpaceGreen 2 1 (0 : Euc 2))
  have hKloc_int : Integrable Kloc volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_freeSpaceGreen_two_one_zero_closedBall R)
  have hTtend := hKloc_int.tendsto_integral_norm_translate_sub (c := fun x : Euc 2 ↦ x)
    (b := x₀) (l := 𝓝 x₀) tendsto_id
  have hTtend_mul :
      Tendsto (fun x : Euc 2 ↦
          (δ * (1 + ‖f‖)) * ∫ z : Euc 2, ‖Kloc (z - x) - Kloc (z - x₀)‖)
        (𝓝 x₀) (𝓝 0) := by
    simpa using hTtend.const_mul (δ * (1 + ‖f‖))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' ?_ ?_ hTtend_mul
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    have hK_eq : ∀ {w : Euc 2} (_hw : ‖w - x₀‖ < 1), ∀ y ∈ B,
        freeSpaceGreen 2 1 w y = Kloc (y - w) := fun {w} hw y hy ↦ by
      have hy1 : ‖y‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
      have hyw : y - w ∈ Metric.closedBall (0 : Euc 2) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖y - w‖ = ‖(y - x₀) - (w - x₀)‖ := by congr 1; abel
        have h2 : ‖y - x₀‖ ≤ 1 + ‖x₀‖ := (norm_sub_le y x₀).trans (by linarith)
        have h3 : ‖(y - x₀) - (w - x₀)‖ ≤ ‖y - x₀‖ + ‖w - x₀‖ := norm_sub_le _ _
        linarith
      dsimp only [Kloc]
      rw [freeSpaceGreen_two_one_eq_zero_sub, Set.indicator_of_mem hyw]
    have hint_x : IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y * F y) B := by
      have hmul := MeasureTheory.Integrable.bdd_mul
        (integrableOn_freeSpaceGreen_two_one_closedBall x 1)
        hF_meas.aestronglyMeasurable (Eventually.of_forall hF_bd)
      exact MeasureTheory.IntegrableOn.congr_fun hmul (fun y _ ↦ mul_comm _ _)
        measurableSet_closedBall
    have hint_x₀ : IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x₀ y * F y) B := by
      have hmul := MeasureTheory.Integrable.bdd_mul
        (integrableOn_freeSpaceGreen_two_one_closedBall x₀ 1)
        hF_meas.aestronglyMeasurable (Eventually.of_forall hF_bd)
      exact MeasureTheory.IntegrableOn.congr_fun hmul (fun y _ ↦ mul_comm _ _)
        measurableSet_closedBall
    have hx_dist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx₀_dist : ‖x₀ - x₀‖ < 1 := by simp
    have hdiff_eq :
        (∫ y in B, freeSpaceGreen 2 1 x y * F y) - (∫ y in B, freeSpaceGreen 2 1 x₀ y * F y) =
          ∫ y in B, (Kloc (y - x) - Kloc (y - x₀)) * F y := by
      rw [← integral_sub hint_x hint_x₀]
      refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      rw [hK_eq hx_dist y hy, hK_eq hx₀_dist y hy, sub_mul]
    rw [hdiff_eq]
    have hint_diff : Integrable (fun z : Euc 2 ↦ ‖Kloc (z - x) - Kloc (z - x₀)‖) volume := by
      have h1 : Integrable (fun z : Euc 2 ↦ Kloc (z - x)) volume :=
        (measurePreserving_sub_right (volume : Measure (Euc 2)) x).integrable_comp_emb
          (Homeomorph.subRight x).measurableEmbedding |>.mpr hKloc_int
      have h2 : Integrable (fun z : Euc 2 ↦ Kloc (z - x₀)) volume :=
        (measurePreserving_sub_right (volume : Measure (Euc 2)) x₀).integrable_comp_emb
          (Homeomorph.subRight x₀).measurableEmbedding |>.mpr hKloc_int
      exact MeasureTheory.Integrable.norm (MeasureTheory.Integrable.sub h1 h2)
    have hint_sub : IntegrableOn (fun y : Euc 2 ↦ ‖(Kloc (y - x) - Kloc (y - x₀)) * F y‖) B :=
      MeasureTheory.Integrable.norm (MeasureTheory.IntegrableOn.congr_fun
        (MeasureTheory.Integrable.sub hint_x hint_x₀)
        (fun y hy ↦ by rw [Pi.sub_apply, hK_eq hx_dist y hy, hK_eq hx₀_dist y hy, sub_mul])
        measurableSet_closedBall)
    calc ‖∫ y in B, (Kloc (y - x) - Kloc (y - x₀)) * F y‖
        ≤ ∫ y in B, ‖(Kloc (y - x) - Kloc (y - x₀)) * F y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in B, (δ * (1 + ‖f‖)) * ‖Kloc (y - x) - Kloc (y - x₀)‖ := by
          refine setIntegral_mono_on hint_sub
            (MeasureTheory.Integrable.integrableOn
              (MeasureTheory.Integrable.const_mul hint_diff _))
            measurableSet_closedBall fun y _ ↦ ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hF_bd y) (norm_nonneg _)
      _ = (δ * (1 + ‖f‖)) * ∫ y in B, ‖Kloc (y - x) - Kloc (y - x₀)‖ :=
          integral_const_mul _ _
      _ ≤ (δ * (1 + ‖f‖)) * ∫ z : Euc 2, ‖Kloc (z - x) - Kloc (z - x₀)‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_diff (Eventually.of_forall fun _ ↦ norm_nonneg _))
            (mul_nonneg hδ_nonneg (by linarith [norm_nonneg f]))

private lemma exists_solution_of_small_contrast_supported_closedBall
    {M₀ δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδM : δ * M₀ ≤ 1 / 5)
    (hL1 : ∀ x : Euc 2,
      ∫ y in Metric.closedBall (0 : Euc 2) 1, ‖freeSpaceGreen 2 1 x y‖ ≤ M₀)
    {Tε : Euc 2 → ℝ} (hTε_meas : Measurable Tε)
    (hTε_supp : ∀ y ∉ Metric.closedBall (0 : Euc 2) 1, Tε y = 1)
    (hTε_bd : ∀ y : Euc 2, |Tε y - 1| ≤ δ)
    {ui : Euc 2 → ℂ} (hui_cont : Continuous ui) (hui_bd : ∀ y : Euc 2, ‖ui y‖ ≤ 1) :
    ∃ us : Euc 2 → ℂ, Continuous us ∧ (∀ y : Euc 2, ‖us y‖ ≤ 1 / 4) ∧
      IsLippmannSchwingerSolution 1 Tε ui us := by
  let B : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  let TmapFun : BoundedContinuousFunction (Euc 2) ℂ → Euc 2 → ℂ := fun f x ↦
    ∫ y in B, freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + f y))
  have hTmap_bd : ∀ (f : BoundedContinuousFunction (Euc 2) ℂ) (x : Euc 2),
      ‖TmapFun f x‖ ≤ (1 / 5) * (1 + ‖f‖) := by
    intro f x
    have hint := MeasureTheory.Integrable.integrableOn (s := B)
      (integrable_freeSpaceGreen_two_one_mul_bdd hTε_meas hTε_supp hui_cont.measurable
        f.continuous.measurable (C := δ * (1 + ‖f‖)) (fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hTε_bd y) ((norm_add_le _ _).trans (add_le_add (hui_bd y)
            (f.norm_coe_le_norm y))) (norm_nonneg _) hδ_nonneg) x)
    have hbound : ∫ y in B, ‖freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + f y))‖ ≤
        ∫ y in B, (δ * (1 + ‖f‖)) * ‖freeSpaceGreen 2 1 x y‖ := by
      refine setIntegral_mono_on (MeasureTheory.Integrable.norm hint)
        (MeasureTheory.Integrable.const_mul
          (MeasureTheory.Integrable.norm (integrableOn_freeSpaceGreen_two_one_closedBall x 1)) _)
        measurableSet_closedBall fun y _ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (δ * (1 + ‖f‖))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hTε_bd y) ((norm_add_le _ _).trans (add_le_add (hui_bd y)
          (f.norm_coe_le_norm y))) (norm_nonneg _) hδ_nonneg)
        (norm_nonneg _)
    calc ‖TmapFun f x‖
        ≤ ∫ y in B, ‖freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + f y))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ (δ * (1 + ‖f‖)) * ∫ y in B, ‖freeSpaceGreen 2 1 x y‖ := by
          simpa [integral_const_mul] using hbound
      _ ≤ (δ * (1 + ‖f‖)) * M₀ :=
          mul_le_mul_of_nonneg_left (hL1 x) (mul_nonneg hδ_nonneg (by linarith [norm_nonneg f]))
      _ = (δ * M₀) * (1 + ‖f‖) := by ring
      _ ≤ (1 / 5) * (1 + ‖f‖) :=
          mul_le_mul_of_nonneg_right hδM (by linarith [norm_nonneg f])
  let Tmap : BoundedContinuousFunction (Euc 2) ℂ → BoundedContinuousFunction (Euc 2) ℂ :=
    fun f ↦
      BoundedContinuousFunction.ofNormedAddCommGroup (TmapFun f)
        (continuous_lippmannSchwingerMapFun hTε_meas hui_cont hui_bd hδ_nonneg hTε_bd f)
        ((1 / 5) * (1 + ‖f‖)) (hTmap_bd f)
  have hTmap_coe : ∀ (f : BoundedContinuousFunction (Euc 2) ℂ) (x : Euc 2),
      Tmap f x = TmapFun f x := fun _ _ ↦ rfl
  let K : ℝ≥0 := ⟨1 / 5, by norm_num⟩
  have hK_coe : (K : ℝ) = 1 / 5 := rfl
  have hK : K < 1 := NNReal.coe_lt_coe.mp (by rw [hK_coe]; norm_num)
  have hContr : ContractingWith K Tmap := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    rw [BoundedContinuousFunction.dist_le (C := (K : ℝ) * dist f₁ f₂)
      (mul_nonneg K.2 dist_nonneg)]
    intro x
    rw [dist_eq_norm, hTmap_coe, hTmap_coe]
    have hint1 := MeasureTheory.Integrable.integrableOn (s := B)
      (integrable_freeSpaceGreen_two_one_mul_bdd hTε_meas hTε_supp hui_cont.measurable
        f₁.continuous.measurable (C := δ * (1 + ‖f₁‖)) (fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hTε_bd y) ((norm_add_le _ _).trans (add_le_add (hui_bd y)
            (f₁.norm_coe_le_norm y))) (norm_nonneg _) hδ_nonneg) x)
    have hint2 := MeasureTheory.Integrable.integrableOn (s := B)
      (integrable_freeSpaceGreen_two_one_mul_bdd hTε_meas hTε_supp hui_cont.measurable
        f₂.continuous.measurable (C := δ * (1 + ‖f₂‖)) (fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hTε_bd y) ((norm_add_le _ _).trans (add_le_add (hui_bd y)
            (f₂.norm_coe_le_norm y))) (norm_nonneg _) hδ_nonneg) x)
    have hdiff : TmapFun f₁ x - TmapFun f₂ x =
        ∫ y in B, freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (f₁ y - f₂ y)) := by
      dsimp only [TmapFun]
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_
      ring
    have hint_diff : IntegrableOn
        (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (f₁ y - f₂ y))) B :=
      MeasureTheory.IntegrableOn.congr_fun (MeasureTheory.Integrable.sub hint1 hint2)
        (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_closedBall
    rw [hdiff]
    calc ‖∫ y in B, freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (f₁ y - f₂ y))‖
        ≤ ∫ y in B, ‖freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (f₁ y - f₂ y))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in B, (δ * dist f₁ f₂) * ‖freeSpaceGreen 2 1 x y‖ := by
          refine setIntegral_mono_on (MeasureTheory.Integrable.norm hint_diff)
            (MeasureTheory.Integrable.const_mul
              (MeasureTheory.Integrable.norm (integrableOn_freeSpaceGreen_two_one_closedBall x 1))
              _)
            measurableSet_closedBall fun y _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (δ * dist f₁ f₂)]
          have hfy : ‖f₁ y - f₂ y‖ ≤ dist f₁ f₂ := by
            rw [← dist_eq_norm]
            exact BoundedContinuousFunction.dist_coe_le_dist y
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hTε_bd y) hfy (norm_nonneg _) hδ_nonneg) (norm_nonneg _)
      _ = (δ * dist f₁ f₂) * ∫ y in B, ‖freeSpaceGreen 2 1 x y‖ := integral_const_mul _ _
      _ ≤ (δ * dist f₁ f₂) * M₀ :=
          mul_le_mul_of_nonneg_left (hL1 x) (mul_nonneg hδ_nonneg dist_nonneg)
      _ = (δ * M₀) * dist f₁ f₂ := by ring
      _ ≤ (K : ℝ) * dist f₁ f₂ :=
          mul_le_mul_of_nonneg_right (hδM.trans (by rw [hK_coe])) dist_nonneg
  let uFix : BoundedContinuousFunction (Euc 2) ℂ := hContr.fixedPoint Tmap
  have hfix : Tmap uFix = uFix := hContr.fixedPoint_isFixedPt
  have huFix_norm : ‖uFix‖ ≤ 1 / 4 := by
    have hdist0 := hContr.dist_fixedPoint_le 0
    have hT0 : ‖Tmap 0‖ ≤ 1 / 5 := by
      refine BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by norm_num) _ |>.trans ?_
      simp
    have hK_val : (1 - (K : ℝ)) = 4 / 5 := by rw [hK_coe]; norm_num
    rw [dist_zero_left, dist_zero_left, hK_val] at hdist0
    calc ‖uFix‖ ≤ ‖Tmap 0‖ / (4 / 5) := hdist0
      _ ≤ (1 / 5) / (4 / 5) := by gcongr
      _ = 1 / 4 := by norm_num
  refine ⟨uFix, uFix.continuous, fun y ↦ (uFix.norm_coe_le_norm y).trans huFix_norm, ?_⟩
  rw [isLippmannSchwingerSolution_def]
  intro x
  have hint_full : Integrable
      (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y * inducedCurrentDensity Tε (ui + uFix) y)
      volume := by
    have heq : (fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y * inducedCurrentDensity Tε (ui + uFix) y) =
        fun y : Euc 2 ↦ freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + uFix y)) := by
      ext y; simp [inducedCurrentDensity_def]
    rw [heq]
    exact integrable_freeSpaceGreen_two_one_mul_bdd hTε_meas hTε_supp hui_cont.measurable
      uFix.continuous.measurable (C := δ * (1 + ‖uFix‖)) (fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hTε_bd y) ((norm_add_le _ _).trans (add_le_add (hui_bd y)
          (uFix.norm_coe_le_norm y))) (norm_nonneg _) hδ_nonneg) x
  refine ⟨hint_full, ?_⟩
  have hval := congrArg (fun f : BoundedContinuousFunction (Euc 2) ℂ ↦ f x) hfix.symm
  rw [hTmap_coe] at hval
  rw [hval, show ((1 ^ 2 : ℝ) : ℂ) = 1 by norm_num, one_mul]
  have hrhs : (∫ y : Euc 2, freeSpaceGreen 2 1 x y * inducedCurrentDensity Tε (ui + uFix) y) =
      ∫ y : Euc 2, freeSpaceGreen 2 1 x y * (((Tε y - 1 : ℝ) : ℂ) * (ui y + uFix y)) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [inducedCurrentDensity_def]
  rw [hrhs]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  simp [hTε_supp y hy]

/-! ### Off-center asymmetric small-contrast witness package -/

private lemma norm_exp_I_mul_sub_exp_I_mul_le_local (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfact : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> [push_cast; skip] <;> ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  set t : ℝ := a - b
  have hexp : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, ← Real.cos_sq_add_sin_sq (t / 2)] at this
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hsq_eq : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    have h1 : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 2 * (1 - Real.cos t) := by
      nlinarith [Real.cos_sq_add_sin_sq t]
    rw [h1, hcos, mul_pow, sq_abs]; ring
  rw [hsq_eq]
  have hsin : 2 * |Real.sin (t / 2)| ≤ |t| := by
    calc 2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
      _ = |t| := by rw [abs_div, abs_two]; ring
  exact pow_le_pow_left₀ (by positivity) hsin 2

private lemma continuous_uLp_ne_zero {f : sphere (0 : Euc 2) 2 → ℂ} (hf_cont : Continuous f)
    (hmem : MemLp f 2 (sphereSurfaceMeasure 2 2))
    {y₀ : sphere (0 : Euc 2) 2} (hy₀ : f y₀ ≠ 0) :
    hmem.toLp f ≠ 0 := by
  intro hzero
  have hae : f =ᵐ[sphereSurfaceMeasure 2 2] 0 := by
    refine (MemLp.coeFn_toLp hmem).symm.trans ?_
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 (sphereSurfaceMeasure 2 2)
  let U : Set (sphere (0 : Euc 2) 2) := {y | f y ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun hf_cont continuous_const
  have hU_sub : U ⊆ {y | f y ≠ 0} := Subset.rfl
  have hU_zero : sphereSurfaceMeasure 2 2 U = 0 :=
    measure_mono_null hU_sub (ae_iff.mp hae)
  let e := unitToSphere (N := 2) 2 zero_lt_two
  let V : Set (sphere (0 : Euc 2) 1) := e ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage e.continuous
  have hy₀V : e.symm y₀ ∈ V := by simp [V, U, hy₀]
  have hz_supp : e.symm y₀ ∈ (TauCeti.Probability.uniformSphereMeasure (Euc 2)).support := by
    rw [TauCeti.Probability.support_uniformSphereMeasure]
    exact mem_univ _
  have hV_pos : 0 < TauCeti.Probability.uniformSphereMeasure (Euc 2) V :=
    (Measure.mem_support_iff_forall (e.symm y₀)).mp hz_supp V (hV_open.mem_nhds hy₀V)
  have hmap_val : sphereSurfaceMeasure 2 2 U =
      ENNReal.ofReal (unitSphereArea 2 * (2 : ℝ) ^ (2 - 1)) *
        TauCeti.Probability.uniformSphereMeasure (Euc 2) V := by
    rw [sphereSurfaceMeasure_of_pos zero_lt_two, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply e.continuous.measurable hU_open.measurableSet]
  rw [hU_zero] at hmap_val
  have hpos_area : ENNReal.ofReal (unitSphereArea 2 * (2 : ℝ) ^ (2 - 1)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (unitSphereArea_pos 2) (by norm_num))
  rcases mul_eq_zero.mp hmap_val.symm with h1 | h2
  · exact hpos_area h1
  · exact hV_pos.ne' h2

/-- Existence of an asymmetric inhomogeneous small-contrast 2D scatterer `ε_r` supported in
`B(0, 1)` admitting unique, continuous, non-vanishing Lippmann–Schwinger scattered fields and
nonzero near-field DSM index function inside `B(0, 1)`. -/
theorem exists_inhomogeneous_small_contrast_witness :
    ∃ (εr : Euc 2 → ℝ),
      (∀ y ∉ Metric.ball (0 : Euc 2) 1, εr y = 1) ∧
      (∃ y ∈ Metric.ball (0 : Euc 2) 1, 1 < εr y) ∧
      reflectOp (!₂[1, 0] : Euc 2) (by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
        norm_num) εr ≠ εr ∧
      rotationOp (Real.pi / 3) εr ≠ εr ∧
      rotationOp (discreteRotationAngle 4 2) εr ≠ εr ∧
      (∀ (T : Euc 2 ≃ₗᵢ[ℝ] Euc 2) (ui v₁ v₂ : Euc 2 → ℂ),
        IsLippmannSchwingerSolution 1 (fun z ↦ εr (T.symm z)) ui v₁ →
        IsLippmannSchwingerSolution 1 (fun z ↦ εr (T.symm z)) ui v₂ →
        v₁ = v₂) ∧
      (∀ (T : Euc 2 ≃ₗᵢ[ℝ] Euc 2) (d' : Euc 2),
        ∃ us : Euc 2 → ℂ,
          Continuous us ∧ (∀ y : Euc 2, ‖us y‖ ≤ 1 / 4) ∧
          IsLippmannSchwingerSolution 1 (fun z ↦ εr (T.symm z)) (incidentPlaneWave 1 d') us) ∧
      (∀ (d' : Euc 2), ‖d'‖ = 1 → ∀ us : Euc 2 → ℂ,
        Continuous us → (∀ y : Euc 2, ‖us y‖ ≤ 1 / 4) →
        IsLippmannSchwingerSolution 1 εr (incidentPlaneWave 1 d') us →
        us ≠ 0 ∧
        ∃ x₀ ∈ Metric.ball (0 : Euc 2) 1,
          nearFieldIndex 2 1 2 (fun y : sphere (0 : Euc 2) 2 ↦ us (y : Euc 2)) x₀ ≠ 0) := by
  classical
  obtain ⟨M₀, hM₀_ge1, hL1⟩ := exists_uniform_L1_bound_freeSpaceGreen_two_one
  have hM₀_pos : 0 < M₀ := by linarith
  let c₀ : Euc 2 := !₂[1 / 2, 1 / 4]
  let xStar : Euc 2 := !₂[2, 0]
  have hc₀_norm_sq : ‖c₀‖ ^ 2 = 5 / 16 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [c₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hc₀_norm_lt : ‖c₀‖ < 3 / 4 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hc₀_norm_sq]
    norm_num
  have hxStar_norm : ‖xStar‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hxStar_mem : xStar ∈ sphere (0 : Euc 2) 2 := by
    rw [mem_sphere_zero_iff_norm, hxStar_norm]
  have hxStar_c₀_gt : 1 < ‖xStar - c₀‖ := by
    have := norm_sub_norm_le xStar c₀
    linarith
  have hxStar_c₀_ne : xStar ≠ c₀ := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
  let aStar : ℝ := ‖freeSpaceGreen 2 1 xStar c₀‖
  have haStar_pos : 0 < aStar := by
    rw [show aStar = ‖(Complex.I / 4) * Complex.hankelH1 0 ((‖xStar - c₀‖ : ℝ) : ℂ)‖ by
      simp [aStar, freeSpaceGreen_two hxStar_c₀_ne]]
    refine norm_pos_iff.mpr (mul_ne_zero ?_ ?_)
    · simp [div_eq_mul_inv, Complex.I_ne_zero]
    · exact hankelH1_ne_zero_of_pos 0 (by linarith)
  have hG_cont : ContinuousAt (fun y : Euc 2 ↦ freeSpaceGreen 2 1 xStar y) c₀ := by
    have hev : (fun y : Euc 2 ↦ freeSpaceGreen 2 1 xStar y) =ᶠ[𝓝 c₀]
        fun y : Euc 2 ↦ (Complex.I / 4) * Complex.hankelH1 0 ((‖xStar - y‖ : ℝ) : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds c₀ (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      have hy_dist : ‖y - c₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hpos : 0 < ‖xStar - y‖ := by
        have heq : xStar - y = (xStar - c₀) - (y - c₀) := by abel
        rw [heq]
        linarith [norm_sub_norm_le (xStar - c₀) (y - c₀)]
      have hne : xStar ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hpos)
      rw [freeSpaceGreen_two hne, one_mul]
    refine ContinuousAt.congr_of_eventuallyEq ?_ hev
    have hslit : ((‖xStar - c₀‖ : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl (by simpa using (by linarith : 0 < ‖xStar - c₀‖))
    have hg : Continuous (fun y : Euc 2 ↦ ((‖xStar - y‖ : ℝ) : ℂ)) := by fun_prop
    have hcomp :
        ContinuousAt (fun y : Euc 2 ↦ Complex.hankelH1 0 ((‖xStar - y‖ : ℝ) : ℂ)) c₀ :=
      ContinuousAt.comp (g := Complex.hankelH1 0) (f := fun y : Euc 2 ↦ ((‖xStar - y‖ : ℝ) : ℂ))
        (Complex.analyticOnNhd_hankelH1 0 _ hslit).continuousAt hg.continuousAt
    exact continuousAt_const.mul hcomp
  obtain ⟨rG, hrG_pos, hrG_bd⟩ := Metric.continuousAt_iff.mp hG_cont (aStar / 8) (by positivity)
  let r₀ : ℝ := min (1 / 8) (rG / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hrG_pos)
  have hr₀_le_eighth : r₀ ≤ 1 / 8 := min_le_left _ _
  have hr₀_lt_rG : r₀ < rG := (min_le_right _ _).trans_lt (half_lt_self hrG_pos)
  let Ω₀ : Set (Euc 2) := Metric.ball c₀ r₀
  let δ : ℝ := 1 / (5 * M₀)
  have hδ_pos : 0 < δ := by positivity
  have hδM : δ * M₀ = 1 / 5 := by dsimp only [δ]; field_simp [hM₀_pos.ne']
  let εr : Euc 2 → ℝ := fun y ↦ if y ∈ Ω₀ then 1 + δ else 1
  have hTε_props : ∀ T : Euc 2 ≃ₗᵢ[ℝ] Euc 2,
      Measurable (fun z ↦ εr (T.symm z)) ∧
      (∀ z ∉ Metric.closedBall (0 : Euc 2) 1, εr (T.symm z) = 1) ∧
      (∀ z : Euc 2, |εr (T.symm z) - 1| ≤ δ) := by
    intro T
    have hpre : (fun z ↦ εr (T.symm z)) =
        fun z ↦ if z ∈ Metric.ball (T c₀) r₀ then 1 + δ else 1 := by
      ext z
      have hmem : T.symm z ∈ Ω₀ ↔ z ∈ Metric.ball (T c₀) r₀ := by
        simp only [Ω₀, Metric.mem_ball, dist_eq_norm]
        rw [← T.norm_map, map_sub, T.apply_symm_apply]
      dsimp only [εr]
      simp only [hmem]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpre]
      exact Measurable.ite measurableSet_ball measurable_const measurable_const
    · intro z hz
      have hpre_z := congrFun hpre z
      rw [hpre_z]
      have hnot : z ∉ Metric.ball (T c₀) r₀ := by
        intro hmem
        apply hz
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        rw [Metric.mem_closedBall, dist_zero_right]
        have hTc : ‖T c₀‖ = ‖c₀‖ := T.norm_map c₀
        have htri : ‖z‖ ≤ ‖z - T c₀‖ + ‖T c₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - T c₀) (T c₀)
        linarith
      split_ifs
      rfl
    · intro z
      dsimp only [εr]
      split_ifs <;> simp [abs_of_pos hδ_pos, hδ_pos.le]
  have hd_norm : ‖(!₂[1, 0] : Euc 2)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hneq_of_not_mem : ∀ {T : Euc 2 ≃ₗᵢ[ℝ] Euc 2}, T c₀ ∉ Ω₀ →
      (fun z ↦ εr (T.symm z)) ≠ εr := by
    intro T hnot heq
    have h1 := congrFun heq (T c₀)
    have hc₀_mem : c₀ ∈ Ω₀ := mem_ball_self hr₀_pos
    dsimp only [εr] at h1
    rw [T.symm_apply_apply] at h1
    split_ifs at h1
    linarith
  have hrefl_neq : reflectOp (!₂[1, 0] : Euc 2) hd_norm εr ≠ εr := by
    have hnot : reflectEquiv (!₂[1, 0] : Euc 2) hd_norm c₀ ∉ Ω₀ := by
      intro hmem
      have hdist : dist (reflectEquiv (!₂[1, 0] : Euc 2) hd_norm c₀) c₀ < r₀ := hmem
      have hval : ‖reflectEquiv (!₂[1, 0] : Euc 2) hd_norm c₀ - c₀‖ = 1 / 2 := by
        have hinner : ⟪c₀, (!₂[1, 0] : Euc 2)⟫_ℝ = 1 / 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [c₀]
        rw [reflectEquiv_apply, hinner, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [c₀]
        norm_num
      rw [dist_eq_norm, hval] at hdist
      linarith
    have heq_op : reflectOp (!₂[1, 0] : Euc 2) hd_norm εr =
        fun z ↦ εr ((reflectEquiv (!₂[1, 0] : Euc 2) hd_norm).symm z) := by
      ext z; simp [reflectOp_apply]
    rw [heq_op]
    exact hneq_of_not_mem hnot
  have hrot_pi3_neq : rotationOp (Real.pi / 3) εr ≠ εr := by
    have hnot : rotationEquiv (Real.pi / 3) c₀ ∉ Ω₀ := by
      intro hmem
      have hdist : dist (rotationEquiv (Real.pi / 3) c₀) c₀ < r₀ := hmem
      have hsq : ‖rotationEquiv (Real.pi / 3) c₀ - c₀‖ ^ 2 = 5 / 16 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, rotationEquiv_zero_apply, rotationEquiv_one_apply, c₀,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.cos_pi_div_three, Real.sin_pi_div_three]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hge : 1 / 2 ≤ ‖rotationEquiv (Real.pi / 3) c₀ - c₀‖ := by
        rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), hsq]
        norm_num
      rw [dist_eq_norm] at hdist
      linarith
    have heq_op : rotationOp (Real.pi / 3) εr =
        fun z ↦ εr ((rotationEquiv (Real.pi / 3)).symm z) := by
      ext z; simp [rotationOp_apply]
    rw [heq_op]
    exact hneq_of_not_mem hnot
  have hrot_pi_neq : rotationOp (discreteRotationAngle 4 2) εr ≠ εr := by
    have hnot : rotationEquiv (discreteRotationAngle 4 2) c₀ ∉ Ω₀ := by
      intro hmem
      have hdist : dist (rotationEquiv (discreteRotationAngle 4 2) c₀) c₀ < r₀ := hmem
      have hangle : discreteRotationAngle 4 2 = Real.pi := by
        rw [discreteRotationAngle_def, show ((2 : Fin 4) : ℕ) = 2 from rfl]
        norm_num
        ring
      have hsq : ‖rotationEquiv (discreteRotationAngle 4 2) c₀ - c₀‖ ^ 2 = 5 / 4 := by
        rw [hangle, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [c₀, Real.cos_pi, Real.sin_pi]
        norm_num
      have hge : 1 ≤ ‖rotationEquiv (discreteRotationAngle 4 2) c₀ - c₀‖ := by
        rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), hsq]
        norm_num
      rw [dist_eq_norm] at hdist
      linarith
    have heq_op : rotationOp (discreteRotationAngle 4 2) εr =
        fun z ↦ εr ((rotationEquiv (discreteRotationAngle 4 2)).symm z) := by
      ext z; simp [rotationOp_apply]
    rw [heq_op]
    exact hneq_of_not_mem hnot
  refine ⟨εr, ?_, ⟨c₀, ?_, ?_⟩, hrefl_neq, hrot_pi3_neq, hrot_pi_neq, ?_, ?_, ?_⟩
  · intro y hy
    have hnot : y ∉ Ω₀ := fun hmem ↦ by
      apply hy
      simp only [Ω₀, Metric.mem_ball, dist_zero_right] at hmem ⊢
      rw [dist_eq_norm] at hmem
      have htri : ‖y‖ ≤ ‖y - c₀‖ + ‖c₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - c₀) c₀
      linarith
    dsimp only [εr]
    split_ifs
    rfl
  · rw [Metric.mem_ball, dist_zero_right]
    linarith
  · dsimp only [εr]
    split_ifs with hmem'
    · linarith
    · exact absurd (mem_ball_self hr₀_pos) hmem'
  · intro T ui v₁ v₂ hv₁ hv₂
    obtain ⟨hm, hs, hb⟩ := hTε_props T
    exact uniqueness_of_small_contrast_supported_closedBall hM₀_pos hδ_pos.le hδM.le hL1
      hm hs hb ui v₁ v₂ hv₁ hv₂
  · intro T d'
    obtain ⟨hm, hs, hb⟩ := hTε_props T
    have hui_cont : Continuous (incidentPlaneWave (N := 2) 1 d') := by
      rw [show incidentPlaneWave (N := 2) 1 d' =
        fun x ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪x, d'⟫_ℝ : ℂ)) from
          funext (incidentPlaneWave_def 1 d')]
      fun_prop
    have hui_bd : ∀ y : Euc 2, ‖incidentPlaneWave 1 d' y‖ ≤ 1 := fun y ↦ by
      rw [incidentPlaneWave_def, Complex.ofReal_one, mul_one, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I]
    exact exists_solution_of_small_contrast_supported_closedBall hδ_pos.le hδM.le hL1
      hm hs hb hui_cont hui_bd
  · intro d' hd' us hus_cont hus_bd hus_sol
    let ui : Euc 2 → ℂ := incidentPlaneWave 1 d'
    have hui_norm : ∀ y : Euc 2, ‖ui y‖ = 1 := fun y ↦ by
      simp [ui, incidentPlaneWave_def, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    let z₀ : ℂ := freeSpaceGreen 2 1 xStar c₀ * ui c₀
    have hz₀_norm : ‖z₀‖ = aStar := by
      rw [norm_mul, hui_norm c₀, mul_one]
    have hΩ₀_sub_ball : Ω₀ ⊆ Metric.ball (0 : Euc 2) 1 := fun y hy ↦ by
      simp only [Ω₀, Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [dist_eq_norm] at hy
      have htri : ‖y‖ ≤ ‖y - c₀‖ + ‖c₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - c₀) c₀
      linarith
    have hΩ₀_sub : Ω₀ ⊆ Metric.closedBall (0 : Euc 2) 1 :=
      fun y hy ↦ Metric.ball_subset_closedBall (hΩ₀_sub_ball hy)
    have hΩ₀_pt : ∀ y ∈ Ω₀, ‖freeSpaceGreen 2 1 xStar y * ui y - z₀‖ ≤ aStar / 4 := by
      intro y hy
      have hy_rG : dist y c₀ < rG := lt_trans (mem_ball.mp hy) hr₀_lt_rG
      have hG_diff : ‖freeSpaceGreen 2 1 xStar y - freeSpaceGreen 2 1 xStar c₀‖ ≤ aStar / 8 := by
        simpa [dist_eq_norm] using (hrG_bd hy_rG).le
      have hui_diff : ‖ui y - ui c₀‖ ≤ 1 / 8 := by
        simp only [ui, incidentPlaneWave_def, Complex.ofReal_one, mul_one]
        have h1 := norm_exp_I_mul_sub_exp_I_mul_le_local ⟪y, d'⟫_ℝ ⟪c₀, d'⟫_ℝ
        have h2 : |⟪y, d'⟫_ℝ - ⟪c₀, d'⟫_ℝ| ≤ ‖y - c₀‖ := by
          rw [← inner_sub_left]
          calc |⟪y - c₀, d'⟫_ℝ| ≤ ‖y - c₀‖ * ‖d'‖ := abs_real_inner_le_norm _ _
            _ = ‖y - c₀‖ := by rw [hd', mul_one]
        exact h1.trans (h2.trans (by
          have hy_r₀ : ‖y - c₀‖ < r₀ := by simpa [Ω₀, mem_ball, dist_eq_norm] using hy
          linarith))
      have hdecomp : freeSpaceGreen 2 1 xStar y * ui y - z₀ =
          (freeSpaceGreen 2 1 xStar y - freeSpaceGreen 2 1 xStar c₀) * ui y +
            freeSpaceGreen 2 1 xStar c₀ * (ui y - ui c₀) := by
        dsimp only [z₀]; ring
      rw [hdecomp]
      calc ‖(freeSpaceGreen 2 1 xStar y - freeSpaceGreen 2 1 xStar c₀) * ui y +
            freeSpaceGreen 2 1 xStar c₀ * (ui y - ui c₀)‖
          ≤ ‖(freeSpaceGreen 2 1 xStar y - freeSpaceGreen 2 1 xStar c₀) * ui y‖ +
              ‖freeSpaceGreen 2 1 xStar c₀ * (ui y - ui c₀)‖ := norm_add_le _ _
        _ = ‖freeSpaceGreen 2 1 xStar y - freeSpaceGreen 2 1 xStar c₀‖ * ‖ui y‖ +
              ‖freeSpaceGreen 2 1 xStar c₀‖ * ‖ui y - ui c₀‖ := by rw [norm_mul, norm_mul]
        _ ≤ (aStar / 8) * 1 + aStar * (1 / 8) := by
            rw [hui_norm y]
            gcongr
        _ = aStar / 4 := by ring
    have hG_upper : ∀ y ∈ Ω₀, ‖freeSpaceGreen 2 1 xStar y‖ ≤ (5 / 4) * aStar := fun y hy ↦ by
      have h1 := hΩ₀_pt y hy
      have hnorm : ‖freeSpaceGreen 2 1 xStar y‖ = ‖freeSpaceGreen 2 1 xStar y * ui y‖ := by
        rw [norm_mul, hui_norm y, mul_one]
      rw [hnorm]
      have htri := norm_add_le (freeSpaceGreen 2 1 xStar y * ui y - z₀) z₀
      have hsub : freeSpaceGreen 2 1 xStar y * ui y - z₀ + z₀ =
          freeSpaceGreen 2 1 xStar y * ui y := sub_add_cancel _ _
      rw [hsub, hz₀_norm] at htri
      linarith
    have hbg : ∀ y ∉ Ω₀, εr y = 1 := fun y hy ↦ by
      dsimp only [εr]
      split_ifs
      rfl
    have hus_eq : us xStar =
        ((δ : ℝ) : ℂ) * ∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * (ui y + us y) := by
      have hset := isLippmannSchwingerSolution_setIntegral_of_eqOn hbg hus_sol xStar
      rw [hset, show ((1 ^ 2 : ℝ) : ℂ) = 1 by norm_num, one_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      dsimp only [εr, ui]
      rw [inducedCurrentDensity_def]
      split_ifs
      simp only [Pi.add_apply, add_sub_cancel_left]
      ring
    have hint_full := ((isLippmannSchwingerSolution_def 1 εr ui us).mp hus_sol xStar).1
    have hint_Ω₀ :
        IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 xStar y * (ui y + us y)) Ω₀ := by
      have hsub := MeasureTheory.Integrable.integrableOn (s := Ω₀) hint_full
      have hcongr : IntegrableOn
          (fun y : Euc 2 ↦ ((δ⁻¹ : ℝ) : ℂ) *
            (freeSpaceGreen 2 1 xStar y * inducedCurrentDensity εr (ui + us) y)) Ω₀ :=
        MeasureTheory.Integrable.const_mul hsub _
      refine MeasureTheory.IntegrableOn.congr_fun hcongr (fun y hy ↦ ?_) measurableSet_ball
      dsimp only [εr]
      rw [inducedCurrentDensity_def]
      split_ifs
      simp only [Pi.add_apply, add_sub_cancel_left]
      rw [← mul_assoc, mul_comm ((δ⁻¹ : ℝ) : ℂ), mul_assoc, ← mul_assoc ((δ⁻¹ : ℝ) : ℂ),
        ← Complex.ofReal_mul, inv_mul_cancel₀ hδ_pos.ne', Complex.ofReal_one, one_mul]
    have hint_ui : IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 xStar y * ui y) Ω₀ := by
      have hG := MeasureTheory.IntegrableOn.mono_set
        (integrableOn_freeSpaceGreen_two_one_closedBall xStar 1) hΩ₀_sub
      have hui_c : Continuous ui := by
        rw [show ui = fun y ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (⟪y, d'⟫_ℝ : ℂ)) from
          funext (incidentPlaneWave_def 1 d')]
        fun_prop
      have hmul := MeasureTheory.Integrable.bdd_mul hG hui_c.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ (hui_norm y).le)
      exact MeasureTheory.IntegrableOn.congr_fun hmul (fun y _ ↦ mul_comm _ _) measurableSet_ball
    have hint_us : IntegrableOn (fun y : Euc 2 ↦ freeSpaceGreen 2 1 xStar y * us y) Ω₀ := by
      have hcongr : IntegrableOn
          (fun y : Euc 2 ↦
            freeSpaceGreen 2 1 xStar y * (ui y + us y) - freeSpaceGreen 2 1 xStar y * ui y) Ω₀ :=
        MeasureTheory.Integrable.sub hint_Ω₀ hint_ui
      exact MeasureTheory.IntegrableOn.congr_fun hcongr (fun y _ ↦ by ring) measurableSet_ball
    let V : ℝ := (volume : Measure (Euc 2)).real Ω₀
    have hV_pos : 0 < V := by
      dsimp only [V, Ω₀, Measure.real_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume c₀ hr₀_pos).ne'
        measure_ball_lt_top.ne
    have hV_lt_top : volume Ω₀ ≠ ⊤ := measure_ball_lt_top.ne
    have hborn_lower : (3 / 4) * V * aStar ≤
        ‖∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * ui y‖ := by
      have hdiff_le : ‖(∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * ui y) - V • z₀‖ ≤
          V * (aStar / 4) := by
        have hconst : V • z₀ = ∫ _ in Ω₀, z₀ := by
          rw [setIntegral_const]
        rw [hconst, ← integral_sub hint_ui (integrableOn_const (hs := hV_lt_top))]
        calc ‖∫ y in Ω₀, (freeSpaceGreen 2 1 xStar y * ui y - z₀)‖
            ≤ ∫ y in Ω₀, ‖freeSpaceGreen 2 1 xStar y * ui y - z₀‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ω₀, (aStar / 4 : ℝ) :=
              setIntegral_mono_on
                (MeasureTheory.Integrable.norm
                  (MeasureTheory.Integrable.sub hint_ui (integrableOn_const (hs := hV_lt_top))))
                (integrableOn_const (hs := hV_lt_top)) measurableSet_ball hΩ₀_pt
          _ = V * (aStar / 4) := by rw [setIntegral_const, smul_eq_mul]
      have hVz_norm : ‖V • z₀‖ = V * aStar := by
        rw [norm_smul, Real.norm_of_nonneg hV_pos.le, hz₀_norm]
      have htri := norm_sub_norm_le (V • z₀) (∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * ui y)
      rw [norm_sub_rev] at htri
      linarith
    have hus_upper : ‖∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * us y‖ ≤
        (5 / 16) * V * aStar := by
      calc ‖∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * us y‖
          ≤ ∫ y in Ω₀, ‖freeSpaceGreen 2 1 xStar y * us y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ω₀, ((5 / 16) * aStar : ℝ) := by
            refine setIntegral_mono_on (MeasureTheory.Integrable.norm hint_us)
              (integrableOn_const (hs := hV_lt_top)) measurableSet_ball fun y hy ↦ ?_
            rw [norm_mul]
            calc ‖freeSpaceGreen 2 1 xStar y‖ * ‖us y‖
                ≤ ((5 / 4) * aStar) * (1 / 4) :=
                  mul_le_mul (hG_upper y hy) (hus_bd y) (norm_nonneg _) (by positivity)
              _ = (5 / 16) * aStar := by ring
        _ = (5 / 16) * V * aStar := by rw [setIntegral_const, smul_eq_mul]; ring
    have hsum_eq :
        ∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * (ui y + us y) =
          (∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * ui y) +
            (∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * us y) := by
      rw [← integral_add hint_ui hint_us]
      refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      ring
    have hsum_pos : 0 < ‖∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * (ui y + us y)‖ := by
      rw [hsum_eq]
      have htri := norm_add_le
        ((∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * ui y) +
          (∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * us y))
        (-(∫ y in Ω₀, freeSpaceGreen 2 1 xStar y * us y))
      simp only [add_neg_cancel_right, norm_neg] at htri
      have hprod_pos : 0 < (7 / 16) * V * aStar := by positivity
      linarith
    have hus_xStar_ne : us xStar ≠ 0 := by
      rw [hus_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') (norm_pos_iff.mp hsum_pos)
    have hus_ne : us ≠ 0 := fun h ↦ hus_xStar_ne (by simp [h])
    refine ⟨hus_ne, ?_⟩
    have : CompactSpace (sphere (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 2)
    let usSph : sphere (0 : Euc 2) 2 → ℂ := fun y ↦ us (y : Euc 2)
    have husSph_cont : Continuous usSph := hus_cont.comp continuous_subtype_val
    obtain ⟨Cs, hCs⟩ := isCompact_univ.exists_bound_of_continuousOn husSph_cont.continuousOn
    have hmem : MemLp usSph 2 (sphereSurfaceMeasure 2 2) :=
      MemLp.of_bound husSph_cont.aestronglyMeasurable Cs
        (Eventually.of_forall fun y ↦ hCs y (mem_univ y))
    let uLp : Lp ℂ 2 (sphereSurfaceMeasure 2 2) := hmem.toLp usSph
    have huLp_ne : uLp ≠ 0 :=
      continuous_uLp_ne_zero husSph_cont hmem (y₀ := ⟨xStar, hxStar_mem⟩) hus_xStar_ne
    have hball_sub : Metric.ball (0 : Euc 2) 1 ⊆ Metric.ball (0 : Euc 2) 2 :=
      Metric.ball_subset_ball (by norm_num)
    have hinj := (theorem1_dsmOperator_injective (Or.inl rfl) zero_lt_one zero_lt_two
      isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ hball_sub).2
    by_contra hnone
    push Not at hnone
    have heq_zero : dsmOperatorLp 2 1 2 (Metric.ball (0 : Euc 2) 1) uLp =
        dsmOperatorLp 2 1 2 (Metric.ball (0 : Euc 2) 1) 0 := by
      ext x
      have hae_u : (uLp : sphere (0 : Euc 2) 2 → ℂ) =ᵐ[sphereSurfaceMeasure 2 2] usSph :=
        MemLp.coeFn_toLp hmem
      have hae_0 : ((0 : Lp ℂ 2 (sphereSurfaceMeasure 2 2)) :
          sphere (0 : Euc 2) 2 → ℂ) =ᵐ[sphereSurfaceMeasure 2 2] 0 :=
        Lp.coeFn_zero ℂ 2 (sphereSurfaceMeasure 2 2)
      have h1 : dsmOperatorLp 2 1 2 (Metric.ball (0 : Euc 2) 1) uLp x =
          dsmOperator 2 1 2 usSph (x : Euc 2) := by
        rw [dsmOperatorLp_def]
        exact congrFun (dsmOperator_congr_ae 1 2 hae_u) (x : Euc 2)
      have h2 : dsmOperatorLp 2 1 2 (Metric.ball (0 : Euc 2) 1) 0 x = 0 := by
        rw [dsmOperatorLp_def, congrFun (dsmOperator_congr_ae 1 2 hae_0) (x : Euc 2),
          dsmOperator_def]
        simp
      have hx0 : dsmOperator 2 1 2 usSph (x : Euc 2) = 0 := by
        rw [← norm_eq_zero, ← nearFieldIndex_def]
        exact hnone (x : Euc 2) x.2
      rw [h1, h2, hx0]
    exact huLp_ne (hinj heq_zero)

end Papers.arxiv_2305_00250
