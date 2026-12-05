module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.WeakLimitHelpers

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Continuous Time-Representative Lifting from Compactness Limits (`arXiv:2303.12522`)

This module lifts weak-$^*$ / weak-$L^2$ compactness limit trajectories
`(u_raw, u_t_raw, u_tt, θ_raw, θ_t)` of half-Galerkin approximations to everywhere
`[0, T]`-continuous Bochner primitive representatives `(u, u_t, θ)` satisfying uniform `≤ C`
norm bounds, initial traces, `u(t) ∈ H¹₀(a, b)`, and a.e. equality with the raw limits.

## Main declarations

* `Papers.«arxiv-2303.12522».lift_weak_limits_of_compactness_1d`: continuous-in-time lifting of
  `θ`, `u_t`, and `u` from `exists_weak_compactness_subseq_of_approx`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.4 (`\label{weakex}`), Gelfand-triple continuity and initial
    trace verification.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma isFiniteMeasure_Ioo_wll (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma lift_theta_trajectory {a b T μ C : ℝ} (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hab : a < b) (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    (hθ_bd : ∀ k, (∀ t ∈ Icc 0 T, ‖θ_n (φ k) t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt (φ k) s‖ ^ 2 ≤ C ^ 2)
    {θ_raw : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hθ_raw : AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C)
    (hθt_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)))
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hθt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_nt (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ))) :
    ∃ θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      MemLp θ ⊤ (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, W1p.value (θ t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_t s) ∧
      ContinuousOn (fun t ↦ W1p.value (θ t)) (Icc 0 T) ∧
      θ 0 = θ₀ ∧
      (∀ t ∈ Icc 0 T, ‖θ t‖ ≤ C) ∧
      θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw := by
  classical
  have := isFiniteMeasure_Ioo_wll a b
  have := isFiniteMeasure_Ioo_wll 0 T
  let valL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  have hθnt_int_seq : ∀ k, Integrable (fun t ↦ θ_nt (φ k) t) (volume.restrict (Ioo 0 T)) :=
    fun k ↦ ((happrox (φ k)).2.2.2.2.2.1).integrable one_le_two
  have hθ_raw_int : Integrable (fun t ↦ W1p.value (θ_raw t)) (volume.restrict (Ioo 0 T)) := by
    refine MemLp.integrable one_le_two (MemLp.of_bound
      ((valL.continuous.comp_aestronglyMeasurable hθ_raw.1).congr
        (.of_forall fun _ ↦ W1p.valueL_apply _)) C ?_)
    filter_upwards [hθ_raw.2] with t ht
    exact (W1p.norm_value_le (θ_raw t)).trans ht
  have hθt_int : Integrable θ_t (volume.restrict (Ioo 0 T)) := hθt_mem.integrable one_le_two
  let θ_tilde_fun : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    fun t ↦ W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_t s
  have hθ_tilde_cont : ContinuousOn θ_tilde_fun (Icc 0 T) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        hθt_int ⟨le_rfl, hT.le⟩)
  have hθ_tilde_int : Integrable θ_tilde_fun (volume.restrict (Ioo 0 T)) :=
    MemLp.integrable one_le_two (hθ_tilde_cont.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2)
  have hθ_raw_eq : (fun t ↦ W1p.value (θ_raw t)) =ᵐ[volume.restrict (Ioo 0 T)] θ_tilde_fun := by
    refine ae_eq_of_forall_indicator_inner_eq hθ_raw_int hθ_tilde_int fun S hS w ↦ ?_
    let ψ_w : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
      fun t ↦ valL.adjoint (S.indicator (fun _ ↦ w) t)
    have hψ_w_int : Integrable ψ_w (volume.restrict (Ioo 0 T)) :=
      valL.adjoint.integrable_comp (integrable_indicator_const_Ioo_wl S hS w)
    have hlhs : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪W1p.value (θ_n (φ k) t), S.indicator (fun _ ↦ w) t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪W1p.value (θ_raw t), S.indicator (fun _ ↦ w) t⟫_ℝ)) := by
      refine (hθ_ws ψ_w hψ_w_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq
        (congrArg 𝓝 ?_)
      · refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [ψ_w]
        rw [ContinuousLinearMap.adjoint_inner_right]
        dsimp only [valL]; rw [W1p.valueL_apply]
      · refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [ψ_w]
        rw [ContinuousLinearMap.adjoint_inner_right]
        dsimp only [valL]; rw [W1p.valueL_apply]
    have hM_θt : ∀ k, ∫ s in Ioo 0 T, ‖θ_nt (φ k) s‖ ≤ T + C ^ 2 := fun k ↦ by
      have hi_add : Integrable (fun s ↦ 1 + ‖θ_nt (φ k) s‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
        (integrableOn_const (by simp)).add ((happrox (φ k)).2.2.2.2.2.1.norm.integrable_sq)
      have hle : ∫ s in Ioo 0 T, ‖θ_nt (φ k) s‖ ≤ ∫ s in Ioo 0 T, (1 + ‖θ_nt (φ k) s‖ ^ 2) :=
        integral_mono (hθnt_int_seq k).norm hi_add fun s ↦ by
          nlinarith [sq_nonneg (‖θ_nt (φ k) s‖ - 1)]
      rw [integral_add (integrableOn_const (by simp))
          ((happrox (φ k)).2.2.2.2.2.1.norm.integrable_sq),
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le, mul_one] at hle
      exact hle.trans (by linarith [(hθ_bd k).2])
    have hws_θt : ∀ t ∈ Ioo 0 T, ∀ z : Lp ℝ 2 (volume.restrict (Ioo a b)),
        Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, ⟪θ_nt (φ k) s, z⟫_ℝ) atTop
          (𝓝 (∫ s in (0 : ℝ)..t, ⟪θ_t s, z⟫_ℝ)) := fun t ht z ↦ by
      simp_rw [intervalIntegral_inner_eq_setIntegral_indicator ht _ z]
      exact hθt_ws ((Ioo 0 t).indicator (fun _ ↦ z))
        (memLp_indicator_const_Ioo_wl (Ioo 0 t) measurableSet_Ioo z)
    have hrhs := tendsto_setIntegral_primitive_inner hT (a₀_seq := fun _ ↦ W1p.value θ₀)
      (a₀ := W1p.value θ₀) tendsto_const_nhds hθnt_int_seq hθt_int hM_θt hws_θt hS w
    have hlhs' : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_nt (φ k) s, S.indicator (fun _ ↦ w) t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪W1p.value (θ_raw t), S.indicator (fun _ ↦ w) t⟫_ℝ)) :=
      hlhs.congr fun k ↦ integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ by
        rw [(happrox (φ k)).2.2.2.2.2.2.1 t (Ioo_subset_Icc_self ht)])
    exact tendsto_nhds_unique hlhs' hrhs
  have hθ_lift : ∀ t ∈ Icc 0 T, ∃ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ‖v‖ ≤ C ∧ W1p.value v = θ_tilde_fun t := by
    have hae : (fun t ↦ valL (θ_raw t)) =ᵐ[volume.restrict (Ioo 0 T)] θ_tilde_fun :=
      EventuallyEq.trans (.of_forall fun t ↦ W1p.valueL_apply (θ_raw t)) hθ_raw_eq
    intro t ht
    obtain ⟨v, hv_bd, hv_eq⟩ := exists_mem_closedBall_clm_eq_of_continuousOn_ae hT
      valL hθ_tilde_cont hθ_raw.2 hae t ht
    exact ⟨v, hv_bd, (W1p.valueL_apply v).symm.trans hv_eq⟩
  let θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦
    if ht : t ∈ Icc 0 T then (hθ_lift t ht).choose else 0
  have hθ_val_eq : ∀ t ∈ Icc 0 T, W1p.value (θ t) = θ_tilde_fun t := fun t ht ↦ by
    dsimp only [θ]; simp only [ht, ↓reduceDIte]; exact (hθ_lift t ht).choose_spec.2
  have hθ_norm_le : ∀ t ∈ Icc 0 T, ‖θ t‖ ≤ C := fun t ht ↦ by
    dsimp only [θ]; simp only [ht, ↓reduceDIte]; exact (hθ_lift t ht).choose_spec.1
  have hθ_zero : θ 0 = θ₀ := W1p.ext_value <| by
    rw [hθ_val_eq 0 (left_mem_Icc.2 hT.le)]; simp [θ_tilde_fun]
  have hθ_ae : θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw := by
    filter_upwards [hθ_raw_eq, ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact W1p.ext_value ((hθ_val_eq t (Ioo_subset_Icc_self htI)).trans ht.symm)
  have hθ_mem : MemLp θ ⊤ (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound (hθ_raw.1.congr hθ_ae.symm) C
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ hθ_norm_le t (Ioo_subset_Icc_self ht))
  exact ⟨θ, hθ_mem, hθ_val_eq, hθ_tilde_cont.congr hθ_val_eq, hθ_zero, hθ_norm_le, hθ_ae⟩

private lemma lift_ut_trajectory {a b T μ C : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    (hutt_bd : ∀ k, ∀ t ∈ Icc 0 T,
      ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t))‖ ≤ C)
    {u_t_raw : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hu_t_raw : AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C)
    (hu_tt : AEStronglyMeasurable u_tt (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_tt t‖ ≤ C)
    (hut_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪(intervalSineGalerkinW1p0 hab
            (fun j ↦ deriv (fun s ↦ c (φ k) s j) t) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T,
          ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ)))
    (hutt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_tt t, ψ t⟫_ℝ))) :
    ∃ u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      MemLp u_t ⊤ (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, W1p.value (u_t t).1 = W1p.value v₀.1 + ∫ s in (0 : ℝ)..t, u_tt s) ∧
      ContinuousOn (fun t ↦ W1p.value (u_t t).1) (Icc 0 T) ∧
      u_t 0 = v₀ ∧
      (∀ t ∈ Icc 0 T, ‖u_t t‖ ≤ C) ∧
      u_t =ᵐ[volume.restrict (Ioo 0 T)] u_t_raw := by
  classical
  have := isFiniteMeasure_Ioo_wll a b
  have := isFiniteMeasure_Ioo_wll 0 T
  let valL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  let val0L : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p0.valueL
  let subL : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
  let ut_seq : ℕ → ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k t ↦
    intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c (φ k) s j) t)
  let utt_seq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun k t ↦
    val0L (intervalSineGalerkinW1p0 hab (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t))
  have hutt_int_seq : ∀ k, Integrable (utt_seq k) (volume.restrict (Ioo 0 T)) := fun k ↦ by
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ C ?_)
    · have hc2 : Continuous (fun t (j : Fin (ord (φ k))) ↦
          iteratedDeriv 2 (fun s ↦ c (φ k) s j) t) :=
        continuous_pi fun j ↦
          ((contDiff_pi.mp (happrox (φ k)).1 j).continuous_iteratedDeriv 2 (by norm_num))
      have hcont : Continuous (utt_seq k) := by
        dsimp only [utt_seq]
        refine val0L.continuous.comp ?_
        simp_rw [intervalSineGalerkinW1p0_def]
        exact continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp hc2).smul continuous_const
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hutt_bd k t (Ioo_subset_Icc_self ht)
  have hu_tt_int : Integrable u_tt (volume.restrict (Ioo 0 T)) :=
    (MemLp.of_bound hu_tt.1 C hu_tt.2).integrable one_le_two
  have hut_raw_int : Integrable (fun t ↦ (u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      (volume.restrict (Ioo 0 T)) :=
    (MemLp.of_bound (subL.continuous.comp_aestronglyMeasurable hu_t_raw.1) C
      hu_t_raw.2).integrable one_le_two
  have hut_val_raw_int : Integrable (fun t ↦ W1p.value (u_t_raw t).1)
      (volume.restrict (Ioo 0 T)) :=
    (valL.integrable_comp hut_raw_int).congr (.of_forall fun _ ↦ W1p.valueL_apply _)
  let ut_tilde_fun : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    fun t ↦ W1p.value v₀.1 + ∫ s in (0 : ℝ)..t, u_tt s
  have hut_tilde_cont : ContinuousOn ut_tilde_fun (Icc 0 T) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        hu_tt_int ⟨le_rfl, hT.le⟩)
  have hut_tilde_int : Integrable ut_tilde_fun (volume.restrict (Ioo 0 T)) :=
    MemLp.integrable one_le_two (hut_tilde_cont.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2)
  have hut_0_lim : Tendsto (fun k ↦ val0L (ut_seq k 0)) atTop (𝓝 (W1p.value v₀.1)) := by
    have heq0 : ∀ k, ut_seq k 0 = intervalSineGalerkinW1p0 hab
        (fun j : Fin (ord (φ k)) ↦ intervalSineProjCoeff hab (W1p.value v₀.1) j.1) := fun k ↦ by
      dsimp only [ut_seq]
      congr 1; funext j; exact ((happrox (φ k)).2.1 j).2
    simp_rw [heq0]
    have hconv := (tendsto_intervalSineGalerkinW1p0_projCoeff hab v₀).comp hord
    rw [W1p0.valueL_apply] at hconv
    have hval := val0L.continuous.continuousAt.tendsto.comp hconv
    refine hval.trans_eq (congrArg 𝓝 ?_)
    dsimp only [val0L]; exact W1p0.valueL_apply v₀
  have hut_raw_eq : (fun t ↦ W1p.value (u_t_raw t).1) =ᵐ[volume.restrict (Ioo 0 T)]
      ut_tilde_fun := by
    refine ae_eq_of_forall_indicator_inner_eq hut_val_raw_int hut_tilde_int fun S hS w ↦ ?_
    let ψ_w : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
      fun t ↦ valL.adjoint (S.indicator (fun _ ↦ w) t)
    have hψ_w_int : Integrable ψ_w (volume.restrict (Ioo 0 T)) :=
      valL.adjoint.integrable_comp (integrable_indicator_const_Ioo_wl S hS w)
    have hlhs : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪val0L (ut_seq k t), S.indicator (fun _ ↦ w) t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪W1p.value (u_t_raw t).1, S.indicator (fun _ ↦ w) t⟫_ℝ)) := by
      refine (hut_ws ψ_w hψ_w_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq
        (congrArg 𝓝 ?_)
      · refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [ψ_w]
        rw [ContinuousLinearMap.adjoint_inner_right]
        dsimp only [valL, val0L, ut_seq]
        rw [W1p.valueL_apply, W1p0.valueL_apply]
      · refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [ψ_w]
        rw [ContinuousLinearMap.adjoint_inner_right]
        dsimp only [valL]; rw [W1p.valueL_apply]
    have hM_utt : ∀ k, ∫ s in Ioo 0 T, ‖utt_seq k s‖ ≤ T * C := fun k ↦ by
      have hi_c : Integrable (fun _ : ℝ ↦ C) (volume.restrict (Ioo 0 T)) :=
        integrableOn_const (by simp)
      have h1 : ∫ s in Ioo 0 T, ‖utt_seq k s‖ ≤ ∫ _s in Ioo 0 T, C := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi_c ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hutt_bd k s (Ioo_subset_Icc_self hs)
      rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le] at h1
    have hws_utt : ∀ t ∈ Ioo 0 T, ∀ z : Lp ℝ 2 (volume.restrict (Ioo a b)),
        Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, ⟪utt_seq k s, z⟫_ℝ) atTop
          (𝓝 (∫ s in (0 : ℝ)..t, ⟪u_tt s, z⟫_ℝ)) := fun t ht z ↦ by
      simp_rw [intervalIntegral_inner_eq_setIntegral_indicator ht _ z]
      exact hutt_ws ((Ioo 0 t).indicator (fun _ ↦ z))
        (integrable_indicator_const_Ioo_wl (Ioo 0 t) measurableSet_Ioo z)
    have hrhs := tendsto_setIntegral_primitive_inner hT hut_0_lim hutt_int_seq hu_tt_int hM_utt
      hws_utt hS w
    have hlhs' : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪val0L (ut_seq k 0) + ∫ s in (0 : ℝ)..t, utt_seq k s,
            S.indicator (fun _ ↦ w) t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪W1p.value (u_t_raw t).1, S.indicator (fun _ ↦ w) t⟫_ℝ)) :=
      hlhs.congr fun k ↦ integral_congr_ae (.of_forall fun t ↦ by
        dsimp only [val0L, utt_seq]
        rw [galerkin_vel_ftc hab (happrox (φ k)).1 t])
    exact tendsto_nhds_unique hlhs' hrhs
  have hut_lift : ∀ t ∈ Icc 0 T, ∃ v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ‖v‖ ≤ C ∧ val0L v = ut_tilde_fun t := by
    have hae : (fun t ↦ val0L (u_t_raw t)) =ᵐ[volume.restrict (Ioo 0 T)] ut_tilde_fun :=
      EventuallyEq.trans (.of_forall fun t ↦ W1p0.valueL_apply (u_t_raw t)) hut_raw_eq
    exact exists_mem_closedBall_clm_eq_of_continuousOn_ae hT val0L hut_tilde_cont
      hu_t_raw.2 hae
  let u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦
    if ht : t ∈ Icc 0 T then (hut_lift t ht).choose else 0
  have hut_val_eq : ∀ t ∈ Icc 0 T, W1p.value (u_t t).1 = ut_tilde_fun t := fun t ht ↦ by
    dsimp only [u_t]; simp only [ht, ↓reduceDIte]; rw [← W1p0.valueL_apply]
    exact (hut_lift t ht).choose_spec.2
  have hut_norm_le : ∀ t ∈ Icc 0 T, ‖u_t t‖ ≤ C := fun t ht ↦ by
    dsimp only [u_t]; simp only [ht, ↓reduceDIte]; exact (hut_lift t ht).choose_spec.1
  have hut_zero : u_t 0 = v₀ := Subtype.ext <| W1p.ext_value <| by
    rw [hut_val_eq 0 (left_mem_Icc.2 hT.le)]; simp [ut_tilde_fun]
  have hut_ae : u_t =ᵐ[volume.restrict (Ioo 0 T)] u_t_raw := by
    filter_upwards [hut_raw_eq, ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact Subtype.ext (W1p.ext_value ((hut_val_eq t (Ioo_subset_Icc_self htI)).trans ht.symm))
  have hut_mem : MemLp u_t ⊤ (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound (hu_t_raw.1.congr hut_ae.symm) C
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ hut_norm_le t (Ioo_subset_Icc_self ht))
  exact ⟨u_t, hut_mem, hut_val_eq, hut_tilde_cont.congr hut_val_eq, hut_zero, hut_norm_le, hut_ae⟩

private lemma lift_u_trajectory {a b T μ C : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀)
    (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    (hut_bd : ∀ k, ∀ t ∈ Icc 0 T,
      ‖intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c (φ k) s j) t)‖ ≤ C)
    {u_raw : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t_raw : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_raw : AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C)
    (hu_t_raw : AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C)
    (hz_ws : ∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪toH2Hilb a b (intervalSineGalerkinWkpTwo hab (c (φ k) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ)))
    (hut_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪(intervalSineGalerkinW1p0 hab
            (fun j ↦ deriv (fun s ↦ c (φ k) s j) t) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T,
          ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ)))
    (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hut_norm_le : ∀ t ∈ Icc 0 T, ‖u_t t‖ ≤ C)
    (hut_ae : u_t =ᵐ[volume.restrict (Ioo 0 T)] u_t_raw) :
    ∃ u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      MemLp u ⊤ (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        Wkp.firstOrder 1 (u t) = Wkp.firstOrder 1 u₀ + ∫ s in (0 : ℝ)..t, (u_t s).1) ∧
      (∀ t ∈ Icc 0 T, Wkp.firstOrder 1 (u t) ∈ W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∧
      ContinuousOn (fun t ↦ Wkp.firstOrder 1 (u t)) (Icc 0 T) ∧
      Wkp.firstOrder 1 (u 0) = Wkp.firstOrder 1 u₀ ∧
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) ∧
      u =ᵐ[volume.restrict (Ioo 0 T)] u_raw := by
  classical
  have := isFiniteMeasure_Ioo_wll a b
  have := isFiniteMeasure_Ioo_wll 0 T
  let subL : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
  let foL : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    Wkp.firstOrderL 1
  let u2_seq : ℕ → ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := fun k t ↦
    intervalSineGalerkinWkpTwo hab (c (φ k) t)
  let ut_seq : ℕ → ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k t ↦
    intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c (φ k) s j) t)
  have hut_int_seq : ∀ k,
      Integrable (fun t ↦ (ut_seq k t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
        (volume.restrict (Ioo 0 T)) := fun k ↦ by
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ C ?_)
    · have hc1 : Continuous (fun t (j : Fin (ord (φ k))) ↦ deriv (fun s ↦ c (φ k) s j) t) :=
        continuous_pi fun j ↦ (coeff_contDiff_deriv (happrox (φ k)).1 j).continuous
      have hcont : Continuous (fun t ↦ (ut_seq k t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
        dsimp only [ut_seq]; simp_rw [intervalSineGalerkinW1p0_def]; push_cast
        exact continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp hc1).smul continuous_const
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hut_bd k t (Ioo_subset_Icc_self ht)
  have hut_raw_int : Integrable (fun t ↦ (u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      (volume.restrict (Ioo 0 T)) :=
    (MemLp.of_bound (subL.continuous.comp_aestronglyMeasurable hu_t_raw.1) C
      hu_t_raw.2).integrable one_le_two
  have hu_t_int : Integrable (fun t ↦ (u_t t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      (volume.restrict (Ioo 0 T)) :=
    hut_raw_int.congr (hut_ae.symm.mono fun _ h ↦ congrArg Subtype.val h)
  have hu_raw_h1_int : Integrable (fun t ↦ Wkp.firstOrder 1 (u_raw t))
      (volume.restrict (Ioo 0 T)) := by
    refine MemLp.integrable one_le_two (MemLp.of_bound
      ((foL.continuous.comp_aestronglyMeasurable hu_raw.1).congr
        (.of_forall fun _ ↦ Wkp.firstOrderL_apply _ _)) C ?_)
    filter_upwards [hu_raw.2] with t ht
    have hle : ‖Wkp.firstOrder 1 (u_raw t)‖ ≤ ‖u_raw t‖ := by
      have h1 : ‖Wkp.firstOrder 1 (u_raw t)‖ ^ 2 ≤ ‖u_raw t‖ ^ 2 := by
        have hv : W1p.value (Wkp.firstOrder 1 (u_raw t)) =
            Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (u_raw t)) := by
          rw [Wkp.value_firstOrder, Wkp.lowerOrder_zero (Wkp.lowerOrder 1 (u_raw t)),
            Wkp.value_lowerOrder_one (u_raw t)]
        have hg : W1p.gradient (Wkp.firstOrder 1 (u_raw t)) =
            Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u_raw t)) := by
          rw [Wkp.firstOrder_one, Wkp.iteratedGradient_zero]
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hv, hg,
          ← Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 _,
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 (u_raw t)]
        linarith [sq_nonneg ‖Wkp.iteratedGradient 1 (u_raw t)‖]
      exact le_of_sq_le_sq h1 (norm_nonneg _)
    exact hle.trans ht
  let u_tilde_fun : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    fun t ↦ Wkp.firstOrder 1 u₀ + ∫ s in (0 : ℝ)..t, (u_t s).1
  have hu_tilde_cont : ContinuousOn u_tilde_fun (Icc 0 T) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        hu_t_int ⟨le_rfl, hT.le⟩)
  have hu_tilde_int : Integrable u_tilde_fun (volume.restrict (Ioo 0 T)) :=
    MemLp.integrable one_le_two (hu_tilde_cont.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2)
  have hu_0_lim : Tendsto (fun k ↦ Wkp.firstOrder 1 (u2_seq k 0)) atTop
      (𝓝 (Wkp.firstOrder 1 u₀)) := by
    have heq0 : ∀ k, u2_seq k 0 = intervalSineGalerkinWkpTwo hab
        (fun j : Fin (ord (φ k)) ↦ intervalSineProjCoeff hab (Wkp.value 2 u₀) j.1) := fun k ↦ by
      dsimp only [u2_seq]
      congr 1; funext j; exact ((happrox (φ k)).2.1 j).1
    simp_rw [heq0]
    have hconv := (tendsto_intervalSineGalerkinWkpTwo_projCoeff hab u₀
      (Wkp.firstOrder_one u₀ ▸ hdata.1)).comp hord
    have hval := foL.continuous.continuousAt.tendsto.comp hconv
    refine hval.congr' (Eventually.of_forall fun k ↦ Wkp.firstOrderL_apply _ _) |>.trans_eq
      (congrArg 𝓝 (Wkp.firstOrderL_apply 1 u₀))
  have hu_raw_eq : (fun t ↦ Wkp.firstOrder 1 (u_raw t)) =ᵐ[volume.restrict (Ioo 0 T)]
      u_tilde_fun := by
    refine ae_eq_of_forall_indicator_inner_eq hu_raw_h1_int hu_tilde_int fun S hS w ↦ ?_
    let ψ_H : ℝ → H2Hilb a b :=
      fun t ↦ WithLp.toLp 2 (S.indicator (fun _ ↦ w) t, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))))
    have hψ_H_int : Integrable ψ_H (volume.restrict (Ioo 0 T)) :=
      ((h2InlL a b).integrable_comp (integrable_indicator_const_Ioo_wl S hS w)).congr
        (.of_forall fun _ ↦ h2InlL_apply a b _)
    have hlhs : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪(intervalSineGalerkinW1p0 hab (c (φ k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
            S.indicator (fun _ ↦ w) t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪Wkp.firstOrder 1 (u_raw t), S.indicator (fun _ ↦ w) t⟫_ℝ)) := by
      refine (hz_ws ψ_H hψ_H_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq
        (congrArg 𝓝 ?_)
      · refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [ψ_H]
        rw [toH2Hilb_apply, WithLp.prod_inner_apply, inner_zero_right, add_zero,
          Wkp.firstOrder_one, lowerOrder_intervalSineGalerkinWkpTwo]
      · refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [ψ_H]
        rw [toH2Hilb_apply, WithLp.prod_inner_apply, inner_zero_right, add_zero]
    have hM_ut : ∀ k, ∫ s in Ioo 0 T,
        ‖(ut_seq k s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ≤ T * C := fun k ↦ by
      have hi_c : Integrable (fun _ : ℝ ↦ C) (volume.restrict (Ioo 0 T)) :=
        integrableOn_const (by simp)
      have h1 : ∫ s in Ioo 0 T, ‖(ut_seq k s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ≤
          ∫ _s in Ioo 0 T, C := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi_c ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hut_bd k s (Ioo_subset_Icc_self hs)
      rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le] at h1
    have hws_ut : ∀ t ∈ Ioo 0 T, ∀ z : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t,
          ⟪(ut_seq k s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), z⟫_ℝ) atTop
          (𝓝 (∫ s in (0 : ℝ)..t,
            ⟪(u_t s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), z⟫_ℝ)) := fun t ht z ↦ by
      have h1 : ∫ s in (0 : ℝ)..t,
            ⟪(u_t s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), z⟫_ℝ =
          ∫ s in Ioo 0 T,
            ⟪(u_t_raw s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
              (Ioo 0 t).indicator (fun _ ↦ z) s⟫_ℝ := by
        rw [intervalIntegral_inner_eq_setIntegral_indicator ht _ z]
        refine integral_congr_ae (hut_ae.mono fun s hs ↦ ?_)
        dsimp only; rw [hs]
      rw [h1]
      simp_rw [intervalIntegral_inner_eq_setIntegral_indicator ht _ z]
      exact hut_ws ((Ioo 0 t).indicator (fun _ ↦ z))
        (integrable_indicator_const_Ioo_wl (Ioo 0 t) measurableSet_Ioo z)
    have hrhs := tendsto_setIntegral_primitive_inner
      (H := W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (a₀_seq := fun k ↦ Wkp.firstOrder 1 (u2_seq k 0)) (a₀ := Wkp.firstOrder 1 u₀)
      (v_seq := fun k s ↦ (ut_seq k s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      (v := fun s ↦ (u_t s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      hT hu_0_lim hut_int_seq hu_t_int hM_ut hws_ut hS w
    have hlhs' : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪Wkp.firstOrder 1 (u2_seq k 0) +
            ∫ s in (0 : ℝ)..t, (ut_seq k s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
            S.indicator (fun _ ↦ w) t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪Wkp.firstOrder 1 (u_raw t), S.indicator (fun _ ↦ w) t⟫_ℝ)) :=
      hlhs.congr fun k ↦ integral_congr_ae (.of_forall fun t ↦ by
        have hftc := galerkin_disp_ftc hab (happrox (φ k)).1 t
        have h0_eq : Wkp.firstOrder 1 (u2_seq k 0) =
            (intervalSineGalerkinW1p0 hab (c (φ k) 0) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
          dsimp only [u2_seq]; rw [Wkp.firstOrder_one, lowerOrder_intervalSineGalerkinWkpTwo]
        dsimp only [ut_seq]
        rw [h0_eq, ← hftc])
    exact tendsto_nhds_unique hlhs' hrhs
  have hu_lift : ∀ t ∈ Icc 0 T,
      ∃ z : h2Range a b, ‖z‖ ≤ C ∧ h2FirstOrderL a b z = u_tilde_fun t := by
    have : CompleteSpace (h2Range a b) := (isClosed_h2Range a b).completeSpace_coe
    let z_raw : ℝ → h2Range a b := fun t ↦ h2Equiv a b (u_raw t)
    have hz_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖z_raw t‖ ≤ C :=
      hu_raw.2.mono fun t ht ↦ by simpa only [z_raw, (h2Equiv a b).norm_map] using ht
    have hae : (fun t ↦ h2FirstOrderL a b (z_raw t)) =ᵐ[volume.restrict (Ioo 0 T)] u_tilde_fun :=
      EventuallyEq.trans (.of_forall fun t ↦ h2FirstOrderL_coe_apply a b (u_raw t)) hu_raw_eq
    exact exists_mem_closedBall_clm_eq_of_continuousOn_ae hT (h2FirstOrderL a b) hu_tilde_cont
      hz_bdd hae
  let u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := fun t ↦
    if ht : t ∈ Icc 0 T then (h2Equiv a b).symm (hu_lift t ht).choose else 0
  have hu_fo_eq : ∀ t ∈ Icc 0 T, Wkp.firstOrder 1 (u t) = u_tilde_fun t := fun t ht ↦ by
    dsimp only [u]; simp only [ht, ↓reduceDIte]; rw [firstOrder_h2Equiv_symm_eq]
    exact (hu_lift t ht).choose_spec.2
  have hu_norm_le : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C := fun t ht ↦ by
    dsimp only [u]; simp only [ht, ↓reduceDIte]; rw [(h2Equiv a b).symm.norm_map]
    exact (hu_lift t ht).choose_spec.1
  have hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)] u_raw := by
    filter_upwards [hu_raw_eq, ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact Wkp.ext_lowerOrder 1 <| by
      rw [← Wkp.firstOrder_one, ← Wkp.firstOrder_one, hu_fo_eq t (Ioo_subset_Icc_self htI), ht]
  have hu_mem : MemLp u ⊤ (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound (hu_raw.1.congr hu_ae.symm) C
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ hu_norm_le t (Ioo_subset_Icc_self ht))
  refine ⟨u, hu_mem, hu_fo_eq, ?_, ?_, ?_, hu_norm_le, hu_ae⟩
  · intro t ht
    rw [hu_fo_eq t ht]
    refine Submodule.add_mem _ hdata.1 ?_
    have hi : IntervalIntegrable u_t volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((MemLp.of_bound (hu_t_raw.1.congr hut_ae.symm) C
          (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦
            hut_norm_le s (Ioo_subset_Icc_self hs))).integrable one_le_two |>.mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hsub_int : (∫ s in (0 : ℝ)..t, (u_t s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
        subL (∫ s in (0 : ℝ)..t, u_t s) := by
      have hcongr : (∫ s in (0 : ℝ)..t, (u_t s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
          ∫ s in (0 : ℝ)..t, subL (u_t s) := intervalIntegral.integral_congr fun _ _ ↦ rfl
      rw [hcongr, subL.intervalIntegral_comp_comm hi]
    rw [hsub_int]
    exact (∫ s in (0 : ℝ)..t, u_t s).2
  · exact hu_tilde_cont.congr hu_fo_eq
  · rw [hu_fo_eq 0 (left_mem_Icc.2 hT.le)]
    simp only [u_tilde_fun, intervalIntegral.integral_same, add_zero]

/-- Lift compactness limit trajectories `(u_raw, u_t_raw, u_tt, θ_raw, θ_t)` of half-Galerkin
approximations to continuous-in-time Bochner primitive representatives `(u, u_t, θ)` on
`[0, T]` with uniform norm bounds `≤ C` and a.e. agreement with the raw limits. -/
theorem lift_weak_limits_of_compactness_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀)
    (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    {C : ℝ}
    (hbd : ∀ n,
      (∀ t ∈ Icc 0 T,
        ‖intervalSineGalerkinW1p0 hab (c n t)‖ ≤ C ∧
        ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c n s k) t)‖ ≤ C ∧
        ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
        ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C ∧
        ‖θ_n n t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt n s‖ ^ 2 ≤ C ^ 2)
    {u_raw : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t_raw : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ_raw : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hu_raw : AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C)
    (hu_t_raw : AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C)
    (hu_tt : AEStronglyMeasurable u_tt (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_tt t‖ ≤ C)
    (hθ_raw : AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C)
    (hθt_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)))
    (hz_ws : ∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪toH2Hilb a b (intervalSineGalerkinWkpTwo hab (c (φ k) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ)))
    (hut_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪(intervalSineGalerkinW1p0 hab
            (fun j ↦ deriv (fun s ↦ c (φ k) s j) t) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T,
          ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ)))
    (hutt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_tt t, ψ t⟫_ℝ)))
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hθt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_nt (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ))) :
    ∃ (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      MemLp u ⊤ (volume.restrict (Ioo 0 T)) ∧
      MemLp u_t ⊤ (volume.restrict (Ioo 0 T)) ∧
      MemLp θ ⊤ (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        Wkp.firstOrder 1 (u t) = Wkp.firstOrder 1 u₀ + ∫ s in (0 : ℝ)..t, (u_t s).1) ∧
      (∀ t ∈ Icc 0 T,
        W1p.value (u_t t).1 = W1p.value v₀.1 + ∫ s in (0 : ℝ)..t, u_tt s) ∧
      (∀ t ∈ Icc 0 T,
        W1p.value (θ t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_t s) ∧
      (∀ t ∈ Icc 0 T, Wkp.firstOrder 1 (u t) ∈ W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∧
      ContinuousOn (fun t ↦ Wkp.firstOrder 1 (u t)) (Icc 0 T) ∧
      Wkp.firstOrder 1 (u 0) = Wkp.firstOrder 1 u₀ ∧
      ContinuousOn (fun t ↦ W1p.value (u_t t).1) (Icc 0 T) ∧
      u_t 0 = v₀ ∧
      ContinuousOn (fun t ↦ W1p.value (θ t)) (Icc 0 T) ∧
      θ 0 = θ₀ ∧
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ C ∧ ‖u_t t‖ ≤ C ∧ ‖θ t‖ ≤ C) ∧
      u =ᵐ[volume.restrict (Ioo 0 T)] u_raw ∧
      u_t =ᵐ[volume.restrict (Ioo 0 T)] u_t_raw ∧
      θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw := by
  obtain ⟨θ, hθ_mem, hθ_val_eq, hθ_cont, hθ_zero, hθ_norm_le, hθ_ae⟩ :=
    lift_theta_trajectory hT hab ord φ c θ_n θ_nt happrox
      (fun k ↦ ⟨fun t ht ↦ (hbd (φ k)).1 t ht |>.2.2.2.2, (hbd (φ k)).2⟩)
      hθ_raw hθt_mem hθ_ws hθt_ws
  obtain ⟨u_t, hut_mem, hut_val_eq, hut_cont, hut_zero, hut_norm_le, hut_ae⟩ :=
    lift_ut_trajectory hab hT ord φ hord c θ_n θ_nt happrox
      (fun k t ht ↦ (hbd (φ k)).1 t ht |>.2.2.2.1)
      hu_t_raw hu_tt hut_ws hutt_ws
  obtain ⟨u, hu_mem, hu_fo_eq, hu_h10, hu_cont, hu_zero, hu_norm_le, hu_ae⟩ :=
    lift_u_trajectory hab hT hdata ord φ hord c θ_n θ_nt happrox
      (fun k t ht ↦ (hbd (φ k)).1 t ht |>.2.1)
      hu_raw hu_t_raw hz_ws hut_ws u_t hut_norm_le hut_ae
  exact ⟨u, u_t, θ, hu_mem, hut_mem, hθ_mem, hu_fo_eq, hut_val_eq, hθ_val_eq, hu_h10, hu_cont,
    hu_zero, hut_cont, hut_zero, hθ_cont, hθ_zero,
    fun t ht ↦ ⟨hu_norm_le t ht, hut_norm_le t ht, hθ_norm_le t ht⟩, hu_ae, hut_ae, hθ_ae⟩

end Papers.arxiv_2303_12522
