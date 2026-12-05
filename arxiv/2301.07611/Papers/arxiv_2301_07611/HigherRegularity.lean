module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.OneDimSolutions
public import Papers.arxiv_2301_07611.PeriodicLift
public import Papers.arxiv_2301_07611.PhaseRegularity
public import Papers.arxiv_2301_07611.WellPosedness
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Papers.arxiv_2301_07611.ClassicalSolutions
import Papers.arxiv_2301_07611.GradientRegularity
import Papers.arxiv_2301_07611.HessianHolder
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Higher Regularity in Each Phase and Global Well-Posedness

Formalizes the culminating Section 5 and Section 1 theorems of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`) under standard Lean
axioms:

* `thm_higher_reg` and `thm_higher_reg_smooth` (`thm:higher_reg`,
  `JMFM_resubmission.tex:1165–1180`):
  `C^{k+2,\alpha}_{\mathrm{loc}}` and `C^\infty` regularity away from the interface `{M = ∂₃p}`,
  handling general (not necessarily zero-mean) `PV_e` via fluctuation projection
  `periodicFluctProjL2`.
* `thm_wp` (`thm:wp`, `JMFM_resubmission.tex:306–316, 1292–1295`):
  global well-posedness in $\mathring{H}^1(\mathbb{T}^3)$ for all `M ∈ L²`, `PV_e ∈ H⁻¹`,
  uniform global `C^{1,\alpha}` and phase-wise `C^\infty` regularity for smooth data, and
  sharpness (`C^{1,1}` but not `C²`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Matrix MeasureTheory Metric Set
open TopologicalSpace Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma twoPi_pos_hr : 0 < 2 * Real.pi := Real.two_pi_pos

/-! ### 1. Higher Regularity in Each Phase (`thm:higher_reg`) -/

private lemma holderOnWith_iteratedFDeriv_neg_add_const {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {k : ℕ} {α : ℝ≥0} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (c : ℝ)
    (hf : ContDiffOn ℝ k f U)
    (hf_hol : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) T) :
    ContDiffOn ℝ k (fun x ↦ -f x + c) U ∧
    ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ k (fun y ↦ -f y + c)) T := by
  refine ⟨hf.neg.add contDiffOn_const, fun x hx ↦ ?_⟩
  obtain ⟨T, hT, K, hK⟩ := hf_hol x hx
  rcases eq_or_ne k 0 with rfl | hk
  · simp_rw [TauCeti.holderOnWith_iteratedFDeriv_zero_iff] at hK ⊢
    refine ⟨T, hT, K, HolderOnWith.of_dist_le fun a ha b hb ↦ ?_⟩
    simpa only [Real.dist_eq, show -f a + c - (-f b + c) = -(f a - f b) by ring, abs_neg] using
      hK.dist_le ha hb
  · refine ⟨T ∩ U, Filter.inter_mem hT (hU.mem_nhds hx), K,
      HolderOnWith.of_dist_le fun a ha b hb ↦ ?_⟩
    have hfa : ContDiffAt ℝ k f a := hf.contDiffAt (hU.mem_nhds ha.2)
    have hfb : ContDiffAt ℝ k f b := hf.contDiffAt (hU.mem_nhds hb.2)
    have hca : ContDiffAt ℝ k (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) a := contDiffAt_const
    have hcb : ContDiffAt ℝ k (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) b := contDiffAt_const
    have ha_eq : iteratedFDeriv ℝ k (fun y ↦ -f y + c) a = -iteratedFDeriv ℝ k f a := by
      rw [fun_iteratedFDeriv_add_apply hfa.neg hca,
        show (fun y ↦ -f y) = -f from rfl, iteratedFDeriv_neg_apply,
        iteratedFDeriv_const_of_ne hk, Pi.zero_apply, add_zero]
    have hb_eq : iteratedFDeriv ℝ k (fun y ↦ -f y + c) b = -iteratedFDeriv ℝ k f b := by
      rw [fun_iteratedFDeriv_add_apply hfb.neg hcb,
        show (fun y ↦ -f y) = -f from rfl, iteratedFDeriv_neg_apply,
        iteratedFDeriv_const_of_ne hk, Pi.zero_apply, add_zero]
    rw [ha_eq, hb_eq, dist_neg_neg]
    exact hK.dist_le ha.1 hb.1

private lemma holderOnWith_iteratedFDeriv_add_half_mul {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {k : ℕ} {α : ℝ≥0} {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₁ : ContDiffOn ℝ k f₁ U) (hf₂ : ContDiffOn ℝ k f₂ U)
    (h₁ : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f₁) T)
    (h₂ : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f₂) T) :
    ContDiffOn ℝ k (fun x ↦ f₁ x + (1 / 2 : ℝ) * f₂ x) U ∧
    ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ k (fun y ↦ f₁ y + (1 / 2 : ℝ) * f₂ y)) T := by
  refine ⟨hf₁.add (contDiffOn_const.mul hf₂), fun x hx ↦ ?_⟩
  obtain ⟨T₁, hT₁, K₁, hK₁⟩ := h₁ x hx
  obtain ⟨T₂, hT₂, K₂, hK₂⟩ := h₂ x hx
  refine ⟨U ∩ (T₁ ∩ T₂), Filter.inter_mem (hU.mem_nhds hx) (Filter.inter_mem hT₁ hT₂),
    K₁ + (1 / 2 : ℝ≥0) * K₂, HolderOnWith.of_dist_le fun a ha b hb ↦ ?_⟩
  have h1a : ContDiffAt ℝ k f₁ a := hf₁.contDiffAt (hU.mem_nhds ha.1)
  have h1b : ContDiffAt ℝ k f₁ b := hf₁.contDiffAt (hU.mem_nhds hb.1)
  have h2a : ContDiffAt ℝ k f₂ a := hf₂.contDiffAt (hU.mem_nhds ha.1)
  have h2b : ContDiffAt ℝ k f₂ b := hf₂.contDiffAt (hU.mem_nhds hb.1)
  have ha_eq : iteratedFDeriv ℝ k (fun y ↦ f₁ y + (1 / 2 : ℝ) * f₂ y) a =
      iteratedFDeriv ℝ k f₁ a + (1 / 2 : ℝ) • iteratedFDeriv ℝ k f₂ a := by
    rw [show (fun y ↦ f₁ y + (1 / 2 : ℝ) * f₂ y) = fun y ↦ f₁ y + (1 / 2 : ℝ) • f₂ y from rfl,
      fun_iteratedFDeriv_add_apply h1a (h2a.const_smul (1 / 2 : ℝ)),
      iteratedFDeriv_const_smul_apply' h2a]
  have hb_eq : iteratedFDeriv ℝ k (fun y ↦ f₁ y + (1 / 2 : ℝ) * f₂ y) b =
      iteratedFDeriv ℝ k f₁ b + (1 / 2 : ℝ) • iteratedFDeriv ℝ k f₂ b := by
    rw [show (fun y ↦ f₁ y + (1 / 2 : ℝ) * f₂ y) = fun y ↦ f₁ y + (1 / 2 : ℝ) • f₂ y from rfl,
      fun_iteratedFDeriv_add_apply h1b (h2b.const_smul (1 / 2 : ℝ)),
      iteratedFDeriv_const_smul_apply' h2b]
  have hd1 := hK₁.dist_le ha.2.1 hb.2.1
  have hd2 := hK₂.dist_le ha.2.2 hb.2.2
  rw [dist_eq_norm] at hd1 hd2
  rw [ha_eq, hb_eq, dist_eq_norm,
    show (iteratedFDeriv ℝ k f₁ a + (1 / 2 : ℝ) • iteratedFDeriv ℝ k f₂ a) -
        (iteratedFDeriv ℝ k f₁ b + (1 / 2 : ℝ) • iteratedFDeriv ℝ k f₂ b) =
      (iteratedFDeriv ℝ k f₁ a - iteratedFDeriv ℝ k f₁ b) +
        (1 / 2 : ℝ) • (iteratedFDeriv ℝ k f₂ a - iteratedFDeriv ℝ k f₂ b) by module]
  have hnorm := norm_add_le (iteratedFDeriv ℝ k f₁ a - iteratedFDeriv ℝ k f₁ b)
    ((1 / 2 : ℝ) • (iteratedFDeriv ℝ k f₂ a - iteratedFDeriv ℝ k f₂ b))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hnorm
  calc ‖(iteratedFDeriv ℝ k f₁ a - iteratedFDeriv ℝ k f₁ b) +
        (1 / 2 : ℝ) • (iteratedFDeriv ℝ k f₂ a - iteratedFDeriv ℝ k f₂ b)‖
      ≤ ‖iteratedFDeriv ℝ k f₁ a - iteratedFDeriv ℝ k f₁ b‖ +
          (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ k f₂ a - iteratedFDeriv ℝ k f₂ b‖ := hnorm
    _ ≤ (K₁ : ℝ) * dist a b ^ (α : ℝ) + (1 / 2 : ℝ) * ((K₂ : ℝ) * dist a b ^ (α : ℝ)) :=
        add_le_add hd1 (mul_le_mul_of_nonneg_left hd2 (by norm_num))
    _ = ((K₁ + (1 / 2 : ℝ≥0) * K₂ : ℝ≥0) : ℝ) * dist a b ^ (α : ℝ) := by push_cast; ring

/-- **Higher regularity in each phase** (`thm:higher_reg`, `JMFM_resubmission.tex:1165–1180`):
if `q > 3`, `k : ℕ`, `α ∈ (0, 1)`, `M ∈ H¹` is continuous with `∇M, ∇∂₃M ∈ L^q({M < ∂₃p})` and
`∂₃M ∈ C^{k,α}_{\mathrm{loc}}({M < ∂₃p})`, and `PV_e ∈ L^q(𝕋³)` with
`∇PV_e ∈ L^q({M ≠ ∂₃p})` and `PV_e ∈ C^{k,α}_{\mathrm{loc}}({M ≠ ∂₃p})` (without requiring
`PV_e` to have mean zero), then `pLift ∈ C^{k+2,α}_{\mathrm{loc}}({M ≠ ∂₃p})` (matching Gilbarg–
Trudinger Theorem 6.17 cited at `JMFM_resubmission.tex:1179`, sharpening the
`JMFM_resubmission.tex:1172` `C^{k,α}` typo). -/
theorem thm_higher_reg {q : ℝ} (hq : 3 < q) (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (M : H1Torus) (M_cont : C(T3, ℝ)) (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    (PV_e : L2Torus) (p : ZeroMeanH1Dot) (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    (hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (dM3 : T3 → EuclideanSpace ℝ (Fin 3))
    (hdM3_weak : TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)))
    (hdM3q : MemLp dM3 (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hM3_cd : ContDiffOn ℝ k
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
      (unsatPhaseSet M_cont p))
    (hM3_hol : ∀ x ∈ unsatPhaseSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal α)
        (iteratedFDeriv ℝ k (TauCeti.MeasureTheory.preciseRepresentative volume
          (liftTorus (partialDeriv 2 M).val))) T)
    (hPVq : MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure)
    (dPV : T3 → EuclideanSpace ℝ (Fin 3))
    (hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)))
    (hdPVq : MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z}))
    (hPV_cd : ContDiffOn ℝ k
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
      (nonInterfaceSet M_cont p))
    (hPV_hol : ∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal α)
        (iteratedFDeriv ℝ k (TauCeti.MeasureTheory.preciseRepresentative volume
          (liftTorus (PV_e : T3 → ℝ)))) T) :
    ∃ pLift : EuclideanSpace ℝ (Fin 3) → ℝ,
      liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
      ContDiff ℝ 1 pLift ∧
      liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), liftPartial3 p x = gradient pLift x 2) ∧
      ContDiffOn ℝ (k + 2) pLift (nonInterfaceSet M_cont p) ∧
      ∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal α) (iteratedFDeriv ℝ (k + 2) pLift) T := by
  let c : ℝ := periodicMean PV_e
  let PV₀ : L2Torus := periodicFluctProjL2 3 twoPi_pos_hr PV_e
  have hPV₀_zm : IsPeriodicZeroMean PV₀ := isPeriodicZeroMean_periodicFluctProjL2 twoPi_pos_hr PV_e
  let hc_mem : MemLp (fun _ : T3 ↦ c) 2 torusMeasure := memLp_const c
  have hPV₀_sub : PV₀ = PV_e - hc_mem.toLp (fun _ ↦ c) := by
    refine eq_of_torusCoeff_eq_periodic twoPi_pos_hr (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_periodicFluctProjL2, torusCosCoeff_sub_periodic twoPi_pos_hr,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_hr).1 hc_mem.coeFn_toLp),
        torusCosCoeff_const]
      by_cases hn : n = 0
      · subst hn; simp [c, periodicMean_def]
      · simp [hn]
    · rw [torusSinCoeff_periodicFluctProjL2, torusSinCoeff_sub_periodic twoPi_pos_hr,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos_hr).1 hc_mem.coeFn_toLp),
        torusSinCoeff_const, sub_zero]
      by_cases hn : n = 0
      · subst hn; simp [torusSinCoeff_zero]
      · simp [hn]
  have hPV₀_ae : (PV₀ : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ PV_e z - c := by
    rw [hPV₀_sub]
    filter_upwards [Lp.coeFn_sub PV_e (hc_mem.toLp (fun _ ↦ c)), hc_mem.coeFn_toLp] with z hz hc
    change (PV_e - hc_mem.toLp (fun _ ↦ c)) z = PV_e z - c
    rw [hz, Pi.sub_apply, hc]
  have hp₀ : weakSolution M.val (l2ToHMinus1 PV₀) p := by
    rw [weakSolution_iff] at hp ⊢
    intro φ
    rw [l2ToHMinus1_apply, inner_periodicFluctProjL2_eq_of_zeroMean twoPi_pos_hr PV_e
      (by simpa [PeriodicSobolev.toL2_apply] using φ.zeroMean)]
    simpa only [l2ToHMinus1_apply] using hp φ
  have hPV₀q : MemLp (PV₀ : T3 → ℝ) (ENNReal.ofReal q) torusMeasure :=
    (hPVq.sub (memLp_const c)).ae_eq hPV₀_ae.symm
  have hdPV₀_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV₀ : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hsub := (hdPV_weak.hasWeakLineDerivOn v).sub
      (TauCeti.hasWeakLineDerivOn_const c (μ := volume) (Ω := nonInterfaceOpens M_cont p) (v := v))
    have hae : (liftTorus (PV_e : T3 → ℝ) - fun _ ↦ c)
        =ᵐ[volume.restrict (nonInterfaceOpens M_cont p : Set _)] liftTorus (PV₀ : T3 → ℝ) := by
      refine ae_restrict_of_ae ((ae_liftTorus hPV₀_ae.symm).mono fun x hx ↦ ?_)
      change liftTorus (PV_e : T3 → ℝ) x - c = liftTorus (PV₀ : T3 → ℝ) x
      simpa only [liftTorus_apply] using hx
    refine (hsub.congr_ae hae).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    change innerSL ℝ (liftTorusVec dPV x) v - 0 = innerSL ℝ (liftTorusVec dPV x) v
    exact sub_zero _
  obtain ⟨hPV₀_cont, -, -, -, pLift, hpLift_ae, hpLift_cd, hpLift_grad, hp3_eq, hpLift_cd2, -,
      hunsat_pde, hsat_pde⟩ :=
    thm_classical_sols_each_phase hq M M_cont hM_cont PV₀ hPV₀_zm p hp₀ hMq dM3 hdM3_weak hdM3q
      hPV₀q dPV hdPV₀_weak hdPVq
  obtain ⟨G, -, hG_ae, -, -, -, -, -, -, -, -, -, -⟩ :=
    cor_phases_are_open hq M M_cont hM_cont PV_e p hp hMq hPVq
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hu_open : IsOpen (unsatPhaseSet M_cont p) := hphase.1
  have hs_open : IsOpen (satPhaseSet M_cont p) := hphase.2.1
  have hn_open : IsOpen (nonInterfaceSet M_cont p) := hphase.2.2.1
  let PVLift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ))
  let PV₀Lift := TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV₀ : T3 → ℝ))
  let M3Lift :=
    TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val)
  have hPV_ae_res : liftTorus (PV_e : T3 → ℝ) =ᵐ[volume.restrict (nonInterfaceSet M_cont p)]
      PVLift := by
    rw [← hphase.2.2.2.2.2]
    exact TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative
      (nonInterfaceOpens M_cont p).isOpen hdPV_weak.locallyIntegrableOn
  have hPV₀_ae_res : liftTorus (PV₀ : T3 → ℝ) =ᵐ[volume.restrict (nonInterfaceSet M_cont p)]
      PV₀Lift := by
    rw [← hphase.2.2.2.2.2]
    exact TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative
      (nonInterfaceOpens M_cont p).isOpen hdPV₀_weak.locallyIntegrableOn
  have hPV₀_eq : Set.EqOn PV₀Lift (fun x ↦ PVLift x - c) (nonInterfaceSet M_cont p) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hn_open hPV₀_cont
      (hPV_cd.continuousOn.sub continuousOn_const)
    filter_upwards [hPV₀_ae_res, hPV_ae_res, ae_restrict_of_ae (ae_liftTorus hPV₀_ae)] with
      x hx0 hx1 hx2
    simp only [← hx0, ← hx1, liftTorus_apply]
    exact hx2
  have hrhs_sat := holderOnWith_iteratedFDeriv_neg_add_const hn_open c hPV_cd hPV_hol
  have hrhs_unsat := holderOnWith_iteratedFDeriv_add_half_mul hu_open
    (hrhs_sat.1.mono (nonInterfaceSet_eq_union M_cont p ▸ Set.subset_union_left)) hM3_cd
    (fun x hx ↦ hrhs_sat.2 x (nonInterfaceSet_eq_union M_cont p ▸ Set.mem_union_left _ hx)) hM3_hol
  have hunsat_reg := const_elliptic_higher_reg (A := Matrix.diagonal ![1, 1, (1 / 2 : ℝ)])
    (lam := 1 / 2) (Lam := 1) (by norm_num)
    (fun ξ ↦ by
      simpa only [unsatEllipticMatrix_def, Matrix.toQuadraticForm'_apply] using
        isUniformlyElliptic_unsatEllipticMatrix.lower_bound
          (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 3))) ξ)
    (fun ξ ↦ by
      simpa only [unsatEllipticMatrix_def, Matrix.toQuadraticForm'_apply, ← sq, mul_assoc] using
        (le_abs_self _).trans (isUniformlyElliptic_unsatEllipticMatrix.upper_bound 0 ξ ξ))
    hα hα1 k (U := unsatPhaseOpens M_cont p)
    (f := fun x ↦ -PVLift x + c + (1 / 2 : ℝ) * M3Lift x)
    (hpLift_cd2.mono (by rw [hphase.2.2.2.1]; exact nonInterfaceSet_eq_union M_cont p ▸
      Set.subset_union_left))
    (fun x hx ↦ by
      change x ∈ (unsatPhaseOpens M_cont p : Set _) at hx
      rw [hphase.2.2.2.1] at hx
      have hpde := (hunsat_pde x hx).1
      have hPV₀x :
          TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV₀ : T3 → ℝ)) x =
            PVLift x - c :=
        hPV₀_eq (nonInterfaceSet_eq_union M_cont p ▸ Set.mem_union_left _ hx)
      rw [hPV₀x] at hpde
      rw [hpde]; ring)
    (by rw [hphase.2.2.2.1]; exact hrhs_unsat.1)
    (fun x hx ↦ by
      change x ∈ (unsatPhaseOpens M_cont p : Set _) at hx
      rw [hphase.2.2.2.1] at hx
      exact hrhs_unsat.2 x hx)
  have hsat_reg := const_elliptic_higher_reg (A := (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (lam := 1 / 2) (Lam := 1) (by norm_num)
    (fun ξ ↦ by
      simpa only [Matrix.toQuadraticForm'_apply] using
        isUniformlyElliptic_one_phase.lower_bound
          (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 3))) ξ)
    (fun ξ ↦ by
      simpa only [Matrix.toQuadraticForm'_apply, ← sq, mul_assoc] using
        (le_abs_self _).trans (isUniformlyElliptic_one_phase.upper_bound 0 ξ ξ))
    hα hα1 k (U := satPhaseOpens M_cont p) (f := fun x ↦ -PVLift x + c)
    (hpLift_cd2.mono (by rw [hphase.2.2.2.2.1]; exact nonInterfaceSet_eq_union M_cont p ▸
      Set.subset_union_right))
    (fun x hx ↦ by
      change x ∈ (satPhaseOpens M_cont p : Set _) at hx
      rw [hphase.2.2.2.2.1] at hx
      have hpde := (hsat_pde x hx).1
      have hPV₀x :
          TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV₀ : T3 → ℝ)) x =
            PVLift x - c :=
        hPV₀_eq (nonInterfaceSet_eq_union M_cont p ▸ Set.mem_union_right _ hx)
      rw [hPV₀x] at hpde
      rw [hpde]; ring)
    (by rw [hphase.2.2.2.2.1]; exact hrhs_sat.1.mono (nonInterfaceSet_eq_union M_cont p ▸
      Set.subset_union_right))
    (fun x hx ↦ by
      change x ∈ (satPhaseOpens M_cont p : Set _) at hx
      rw [hphase.2.2.2.2.1] at hx
      exact hrhs_sat.2 x (nonInterfaceSet_eq_union M_cont p ▸ Set.mem_union_right _ hx))
  refine ⟨pLift, hpLift_ae, hpLift_cd, hpLift_grad, hp3_eq, ?_, ?_⟩
  · refine hn_open.contDiffOn_iff.2 fun x hx ↦ ?_
    rw [nonInterfaceSet_eq_union] at hx
    rcases hx with hxu | hxs
    · exact hunsat_reg.1.contDiffAt (by rw [hphase.2.2.2.1]; exact hu_open.mem_nhds hxu)
    · exact hsat_reg.1.contDiffAt (by rw [hphase.2.2.2.2.1]; exact hs_open.mem_nhds hxs)
  · intro x hx
    rw [nonInterfaceSet_eq_union] at hx
    rcases hx with hxu | hxs
    · exact hunsat_reg.2 x (by
        change x ∈ (unsatPhaseOpens M_cont p : Set _)
        rw [hphase.2.2.2.1]; exact hxu)
    · exact hsat_reg.2 x (by
        change x ∈ (satPhaseOpens M_cont p : Set _)
        rw [hphase.2.2.2.2.1]; exact hxs)

/-- **Smoothness in each phase** (`thm:higher_reg`, `JMFM_resubmission.tex:1173–1174`):
if `∂₃M` is `C^\infty` on `{M < ∂₃p}` and `PV_e` is `C^\infty` on `{M ≠ ∂₃p}` (in addition to
`L^q` gradient hypotheses for `q > 3`), then `pLift` is `C^\infty` on `{M ≠ ∂₃p}`. -/
theorem thm_higher_reg_smooth {q : ℝ} (hq : 3 < q)
    (M : H1Torus) (M_cont : C(T3, ℝ)) (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    (PV_e : L2Torus) (p : ZeroMeanH1Dot) (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    (hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (dM3 : T3 → EuclideanSpace ℝ (Fin 3))
    (hdM3_weak : TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)))
    (hdM3q : MemLp dM3 (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hM3_smooth : ContDiffOn ℝ ∞
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
      (unsatPhaseSet M_cont p))
    (hPVq : MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure)
    (dPV : T3 → EuclideanSpace ℝ (Fin 3))
    (hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)))
    (hdPVq : MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z}))
    (hPV_smooth : ContDiffOn ℝ ∞
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
      (nonInterfaceSet M_cont p)) :
    ∃ pLift : EuclideanSpace ℝ (Fin 3) → ℝ,
      liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
      ContDiff ℝ 1 pLift ∧
      liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), liftPartial3 p x = gradient pLift x 2) ∧
      ContDiffOn ℝ ∞ pLift (nonInterfaceSet M_cont p) := by
  obtain ⟨G, pLift, hG_ae, hpLift_cd, hpLift_ae, hpLift_grad, -, -, -, -, -, -, -⟩ :=
    cor_phases_are_open hq M M_cont hM_cont PV_e p hp hMq hPVq
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  refine ⟨pLift, hpLift_ae, hpLift_cd, ?_,
    fun x ↦ (liftPartial3_eq_of_ae_continuous hG_ae x).trans (congrArg (fun v ↦ v 2)
      (hpLift_grad x)).symm, contDiffOn_infty.2 fun k ↦ ?_⟩
  · filter_upwards [ae_liftTorusVec_eq hG_ae] with x hx
    exact (hx.trans (liftTorusVec_apply _ x)).trans (hpLift_grad x).symm
  · have hm3 := locallyHolder_iteratedFDeriv_of_contDiffOn_infty hphase.1 hM3_smooth k
    have hpv := locallyHolder_iteratedFDeriv_of_contDiffOn_infty hphase.2.2.1 hPV_smooth k
    obtain ⟨pLift_k, hpLift_k_ae, hpLift_k_cd, -, -, hpLift_k_cd2, -⟩ :=
      thm_higher_reg hq k (α := 1 / 2) (by norm_num) (by norm_num) M M_cont hM_cont PV_e p hp hMq
        dM3 hdM3_weak hdM3q hm3.1 hm3.2 hPVq dPV hdPV_weak hdPVq hpv.1 hpv.2
    have heq : Set.EqOn pLift_k pLift Set.univ :=
      Measure.eqOn_open_of_ae_eq
        (by rw [Measure.restrict_univ]; exact hpLift_k_ae.symm.trans hpLift_ae)
        isOpen_univ hpLift_k_cd.continuous.continuousOn hpLift_cd.continuous.continuousOn
    exact (hpLift_k_cd2.of_le (by norm_cast; omega)).congr fun x _ ↦ (heq (Set.mem_univ x)).symm

/-! ### 2. Global Well-Posedness, Regularity, and Sharpness (`thm:wp`) -/

private lemma locallyIntegrable_liftTorus_hr (f : L2Torus) :
    LocallyIntegrable (liftTorus (f : T3 → ℝ)) volume := fun y ↦
  have : IsFiniteMeasure (volume.restrict (Metric.ball y 1)) := ⟨by simp [measure_ball_lt_top]⟩
  ⟨Metric.ball y 1, Metric.ball_mem_nhds y one_pos,
    (memLp_liftTorus_of_isBounded Metric.isBounded_ball (Lp.memLp f)).integrable one_le_two⟩

private lemma memLp_continuous_torus_ofReal {E : Type*} [NormedAddCommGroup E]
    (f : C(T3, E)) (q : ℝ) : MemLp f (ENNReal.ofReal q) torusMeasure :=
  let ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ f.continuous.continuousOn
  MemLp.of_bound f.continuous.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC z (Set.mem_univ z))

/-- **Global well-posedness, regularity, and sharpness**
(`thm:wp`, `JMFM_resubmission.tex:306–316, 1292–1295`):
1. For every `M ∈ L²(𝕋³)` and `PV_e ∈ H⁻¹(𝕋³)`, there exists a unique weak solution
   `p ∈ mathring{H}¹(𝕋³)` (and unique global energy minimizer) of $PV_e$-and-$M$ inversion.
2. There exists a uniform `α ∈ (0, 1)` such that whenever `M` and `PV_e` are smooth on `𝕋³`,
   there exists a global `C^{1,α}` lift `pLift` of the unique weak solution `p` such that
   `{M < ∂₃p}` and `{∂₃p < M}` are open sets (on both `𝕋³` and `ℝ³`) and `pLift` is
   `C^\infty` away from `{M = ∂₃p}`.
3. Regularity is sharp: there exist smooth periodic `M` and `PV_e` whose unique weak
   solution has Lipschitz gradient (`C^{1,1}`) that fails to be differentiable (`C²`) at `0`. -/
theorem thm_wp :
    (∀ (M : L2Torus) (PV_e : HMinus1),
      ∃! p : ZeroMeanH1Dot,
        (∀ q : ZeroMeanH1Dot, energy M PV_e p ≤ energy M PV_e q) ∧ weakSolution M PV_e p) ∧
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (M_cont PV_cont : C(T3, ℝ)),
        ContDiff ℝ ∞ (liftTorus M_cont) → ContDiff ℝ ∞ (liftTorus PV_cont) →
        let M_L2 : L2Torus :=
          (M_cont.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp
            (M_cont : T3 → ℝ)
        let PV_L2 : L2Torus :=
          (PV_cont.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp
            (PV_cont : T3 → ℝ)
        let p := uniqueWeakSolution M_L2 (l2ToHMinus1 PV_L2)
        ∃ (K : ℝ≥0) (G : C(T3, EuclideanSpace ℝ (Fin 3)))
          (pLift : EuclideanSpace ℝ (Fin 3) → ℝ),
          gradH1 p.toH1 =ᵐ[torusMeasure] G ∧
          ContDiff ℝ 1 pLift ∧
          liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
          liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
          (∀ x : EuclideanSpace ℝ (Fin 3), gradient pLift x = G (toTorus x)) ∧
          HolderWith K (Real.toNNReal α) (gradient pLift) ∧
          IsOpen {z : T3 | M_cont z < G z 2} ∧
          IsOpen {z : T3 | G z 2 < M_cont z} ∧
          IsOpen (unsatPhaseSet M_cont p) ∧
          IsOpen (satPhaseSet M_cont p) ∧
          ContDiffOn ℝ ∞ pLift (nonInterfaceSet M_cont p)) ∧
    (∃ (M_fun PV_fun : ℝ → ℝ)
      (hM_smooth : ContDiff ℝ (⊤ : ℕ∞) M_fun) (hM_per : Function.Periodic M_fun (2 * Real.pi))
      (hPV_smooth : ContDiff ℝ (⊤ : ℕ∞) PV_fun) (hPV_per : Function.Periodic PV_fun (2 * Real.pi))
      (pTorus : ZeroMeanH1Dot) (pLift : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ M_fun (x 2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ PV_fun (x 2)) ∧
      pTorus = uniqueWeakSolution (lift1DToL2 M_fun hM_smooth.continuous hM_per)
        (l2ToHMinus1 (lift1DToL2 PV_fun hPV_smooth.continuous hPV_per)) ∧
      weakSolution (lift1DToL2 M_fun hM_smooth.continuous hM_per)
        (l2ToHMinus1 (lift1DToL2 PV_fun hPV_smooth.continuous hPV_per)) pTorus ∧
      ContDiff ℝ 1 pLift ∧
      liftTorus (PeriodicSobolev.toL2 pTorus.toH1) =ᵐ[volume] pLift ∧
      liftTorusVec (gradH1 pTorus.toH1) =ᵐ[volume] gradient pLift ∧
      (∃ K : ℝ≥0, LipschitzWith K (gradient pLift)) ∧
      ¬ DifferentiableAt ℝ (gradient pLift) 0) := by
  refine ⟨thm_exist_and_unique, ?_, ?_⟩
  · obtain ⟨α, hα0, hα1, _, _, _, hgrad⟩ := thm_Holder_cty_grad (by norm_num : (3 : ℝ) < 4)
    refine ⟨α, hα0, hα1, fun M_cont PV_cont hM_inf hPV_inf ↦ ?_⟩
    intro M_L2 PV_L2 p
    obtain ⟨M_H2, dM, hM_H2_ae, hdM_lift, hdM_inf, hdM_pd⟩ := smooth_torus_cont_to_H2 M_cont hM_inf
    obtain ⟨M3_H2, ddM3, hM3_ae, hddM3_lift, -, -⟩ := smooth_torus_cont_to_H2 (dM 2) (hdM_inf 2)
    obtain ⟨PV_H2, dPV_c, hPV_H2_ae, hdPV_lift, -, -⟩ := smooth_torus_cont_to_H2 PV_cont hPV_inf
    let M_H1 : H1Torus := PeriodicSobolev.toLower (by decide : 1 ≤ 2) M_H2
    have hM_L2_ae : (M_L2 : T3 → ℝ) =ᵐ[torusMeasure] M_cont :=
      (M_cont.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)).coeFn_toLp
    have hPV_L2_ae : (PV_L2 : T3 → ℝ) =ᵐ[torusMeasure] PV_cont :=
      (PV_cont.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)).coeFn_toLp
    have hM_eq : M_H1.val = M_L2 := by
      refine Lp.ext ?_
      have h1 : (M_H1.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont := by
        simpa only [M_H1, PeriodicSobolev.val_toLower] using hM_H2_ae
      exact h1.trans hM_L2_ae.symm
    have hM_H1_ae : (M_H1.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont := by rw [hM_eq]; exact hM_L2_ae
    have hp : weakSolution M_H1.val (l2ToHMinus1 PV_L2) p := by
      rw [hM_eq]; exact weakSolution_uniqueWeakSolution M_L2 (l2ToHMinus1 PV_L2)
    have hpdM_ae (j : Fin 3) : ((partialDeriv j M_H1).val : T3 → ℝ) =ᵐ[torusMeasure] dM j := by
      have heq : (partialDeriv j M_H1).val = (partialDeriv j M_H2).val := by
        dsimp only [M_H1]
        rw [← toLower_partialDeriv (by decide : 0 ≤ 1) j M_H2, PeriodicSobolev.val_toLower]
      rw [heq]; exact hdM_pd j
    let dM_vec : C(T3, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun z ↦ WithLp.toLp 2 fun j ↦ dM j z,
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (dM j).continuous)⟩
    have hgradM_ae : gradH1 M_H1 =ᵐ[torusMeasure] dM_vec := by
      filter_upwards [ae_all_iff.2 hpdM_ae] with z hz
      ext j; simp only [gradH1_apply, dM_vec, ContinuousMap.coe_mk, WithLp.ofLp_toLp]; exact hz j
    have hMq_full : MemLp (gradH1 M_H1) (ENNReal.ofReal 4) torusMeasure :=
      (memLp_continuous_torus_ofReal dM_vec 4).ae_eq hgradM_ae.symm
    have hMq := hMq_full.restrict {z : T3 | M_H1.val z < (partialDeriv 2 p.toH1).val z}
    let dM3_cont : C(T3, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun z ↦ WithLp.toLp 2 fun j ↦ ddM3 j z,
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (ddM3 j).continuous)⟩
    have hdM3q : MemLp (dM3_cont : T3 → EuclideanSpace ℝ (Fin 3)) (ENNReal.ofReal 4)
        (torusMeasure.restrict {z : T3 | M_H1.val z < (partialDeriv 2 p.toH1).val z}) :=
      (memLp_continuous_torus_ofReal dM3_cont 4).restrict _
    have hgrad_dM2 (x : EuclideanSpace ℝ (Fin 3)) :
        gradient (liftTorus (dM 2)) x =
          liftTorusVec (dM3_cont : T3 → EuclideanSpace ℝ (Fin 3)) x := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left]
      have hrepr : v = ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ •
          EuclideanSpace.single j (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v).symm
      conv_lhs => rw [hrepr, map_sum]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, liftTorusVec_apply, RCLike.inner_apply, conj_trivial]
      change _ = v j * ddM3 j (toTorus x)
      rw [← liftTorus_apply (ddM3 j), hddM3_lift j]
      simp [EuclideanSpace.inner_single_left]
    have hdM3_weak : TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
        (liftTorus (partialDeriv 2 M_H1).val)
        (fun x ↦ innerSL ℝ (liftTorusVec (dM3_cont : T3 → EuclideanSpace ℝ (Fin 3)) x)) := by
      have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
        (Ω := unsatPhaseOpens M_cont p) ((hdM_inf 2).contDiffOn.of_le (by simp))
      refine (hw.congr_ae (ae_restrict_of_ae (ae_liftTorus_eq (hpdM_ae 2).symm))).congr_ae_deriv
        (Eventually.of_forall fun x ↦ congrArg (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))
          (hgrad_dM2 x))
    have hM3_rep : TauCeti.MeasureTheory.preciseRepresentative volume
        (liftTorus (partialDeriv 2 M_H1).val) = liftTorus (dM 2) := by
      ext x
      exact TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_univ
        ((locallyIntegrable_liftTorus_hr (partialDeriv 2 M_H1).val).locallyIntegrableOn Set.univ)
        (by rw [Measure.restrict_univ]; exact ae_liftTorus_eq (hpdM_ae 2))
        (hdM_inf 2).continuous.continuousOn (Set.mem_univ x)
    have hM3_smooth : ContDiffOn ℝ ∞
        (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M_H1).val))
        (unsatPhaseSet M_cont p) := by
      rw [hM3_rep]; exact (hdM_inf 2).contDiffOn
    let dPV_cont : C(T3, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun z ↦ WithLp.toLp 2 fun j ↦ dPV_c j z,
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (dPV_c j).continuous)⟩
    have hPVq : MemLp (PV_L2 : T3 → ℝ) (ENNReal.ofReal 4) torusMeasure :=
      (memLp_continuous_torus_ofReal PV_cont 4).ae_eq hPV_L2_ae.symm
    have hdPVq : MemLp (dPV_cont : T3 → EuclideanSpace ℝ (Fin 3)) (ENNReal.ofReal 4)
        (torusMeasure.restrict {z : T3 | M_H1.val z ≠ (partialDeriv 2 p.toH1).val z}) :=
      (memLp_continuous_torus_ofReal dPV_cont 4).restrict _
    have hgrad_PV (x : EuclideanSpace ℝ (Fin 3)) :
        gradient (liftTorus PV_cont) x =
          liftTorusVec (dPV_cont : T3 → EuclideanSpace ℝ (Fin 3)) x := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left]
      have hrepr : v = ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ •
          EuclideanSpace.single j (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v).symm
      conv_lhs => rw [hrepr, map_sum]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, liftTorusVec_apply, RCLike.inner_apply, conj_trivial]
      change _ = v j * dPV_c j (toTorus x)
      rw [← liftTorus_apply (dPV_c j), hdPV_lift j]
      simp [EuclideanSpace.inner_single_left]
    have hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
        (liftTorus (PV_L2 : T3 → ℝ))
        (fun x ↦ innerSL ℝ (liftTorusVec (dPV_cont : T3 → EuclideanSpace ℝ (Fin 3)) x)) := by
      have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
        (Ω := nonInterfaceOpens M_cont p) (hPV_inf.contDiffOn.of_le (by simp))
      refine (hw.congr_ae (ae_restrict_of_ae (ae_liftTorus_eq hPV_L2_ae.symm))).congr_ae_deriv
        (Eventually.of_forall fun x ↦ congrArg (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))
          (hgrad_PV x))
    have hPV_rep : TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_L2 : T3 → ℝ)) =
        liftTorus PV_cont := by
      ext x
      exact TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_univ
        ((locallyIntegrable_liftTorus_hr PV_L2).locallyIntegrableOn Set.univ)
        (by rw [Measure.restrict_univ]; exact ae_liftTorus_eq hPV_L2_ae)
        hPV_inf.continuous.continuousOn (Set.mem_univ x)
    have hPV_smooth : ContDiffOn ℝ ∞
        (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_L2 : T3 → ℝ)))
        (nonInterfaceSet M_cont p) := by
      rw [hPV_rep]; exact hPV_inf.contDiffOn
    obtain ⟨G, pLift, hG_ae, hpLift_cd, hpLift_ae, hpLift_grad_ae, hpLift_grad_eq, -, -,
        hpLift_hol⟩ :=
      hgrad M_H1 PV_L2 p hp hMq hPVq
    obtain ⟨G', pLift', hG'_ae, hpLift'_cd, hpLift'_ae, hpLift'_grad_eq, -, hopen_u_T3, hopen_s_T3,
        -, -, -, -⟩ :=
      cor_phases_are_open (by norm_num : (3 : ℝ) < 4) M_H1 M_cont hM_H1_ae PV_L2 p hp hMq hPVq
    obtain ⟨pLift'', hpLift''_ae, hpLift''_cd, -, -, hpLift''_inf⟩ :=
      thm_higher_reg_smooth (by norm_num : (3 : ℝ) < 4) M_H1 M_cont hM_H1_ae PV_L2 p hp hMq
        dM3_cont hdM3_weak hdM3q hM3_smooth hPVq dPV_cont hdPV_weak hdPVq hPV_smooth
    have hpLift_eq'' : Set.EqOn pLift'' pLift Set.univ :=
      Measure.eqOn_open_of_ae_eq
        (by rw [Measure.restrict_univ]; exact hpLift''_ae.symm.trans hpLift_ae)
        isOpen_univ hpLift''_cd.continuous.continuousOn hpLift_cd.continuous.continuousOn
    have hG_eq : G' = G := by
      have hlift_ae : (fun x : EuclideanSpace ℝ (Fin 3) ↦ G' (toTorus x) - G (toTorus x))
          =ᵐ[volume.restrict Set.univ] 0 := by
        rw [Measure.restrict_univ]
        filter_upwards [ae_liftTorusVec_eq hG'_ae, ae_liftTorusVec_eq hG_ae] with x hx' hx
        exact sub_eq_zero.2 (by simpa only [liftTorusVec_apply] using hx'.symm.trans hx)
      have hlift_eq := Measure.eqOn_open_of_ae_eq hlift_ae isOpen_univ
        ((G'.continuous.comp continuous_toTorus).sub
          (G.continuous.comp continuous_toTorus)).continuousOn continuousOn_const
      ext z j
      obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      let x : EuclideanSpace ℝ (Fin 3) := (2 * Real.pi) • WithLp.toLp 2 y
      have hx : toTorus x = fun i ↦ (y i : UnitAddCircle) := funext fun i ↦ by
        simp [x, toTorus_apply, mul_comm]
      have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j)
        (sub_eq_zero.1 (hlift_eq (Set.mem_univ x)))
      simpa only [hx] using hpt
    have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
    refine ⟨_, G, pLift, hG_ae, hpLift_cd, hpLift_ae, hpLift_grad_ae,
      hpLift_grad_eq, hpLift_hol, ?_, ?_, hphase.1, hphase.2.1,
      hpLift''_inf.congr fun x _ ↦ (hpLift_eq'' (Set.mem_univ x)).symm⟩
    · rwa [← hG_eq]
    · rwa [← hG_eq]
  · obtain ⟨M_fun, PV_fun, hM_sm, hM_per, hPV_sm, hPV_per, pTorus, pLift, hM_cd, hPV_cd,
        hweak, hpLift_cd, hpLift_ae, hgrad_ae, hlip, hndiff⟩ :=
      exists_smooth_data_solution_C11_not_C2
    exact ⟨M_fun, PV_fun, hM_sm, hM_per, hPV_sm, hPV_per, pTorus, pLift, hM_cd, hPV_cd,
      eq_uniqueWeakSolution_of_weakSolution hweak, hweak, hpLift_cd, hpLift_ae, hgrad_ae, hlip,
      hndiff⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `lemma_Holder_cty_Hessian`,
`thm_classical_sols_each_phase`, `thm_higher_reg`, `thm_higher_reg_smooth`, and `thm_wp`
(Part 2), instantiated on the smooth "baseball cap" data `baseballM`, `PV_e = 0`, and
`baseballPTorus`: both `M_cont ≠ 0` and `p ≠ 0`, both phases `{M < ∂₃p}` and `{∂₃p < M}`
are nonempty (witnessed at `(0, 0, -π/2)` and `(0, 0, π/2)`), and every hypothesis of all five
theorems holds simultaneously under standard Lean axioms. -/
theorem nonvacuity_phase_regularity_witness :
    let q : ℝ := 4
    let M_cont : C(T3, ℝ) :=
      lift1DToTorus baseballM contDiff_baseballM.continuous baseballM_periodic
    let M : H1Torus :=
      lift1DToH1 contDiff_baseballM.continuous baseballM_periodic
        (Real.continuous_cos.comp continuous_id) Real.cos_periodic
        (fun x ↦ by
          rw [baseballM_def]
          exact (Real.hasDerivAt_sin x).sub_const (1 / Real.pi))
    let PV_e : L2Torus := 0
    let p : ZeroMeanH1Dot :=
      lift1DToZeroMean contDiff_baseballP.continuous baseballP_periodic
        continuous_baseballTheta baseballTheta_periodic hasDerivAt_baseballP
    M_cont ≠ 0 ∧ p ≠ 0 ∧
    (unsatPhaseSet M_cont p).Nonempty ∧
    (satPhaseSet M_cont p).Nonempty ∧
    3 < q ∧
    ((M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont) ∧
    IsPeriodicZeroMean PV_e ∧
    weakSolution M.val (l2ToHMinus1 PV_e) p ∧
    MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) ∧
    (∃ d3M : T3 → EuclideanSpace ℝ (Fin 3),
      TauCeti.HasWeakLineDerivOn volume (unsatPhaseOpens M_cont p)
        (liftTorusVec (gradH1 M)) (liftTorusVec d3M) (EuclideanSpace.single 2 (1 : ℝ)) ∧
      MemLp d3M (ENNReal.ofReal q)
        (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z})) ∧
    (∃ dM3 : T3 → EuclideanSpace ℝ (Fin 3),
      TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
        (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)) ∧
      MemLp dM3 (ENNReal.ofReal q)
        (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) ∧
      ContDiffOn ℝ ∞
        (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
        (unsatPhaseSet M_cont p) ∧
      ∀ k : ℕ, ContDiffOn ℝ k
        (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
        (unsatPhaseSet M_cont p) ∧
      ∀ x ∈ unsatPhaseSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 / 2 : ℝ))
          (iteratedFDeriv ℝ k (TauCeti.MeasureTheory.preciseRepresentative volume
            (liftTorus (partialDeriv 2 M).val))) T) ∧
    MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure ∧
    (∃ dPV : T3 → EuclideanSpace ℝ (Fin 3),
      TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
        (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)) ∧
      MemLp dPV (ENNReal.ofReal q)
        (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z}) ∧
      ContDiffOn ℝ ∞
        (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
        (nonInterfaceSet M_cont p) ∧
      ∀ k : ℕ, ContDiffOn ℝ k
        (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
        (nonInterfaceSet M_cont p) ∧
      ∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 / 2 : ℝ))
          (iteratedFDeriv ℝ k (TauCeti.MeasureTheory.preciseRepresentative volume
            (liftTorus (PV_e : T3 → ℝ)))) T) ∧
    ContDiff ℝ ∞ (liftTorus M_cont) ∧
    ContDiff ℝ ∞ (liftTorus (ContinuousMap.const T3 (0 : ℝ))) := by
  intro q M_cont M PV_e p
  have hM_val_eq :
      M.val = lift1DToL2 baseballM contDiff_baseballM.continuous baseballM_periodic := by
    rw [← PeriodicSobolev.toL2_apply, toL2_lift1DToH1]
  have hM_ae : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont := by
    rw [hM_val_eq]
    exact lift1DToL2_ae baseballM contDiff_baseballM.continuous baseballM_periodic
  have hweak : weakSolution M.val (l2ToHMinus1 PV_e) p := by
    obtain ⟨_, _, _, _, _, _, _, _, hΘ_cont, hΘ_per, hp_cont, hp_per, hwk⟩ :=
      cor_sharp_reg Real.sin sin_satisfies_cor_sharp_reg.1 sin_satisfies_cor_sharp_reg.2.1
        sin_satisfies_cor_sharp_reg.2.2.1 sin_satisfies_cor_sharp_reg.2.2.2
    have hc : (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, min0 (Real.sin x) =
        -(1 / Real.pi) := by
      rw [integral_min0_sin]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    have hp_eq (t : ℝ) : baseballP t = ∫ s in (-Real.pi)..t,
        (((2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi, min0 (Real.sin y)) -
          min0 (Real.sin s)) := by
      rw [baseballP_apply]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hc, baseballTheta_apply]
      ring
    rw [lift1DToL2_congr _ _ contDiff_baseballM.continuous baseballM_periodic
        (fun x ↦ by rw [hc, baseballM_apply]; ring),
      lift1DToZeroMean_congr hp_cont hp_per hΘ_cont hΘ_per _
        contDiff_baseballP.continuous baseballP_periodic continuous_baseballTheta
        baseballTheta_periodic _ (fun t ↦ (hp_eq t).symm)] at hwk
    simpa [PV_e, hM_val_eq] using hwk
  have hM_inf : ContDiff ℝ ∞ (liftTorus M_cont) := by
    have heq : liftTorus M_cont = fun x : EuclideanSpace ℝ (Fin 3) ↦
        Real.sin (x 2) - 1 / Real.pi := by
      ext x
      rw [liftTorus_apply, lift1DToTorus_toTorus, baseballM_apply]
    rw [heq]
    exact (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).sub
      contDiff_const
  have hPV_inf : ContDiff ℝ ∞ (liftTorus (ContinuousMap.const T3 (0 : ℝ))) := by
    have heq : liftTorus (ContinuousMap.const T3 (0 : ℝ)) =
        fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ) := by
      ext x
      rw [liftTorus_apply, ContinuousMap.const_apply]
    rw [heq]
    exact contDiff_const
  have hM_ne : M_cont ≠ 0 := by
    intro h0
    have hpt := congrArg (fun f : C(T3, ℝ) ↦ f (toTorus (WithLp.toLp 2 ![0, 0, Real.pi / 2]))) h0
    simp only [M_cont, ContinuousMap.coe_zero, Pi.zero_apply, lift1DToTorus_toTorus,
      baseballM_apply] at hpt
    have hsin : Real.sin (WithLp.toLp 2 (![0, 0, Real.pi / 2] : Fin 3 → ℝ) 2) = 1 := by
      simp
    rw [hsin] at hpt
    have h1 : (1 : ℝ) = 1 / Real.pi := sub_eq_zero.1 hpt
    have h2 : Real.pi = 1 := by
      have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hne] at h1
      exact h1
    linarith [Real.two_le_pi]
  have hp_dp2_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure]
      lift1DToTorus baseballTheta continuous_baseballTheta baseballTheta_periodic := by
    rw [← PeriodicSobolev.toL2_apply, toL2_partialDeriv_two_lift1DToZeroMean]
    exact lift1DToL2_ae baseballTheta continuous_baseballTheta baseballTheta_periodic
  have hp_ne : p ≠ 0 := by
    intro h0
    have hdp_zero : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] 0 := by
      rw [h0, ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
      exact Lp.coeFn_zero ℝ 2 torusMeasure
    have htheta_ae : (lift1DToTorus baseballTheta continuous_baseballTheta
        baseballTheta_periodic : T3 → ℝ) =ᵐ[torusMeasure] 0 :=
      hp_dp2_ae.symm.trans hdp_zero
    have hlift_ae : (fun x : EuclideanSpace ℝ (Fin 3) ↦ baseballTheta (x 2)) =ᵐ[volume] 0 := by
      filter_upwards [ae_liftTorus htheta_ae] with x hx
      simpa [lift1DToTorus_toTorus] using hx
    have htheta_eq : Set.EqOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ baseballTheta (x 2))
        (0 : EuclideanSpace ℝ (Fin 3) → ℝ) Set.univ :=
      Measure.eqOn_open_of_ae_eq (by rwa [Measure.restrict_univ]) isOpen_univ
        (continuous_baseballTheta.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).continuousOn
        continuousOn_const
    have hpt := htheta_eq (Set.mem_univ (WithLp.toLp 2 ![0, 0, Real.pi / 2]))
    have hsin : Real.sin (WithLp.toLp 2 (![0, 0, Real.pi / 2] : Fin 3 → ℝ) 2) = 1 := by
      simp
    simp only [Pi.zero_apply, baseballTheta_apply, hsin, min0_apply,
      min_eq_right zero_le_one, neg_zero, zero_sub] at hpt
    have hpi : (1 / Real.pi : ℝ) = 0 := neg_eq_zero.1 hpt
    exact one_div_ne_zero Real.pi_pos.ne' hpi
  have hp_dp3_all (x : EuclideanSpace ℝ (Fin 3)) :
      liftPartial3 p x = baseballTheta (x 2) := by
    rw [liftPartial3_def]
    refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt
      (f := liftTorus (partialDeriv 2 p.toH1).val)
      (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ baseballTheta (y 2)) univ_mem ?_ ?_ ?_
    · exact (locallyIntegrable_liftTorus_hr (partialDeriv 2 p.toH1).val) x
    · rw [Measure.restrict_univ]
      filter_upwards [ae_liftTorus hp_dp2_ae] with y hy
      rw [liftTorus_apply, hy, lift1DToTorus_toTorus]
    · exact (continuous_baseballTheta.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).continuousAt
  have h_unsat_nonempty : (unsatPhaseSet M_cont p).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 0, -Real.pi / 2], ?_⟩
    rw [mem_unsatPhaseSet, lift1DToTorus_toTorus, hp_dp3_all]
    simp [baseballM_apply, baseballTheta_apply, min0_apply,
      show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  have h_sat_nonempty : (satPhaseSet M_cont p).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 0, Real.pi / 2], ?_⟩
    rw [mem_satPhaseSet, lift1DToTorus_toTorus, hp_dp3_all]
    simp [baseballM_apply, baseballTheta_apply, min0_apply, Real.sin_pi_div_two]
  have hpdM_cos : ((partialDeriv 2 M).val : T3 → ℝ) =ᵐ[torusMeasure]
      lift1DToTorus Real.cos Real.continuous_cos Real.cos_periodic := by
    rw [← PeriodicSobolev.toL2_apply, toL2_partialDeriv_two_lift1DToH1]
    exact lift1DToL2_ae Real.cos Real.continuous_cos Real.cos_periodic
  have hpdM_horiz (j : Fin 3) (hj : j ≠ 2) :
      ((partialDeriv j M).val : T3 → ℝ) =ᵐ[torusMeasure] 0 := by
    rw [partialDeriv_horiz_lift1DToH1 _ _ _ _ _ hj, PeriodicSobolev.val_zero]
    exact Lp.coeFn_zero ℝ 2 torusMeasure
  let dM_vec : C(T3, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z ↦ WithLp.toLp 2 ![0, 0, lift1DToTorus Real.cos Real.continuous_cos Real.cos_periodic z],
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        fin_cases j
        · exact continuous_const
        · exact continuous_const
        · exact (lift1DToTorus Real.cos Real.continuous_cos Real.cos_periodic).continuous)⟩
  have hgradM_ae : gradH1 M =ᵐ[torusMeasure] dM_vec := by
    filter_upwards [hpdM_horiz 0 (by decide), hpdM_horiz 1 (by decide), hpdM_cos] with z h0 h1 h2
    ext j
    fin_cases j
    · simpa [gradH1_apply, dM_vec] using h0
    · simpa [gradH1_apply, dM_vec] using h1
    · simpa [gradH1_apply, dM_vec] using h2
  have hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) :=
    ((memLp_continuous_torus_ofReal dM_vec q).ae_eq hgradM_ae.symm).restrict _
  have hnsin_per : Function.Periodic (fun t : ℝ ↦ -Real.sin t) (2 * Real.pi) :=
    fun t ↦ by simp [Real.sin_periodic t]
  let dM3 : T3 → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ WithLp.toLp 2 ![0, 0, lift1DToTorus (fun t ↦ -Real.sin t)
      (continuous_neg.comp Real.continuous_sin) hnsin_per z]
  have hdM3_cont : Continuous dM3 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact (lift1DToTorus (fun t ↦ -Real.sin t)
          (continuous_neg.comp Real.continuous_sin) hnsin_per).continuous)
  have hdM3q : MemLp dM3 (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}) :=
    (memLp_continuous_torus_ofReal ⟨dM3, hdM3_cont⟩ q).restrict _
  have hcos_smooth : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x 2)) :=
    Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hgrad_cos (x : EuclideanSpace ℝ (Fin 3)) :
      gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y 2)) x = liftTorusVec dM3 x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y 2))
        ((-Real.sin (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x := by
      change HasFDerivAt (Real.cos ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))
        ((-Real.sin (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x
      exact (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    rw [hfd.fderiv, smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three]
    simp [dM3, liftTorusVec_apply, lift1DToTorus_toTorus]
    ring
  have hdM3_weak : TauCeti.HasWeakFDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorus (partialDeriv 2 M).val) (fun x ↦ innerSL ℝ (liftTorusVec dM3 x)) := by
    have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (Ω := unsatPhaseOpens M_cont p) (hcos_smooth.contDiffOn.of_le (by simp))
    have hae : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x 2))
        =ᵐ[volume.restrict (unsatPhaseOpens M_cont p : Set _)]
        liftTorus (partialDeriv 2 M).val := by
      refine ae_restrict_of_ae ((ae_liftTorus hpdM_cos).mono fun x hx ↦ ?_)
      rw [liftTorus_apply, hx, lift1DToTorus_toTorus]
    have hderiv_eq : (fun x ↦ innerSL ℝ (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦
          Real.cos (y 2)) x)) =
        fun x ↦ innerSL ℝ (liftTorusVec dM3 x) := funext fun x ↦ by
      rw [hgrad_cos x]
    exact hderiv_eq ▸ hw.congr_ae hae
  have hd3M_weak : TauCeti.HasWeakLineDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorusVec (gradH1 M)) (liftTorusVec dM3) (EuclideanSpace.single 2 (1 : ℝ)) :=
    hasWeakLineDerivOn_gradM_of_dM3 hdM3_weak
  have hM3_rep : TauCeti.MeasureTheory.preciseRepresentative volume
      (liftTorus (partialDeriv 2 M).val) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x 2) := by
    ext x
    refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt univ_mem
      ((locallyIntegrable_liftTorus_hr (partialDeriv 2 M).val) x) ?_
      hcos_smooth.continuous.continuousAt
    rw [Measure.restrict_univ]
    filter_upwards [ae_liftTorus hpdM_cos] with y hy
    rw [liftTorus_apply, hy, lift1DToTorus_toTorus]
  have hM3_smooth : ContDiffOn ℝ ∞
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (partialDeriv 2 M).val))
      (unsatPhaseSet M_cont p) := by
    rw [hM3_rep]
    exact hcos_smooth.contDiffOn
  have hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec (0 : T3 → _) x)) := by
    have hae : (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (nonInterfaceOpens M_cont p : Set _)]
        liftTorus (PV_e : T3 → ℝ) :=
      ae_restrict_of_ae ((ae_liftTorus (Lp.coeFn_zero ℝ 2 torusMeasure)).mono fun x hx ↦ by
        change (0 : ℝ) = liftTorus (0 : L2Torus) x
        rw [liftTorus_apply, hx, Pi.zero_apply])
    refine (TauCeti.hasWeakFDerivOn_zero.congr_ae hae).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    simp [liftTorusVec_apply]
  have hPV_rep : TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)) =
      0 := by
    ext x
    refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt univ_mem
      ((locallyIntegrable_liftTorus_hr PV_e) x) ?_ continuousAt_const
    rw [Measure.restrict_univ]
    filter_upwards [ae_liftTorus (Lp.coeFn_zero ℝ 2 torusMeasure)] with y hy
    change liftTorus (0 : L2Torus) y = (0 : ℝ)
    rw [liftTorus_apply, hy, Pi.zero_apply]
  have hPV_smooth : ContDiffOn ℝ ∞
      (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (PV_e : T3 → ℝ)))
      (nonInterfaceSet M_cont p) := by
    rw [hPV_rep]
    exact contDiffOn_const
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont
    (by
      have h0 : (partialDeriv 0 p.toH1).val =ᵐ[torusMeasure] 0 := by
        rw [partialDeriv_horiz_lift1DToZeroMean _ _ _ _ _ (by decide),
          PeriodicSobolev.val_zero]
        exact Lp.coeFn_zero ℝ 2 torusMeasure
      have h1 : (partialDeriv 1 p.toH1).val =ᵐ[torusMeasure] 0 := by
        rw [partialDeriv_horiz_lift1DToZeroMean _ _ _ _ _ (by decide),
          PeriodicSobolev.val_zero]
        exact Lp.coeFn_zero ℝ 2 torusMeasure
      let G : C(T3, EuclideanSpace ℝ (Fin 3)) :=
        ⟨fun z ↦ WithLp.toLp 2
            ![0, 0, lift1DToTorus baseballTheta continuous_baseballTheta baseballTheta_periodic z],
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
            fin_cases j
            · exact continuous_const
            · exact continuous_const
            · exact (lift1DToTorus baseballTheta continuous_baseballTheta
                baseballTheta_periodic).continuous)⟩
      change gradH1 p.toH1 =ᵐ[torusMeasure] G
      filter_upwards [h0, h1, hp_dp2_ae] with z hz0 hz1 hz2
      ext j
      fin_cases j
      · simpa [G, gradH1_apply] using hz0
      · simpa [G, gradH1_apply] using hz1
      · simpa [G, gradH1_apply] using hz2)
  refine ⟨hM_ne, hp_ne, h_unsat_nonempty, h_sat_nonempty, by norm_num, hM_ae,
    isPeriodicZeroMean_zero twoPi_pos_hr, hweak, hMq, ⟨dM3, hd3M_weak, hdM3q⟩,
    ⟨dM3, hdM3_weak, hdM3q, hM3_smooth, fun k ↦
      locallyHolder_iteratedFDeriv_of_contDiffOn_infty hphase.1 hM3_smooth k⟩,
    ?_, ⟨0, hdPV_weak, (memLp_const (0 : EuclideanSpace ℝ (Fin 3))).restrict _, hPV_smooth,
      fun k ↦ locallyHolder_iteratedFDeriv_of_contDiffOn_infty hphase.2.2.1 hPV_smooth k⟩,
    hM_inf, hPV_inf⟩
  have h0_ae : (PV_e : T3 → ℝ) =ᵐ[torusMeasure] fun _ : T3 ↦ (0 : ℝ) :=
    (Lp.coeFn_zero ℝ 2 torusMeasure).mono fun _ hx ↦ hx
  exact (memLp_const (0 : ℝ)).ae_eq h0_ae.symm

end Papers.arxiv_2301_07611
