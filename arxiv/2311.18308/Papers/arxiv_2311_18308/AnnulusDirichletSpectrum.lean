module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18308.AnnulusSturmLiouvilleSpectrum
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.SecondOrder
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Annular Dirichlet Positivity, Multiplicity Bounds, and Sign Counterexamples

Complements `AnnulusSturmLiouvilleSpectrum` for Section 3 of Yongqian Han (`arXiv:2311.18308v2`),
under standard Lean axioms, by proving:
1. Strict positivity `0 < ζ 0`, annular Sobolev regularity `H¹₀(R) ∩ H^∞(R) ∩ C^∞(R)`, and
   weak/Dirichlet eigenvalue membership for the Dirichlet problem on `annulusOpens R₁ R₂`.
2. Geometric multiplicity bounds for radial Sturm–Liouville eigenfunctions via logarithmic Cauchy
   uniqueness (`TauCeti.max_norm_le_exp_of_second_order`): separated boundary conditions have
   simple eigenspaces (`dim ≤ 1`), while coupled `SL(2, ℝ)` boundary conditions have eigenspaces
   of dimension at most `2` (`main.tex:489`).
3. Explicit sign counterexamples showing that `0 < ζ₁` fails for general separated or coupled
   `SL(2, ℝ)` boundary conditions (`μ = 0` for Neumann and periodic boundary conditions, and
   `μ = -1` via `Real.besselI 0` for separated Robin and coupled `SL(2, ℝ)` boundary conditions).

## Main declarations

* `Papers.arxiv_2311_18308.exists_dirichlet_sturmLiouville_spectrum`: strict positivity `0 < ζ 0`
  and `H¹₀(R) ∩ H^∞(R) ∩ C^∞(R)` regularity for Dirichlet annular eigenmodes.
* `Papers.arxiv_2311_18308.sl_ode_eq_zero_of_left_zero`: Cauchy uniqueness for `-(r V')' = μ r V`
  on `[R₁, R₂]`.
* `Papers.arxiv_2311_18308.sl_separated_eigenspace_simple`: geometric simplicity (`dim ≤ 1`) for
  separated Sturm–Liouville boundary conditions.
* `Papers.arxiv_2311_18308.sl_coupled_eigenspace_dim_le_two`: multiplicity bound `dim ≤ 2` for
  coupled `SL(2, ℝ)` Sturm–Liouville boundary conditions.
* `Papers.arxiv_2311_18308.neumannSeparatedSLBC`,
  `Papers.arxiv_2311_18308.neumann_sturmLiouville_zero_eigenvalue`,
  `Papers.arxiv_2311_18308.periodic_sturmLiouville_zero_eigenvalue`,
  `Papers.arxiv_2311_18308.robin_and_coupled_sturmLiouville_neg_eigenvalue`: zero and negative
  eigenvalue counterexamples for non-Dirichlet boundary conditions.

## Source correspondence

* Section 3 of `main.tex` (`arXiv:2311.18308v2`, lines 459–495).

## Formalization Notes

* For general separated or coupled `SL(2, ℝ)` boundary conditions, Sturm–Liouville eigenvalues
  satisfy `μ 0 ≤ μ 1 ≤ ⋯ → +∞` in `ℝ` rather than unconditional strict positivity `0 < ζ₁`; see
  Section `3b` of `README.md#formalization-notes` and the Neumann, periodic, and
  Robin/coupled counterexamples below. Under Dirichlet boundary conditions `(1, 0)` at both
  endpoints, `0 < ζ 0` and `V j ‖·‖ ∈ H¹₀(R) ∩ H^∞(R) ∩ C^∞(R)` hold unconditionally.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Real Topology

namespace Papers.arxiv_2311_18308

private theorem intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ t in a..b, f t = ∫ t in Set.Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

private theorem exists_contDiff_extension_Icc :
    ∀ (k : ℕ) {a b : ℝ}, a < b → ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g (Set.Icc a b) →
      ∃ G : ℝ → ℝ, ContDiff ℝ k G ∧ ∀ r ∈ Set.Icc a b, G r = g r
  | 0, a, b, hab, g, hg => by
    refine ⟨fun r ↦ g (max a (min b r)), contDiff_zero.mpr ?_, fun r hr ↦ ?_⟩
    · exact hg.continuousOn.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun _ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    · dsimp only
      rw [min_eq_right hr.2, max_eq_right hr.1]
  | k + 1, a, b, hab, g, hg => by
    have hd_cd : ContDiffOn ℝ ∞ (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
      ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hg).2
    obtain ⟨D, hD_cd, hD_eq⟩ := exists_contDiff_extension_Icc k hab hd_cd
    let G : ℝ → ℝ := fun r ↦ g a + ∫ s in a..r, D s
    have hG_deriv : ∀ r : ℝ, HasDerivAt G (D r) r := fun r ↦
      (hD_cd.continuous.integral_hasStrictDerivAt a r).hasDerivAt.const_add (g a)
    refine ⟨G, ?_, fun r hr ↦ ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun r ↦ (hG_deriv r).differentiableAt, by simp, ?_⟩
      rw [show deriv G = D from funext fun r ↦ (hG_deriv r).deriv]
      exact hD_cd
    · have hderiv : ∀ s ∈ Set.Ioo a r, HasDerivAt g (D s) s := fun s hs ↦ by
        have hs_ab : s ∈ Set.Ioo a b := ⟨hs.1, hs.2.trans_le hr.2⟩
        have hdiff : DifferentiableAt ℝ g s :=
          (((hg.mono Ioo_subset_Icc_self).of_le (by simp)).differentiableOn one_ne_zero s
            hs_ab).differentiableAt (isOpen_Ioo.mem_nhds hs_ab)
        have hd_eq : D s = deriv g s := by
          rw [hD_eq s (Ioo_subset_Icc_self hs_ab),
            derivWithin_of_mem_nhds (Icc_mem_nhds hs_ab.1 hs_ab.2)]
        exact hd_eq ▸ hdiff.hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        (hg.continuousOn.mono (Set.Icc_subset_Icc_right hr.2)) hderiv
        (hD_cd.continuous.intervalIntegrable a r)
      dsimp only [G]
      linarith

/-! ### 1. Dirichlet Positivity and Annular Sobolev Regularity -/

/-- **Dirichlet Annular Sturm--Liouville Spectrum**: for `0 < R₁ < R₂` and
`bc = dirichletSeparatedSLBC`, every Sturm--Liouville eigenvalue is strictly positive, so setting
`ζ j := √(μ j)` gives `0 < ζ 0`, `Monotone ζ`, `Tendsto ζ atTop atTop`,
`-(r V_j'(r))' = (ζ j)^2 r V_j(r)`, `x ↦ V_j ‖x‖` lies in
`H¹₀(annulusOpens R₁ R₂) ∩ H^∞(annulusOpens R₁ R₂) ∩ C^∞(annulusOpens R₁ R₂)`, and `(V_j)`
forms a complete orthonormal system in `L²((R₁, R₂), r dr)`. -/
theorem exists_dirichlet_sturmLiouville_spectrum {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ (ζ : ℕ → ℝ) (V : ℕ → ℝ → ℝ) (u : ℕ → TauCeti.W1p0 volume (annulusOpens R₁ R₂) 2),
      0 < ζ 0 ∧
      Monotone ζ ∧
      Tendsto ζ atTop atTop ∧
      (∀ j, ContDiffOn ℝ ∞ (V j) (Set.Icc R₁ R₂)) ∧
      (∀ j, IsRadialSLEigenpair R₁ R₂ ((ζ j) ^ 2) (V j)) ∧
      (∀ j, SatisfiesSeparatedSLBC dirichletSeparatedSLBC R₁ R₂ (V j)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ V j ‖x‖)
        (annulusOpens R₁ R₂)) ∧
      (∀ j, TauCeti.W1p.value (u j : TauCeti.W1p volume (annulusOpens R₁ R₂) 2) =ᵐ[
        volume.restrict (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun x ↦ V j ‖x‖)) ∧
      (∀ (j k : ℕ), ∃ U : TauCeti.Wkp volume (annulusOpens R₁ R₂) 2 k,
        (TauCeti.Wkp.value k U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2)))]
          (fun x ↦ V j ‖x‖)) ∧
      (∀ j, TauCeti.PDE.IsDirichletEigenvalue volume (annulusOpens R₁ R₂) (fun _ ↦ 1) 0 0
        ((ζ j) ^ 2)) ∧
      (∀ j k : ℕ, j ≠ k → ∫ r in R₁..R₂, r * V j r * V k r = 0) ∧
      (∀ j : ℕ, ∫ r in R₁..R₂, r * V j r ^ 2 = 1) ∧
      (∀ f : ℝ → ℝ, IntegrableOn (fun r ↦ r * f r ^ 2) (Set.Ioo R₁ R₂) →
        AEStronglyMeasurable f (volume.restrict (Set.Ioo R₁ R₂)) →
        (∀ j : ℕ, ∫ r in R₁..R₂, r * f r * V j r = 0) →
        f =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0) := by
  let a := Real.log R₁
  let b := Real.log R₂
  have hab : a < b := Real.log_lt_log hR₁ hR₁₂
  let Vsub : ClosedSubmodule ℝ (SLH1Interval a b) :=
    TauCeti.w1p0Submodule volume (slIntervalOpens a b) 2
  obtain ⟨μ, V, u_iv, hμ_mono, hμ_top, hV_smooth, hV_eig, hV_tr, _hV_bdy, hV_en,
      hV_ann, hV_orth, hV_norm, hV_comp⟩ :=
    exists_sturmLiouville_spectrum_of_boundaryData hR₁ hR₁₂ Vsub le_rfl 0 0 0
  have hV_bdy0 : ∀ j, V j R₁ = 0 ∧ V j R₂ = 0 := by
    intro j
    have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (u_iv j).2
    rw [(hV_tr j).1, (hV_tr j).2, htr]
    exact ⟨rfl, rfl⟩
  have hμ_pos : ∀ j, 0 < μ j := by
    intro j
    have hen := hV_en j
    simp only [zero_mul, mul_zero, add_zero] at hen
    have hdiff_on : ∀ r ∈ Set.Icc R₁ R₂, HasDerivAt (V j) (deriv (V j) r) r := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | h1
      · exact (hV_eig j).2.1.hasDerivAt
      · rcases eq_or_lt_of_le hr.2 with rfl | h2
        · exact (hV_eig j).2.2.1.hasDerivAt
        · exact ((((hV_smooth j).mono Ioo_subset_Icc_self).of_le (by simp)).differentiableOn
            two_ne_zero r ⟨h1, h2⟩).differentiableAt (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) |>.hasDerivAt
    have hcont_dV : ContinuousOn (deriv (V j)) (Set.Icc R₁ R₂) := by
      have hd_within := ((hV_smooth j).derivWithin (m := 1) (uniqueDiffOn_Icc hR₁₂)
        (by simp)).continuousOn
      refine hd_within.congr fun r hr ↦ ?_
      exact ((hdiff_on r hr).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hR₁₂) r hr)).symm
    have hcont_int : ContinuousOn (fun r ↦ r * deriv (V j) r ^ 2) (Set.Icc R₁ R₂) :=
      continuousOn_id.mul (hcont_dV.pow 2)
    have hμ_nonneg : 0 ≤ μ j := by
      rw [hen]
      exact intervalIntegral.integral_nonneg hR₁₂.le fun r hr ↦
        mul_nonneg (hR₁.le.trans hr.1) (sq_nonneg _)
    rcases lt_or_eq_of_le hμ_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hint_ioo : ∫ r in Set.Ioo R₁ R₂, r * deriv (V j) r ^ 2 = 0 := by
        rw [← intervalIntegral_eq_setIntegral_Ioo hR₁₂]
        linarith
      have hae_zero :
          (fun r ↦ r * deriv (V j) r ^ 2) =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).1 hint_ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact mul_nonneg (hR₁.trans hr.1).le (sq_nonneg _)
        · exact hcont_int.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hzero_on : EqOn (fun r ↦ r * deriv (V j) r ^ 2) 0 (Set.Ioo R₁ R₂) :=
        Measure.eqOn_open_of_ae_eq (μ := volume) hae_zero isOpen_Ioo
          (hcont_int.mono Ioo_subset_Icc_self) continuousOn_const
      have hdV_zero : ∀ r ∈ Set.Ioo R₁ R₂, deriv (V j) r = 0 := by
        intro r hr
        rcases mul_eq_zero.1 (hzero_on hr) with hr0 | hsq0
        · exact absurd hr0 (hR₁.trans hr.1).ne'
        · exact sq_eq_zero_iff.1 hsq0
      obtain ⟨r0, hr0, hr0ne⟩ := (hV_eig j).2.2.2.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hdiff_on r (Set.Icc_subset_Icc_right hr0.2.le (Set.uIcc_of_le hr0.1.le ▸ hr)))
        ((hcont_dV.mono (Set.Icc_subset_Icc_right hr0.2.le)).intervalIntegrable_of_Icc hr0.1.le)
      have hint0 : ∫ r in R₁..r0, deriv (V j) r = 0 := by
        rw [intervalIntegral_eq_setIntegral_Ioo hr0.1]
        exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
          hdV_zero r ⟨hr.1, hr.2.trans hr0.2⟩
      rw [hint0, (hV_bdy0 j).1, sub_zero] at hftc
      exact hr0ne hftc.symm
  let ζ : ℕ → ℝ := fun j ↦ Real.sqrt (μ j)
  have hζ_sq : ∀ j, (ζ j) ^ 2 = μ j := fun j ↦ Real.sq_sqrt (hμ_pos j).le
  have hex_ann : ∀ j, ∃ u : TauCeti.W1p0 volume (annulusOpens R₁ R₂) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (annulusOpens R₁ R₂) 2) =ᵐ[
        volume.restrict (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun x ↦ V j ‖x‖) ∧
      ∀ v : TauCeti.W1p0 volume (annulusOpens R₁ R₂) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (annulusOpens R₁ R₂) 2)
            (v : TauCeti.W1p volume (annulusOpens R₁ R₂) 2) =
          (ζ j) ^ 2 * ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (annulusOpens R₁ R₂) 2),
            TauCeti.W1p.value (v : TauCeti.W1p volume (annulusOpens R₁ R₂) 2)⟫_ℝ := by
    intro j
    refine TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
      (isBounded_annulusOpens R₁ R₂) ((hV_ann j).of_le (by simp)) ?_ ?_ ?_
    · exact (hV_smooth j).continuousOn.comp continuous_norm.continuousOn
        fun x hx ↦ closure_annulusSet_subset hx
    · intro x hx
      rcases frontier_annulusSet_subset hx with h1 | h2
      · rw [h1, (hV_bdy0 j).1]
      · rw [h2, (hV_bdy0 j).2]
    · intro x hx
      have hpde := (isRadialEigenmode2D_iff_sturmLiouville hR₁
        (((hV_smooth j).mono Ioo_subset_Icc_self).of_le (by simp))
        ((ζ j) ^ 2)).2 (fun r hr ↦ by rw [hζ_sq j]; exact (hV_eig j).2.2.2.2 r hr) x hx
      linarith
  choose u_ann hu_val hu_weak using hex_ann
  have hu_wkp : ∀ (j k : ℕ), ∃ U : TauCeti.Wkp volume (annulusOpens R₁ R₂) 2 k,
      (TauCeti.Wkp.value k U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun x ↦ V j ‖x‖) := by
    intro j k
    obtain ⟨G, hG_cd, hG_eq⟩ := exists_contDiff_extension_Icc k hR₁₂ (hV_smooth j)
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₂ \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₁
    have hU : IsOpen U := isOpen_compl_singleton
    have hK : IsCompact K := (isCompact_closedBall 0 R₂).diff Metric.isOpen_ball
    have hΩK : (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := by
      intro x hx
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.le
      · simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx.1.le
    have hKU : K ⊆ U := by
      intro x hx h0
      have hr : R₁ ≤ ‖x‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx.2
      rw [h0, norm_zero] at hr
      linarith
    have hG_norm : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ G ‖x‖) U := by
      intro x hx
      exact (hG_cd.contDiffAt.comp x
        ((contDiffAt_norm_of_ne_zero hx).of_le (by simp))).contDiffWithinAt
    obtain ⟨W, hW⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := annulusOpens R₁ R₂) (p := 2) k hU hG_norm hK hΩK hKU
    refine ⟨W, hW.trans ?_⟩
    filter_upwards [ae_restrict_mem (annulusOpens R₁ R₂).isOpen.measurableSet] with x hx
    exact hG_eq ‖x‖ ⟨hx.1.le, hx.2.le⟩
  refine ⟨ζ, V, u_ann, Real.sqrt_pos.2 (hμ_pos 0), fun i j hij ↦ Real.sqrt_le_sqrt (hμ_mono hij),
    Real.tendsto_sqrt_atTop.comp hμ_top, hV_smooth, ?_, ?_, hV_ann, hu_val, hu_wkp, ?_,
    hV_orth, hV_norm, hV_comp⟩
  · intro j
    rw [hζ_sq j]
    exact hV_eig j
  · intro j
    rw [satisfiesSeparatedSLBC_dirichlet_iff]
    exact hV_bdy0 j
  · intro j
    refine (TauCeti.PDE.isDirichletEigenvalue_iff _).2 ⟨u_ann j, fun h0 ↦ ?_, hu_weak j⟩
    have hval0 : TauCeti.W1p.value (u_ann j : TauCeti.W1p volume (annulusOpens R₁ R₂) 2) = 0 := by
      rw [← TauCeti.W1p0.valueL_apply, h0, map_zero]
    have hzero_on : EqOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ V j ‖x‖) 0 (annulusOpens R₁ R₂) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (annulusOpens R₁ R₂).isOpen
        ((hV_ann j).continuousOn) continuousOn_const
      filter_upwards [hu_val j, Lp.coeFn_zero ℝ 2
        (volume.restrict (annulusOpens R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2))))] with x h1 h2
      rw [← h1, hval0, h2]
    obtain ⟨r0, hr0, hr0ne⟩ := (hV_eig j).2.2.2.1
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r0, 0]
    have hx0norm : ‖x0‖ = r0 := by
      rw [EuclideanSpace.norm_eq]
      simp [x0, Real.sqrt_sq (hR₁.trans hr0.1).le]
    have hzx := hzero_on (mem_annulusOpens.mpr (hx0norm ▸ hr0))
    simp only [Pi.zero_apply, hx0norm] at hzx
    exact hr0ne hzx

/-! ### 2. Geometric Multiplicity Bounds (Simple Separated, At Most Double Coupled) -/

/-- **Cauchy uniqueness for the radial Sturm–Liouville ODE**: any `C²([R₁, R₂])` solution of
`-(r V')' = μ r V` on `(R₁, R₂)` (differentiable at `R₁, R₂`) vanishing with its derivative at
`R₁` vanishes identically on `[R₁, R₂]`. -/
theorem sl_ode_eq_zero_of_left_zero {R₁ R₂ μ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {V : ℝ → ℝ} (hV_smooth : ContDiffOn ℝ 2 V (Set.Icc R₁ R₂))
    (hV_d1 : DifferentiableAt ℝ V R₁) (hV_d2 : DifferentiableAt ℝ V R₂)
    (hV_ode : ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V s) r = μ * r * V r)
    (hV0 : V R₁ = 0) (hdV0 : deriv V R₁ = 0) :
    ∀ r ∈ Set.Icc R₁ R₂, V r = 0 := by
  let a := Real.log R₁
  let b := Real.log R₂
  have hab : a < b := Real.log_lt_log hR₁ hR₁₂
  let y : ℝ → ℝ := fun t ↦ V (Real.exp t)
  let v : ℝ → ℝ := fun t ↦ Real.exp t * deriv V (Real.exp t)
  let v' : ℝ → ℝ := fun t ↦ -μ * Real.exp (2 * t) * y t
  have hmaps : MapsTo Real.exp (Set.Icc a b) (Set.Icc R₁ R₂) := fun t ht ↦
    ⟨(Real.log_le_iff_le_exp hR₁).1 ht.1, (Real.le_log_iff_exp_le (hR₁.trans hR₁₂)).1 ht.2⟩
  have hV_diff : ∀ r ∈ Set.Icc R₁ R₂, DifferentiableAt ℝ V r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | h1
    · exact hV_d1
    · rcases eq_or_lt_of_le hr.2 with rfl | h2
      · exact hV_d2
      · exact ((hV_smooth.mono Ioo_subset_Icc_self).differentiableOn two_ne_zero r ⟨h1, h2⟩)
          |>.differentiableAt (isOpen_Ioo.mem_nhds ⟨h1, h2⟩)
  have hy_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y (v t) (Set.Icc a b) t := fun t ht ↦ by
    have hcomp := (hV_diff (Real.exp t) (hmaps ht)).hasDerivAt.comp t (Real.hasDerivAt_exp t)
    simpa only [y, v, mul_comm, Function.comp_def] using hcomp.hasDerivWithinAt
  have hdV_cont : ContinuousOn (deriv V) (Set.Icc R₁ R₂) := by
    have hdw := (hV_smooth.derivWithin (m := 1) (uniqueDiffOn_Icc hR₁₂) le_rfl).continuousOn
    refine hdw.congr fun r hr ↦ ?_
    exact ((hV_diff r hr).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hR₁₂) r hr)).symm
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    Real.continuous_exp.continuousOn.mul (hdV_cont.comp Real.continuous_exp.continuousOn hmaps)
  have hv_ioo : ∀ t ∈ Set.Ioo a b, HasDerivAt v (v' t) t := fun t ht ↦ by
    have hr_ioo : Real.exp t ∈ Set.Ioo R₁ R₂ :=
      ⟨(Real.log_lt_iff_lt_exp hR₁).1 ht.1, (Real.lt_log_iff_exp_lt (hR₁.trans hR₁₂)).1 ht.2⟩
    have hVat : ContDiffAt ℝ 2 V (Real.exp t) :=
      (hV_smooth.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hr_ioo)
    have hdV_at : DifferentiableAt ℝ (deriv V) (Real.exp t) :=
      (hVat.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hprod : DifferentiableAt ℝ (fun s ↦ s * deriv V s) (Real.exp t) :=
      differentiableAt_id.fun_mul hdV_at
    have hode := hV_ode (Real.exp t) hr_ioo
    have hd_prod : HasDerivAt (fun s ↦ s * deriv V s)
        (-(μ * Real.exp t * V (Real.exp t))) (Real.exp t) := by
      have h1 := hprod.hasDerivAt
      rwa [show deriv (fun s ↦ s * deriv V s) (Real.exp t) =
        -(μ * Real.exp t * V (Real.exp t)) by linarith] at h1
    have hcomp := hd_prod.comp t (Real.hasDerivAt_exp t)
    refine hcomp.congr_deriv ?_
    dsimp only [y, v']
    rw [two_mul, Real.exp_add]
    ring
  let yExt : ℝ → ℝ := fun t ↦ y (projIcc a b hab.le t)
  let v'Ext : ℝ → ℝ := fun t ↦ -μ * Real.exp (2 * t) * yExt t
  have hy_cont : ContinuousOn y (Set.Icc a b) :=
    hV_smooth.continuousOn.comp Real.continuous_exp.continuousOn hmaps
  have hyExt_cont : Continuous yExt :=
    hy_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hv'Ext_cont : Continuous v'Ext := by fun_prop
  let F : ℝ → ℝ := fun t ↦ v a + ∫ s in a..t, v'Ext s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (v'Ext t) t := fun t ↦
    (hv'Ext_cont.integral_hasStrictDerivAt a t).hasDerivAt.const_add (v a)
  have hEqOn : EqOn v F (Set.Icc a b) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simp [F]
    · have hint : ∫ s in a..t, v' s = ∫ s in a..t, v'Ext s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : s ∈ Set.Icc a b :=
          (Set.Icc_subset_Icc_right ht.2) (Set.uIcc_of_le hat.le ▸ hs)
        simp [v', v'Ext, yExt, projIcc_of_mem hab.le hs']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
        (hv_cont.mono (Set.Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hv_ioo s ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hv'Ext_cont.intervalIntegrable a t).congr fun s hs ↦ by
          have hs' : s ∈ Set.Icc a b :=
            (Set.Icc_subset_Icc_right ht.2) (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hat.le ▸ hs))
          simp [v', v'Ext, yExt, projIcc_of_mem hab.le hs'])
      dsimp only [F]
      rw [← hint, hftc]
      ring
  have hv_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt v (v' t) (Set.Icc a b) t := fun t ht ↦ by
    have hFt := (hF_deriv t).hasDerivWithinAt.congr_of_mem hEqOn ht
    simpa only [v'Ext, yExt, projIcc_of_mem hab.le ht] using hFt
  let C : ℝ := |μ| * Real.exp (2 * b)
  have hbound : ∀ t ∈ Set.Icc a b, ‖v' t‖ ≤ C * ‖y t‖ := fun t ht ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [v', C]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (2 * t) ≤ Real.exp (2 * b) :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)) (abs_nonneg _)
  have hy0 : y a = 0 := by simp [y, a, Real.exp_log hR₁, hV0]
  have hv0 : v a = 0 := by simp [v, a, Real.exp_log hR₁, hdV0]
  intro r hr
  have hrpos : 0 < r := hR₁.trans_le hr.1
  have ht_mem : Real.log r ∈ Set.Icc a b :=
    ⟨Real.log_le_log hR₁ hr.1, Real.log_le_log hrpos hr.2⟩
  have hgr := TauCeti.max_norm_le_exp_of_second_order hy_deriv hv_deriv hbound ht_mem
  rw [hy0, hv0, norm_zero, max_self, zero_mul] at hgr
  have hyn0 : ‖y (Real.log r)‖ = 0 := le_antisymm ((le_max_left _ _).trans hgr) (norm_nonneg _)
  have hy_eq : y (Real.log r) = 0 := norm_eq_zero.1 hyn0
  simpa only [y, Real.exp_log hrpos] using hy_eq

/-- **Separated Sturm–Liouville eigenspace simplicity (`dim ≤ 1`)**: for any separated boundary
condition `bc : SeparatedSLBC`, any two radial Sturm–Liouville solutions `V₁, V₂` with the same
eigenvalue `μ` and `V₁` nontrivial on `(R₁, R₂)` are scalar multiples on `[R₁, R₂]`. -/
theorem sl_separated_eigenspace_simple {R₁ R₂ μ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (bc : SeparatedSLBC) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsRadialSLEigenpair R₁ R₂ μ V₁) (hbc₁ : SatisfiesSeparatedSLBC bc R₁ R₂ V₁)
    (hV₂_smooth : ContDiffOn ℝ 2 V₂ (Set.Icc R₁ R₂))
    (hV₂_d1 : DifferentiableAt ℝ V₂ R₁) (hV₂_d2 : DifferentiableAt ℝ V₂ R₂)
    (hV₂_ode : ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V₂ s) r = μ * r * V₂ r)
    (hbc₂ : SatisfiesSeparatedSLBC bc R₁ R₂ V₂) :
    ∃ c : ℝ, ∀ r ∈ Set.Icc R₁ R₂, V₂ r = c * V₁ r := by
  have hV₁_ne : V₁ R₁ ≠ 0 ∨ deriv V₁ R₁ ≠ 0 := by
    by_contra! hzero
    obtain ⟨r0, hr0, hr0ne⟩ := hV₁.2.2.2.1
    exact hr0ne (sl_ode_eq_zero_of_left_zero hR₁ hR₁₂ hV₁.1 hV₁.2.1 hV₁.2.2.1 hV₁.2.2.2.2
      hzero.1 hzero.2 r0 (Ioo_subset_Icc_self hr0))
  have hcombo : ∀ c : ℝ,
      ContDiffOn ℝ 2 (fun r ↦ V₂ r - c * V₁ r) (Set.Icc R₁ R₂) ∧
      DifferentiableAt ℝ (fun r ↦ V₂ r - c * V₁ r) R₁ ∧
      DifferentiableAt ℝ (fun r ↦ V₂ r - c * V₁ r) R₂ ∧
      (∀ r ∈ Set.Ioo R₁ R₂,
        -deriv (fun s ↦ s * deriv (fun r ↦ V₂ r - c * V₁ r) s) r =
          μ * r * (V₂ r - c * V₁ r)) := by
    intro c
    refine ⟨hV₂_smooth.sub (contDiffOn_const.mul hV₁.1),
      hV₂_d1.fun_sub (hV₁.2.1.const_mul c), hV₂_d2.fun_sub (hV₁.2.2.1.const_mul c), ?_⟩
    intro r hr
    have hev : (fun s ↦ s * deriv (fun t ↦ V₂ t - c * V₁ t) s) =ᶠ[𝓝 r]
        fun s ↦ s * deriv V₂ s - c * (s * deriv V₁ s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      have hd2 : DifferentiableAt ℝ V₂ s :=
        ((hV₂_smooth.mono Ioo_subset_Icc_self).differentiableOn two_ne_zero s hs).differentiableAt
          (isOpen_Ioo.mem_nhds hs)
      have hd1 : DifferentiableAt ℝ V₁ s :=
        ((hV₁.1.mono Ioo_subset_Icc_self).differentiableOn two_ne_zero s hs).differentiableAt
          (isOpen_Ioo.mem_nhds hs)
      rw [show (fun t ↦ V₂ t - c * V₁ t) = fun t ↦ V₂ t + (-c) * V₁ t from funext fun _ ↦ by ring,
        deriv_fun_add hd2 (hd1.const_mul (-c)), deriv_const_mul (-c) hd1]
      ring
    have hV2at : ContDiffAt ℝ 2 V₂ r :=
      (hV₂_smooth.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hr)
    have hV1at : ContDiffAt ℝ 2 V₁ r :=
      (hV₁.1.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hr)
    have hd_mul2 : DifferentiableAt ℝ (fun s ↦ s * deriv V₂ s) r :=
      differentiableAt_id.fun_mul
        ((hV2at.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hd_mul1 : DifferentiableAt ℝ (fun s ↦ s * deriv V₁ s) r :=
      differentiableAt_id.fun_mul
        ((hV1at.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
    rw [hev.deriv_eq, deriv_fun_sub hd_mul2 (hd_mul1.const_mul c), deriv_const_mul c hd_mul1,
      show -(deriv (fun s ↦ s * deriv V₂ s) r - c * deriv (fun s ↦ s * deriv V₁ s) r) =
        (-deriv (fun s ↦ s * deriv V₂ s) r) - c * (-deriv (fun s ↦ s * deriv V₁ s) r) by ring,
      hV₂_ode r hr, hV₁.2.2.2.2 r hr]
    ring
  by_cases hm12 : bc.m₁₂ = 0
  · have hm11 : bc.m₁₁ ≠ 0 := fun h ↦ bc.nondeg₁ (Prod.ext h hm12)
    have hV1_0 : V₁ R₁ = 0 := by
      have h := hbc₁.1
      rw [hm12, zero_mul, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hm11
    have hV2_0 : V₂ R₁ = 0 := by
      have h := hbc₂.1
      rw [hm12, zero_mul, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hm11
    have hd1_ne : deriv V₁ R₁ ≠ 0 := hV₁_ne.resolve_left (not_not.2 hV1_0)
    let c : ℝ := deriv V₂ R₁ / deriv V₁ R₁
    refine ⟨c, fun r hr ↦ ?_⟩
    obtain ⟨hc_sm, hc_d1, hc_d2, hc_ode⟩ := hcombo c
    have hW0 : (fun r ↦ V₂ r - c * V₁ r) R₁ = 0 := by simp [hV1_0, hV2_0]
    have hdW0 : deriv (fun r ↦ V₂ r - c * V₁ r) R₁ = 0 := by
      rw [show (fun t ↦ V₂ t - c * V₁ t) = fun t ↦ V₂ t + (-c) * V₁ t from
          funext fun _ ↦ by ring,
        deriv_fun_add hV₂_d1 (hV₁.2.1.const_mul (-c)), deriv_const_mul (-c) hV₁.2.1]
      dsimp only [c]
      field_simp [hd1_ne]
      ring
    exact sub_eq_zero.1
      (sl_ode_eq_zero_of_left_zero hR₁ hR₁₂ hc_sm hc_d1 hc_d2 hc_ode hW0 hdW0 r hr)
  · have hV1_ne0 : V₁ R₁ ≠ 0 := by
      intro h0
      apply absurd h0
      rcases hV₁_ne with h | h
      · exact h
      · exfalso
        have hbc := hbc₁.1
        rw [h0, mul_zero, zero_add] at hbc
        rcases mul_eq_zero.1 hbc with h12 | hrd
        · exact hm12 h12
        · rcases mul_eq_zero.1 hrd with hR | hd
          · exact hR₁.ne' hR
          · exact h hd
    let c : ℝ := V₂ R₁ / V₁ R₁
    refine ⟨c, fun r hr ↦ ?_⟩
    obtain ⟨hc_sm, hc_d1, hc_d2, hc_ode⟩ := hcombo c
    have hW0 : (fun r ↦ V₂ r - c * V₁ r) R₁ = 0 := by
      dsimp only [c]
      field_simp [hV1_ne0]
      ring
    have hdW0 : deriv (fun r ↦ V₂ r - c * V₁ r) R₁ = 0 := by
      have hb1 : bc.m₁₁ * V₁ R₁ + bc.m₁₂ * (R₁ * deriv V₁ R₁) = 0 := hbc₁.1
      have hb2 : bc.m₁₁ * V₂ R₁ + bc.m₁₂ * (R₁ * deriv V₂ R₁) = 0 := hbc₂.1
      have hderiv_combo :
          deriv (fun r ↦ V₂ r - c * V₁ r) R₁ = deriv V₂ R₁ - c * deriv V₁ R₁ := by
        rw [show (fun t ↦ V₂ t - c * V₁ t) = fun t ↦ V₂ t + (-c) * V₁ t from
            funext fun _ ↦ by ring,
          deriv_fun_add hV₂_d1 (hV₁.2.1.const_mul (-c)), deriv_const_mul (-c) hV₁.2.1]
        ring
      have hmul : bc.m₁₂ * R₁ * deriv (fun r ↦ V₂ r - c * V₁ r) R₁ = 0 := by
        rw [hderiv_combo]
        have hV2_eq : V₂ R₁ = c * V₁ R₁ := by dsimp only [c]; field_simp [hV1_ne0]
        rw [hV2_eq] at hb2
        linear_combination hb2 - c * hb1
      exact (mul_eq_zero.1 hmul).resolve_left (mul_ne_zero hm12 hR₁.ne')
    exact sub_eq_zero.1
      (sl_ode_eq_zero_of_left_zero hR₁ hR₁₂ hc_sm hc_d1 hc_d2 hc_ode hW0 hdW0 r hr)

/-- Any three solutions `V 0, V 1, V 2` of `-(r V')' = μ r V` on `[R₁, R₂]` are linearly dependent
on `Set.Icc R₁ R₂` (so coupled `SL(2, ℝ)` eigenspaces have geometric multiplicity at most `2`). -/
theorem sl_ode_three_linearDependent {R₁ R₂ μ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (V : Fin 3 → ℝ → ℝ)
    (hV_smooth : ∀ i, ContDiffOn ℝ 2 (V i) (Set.Icc R₁ R₂))
    (hV_d1 : ∀ i, DifferentiableAt ℝ (V i) R₁)
    (hV_d2 : ∀ i, DifferentiableAt ℝ (V i) R₂)
    (hV_ode : ∀ i, ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv (V i) s) r = μ * r * V i r) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ ∀ r ∈ Set.Icc R₁ R₂, ∑ i : Fin 3, c i * V i r = 0 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun c ↦ (∑ i : Fin 3, c i * V i R₁, ∑ i : Fin 3, c i * deriv (V i) R₁)
      map_add' := fun c d ↦ by ext <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun r c ↦ by ext <;> simp [Finset.mul_sum, mul_assoc] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    rw [hbot, finrank_bot, add_zero] at hsum
    have hrng : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (ℝ × ℝ) :=
      Submodule.finrank_le _
    have hfin3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    have hfin2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    omega
  obtain ⟨c, hc_ker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, hc0, fun r hr ↦ ?_⟩
  let W : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, c i * V i s
  have hW_sm : ContDiffOn ℝ 2 W (Set.Icc R₁ R₂) :=
    ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (hV_smooth i)
  have hW_d1 : DifferentiableAt ℝ W R₁ :=
    DifferentiableAt.fun_sum fun i _ ↦ (hV_d1 i).const_mul (c i)
  have hW_d2 : DifferentiableAt ℝ W R₂ :=
    DifferentiableAt.fun_sum fun i _ ↦ (hV_d2 i).const_mul (c i)
  have hW_ode : ∀ s ∈ Set.Ioo R₁ R₂, -deriv (fun t ↦ t * deriv W t) s = μ * s * W s := by
    intro s hs
    have hmul_at : ∀ i, DifferentiableAt ℝ (fun t ↦ t * deriv (V i) t) s := fun i ↦
      differentiableAt_id.fun_mul
        (((((hV_smooth i).mono Ioo_subset_Icc_self).contDiffAt
          (isOpen_Ioo.mem_nhds hs)).derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num))
    have hev : (fun t ↦ t * deriv W t) =ᶠ[𝓝 s] fun t ↦ ∑ i : Fin 3, c i * (t * deriv (V i) t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      have hdt : ∀ i, DifferentiableAt ℝ (fun x ↦ c i * V i x) t := fun i ↦
        ((((hV_smooth i).mono Ioo_subset_Icc_self).differentiableOn two_ne_zero t
          ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).const_mul (c i)
      change t * deriv (fun x ↦ ∑ i : Fin 3, c i * V i x) t = _
      rw [deriv_fun_sum fun i _ ↦ hdt i]
      simp_rw [deriv_const_mul _ ((((hV_smooth _).mono Ioo_subset_Icc_self).differentiableOn
        two_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hev.deriv_eq, deriv_fun_sum fun i _ ↦ (hmul_at i).const_mul (c i)]
    simp_rw [deriv_const_mul _ (hmul_at _)]
    calc -∑ i : Fin 3, c i * deriv (fun t ↦ t * deriv (V i) t) s
        = ∑ i : Fin 3, c i * (-deriv (fun t ↦ t * deriv (V i) t) s) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin 3, c i * (μ * s * V i s) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hV_ode i s hs]
      _ = μ * s * W s := by
          simp only [W, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL0 : L c = 0 := LinearMap.mem_ker.1 hc_ker
  have hW0 : W R₁ = 0 := congrArg Prod.fst hL0
  have hdW0 : deriv W R₁ = 0 := by
    have hd := congrArg Prod.snd hL0
    change ∑ i : Fin 3, c i * deriv (V i) R₁ = 0 at hd
    change deriv (fun x ↦ ∑ i : Fin 3, c i * V i x) R₁ = 0
    rw [deriv_fun_sum fun i _ ↦ (hV_d1 i).const_mul (c i)]
    simpa [deriv_const_mul _ (hV_d1 _)] using hd
  exact sl_ode_eq_zero_of_left_zero hR₁ hR₁₂ hW_sm hW_d1 hW_d2 hW_ode hW0 hdW0 r hr

/-- **Coupled `SL(2, ℝ)` Sturm–Liouville multiplicity bound (`dim ≤ 2`)**: no three radial
Sturm–Liouville eigenfunctions `V 0, V 1, V 2` sharing eigenvalue `μ` and boundary condition `K`
can be linearly independent on `[R₁, R₂]`. -/
theorem sl_coupled_eigenspace_dim_le_two {R₁ R₂ μ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (K : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (V : Fin 3 → {f : ℝ → ℝ //
      IsRadialSLEigenpair R₁ R₂ μ f ∧ SatisfiesCoupledSLBC K R₁ R₂ f}) :
    ¬ LinearIndependent ℝ (fun (i : Fin 3) (r : Set.Icc R₁ R₂) ↦ (V i : ℝ → ℝ) r) := by
  intro hlin
  obtain ⟨c, hc0, hsum⟩ := sl_ode_three_linearDependent hR₁ hR₁₂ (fun i ↦ (V i : ℝ → ℝ))
    (fun i ↦ (V i).2.1.1) (fun i ↦ (V i).2.1.2.1) (fun i ↦ (V i).2.1.2.2.1)
    (fun i ↦ (V i).2.1.2.2.2.2)
  have hcomb : (∑ i : Fin 3, c i • fun r : Set.Icc R₁ R₂ ↦ (V i : ℝ → ℝ) r) = 0 := by
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hsum r.1 r.2
  have hc_zero := (linearIndependent_iff.1 hlin) (Finsupp.onFinset Finset.univ c (fun _ _ ↦ by
    simp)) (by simpa [Finsupp.linearCombination_apply] using hcomb)
  apply hc0
  ext i
  exact DFunLike.congr_fun hc_zero i

/-! ### 3. Non-Positivity Counterexamples (Section 3b of `README.md#formalization-notes`) -/

/-- Neumann separated boundary condition `(m₁₁, m₁₂) = (0, 1)`, `(m₂₁, m₂₂) = (0, 1)`. -/
def neumannSeparatedSLBC : SeparatedSLBC :=
  ⟨0, 1, 0, 1, by simp, by simp⟩

/-- Counterexample to `0 < ζ₁`: for any `0 < R₁ < R₂`, Neumann separated boundary conditions admit
the constant eigenfunction `V ≡ 1` (solving both the 1D Sturm–Liouville equation and the 2D radial
eigenmode PDE `-Δ(V ∘ ‖·‖) = 0` on `annulusSet R₁ R₂`) with eigenvalue `μ = 0` (`¬ (0 < μ)`). -/
theorem neumann_sturmLiouville_zero_eigenvalue {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    IsRadialSLEigenpair R₁ R₂ 0 (fun _ ↦ 1) ∧
      (∀ x ∈ annulusSet R₁ R₂, -Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x = 0) ∧
      SatisfiesSeparatedSLBC neumannSeparatedSLBC R₁ R₂ (fun _ ↦ 1) ∧
      ¬ (0 < (0 : ℝ)) := by
  refine ⟨⟨contDiffOn_const, differentiableAt_const 1, differentiableAt_const 1,
      ⟨(R₁ + R₂) / 2, ⟨by linarith, by linarith⟩, one_ne_zero⟩, fun r _ ↦ by simp⟩,
    by simpa only [zero_mul] using
      (isRadialEigenmode2D_iff_sturmLiouville hR₁ (V := fun _ ↦ (1 : ℝ)) contDiffOn_const 0).mpr
        (fun r _ ↦ by simp),
    by simp [satisfiesSeparatedSLBC_iff, neumannSeparatedSLBC], lt_irrefl 0⟩

/-- Counterexample to `0 < ζ₁`: for any `0 < R₁ < R₂`, periodic coupled boundary conditions `K = 1`
admit the constant eigenfunction `V ≡ 1` (solving both the 1D Sturm–Liouville equation and the 2D
radial eigenmode PDE `-Δ(V ∘ ‖·‖) = 0` on `annulusSet R₁ R₂`) with eigenvalue `μ = 0`
(`¬ (0 < μ)`). -/
theorem periodic_sturmLiouville_zero_eigenvalue {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    IsRadialSLEigenpair R₁ R₂ 0 (fun _ ↦ 1) ∧
      (∀ x ∈ annulusSet R₁ R₂, -Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x = 0) ∧
      SatisfiesCoupledSLBC (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) R₁ R₂ (fun _ ↦ 1) ∧
      ¬ (0 < (0 : ℝ)) := by
  refine ⟨⟨contDiffOn_const, differentiableAt_const 1, differentiableAt_const 1,
      ⟨(R₁ + R₂) / 2, ⟨by linarith, by linarith⟩, one_ne_zero⟩, fun r _ ↦ by simp⟩,
    by simpa only [zero_mul] using
      (isRadialEigenmode2D_iff_sturmLiouville hR₁ (V := fun _ ↦ (1 : ℝ)) contDiffOn_const 0).mpr
        (fun r _ ↦ by simp),
    by simp [satisfiesCoupledSLBC_iff], lt_irrefl 0⟩

private theorem hasDerivAt_besselI_zero {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 r) r := by
  simpa using Real.hasDerivAt_besselI 0 hr

private theorem besselI_zero_ode {r : ℝ} (hr : 0 < r) :
    -deriv (fun s ↦ s * deriv (Real.besselI 0) s) r = (-1) * r * Real.besselI 0 r := by
  have hev : (fun s ↦ s * deriv (Real.besselI 0) s) =ᶠ[𝓝 r] fun s ↦ s * Real.besselI 1 s := by
    filter_upwards [eventually_ne_nhds hr.ne'] with s hs
    rw [(hasDerivAt_besselI_zero hs).deriv]
  have hmul := (hasDerivAt_id' r).fun_mul (Real.hasDerivAt_besselI 1 hr.ne')
  have hrec := Real.besselI_sub_besselI 1 hr.ne'
  simp only [sub_self, one_add_one_eq_two, mul_one] at hrec
  rw [hev.deriv_eq, hmul.deriv]
  have hrne : r ≠ 0 := hr.ne'
  have h2 : Real.besselI 2 r = Real.besselI 0 r - 2 / r * Real.besselI 1 r := by linarith
  rw [show (1 + 1 : ℝ) = 2 by norm_num, h2]
  field_simp
  ring

private theorem contDiffOn_besselI_zero_Ioi : ContDiffOn ℝ 2 (Real.besselI 0) (Set.Ioi 0) := by
  have hI1 : ContDiffOn ℝ 1 (Real.besselI 1) (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (isOpen_Ioi.uniqueDiffOn (𝕜 := ℝ) (E := ℝ))]
    refine ⟨fun r hr ↦
        (Real.hasDerivAt_besselI 1 (ne_of_gt hr)).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    have hc2 : ContinuousOn (Real.besselI 2) (Set.Ioi 0) := by
      simpa using (Real.continuous_besselI_natCast 2).continuousOn
    have hc1 : ContinuousOn (Real.besselI 1) (Set.Ioi 0) := by
      simpa using (Real.continuous_besselI_natCast 1).continuousOn
    have hcont : ContinuousOn (fun r ↦ Real.besselI 2 r + 1 / r * Real.besselI 1 r)
        (Set.Ioi 0) :=
      hc2.add (((continuousOn_const.div continuousOn_id fun r hr ↦ ne_of_gt hr)).mul hc1)
    refine hcont.congr fun r hr ↦ ?_
    rw [derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hr),
      (Real.hasDerivAt_besselI 1 (ne_of_gt hr)).deriv, show (1 + 1 : ℝ) = 2 by norm_num]
  have h1 : ContDiffOn ℝ 1 (deriv (Real.besselI 0)) (Set.Ioi 0) :=
    hI1.congr fun r hr ↦ by simpa using (Real.hasDerivAt_besselI 0 (ne_of_gt hr)).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (isOpen_Ioi.uniqueDiffOn (𝕜 := ℝ) (E := ℝ))]
  refine ⟨fun r hr ↦
      (Real.hasDerivAt_besselI 0 (ne_of_gt hr)).differentiableAt.differentiableWithinAt,
    by simp, h1.congr fun r hr ↦ derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hr)⟩

/-- Counterexample to `0 < ζ₁`: on `[R₁, R₂] = [1, 2]`, the modified Bessel function
`Real.besselI 0` solves the radial Sturm--Liouville equation with strictly negative eigenvalue
`μ = -1 < 0` and satisfies both an explicit separated Robin boundary condition `bc` and an explicit
coupled `SL(2, ℝ)` boundary condition `K` (so no real `ζ` satisfies `ζ ^ 2 = μ`). -/
theorem robin_and_coupled_sturmLiouville_neg_eigenvalue :
    ∃ (bc : SeparatedSLBC) (K : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      IsRadialSLEigenpair 1 2 (-1) (Real.besselI 0) ∧
        SatisfiesSeparatedSLBC bc 1 2 (Real.besselI 0) ∧
        SatisfiesCoupledSLBC K 1 2 (Real.besselI 0) ∧
        (-1 : ℝ) < 0 ∧ ¬ ∃ ζ : ℝ, ζ ^ 2 = (-1 : ℝ) := by
  let v₁ : ℝ := Real.besselI 0 1
  let d₁ : ℝ := 1 * deriv (Real.besselI 0) 1
  let v₂ : ℝ := Real.besselI 0 2
  let d₂ : ℝ := 2 * deriv (Real.besselI 0) 2
  have hv₁ : 1 ≤ v₁ := Real.one_le_besselI_zero_left 1
  have hv₂ : 1 ≤ v₂ := Real.one_le_besselI_zero_left 2
  have hv₁ne : v₁ ≠ 0 := by linarith
  have hv₂ne : v₂ ≠ 0 := by linarith
  let bc : SeparatedSLBC :=
    ⟨-d₁, v₁, -d₂, v₂, fun h ↦ hv₁ne (Prod.ext_iff.1 h).2, fun h ↦ hv₂ne (Prod.ext_iff.1 h).2⟩
  let mat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![v₁ / v₂, 0], ![d₁ / v₂ - d₂ / v₁, v₂ / v₁]]
  have hdet : mat.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    field_simp
    ring
  let K : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨mat, hdet⟩
  refine ⟨bc, K, ?_, ?_, ?_, by norm_num, fun ⟨ζ, hζ⟩ ↦ by nlinarith [sq_nonneg ζ]⟩
  · refine ⟨contDiffOn_besselI_zero_Ioi.mono fun r hr ↦ lt_of_lt_of_le zero_lt_one hr.1,
      (hasDerivAt_besselI_zero one_ne_zero).differentiableAt,
      (hasDerivAt_besselI_zero two_ne_zero).differentiableAt, ?_,
      fun r hr ↦ besselI_zero_ode (by linarith [hr.1])⟩
    exact ⟨3 / 2, ⟨by norm_num, by norm_num⟩,
      by linarith [Real.one_le_besselI_zero_left (3 / 2)]⟩
  · rw [satisfiesSeparatedSLBC_iff]
    dsimp only [bc, v₁, d₁, v₂, d₂]
    constructor <;> ring
  · rw [satisfiesCoupledSLBC_iff]
    simp only [K, mat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    change v₁ = (v₁ / v₂) * v₂ + 0 * d₂ ∧ d₁ = (d₁ / v₂ - d₂ / v₁) * v₂ + (v₂ / v₁) * d₂
    constructor <;> · field_simp; ring

end Papers.arxiv_2311_18308

end
