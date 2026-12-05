module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.SpectralResidue

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Annular Sector Cells and Contour Telescoping Criterion for `(S1)`

Annular Hankel sector cells (`lidskiiCellIntegral`), exact cell residue evaluation, ray
integrability, and the contour telescoping criterion (`satisfiesS1_of_ring_bounds`) for
`arXiv:2303.11627v1`, proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- `lidskiiCellIntegral`, `lidskiiCellIntegral_def`,
  `lidskiiCellIntegral_eq_sum_eigenvalueResidueTerm`.
- `satisfiesS1_of_ring_bounds`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1--1487):
- Section 3.5 (lines 786--795, 1036--1054, `T2`--`T3` telescoping):
  `lidskiiCellIntegral_eq_sum_eigenvalueResidueTerm`, `satisfiesS1_of_ring_bounds`.

## Formalization Notes

None.
-/

open scoped InnerProductSpace NNReal ENNReal BigOperators
open Bornology Complex Filter MeasureTheory Set Topology
open TauCeti.Contour (Cycle)

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Annular sector contour cells and exact finite-cell residue sum -/

private lemma analyticAt_cpow_const' {z : ℂ} (hz : z ∈ Complex.slitPlane) (c : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ w ^ c) z := by
  refine ((analyticAt_clog hz).mul (analyticAt_const : AnalyticAt ℂ (fun _ ↦ c) z)).cexp.congr ?_
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw) c).symm

private lemma exp_mem_slitPlane_of_abs_im_lt' {u : ℂ} (hu : |u.im| < Real.pi / 2) :
    0 < (Complex.exp u).re ∧ Complex.exp u ∈ Complex.slitPlane :=
  let h : 0 < (Complex.exp u).re := by
    rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hu))
  ⟨h, Complex.mem_slitPlane_iff.mpr (Or.inl h)⟩

private lemma rectCycle_isIn_and_nullHomologous {z_r w_r : ℂ} {U : Set ℂ}
    (hsub : Complex.Rectangle z_r w_r ⊆ U) :
    (Complex.rectPolygon z_r w_r).contourCycle.IsIn U ∧
      (Complex.rectPolygon z_r w_r).contourCycle.IsNullHomologous U :=
  ⟨Cycle.isIn_iff.mpr <| by
    rw [_root_.Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
    exact (Complex.isClosed_rectangle z_r w_r).frontier_subset.trans hsub,
   by rw [_root_.Polygon.contourCycle_def, _root_.Polygon.contourCurve_def,
        Cycle.isNullHomologous_of_raw_iff, Nat.cast_ofNat, ← Complex.rectBoundary_def]
      exact TauCeti.Contour.isNullHomologous_rectBoundary hsub⟩

/-- Finite annular sector contour integral of `resolventKernel B α t f` between radii `r₁` and
`r₂` at half-angle `φ`, oriented clockwise around the cell `{ r₁ < |λ| < r₂, |arg λ| < φ }`
so that `lidskiiCellIntegral B α t r₁ r₂ φ f = lidskiiContourIntegral ... r₁ - ... r₂`. -/
noncomputable def lidskiiCellIntegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (α t r₁ r₂ φ : ℝ) (f : H) : H :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    (-(∫ s in r₁..r₂, Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) •
        resolventKernel B α t f ((s : ℂ) * Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)))) +
      hankelArcIntegral (resolventKernel B α t f) r₁ φ +
      (∫ s in r₁..r₂, Complex.exp (Complex.I * (φ : ℂ)) •
        resolventKernel B α t f ((s : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) -
      hankelArcIntegral (resolventKernel B α t f) r₂ φ)

theorem lidskiiCellIntegral_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (α t r₁ r₂ φ : ℝ) (f : H) :
    lidskiiCellIntegral B α t r₁ r₂ φ f =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (-(∫ s in r₁..r₂, Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) •
            resolventKernel B α t f ((s : ℂ) * Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)))) +
          hankelArcIntegral (resolventKernel B α t f) r₁ φ +
          (∫ s in r₁..r₂, Complex.exp (Complex.I * (φ : ℂ)) •
            resolventKernel B α t f ((s : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) -
          hankelArcIntegral (resolventKernel B α t f) r₂ φ) := by rfl

/-- Exact evaluation of `lidskiiCellIntegral` over an eigenvalue-free annulus `{r₁, r₂}` as the
sum of `eigenvalueResidueTerm` over all spectral points `μ` with `r₁ < ‖μ‖⁻¹ < r₂`. -/
theorem lidskiiCellIntegral_eq_sum_eigenvalueResidueTerm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {θ α t r₁ r₂ ε : ℝ}
    (hB : IsSectorialCLM B θ) (hBc : IsCompactOperator B) (hε0 : 0 < ε)
    (hθε : θ + ε < Real.pi / 2) (hr₁0 : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₁_av : ∀ μ ∈ spectrum ℂ B, μ ≠ 0 → ‖μ‖⁻¹ ≠ r₁)
    (hr₂_av : ∀ μ ∈ spectrum ℂ B, μ ≠ 0 → ‖μ‖⁻¹ ≠ r₂) (f : H) (S : Finset ℂ)
    (hS : ∀ μ : ℂ, μ ∈ S ↔ μ ∈ spectrum ℂ B ∧ μ ≠ 0 ∧ r₁ < ‖μ‖⁻¹ ∧ ‖μ‖⁻¹ < r₂) :
    lidskiiCellIntegral B α t r₁ r₂ (θ + ε) f =
      ∑ μ ∈ S, eigenvalueResidueTerm B (fun z : ℂ ↦ z ^ (α : ℂ)) t μ f := by
  classical
  let φ : ℝ := θ + ε; have hr₂0 : 0 < r₂ := hr₁0.trans hr₁₂
  have hφ_pos : 0 < φ := add_pos_of_nonneg_of_pos (isSectorialCLM_iff.mp hB).1 hε0
  let z_r : ℂ := (Real.log r₁ : ℂ) - Complex.I * (φ : ℂ)
  let w_r : ℂ := (Real.log r₂ : ℂ) + Complex.I * (φ : ℂ)
  have ⟨hz_re, hz_im⟩ : z_r.re = Real.log r₁ ∧ z_r.im = -φ := by simp [z_r]
  have ⟨hw_re, hw_im⟩ : w_r.re = Real.log r₂ ∧ w_r.im = φ := by simp [w_r]
  have hz_lt_re : z_r.re < w_r.re := by rw [hz_re, hw_re]; exact Real.log_lt_log hr₁0 hr₁₂
  have hz_lt_im : z_r.im < w_r.im := by rw [hz_im, hw_im]; linarith
  let rect := (Complex.rectPolygon z_r w_r).contourCycle
  let U_rect : Set ℂ := {u : ℂ | |u.im| < Real.pi / 2}
  have hU_rect : IsOpen U_rect := isOpen_Iio.preimage (continuous_abs.comp Complex.imCLM.continuous)
  have hrect_sub : Complex.Rectangle z_r w_r ⊆ U_rect := fun u hu ↦ by
    have him := (Complex.mem_reProdIm.mp hu).2
    rw [uIcc_of_le hz_lt_im.le, hz_im, hw_im, Set.mem_Icc] at him; dsimp only [φ] at him
    change |u.im| < Real.pi / 2; exact abs_lt.mpr ⟨by linarith [him.1], by linarith [him.2]⟩
  have htr_eq : rect.trace = frontier (Complex.Rectangle z_r w_r) := by
    rw [_root_.Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have hfr_unit : ∀ u ∈ frontier (Complex.Rectangle z_r w_r),
      IsUnit (1 - Complex.exp u • B) := fun u hu ↦ by
    have him :=
      (Complex.mem_reProdIm.mp ((Complex.isClosed_rectangle z_r w_r).frontier_subset hu)).2
    rw [uIcc_of_le hz_lt_im.le, hz_im, hw_im] at him; rw [Complex.frontier_rectangle] at hu
    rcases hu with ⟨_, him_eq⟩ | ⟨hre_eq, _⟩
    · have him_abs : |u.im| = φ := by
        rcases him_eq with h1 | h2 <;> [rw [h1, hz_im, abs_neg]; rw [h2, hw_im]] <;>
          exact abs_of_pos hφ_pos
      have harg : |(Complex.exp u).arg| = φ := by
        rw [Complex.arg_exp u, (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [Real.pi_pos, him.1], by linarith [Real.pi_pos, him.2]⟩, him_abs]
      exact (isUnit_one_sub_smul_and_norm_ringInverse_le hB hε0 hθε
        (Or.inr (by dsimp [φ] at harg; exact harg.ge))).1
    · refine isUnit_one_sub_smul_of_inv_notMem_spectrum (Or.inr fun hmem ↦ ?_)
      have hnorm : ‖Complex.exp u‖ = Real.exp u.re := Complex.norm_exp u
      rcases hre_eq with h1 | h2
      · rw [h1, hz_re, Real.exp_log hr₁0] at hnorm
        exact hr₁_av _ hmem (inv_ne_zero (Complex.exp_ne_zero u)) (by rwa [norm_inv, inv_inv])
      · rw [h2, hw_re, Real.exp_log hr₂0] at hnorm
        exact hr₂_av _ hmem (inv_ne_zero (Complex.exp_ne_zero u)) (by rwa [norm_inv, inv_inv])
  have hrect_cont (g₀ : H) : ContinuousOn
      (fun u ↦ Complex.exp u • resolventKernel B α t g₀ (Complex.exp u))
      (frontier (Complex.Rectangle z_r w_r)) := continuousOn_exp_smul_resolventKernel B α t
    (fun u hu ↦ (exp_mem_slitPlane_of_abs_im_lt'
      (hrect_sub ((Complex.isClosed_rectangle z_r w_r).frontier_subset hu))).2) hfr_unit g₀
  have hcell_rect : lidskiiCellIntegral B α t r₁ r₂ φ f = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun u ↦ Complex.exp u • resolventKernel B α t f (Complex.exp u)) rect := by
    let G_c : ℂ → H := fun u ↦ Complex.exp u • resolventKernel B α t f (Complex.exp u)
    have hint_r : Cycle.integral G_c rect =
        (∫ x in Real.log r₁..Real.log r₂, G_c ((x : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)) -
        (∫ x in Real.log r₁..Real.log r₂, G_c ((x : ℂ) + (φ : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-φ)..φ, G_c ((Real.log r₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-φ)..φ, G_c ((Real.log r₁ : ℂ) + (y : ℂ) * Complex.I)) := by
      dsimp only [rect]; rw [_root_.Polygon.contourCycle_def, _root_.Polygon.contourCurve_def,
        Cycle.integral_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def,
        Complex.integral_rectBoundary (hrect_cont f), hz_re, hw_re, hz_im, hw_im]
    let I_exp := Real.exp '' uIcc (Real.log r₁) (Real.log r₂)
    have hexp_ne : ∀ s ∈ I_exp, s ≠ 0 := by rintro _ ⟨x, _, rfl⟩; exact (Real.exp_pos x).ne'
    have hsubst (ψ : ℝ) (hψ : ψ = -φ ∨ ψ = φ) :
        ∫ x in Real.log r₁..Real.log r₂, G_c ((x : ℂ) + (ψ : ℂ) * Complex.I) =
          ∫ s in r₁..r₂, Complex.exp (Complex.I * (ψ : ℂ)) •
            resolventKernel B α t f ((s : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) := by
      let h_line : ℝ → H := fun s ↦ Complex.exp (Complex.I * (ψ : ℂ)) •
        resolventKernel B α t f ((s : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))
      have hcongr_x (x : ℝ) : G_c ((x : ℂ) + (ψ : ℂ) * Complex.I) =
          Real.exp x • h_line (Real.exp x) := by
        dsimp only [G_c, h_line]; rw [show Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I) =
          ((Real.exp x : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) by
            rw [Complex.exp_add, Complex.ofReal_exp, mul_comm (ψ : ℂ) Complex.I],
          mul_smul, Complex.coe_smul]
      have hcont_line : ContinuousOn h_line I_exp := by
        have hG : ContinuousOn (fun s : ℝ ↦ G_c ((Real.log s : ℂ) + (ψ : ℂ) * Complex.I))
            I_exp := (hrect_cont f).comp (ContinuousOn.add
          (Complex.continuous_ofReal.continuousOn.comp
            (Real.continuousOn_log.mono hexp_ne) fun _ _ ↦ Set.mem_univ _) continuousOn_const)
          (by rintro s ⟨x, hx, rfl⟩; dsimp only; rw [Real.log_exp, Complex.frontier_rectangle]
              exact Or.inl ⟨by simpa [hz_re, hw_re] using hx, by simpa [hz_im, hw_im] using hψ⟩)
        refine ((continuousOn_inv₀.mono hexp_ne).smul hG).congr fun s hs ↦ ?_
        rcases hs with ⟨x, _, rfl⟩
        change h_line (Real.exp x) =
          (Real.exp x)⁻¹ • G_c ((Real.log (Real.exp x) : ℂ) + (ψ : ℂ) * Complex.I)
        rw [Real.log_exp, hcongr_x x, inv_smul_smul₀ (Real.exp_pos x).ne']
      simp_rw [hcongr_x]; simpa only [Function.comp_apply, Real.exp_log hr₁0, Real.exp_log hr₂0]
        using intervalIntegral.integral_deriv_smul_comp' (fun x _ ↦ Real.hasDerivAt_exp x)
          Real.continuous_exp.continuousOn hcont_line
    have harc (r : ℝ) (hr0 : 0 < r) : Complex.I • (∫ y in (-φ)..φ,
        G_c ((Real.log r : ℂ) + (y : ℂ) * Complex.I)) =
          hankelArcIntegral (resolventKernel B α t f) r φ := by
      rw [← intervalIntegral.integral_smul, hankelArcIntegral_def]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_; dsimp only [G_c]
      rw [show Complex.exp ((Real.log r : ℂ) + (y : ℂ) * Complex.I) =
          (r : ℂ) * Complex.exp (Complex.I * (y : ℂ)) by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0, mul_comm (y : ℂ) Complex.I],
        smul_smul, mul_assoc]
    rw [lidskiiCellIntegral_def, hint_r, hsubst (-φ) (Or.inl rfl), hsubst φ (Or.inr rfl),
      harc r₂ hr₂0, harc r₁ hr₁0, neg_smul, ← smul_neg]; congr 1; abel
  let U_ker : Set ℂ := {u : ℂ | |u.im| < Real.pi / 2 ∧ ‖Complex.exp u‖ < 2 * r₂}
  have hU_ker : IsOpen U_ker :=
    hU_rect.inter (isOpen_Iio.preimage (continuous_norm.comp Complex.continuous_exp))
  obtain ⟨hrect_in_U, hrect_null_U⟩ := rectCycle_isIn_and_nullHomologous hrect_sub
  obtain ⟨hrect_in_ker, hrect_null_ker⟩ := rectCycle_isIn_and_nullHomologous (z_r := z_r)
    (w_r := w_r) (U := U_ker) fun u hu ↦ ⟨hrect_sub hu, by
      have hre := (Complex.mem_reProdIm.mp hu).1
      rw [uIcc_of_le hz_lt_re.le, hz_re, hw_re] at hre
      rw [Complex.norm_exp]; linarith [Real.exp_le_exp.mpr hre.2 |>.trans_eq (Real.exp_log hr₂0)]⟩
  have hS_spec : ∀ μ ∈ S, μ ∈ spectrum ℂ B ∧ μ ≠ 0 ∧ (2 * r₂)⁻¹ < ‖μ‖ := fun μ hμ ↦ by
    obtain ⟨hspec, hne, _, hlt2⟩ := (hS μ).mp hμ
    refine ⟨hspec, hne, ?_⟩; rw [inv_lt_comm₀ (by positivity : 0 < 2 * r₂) (norm_pos_iff.mpr hne)]
    linarith
  have hrest_zero : ∀ ν ∈ spectrum ℂ B, (2 * r₂)⁻¹ < ‖ν‖ → ν ∉ S →
      ∃ U_ν : Set ℂ, IsOpen U_ν ∧ rect.IsIn U_ν ∧ rect.IsNullHomologous U_ν ∧
        (∀ u ∈ U_ν, |u.im| < Real.pi / 2) ∧ (∀ u ∈ U_ν, Complex.exp (-u) ≠ ν) := by
    intro ν hν_spec hν_lt hν_not
    have hν0 : ν ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hν_lt; linarith [inv_pos.mpr (by positivity : 0 < 2 * r₂)]
    obtain ⟨hin, hnull⟩ := rectCycle_isIn_and_nullHomologous (z_r := z_r) (w_r := w_r)
      (U := {u : ℂ | |u.im| < Real.pi / 2 ∧ Complex.exp (-u) ≠ ν}) fun u hu ↦
        ⟨hrect_sub hu, fun heq ↦ by
          have hre := (Complex.mem_reProdIm.mp hu).1
          rw [uIcc_of_le hz_lt_re.le, hz_re, hw_re] at hre
          have hnorm : ‖ν‖⁻¹ = Real.exp u.re := by
            rw [← heq, Complex.norm_exp, Complex.neg_re, Real.exp_neg, inv_inv]
          exact hν_not ((hS ν).mpr ⟨hν_spec, hν0,
            lt_of_le_of_ne (hnorm ▸ (Real.exp_log hr₁0 ▸ Real.exp_le_exp.mpr hre.1))
              (hr₁_av ν hν_spec hν0).symm,
            lt_of_le_of_ne (hnorm ▸ (Real.exp_log hr₂0 ▸ Real.exp_le_exp.mpr hre.2))
              (hr₂_av ν hν_spec hν0)⟩)⟩
    exact ⟨_, hU_rect.inter
      (isClosed_singleton.isOpen_compl.preimage (Complex.continuous_exp.comp continuous_neg)),
      hin, hnull, fun _ hu ↦ hu.1, fun _ hu ↦ hu.2⟩
  have hS_win : ∀ μ ∈ S, ∃ u₀ ∈ U_rect, Complex.exp (-u₀) = μ ∧ rect.IsIn (U_rect \ {u₀}) ∧
      rect.windingNumber u₀ = 1 := fun μ hμ ↦ by
    obtain ⟨hspec, hne, hlt1, hlt2⟩ := (hS μ).mp hμ
    have harg_lt : |(μ⁻¹).arg| < φ := by
      by_contra hnot
      have hunit1 := (isUnit_one_sub_smul_and_norm_ringInverse_le hB hε0 hθε
        (Or.inr (not_lt.mp hnot))).1
      have hmul : μ • (1 - μ⁻¹ • B) = μ • (1 : H →L[ℂ] H) - B := by
        ext x; simp [smul_sub, smul_smul, mul_inv_cancel₀ hne]
      exact (spectrum.notMem_iff.mpr (by simpa [Algebra.algebraMap_eq_smul_one] using
        hmul ▸ (isUnit_smul_iff (Units.mk0 μ hne) _).mpr hunit1)) hspec
    let u₀ : ℂ := Complex.log (μ⁻¹)
    have hu₀ : Complex.exp (-u₀) = μ := by
      rw [Complex.exp_neg, Complex.exp_log (inv_ne_zero hne), inv_inv]
    have hu₀_in : u₀ ∈ Ioo z_r.re w_r.re ×ℂ Ioo z_r.im w_r.im := Complex.mem_reProdIm.mpr
      ⟨by rw [Complex.log_re, norm_inv, hz_re, hw_re]
          exact ⟨Real.log_lt_log hr₁0 hlt1, Real.log_lt_log (hr₁0.trans hlt1) hlt2⟩,
        by rw [Complex.log_im, hz_im, hw_im]; exact abs_lt.mp harg_lt⟩
    refine ⟨u₀, hrect_sub <| interior_subset
        (Complex.interior_rectangle hz_lt_re.le hz_lt_im.le ▸ hu₀_in), hu₀,
      Cycle.isIn_iff.mpr fun u hu ↦ ⟨(Cycle.isIn_iff.mp hrect_in_U) hu, fun hmem ↦
        (Set.disjoint_left.mp disjoint_interior_frontier
          (Complex.interior_rectangle hz_lt_re.le hz_lt_im.le ▸ hu₀_in))
          (htr_eq ▸ (Set.mem_singleton_iff.mp hmem ▸ hu))⟩, ?_⟩
    dsimp only [rect]; rw [_root_.Polygon.contourCycle_def, _root_.Polygon.contourCurve_def,
      Cycle.windingNumber_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def]
    exact TauCeti.Contour.windingNumber_rectBoundary_eq_one hu₀_in
  rw [hcell_rect]
  exact sum_eigenvalueResidueTerm_eq_cycleIntegral hBc (by positivity) hU_rect
    hrect_null_U (fun _ hu ↦ hu) hU_ker hrect_in_ker hrect_null_ker (fun _ hu ↦ hu.1)
    (fun _ hu ↦ hu.2) (fun u hu ↦ hfr_unit u (htr_eq ▸ hu)) hS_spec hrest_zero hS_win α t f

/-! ### 2. Contour telescoping criterion for `(S1)` -/

private noncomputable def hankelRayIntegrand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (α t : ℝ) (f : H) (ψ s : ℝ) : H :=
  Complex.exp (Complex.I * (ψ : ℂ)) •
    resolventKernel B α t f ((s : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))

private lemma integrableOn_ray_resolventKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {θ α t r₀ ε ψ : ℝ}
    (hB : IsSectorialCLM B θ) (hα : 0 < α) (hε0 : 0 < ε) (hθε : θ + ε < Real.pi / 2)
    (hθα : θ + ε < Real.pi / (2 * α)) (ht : 0 < t) (hr₀ : 0 < r₀) (hψ : |ψ| = θ + ε) (f : H) :
    IntegrableOn (hankelRayIntegrand B α t f ψ) (Set.Ioi r₀) := by
  let uψ : ℂ := Complex.exp (Complex.I * (ψ : ℂ))
  have hψ_pi2 : |ψ| < Real.pi / 2 := hψ.symm ▸ hθε
  have huψ_arg : uψ.arg = ψ := by
    rw [Complex.arg_exp, show (Complex.I * (ψ : ℂ)).im = ψ by simp,
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos, (abs_lt.mp hψ_pi2).1],
        by linarith [Real.pi_pos, (abs_lt.mp hψ_pi2).2]⟩]
  have huψ_norm : ‖uψ‖ = 1 := by dsimp only [uψ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hunit_s (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) : IsUnit (1 - ((s : ℂ) * uψ) • B) ∧
      ‖Ring.inverse (1 - ((s : ℂ) * uψ) • B)‖ ≤ (Real.sin ε)⁻¹ :=
    isUnit_one_sub_smul_and_norm_ringInverse_le hB hε0 hθε <| Or.inr <| by
      rw [Complex.arg_real_mul uψ hs, huψ_arg, hψ]
  have hslit_s (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) : (s : ℂ) * uψ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
      rw [show ((s : ℂ) * uψ).re = s * Real.cos ψ by
        dsimp only [uψ]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]]
      exact mul_pos hs (Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ_pi2))
  have hcont : ContinuousOn (fun s : ℝ ↦ uψ • resolventKernel B α t f ((s : ℂ) * uψ))
      (Set.Ioi 0) := fun s hs ↦ by
    have hinv_cont : ContinuousOn (fun A : H →L[ℂ] H ↦ Ring.inverse A) {A | IsUnit A} :=
      ((differentiable_id (𝕜 := ℂ) (E := H →L[ℂ] H)).differentiableOn.inverse
        fun _ h ↦ h).continuousOn
    have hres_s := hinv_cont.comp ((continuous_const.sub
      ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)).continuousOn)
      fun x hx ↦ (hunit_s x hx).1
    simpa [resolventKernel_def] using continuousWithinAt_const.fun_smul
      (((((analyticAt_cpow_const' (hslit_s s hs) (α : ℂ)).neg).mul
        analyticAt_const).cexp.continuousAt).comp_continuousWithinAt
        (f := fun x : ℝ ↦ (x : ℂ) * uψ)
        (Complex.continuous_ofReal.mul continuous_const).continuousWithinAt |>.fun_smul
        (B.continuous.continuousAt.comp_continuousWithinAt
          ((hres_s s hs).clm_apply continuousWithinAt_const)))
  have hc_pos : 0 < t * Real.cos (α * ψ) := mul_pos ht <| Real.cos_pos_of_mem_Ioo <| abs_lt.mp <|
    by rw [abs_mul, abs_of_pos hα, hψ]; have hlt := mul_lt_mul_of_pos_left hθα hα
       rwa [show α * (Real.pi / (2 * α)) = Real.pi / 2 by field_simp [hα.ne']] at hlt
  let C₀ : ℝ := ‖B‖ * (Real.sin ε)⁻¹ * ‖f‖
  have hmajor : IntegrableOn
      (fun s : ℝ ↦ C₀ * (s ^ (0 : ℝ) * Real.exp (-(t * Real.cos (α * ψ)) * s ^ α)))
      (Set.Ioi r₀) := MeasureTheory.IntegrableOn.mono_set
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 0) hα hc_pos).const_mul C₀)
    (Set.Ioi_subset_Ioi hr₀.le)
  refine hmajor.mono'
    ((hcont.mono (Set.Ioi_subset_Ioi hr₀.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hr₀.trans hs
  have hlam_norm : ‖(s : ℂ) * uψ‖ = s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, huψ_norm, mul_one]
  have hre_cpow : (((s : ℂ) * uψ) ^ (α : ℂ)).re = s ^ α * Real.cos (α * ψ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')
        (by dsimp [uψ]; exact Complex.exp_ne_zero _)), Complex.exp_re,
      show (Complex.log ((s : ℂ) * uψ) * (α : ℂ)).re = Real.log s * α by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, hlam_norm]
        ring,
      show (Complex.log ((s : ℂ) * uψ) * (α : ℂ)).im = ψ * α by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im,
          Complex.arg_real_mul uψ hs0, huψ_arg]; ring,
      mul_comm ψ α, Real.rpow_def_of_pos hs0, mul_comm (Real.log s) α]
  have hexp_norm : ‖Complex.exp (-(((s : ℂ) * uψ) ^ (α : ℂ)) * (t : ℂ))‖ =
      Real.exp (-(t * Real.cos (α * ψ)) * s ^ α) := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, hre_cpow]; ring
  have hres_norm : ‖B (Ring.inverse (1 - ((s : ℂ) * uψ) • B) f)‖ ≤ C₀ := by
    calc ‖B (Ring.inverse (1 - ((s : ℂ) * uψ) • B) f)‖
        ≤ ‖B‖ * ‖Ring.inverse (1 - ((s : ℂ) * uψ) • B) f‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (‖Ring.inverse (1 - ((s : ℂ) * uψ) • B)‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖B‖ * ((Real.sin ε)⁻¹ * ‖f‖) := by gcongr; exact (hunit_s s hs0).2
      _ = C₀ := by ring
  change ‖uψ • resolventKernel B α t f ((s : ℂ) * uψ)‖ ≤ _
  rw [resolventKernel_def, norm_smul, huψ_norm, one_mul, norm_smul, hexp_norm, Real.rpow_zero,
    one_mul, mul_comm C₀]; exact mul_le_mul_of_nonneg_left hres_norm (Real.exp_pos _).le

private lemma lidskiiContourIntegral_sub_eq_cell {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (α t a b φ : ℝ) (f : H) (hab : a ≤ b)
    (hneg : IntegrableOn (hankelRayIntegrand B α t f (-φ)) (Set.Ioi a))
    (hpos : IntegrableOn (hankelRayIntegrand B α t f φ) (Set.Ioi a)) :
    lidskiiContourIntegral B α t a φ f - lidskiiContourIntegral B α t b φ f =
      lidskiiCellIntegral B α t a b φ f := by
  have hsub_neg := intervalIntegral.integral_Ioi_sub_Ioi hneg hab
  have hsub_pos := intervalIntegral.integral_Ioi_sub_Ioi hpos hab
  dsimp only [hankelRayIntegrand] at hsub_neg hsub_pos
  rw [lidskiiContourIntegral_def, lidskiiContourIntegral_def, lidskiiCellIntegral_def, ← smul_sub]
  congr 1; simp only [hankelRayIntegral_def, ← hsub_neg, ← hsub_pos]; abel

private lemma norm_lidskiiCellIntegral_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (α t a b φ : ℝ) (f : H) (hab : a ≤ b) :
    ‖lidskiiCellIntegral B α t a b φ f‖ ≤ (2 * Real.pi)⁻¹ *
      ((∫ s in a..b, ‖hankelRayIntegrand B α t f (-φ) s‖) +
        ‖hankelArcIntegral (resolventKernel B α t f) a φ‖ +
        (∫ s in a..b, ‖hankelRayIntegrand B α t f φ s‖) +
        ‖hankelArcIntegral (resolventKernel B α t f) b φ‖) := by
  rw [lidskiiCellIntegral_def, norm_smul, norm_inv, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]
  have h1 : ‖-(∫ s in a..b, hankelRayIntegrand B α t f (-φ) s)‖ ≤
      ∫ s in a..b, ‖hankelRayIntegrand B α t f (-φ) s‖ :=
    (norm_neg _).trans_le (intervalIntegral.norm_integral_le_integral_norm hab)
  have h2 : ‖∫ s in a..b, hankelRayIntegrand B α t f φ s‖ ≤
      ∫ s in a..b, ‖hankelRayIntegrand B α t f φ s‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  dsimp only [hankelRayIntegrand] at h1 h2
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl))
    (by positivity)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 le_rfl)) h2)

/-- **Contour telescoping criterion for `(S1)`**: if `R : ℕ → ℝ` is a strictly increasing
sequence of eigenvalue-free radii with `‖B‖⁻¹ ≤ R 0` bracketing `ev` according to `N`
(`‖ev q‖⁻¹ < R ν ↔ q < N (ν + 1)`), and the circular arc norms along `|λ| = R ν` are summable,
then `SatisfiesS1 B θ α ev N` holds. -/
theorem satisfiesS1_of_ring_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L[ℂ] H} {θ α : ℝ} {ev : ℕ → ℂ} {N : ℕ → ℕ} {R : ℕ → ℝ}
    (hBc : IsCompactOperator B) (hB : IsSectorialCLM B θ) (hα : 0 < α)
    (hEv : IsEigenvalueEnum B ev) (hN0 : N 0 = 0) (hN_mono : StrictMono N)
    (hR_mono : StrictMono R) (hR0 : ‖B‖⁻¹ ≤ R 0) (hR_avoid : ∀ ν q : ℕ, ‖ev q‖⁻¹ ≠ R ν)
    (hR_mem : ∀ ν q : ℕ, ‖ev q‖⁻¹ < R ν ↔ q < N (ν + 1))
    (harc_sum : ∀ (ε t : ℝ), 0 < ε → θ + ε < Real.pi / 2 → θ + ε < Real.pi / (2 * α) →
      0 < t → ∀ f : H,
        Summable (fun ν ↦ ‖hankelArcIntegral (resolventKernel B α t f) (R ν) (θ + ε)‖)) :
    SatisfiesS1 B θ α ev N := by
  classical
  obtain ⟨hEv_inj, hEv_range, _⟩ := isEigenvalueEnum_iff.mp hEv; rw [satisfiesS1_iff]
  refine ⟨hN0, hN_mono, fun r₀ ε t hr₀ hr₀B hε0 hθε hθα ht f ↦ ?_⟩
  let φ : ℝ := θ + ε
  have hφ_pos : 0 < φ := add_pos_of_nonneg_of_pos (isSectorialCLM_iff.mp hB).1 hε0
  have hev0 : ev 0 ∈ spectrum ℂ B \ {0} := hEv_range ▸ Set.mem_range_self 0
  have hB_pos : 0 < ‖B‖ := (norm_pos_iff.mpr hev0.2).trans_le (norm_le_of_mem_spectrum hev0.1)
  have hr₀_lt_B : r₀ < ‖B‖⁻¹ := by rw [← one_div, lt_div_iff₀ hB_pos]; linarith
  have hspec_ge : ∀ μ ∈ spectrum ℂ B, μ ≠ 0 → ‖B‖⁻¹ ≤ ‖μ‖⁻¹ := fun μ hμ hμ0 ↦
    inv_anti₀ (norm_pos_iff.mpr hμ0) (norm_le_of_mem_spectrum hμ)
  have hev_ex : ∀ {μ : ℂ}, μ ∈ spectrum ℂ B → μ ≠ 0 → ∃ q : ℕ, ev q = μ := fun hμ hμ0 ↦
    (hEv_range.symm ▸ ⟨hμ, hμ0⟩ : _ ∈ Set.range ev)
  let r_seq : ℕ → ℝ := fun ν ↦ match ν with | 0 => r₀ | ν + 1 => R ν
  have hr_pos : ∀ ν : ℕ, 0 < r_seq ν
    | 0 => hr₀
    | ν + 1 => hr₀.trans ((hr₀_lt_B.trans_le hR0).trans_le (hR_mono.monotone (Nat.zero_le ν)))
  have hr_lt : ∀ ν : ℕ, r_seq ν < r_seq (ν + 1)
    | 0 => hr₀_lt_B.trans_le hR0 | ν + 1 => hR_mono (Nat.lt_succ_self ν)
  have hr_av : ∀ ν : ℕ, ∀ μ ∈ spectrum ℂ B, μ ≠ 0 → ‖μ‖⁻¹ ≠ r_seq ν
    | 0, μ, hμ, hμ0 => (hr₀_lt_B.trans_le (hspec_ge μ hμ hμ0)).ne'
    | ν + 1, μ, hμ, hμ0 => by obtain ⟨q, rfl⟩ := hev_ex hμ hμ0; exact hR_avoid ν q
  have hr_mem : ∀ ν q : ℕ, ‖ev q‖⁻¹ < r_seq ν ↔ q < N ν
    | 0, q => by
      have hq : ev q ∈ spectrum ℂ B \ {0} := hEv_range ▸ Set.mem_range_self q
      simp [r_seq, hN0, not_lt.mpr (hr₀_lt_B.trans_le (hspec_ge _ hq.1 hq.2)).le]
    | ν + 1, q => hR_mem ν q
  have hray_int (ψ : ℝ) (hψ : |ψ| = φ) (a : ℝ) (ha : 0 < a) :
      IntegrableOn (hankelRayIntegrand B α t f ψ) (Set.Ioi a) :=
    integrableOn_ray_resolventKernel hB hα hε0 hθε hθα ht ha hψ f
  have hcell_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      lidskiiContourIntegral B α t a φ f - lidskiiContourIntegral B α t b φ f =
        lidskiiCellIntegral B α t a b φ f :=
    lidskiiContourIntegral_sub_eq_cell B α t a b φ f hab
      (hray_int (-φ) (by rw [abs_neg, abs_of_pos hφ_pos]) a ha)
      (hray_int φ (abs_of_pos hφ_pos) a ha)
  have hblock (ν : ℕ) : abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f =
      lidskiiContourIntegral B α t (r_seq ν) φ f -
        lidskiiContourIntegral B α t (r_seq (ν + 1)) φ f := by
    rw [hcell_sub (hr_pos ν) (hr_lt ν).le, abelLidskiiBlock_def]
    let Sν := (Finset.Ico (N ν) (N (ν + 1))).image ev
    have hSν (μ : ℂ) : μ ∈ Sν ↔
        μ ∈ spectrum ℂ B ∧ μ ≠ 0 ∧ r_seq ν < ‖μ‖⁻¹ ∧ ‖μ‖⁻¹ < r_seq (ν + 1) := by
      constructor
      · rintro hμ; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hμ
        have hq_mem : ev q ∈ spectrum ℂ B \ {0} := hEv_range ▸ Set.mem_range_self q
        exact ⟨hq_mem.1, hq_mem.2, lt_of_le_of_ne (not_lt.mp fun hlt ↦
          absurd ((hr_mem ν q).mp hlt) (not_lt.mpr (Finset.mem_Ico.mp hq).1))
            (hr_av ν _ hq_mem.1 hq_mem.2).symm, (hr_mem (ν + 1) q).mpr (Finset.mem_Ico.mp hq).2⟩
      · rintro ⟨hspec, hne, hgt, hlt⟩; obtain ⟨q, rfl⟩ := hev_ex hspec hne
        exact Finset.mem_image.mpr ⟨q, Finset.mem_Ico.mpr
          ⟨not_lt.mp fun hltq ↦ absurd ((hr_mem ν q).mpr hltq) (not_lt.mpr hgt.le),
            (hr_mem (ν + 1) q).mp hlt⟩, rfl⟩
    rw [lidskiiCellIntegral_eq_sum_eigenvalueResidueTerm hB hBc hε0 hθε (hr_pos ν) (hr_lt ν)
      (hr_av ν) (hr_av (ν + 1)) f Sν hSν, Finset.sum_image (fun x _ y _ h ↦ hEv_inj h)]
  have hsum_norm_ray (ψ : ℝ) (hψ : |ψ| = φ) :
      Summable (fun ν : ℕ ↦ ∫ s in R ν..R (ν + 1), ‖hankelRayIntegrand B α t f ψ s‖) := by
    have hg_int : IntegrableOn (fun s ↦ ‖hankelRayIntegrand B α t f ψ s‖) (Set.Ioi (R 0)) :=
      (hray_int ψ hψ (R 0) (hr_pos 1)).norm
    refine summable_of_sum_le (fun ν ↦ intervalIntegral.integral_nonneg
      (hR_mono (Nat.lt_succ_self ν)).le fun _ _ ↦ norm_nonneg _)
      (c := ∫ s in Set.Ioi (R 0), ‖hankelRayIntegrand B α t f ψ s‖) fun K ↦ ?_
    have hint_k (ν : ℕ) : IntervalIntegrable (fun s ↦ ‖hankelRayIntegrand B α t f ψ s‖)
        volume (R ν) (R (ν + 1)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (hR_mono (Nat.lt_succ_self ν)).le).mpr <| hg_int.mono_set fun x hx ↦
        Set.mem_Ioi.mpr ((hR_mono.monotone (Nat.zero_le ν)).trans_lt hx.1)
    let M := K.sup id + 1
    calc ∑ k ∈ K, ∫ s in R k..R (k + 1), ‖hankelRayIntegrand B α t f ψ s‖
        ≤ ∑ k ∈ Finset.range M, ∫ s in R k..R (k + 1), ‖hankelRayIntegrand B α t f ψ s‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
            fun _ _ _ ↦ intervalIntegral.integral_nonneg
              (hR_mono (Nat.lt_succ_self _)).le fun _ _ ↦ norm_nonneg _
      _ = ∫ s in Set.Ioc (R 0) (R M), ‖hankelRayIntegrand B α t f ψ s‖ := by
          rw [intervalIntegral.sum_integral_adjacent_intervals fun ν _ ↦ hint_k ν,
            intervalIntegral.integral_of_le (hR_mono.monotone (Nat.zero_le M))]
      _ ≤ ∫ s in Set.Ioi (R 0), ‖hankelRayIntegrand B α t f ψ s‖ := setIntegral_mono_set hg_int
          (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.1)
  have hsum : Summable (fun ν ↦ ‖abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f‖) :=
    (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
      rw [hblock (ν + 1), hcell_sub (hr_pos (ν + 1)) (hr_lt (ν + 1)).le]
      exact norm_lidskiiCellIntegral_le B α t (R ν) (R (ν + 1)) φ f (hr_lt (ν + 1)).le) <|
      Summable.mul_left (2 * Real.pi)⁻¹ ((((hsum_norm_ray (-φ) (by rw [abs_neg,
        abs_of_pos hφ_pos])).add (harc_sum ε t hε0 hθε hθα ht f)).add
        (hsum_norm_ray φ (abs_of_pos hφ_pos))).add
        ((summable_nat_add_iff 1).mpr (harc_sum ε t hε0 hθε hθα ht f)))
  refine ⟨?_, hsum⟩; rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  have hR_tend : Tendsto R atTop atTop := by
    have hev_tend := tendsto_norm_zero_of_inj_mem_spectrum hBc hEv_inj fun q ↦
      hEv_range ▸ Set.mem_range_self q
    exact tendsto_atTop_mono (fun ν ↦ ((hR_mem ν ν).mpr
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self ν) (hN_mono.id_le (ν + 1)))).le) <|
      tendsto_atTop_atTop.mpr fun M ↦ by
        by_cases hM : M ≤ 0
        · exact ⟨0, fun q _ ↦ hM.trans (inv_nonneg.mpr (norm_nonneg _))⟩
        · obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hev_tend M⁻¹ (inv_pos.mpr (lt_of_not_ge hM))
          refine ⟨Q, fun q hq ↦ (le_inv_comm₀ (lt_of_not_ge hM)
            (norm_pos_iff.mpr (hEv_range ▸ Set.mem_range_self q).2)).mpr ?_⟩
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hQ q hq).le
  have htail_zero : Tendsto (fun M : ℕ ↦ lidskiiContourIntegral B α t (R M) φ f) atTop (𝓝 0) := by
    have hsum_t := Tendsto.const_smul (((MeasureTheory.tendsto_integral_Ioi_zero
      (f := hankelRayIntegrand B α t f (-φ)) (μ := volume) hR_tend).neg.add
      (tendsto_zero_iff_norm_tendsto_zero.mpr
        (harc_sum ε t hε0 hθε hθα ht f).tendsto_atTop_zero)).add
      (MeasureTheory.tendsto_integral_Ioi_zero (f := hankelRayIntegrand B α t f φ)
        (μ := volume) hR_tend)) (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    simp only [neg_zero, add_zero, smul_zero] at hsum_t
    simpa only [lidskiiContourIntegral_def, hankelRayIntegral_def, hankelRayIntegrand]
      using hsum_t
  have hlim : Tendsto (fun M : ℕ ↦ ∑ ν ∈ Finset.range (M + 1),
      abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f) atTop
      (𝓝 (lidskiiContourIntegral B α t r₀ φ f)) := by
    simp_rw [hblock, Finset.sum_range_sub' (fun ν ↦ lidskiiContourIntegral B α t (r_seq ν) φ f)]
    simpa using Tendsto.const_sub (lidskiiContourIntegral B α t r₀ φ f) htail_zero
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

end

end Papers.arxiv_2303_11627
