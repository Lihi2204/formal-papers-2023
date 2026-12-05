module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v1), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.SumrateCaseStudy
public import Papers.arxiv_2304_11464.WeakConcavityConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# `(2SSRM)` `U(1)` Phase Singularity and Appendix B Case-2 Refutation

Formal refutation of Appendix B Case 2 SSOSC on the Section IV MISO downlink sumrate utility
`(2SSRM)` (`zosga_arxiv_revision_1.tex:791, 918–953`):

1. `sumrate_phase_singularity`: `U(1)` phase rotation `W ↦ e^{i t} • W` preserves
   `sumrateUtility` and `‖W‖²`, forcing `Complex.I • WStar` into the tangent hyperplane
   `⟪WStar, Complex.I • WStar⟫_ℝ = 0` and the kernel of `∇²_W L(WStar, lam)`.
2. `case2_sumrate_ssosc_refuted`: for ALL `0 < M`, `0 < K`, `0 < P`, `0 ≤ α`, `0 < σ_sq`, ANY
   channel `H`, `θ`, `w₀`, ANY maximizer `WStar` on `powerBall M K P`, and ANY multiplier `lam`,
   BOTH `SecondStageSSOSC` and `SecondStageSSOSCLiteral` fail unconditionally.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Case 2 `(2SSRM)` Refutation: `U(1)` Phase Singularity Kills SSOSC Everywhere -/

section Case2SumrateRefutation

private lemma sumrateUtility_exp_I_smul {M K : ℕ} (α σ_sq : Fin K → ℝ) (t : ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) :
    sumrateUtility α σ_sq (Complex.exp ((t : ℂ) * Complex.I) • W) Hvec =
      sumrateUtility α σ_sq W Hvec := by
  let c : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hcnorm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hsig : ∀ k j : Fin K,
      ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice (c • W) j m‖ ^ 2 =
        ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m‖ ^ 2 := fun k j ↦ by
    have hsum : ∑ m : Fin M, star (userSlice Hvec k m) * userSlice (c • W) j m =
        c * ∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [userSlice_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsum, norm_mul, hcnorm, one_mul]
  rw [sumrateUtility_apply, sumrateUtility_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsig' : ∀ k j : Fin K,
      ‖∑ m : Fin M, star (userSlice Hvec k m) *
          userSlice (Complex.exp ((t : ℂ) * Complex.I) • W) j m‖ ^ 2 =
        ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m‖ ^ 2 := hsig
  simp only [sumrateSINR_apply, hsig']

private lemma inner_real_complex_eucl_smul {N : ℕ} (c : ℂ) (hc : ‖c‖ = 1)
    (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪c • x, c • y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcsq : c.re * c.re + c.im * c.im = 1 := by
    have h1 := Complex.normSq_eq_norm_sq c
    rw [hc, one_pow, Complex.normSq_apply] at h1
    exact h1
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination (y i).re * (x i).re * hcsq + (y i).im * (x i).im * hcsq

private lemma inner_real_complex_eucl_self_I {N : ℕ} (W : EuclideanSpace ℂ (Fin N)) :
    ⟪W, Complex.I • W⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

/-- **`U(1)` Phase Singularity for `(2SSRM)`**: for any `M, K`, `0 < σ_sq`, any
channel `H`, any `WStar` satisfying `fderiv ℝ L WStar = 0` for
`L W = ssrmLagrangian (sumrateUtility α σ_sq) ...`, rotating `WStar ↦ e^{i t} • WStar` leaves
`L` invariant and forces
`fderiv ℝ (gradient L) WStar (Complex.I • WStar) = 0`, where `⟪WStar, Complex.I • WStar⟫_ℝ = 0`.
Whenever `WStar ≠ 0` (e.g. `‖WStar‖^2 = P > 0`), both `SecondStageSSOSC` and
`SecondStageSSOSCLiteral` fail unconditionally. -/
theorem sumrate_phase_singularity {S M K : ℕ} {Ω : Type*}
    {α σ_sq : Fin K → ℝ} (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K)))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    {WStar : EuclideanSpace ℂ (Fin (M * K))} {lam : ℝ}
    (hstat : fderiv ℝ (fun W ↦
      ssrmLagrangian (sumrateUtility (M := M) α σ_sq) H P θ w₀ W lam) WStar = 0) :
    let L := fun W ↦ ssrmLagrangian (sumrateUtility (M := M) α σ_sq) H P θ w₀ W lam
    ⟪WStar, Complex.I • WStar⟫_ℝ = 0 ∧
      fderiv ℝ (fun W' ↦ gradient L W') WStar (Complex.I • WStar) = 0 ∧
      (WStar ≠ 0 →
        ¬ (fderiv ℝ (fun W' ↦ gradient L W') WStar).IsInvertible ∧
        ¬ SecondStageSSOSC (sumrateUtility (M := M) α σ_sq) H P θ w₀ WStar lam ∧
        ¬ SecondStageSSOSCLiteral (sumrateUtility (M := M) α σ_sq) H P θ w₀ WStar lam) := by
  intro L
  have horth : ⟪WStar, Complex.I • WStar⟫_ℝ = 0 := inner_real_complex_eucl_self_I WStar
  have hL_cd : ContDiff ℝ 2 L := by
    have h1 : ContDiff ℝ 2 (fun W ↦ sumrateUtility (M := M) α σ_sq W (H θ w₀)) :=
      ((contDiff_sumrateUtility α hσ).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have h2 : ContDiff ℝ 2 (fun W : EuclideanSpace ℂ (Fin (M * K)) ↦ lam * (‖W‖ ^ 2 - P)) :=
      contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
    have hfn : L = fun W ↦ sumrateUtility (M := M) α σ_sq W (H θ w₀) - lam * (‖W‖ ^ 2 - P) := by
      ext W; exact ssrmLagrangian_apply _ _ _ _ _ _ _
    rw [hfn]; exact h1.sub h2
  have hL_inv : ∀ (t : ℝ) (W : EuclideanSpace ℂ (Fin (M * K))),
      L (Complex.exp ((t : ℂ) * Complex.I) • W) = L W := fun t W ↦ by
    have hcnorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    simp only [L, ssrmLagrangian_apply, sumrateUtility_exp_I_smul, norm_smul, hcnorm, one_mul]
  have hgrad_equiv : ∀ (t : ℝ) (W : EuclideanSpace ℂ (Fin (M * K))),
      gradient L (Complex.exp ((t : ℂ) * Complex.I) • W) =
        Complex.exp ((t : ℂ) * Complex.I) • gradient L W := by
    intro t W
    let c : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    let R : EuclideanSpace ℂ (Fin (M * K)) →L[ℝ] EuclideanSpace ℂ (Fin (M * K)) :=
      (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (M * K)))).restrictScalars ℝ
    have hR_apply : ∀ u, R u = c • u := fun _ ↦ rfl
    have hcomp_deriv : HasFDerivAt (fun u ↦ L (R u))
        ((fderiv ℝ L (R W)).comp R) W :=
      (hL_cd.differentiable (by norm_num) (R W)).hasFDerivAt.comp W R.hasFDerivAt
    have hcomp_eq : (fun u ↦ L (R u)) = L := funext fun u ↦ hL_inv t u
    have hfderiv_eq : (fderiv ℝ L (R W)).comp R = fderiv ℝ L W := by
      rw [← hcomp_deriv.fderiv, hcomp_eq]
    have hdiff_RW : DifferentiableAt ℝ L (R W) := hL_cd.differentiable (by norm_num) (R W)
    have hdiff_W : DifferentiableAt ℝ L W := hL_cd.differentiable (by norm_num) W
    have hfd_RW : fderiv ℝ L (R W) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin (M * K))) (gradient L (R W)) :=
      (hasGradientAt_iff_hasFDerivAt.1 hdiff_RW.hasGradientAt).fderiv
    have hfd_W : fderiv ℝ L W =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin (M * K))) (gradient L W) :=
      (hasGradientAt_iff_hasFDerivAt.1 hdiff_W.hasGradientAt).fderiv
    refine ext_inner_right ℝ fun y ↦ ?_
    let cInv : ℂ := star c
    have hcc : c * cInv = 1 := by
      have hsq : Complex.normSq c = 1 := by
        rw [Complex.normSq_eq_norm_sq, hc, one_pow]
      have hmc : c * starRingEnd ℂ c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
      change c * star c = 1
      rw [show star c = starRingEnd ℂ c from rfl, hmc, hsq, Complex.ofReal_one]
    have hy : R (cInv • y) = y := by
      rw [hR_apply, smul_smul, hcc, one_smul]
    calc ⟪gradient L (R W), y⟫_ℝ
        = ⟪gradient L (R W), R (cInv • y)⟫_ℝ := by rw [hy]
      _ = InnerProductSpace.toDual ℝ _ (gradient L (R W)) (R (cInv • y)) :=
          InnerProductSpace.toDual_apply_apply.symm
      _ = fderiv ℝ L (R W) (R (cInv • y)) := by rw [hfd_RW]
      _ = ((fderiv ℝ L (R W)).comp R) (cInv • y) := rfl
      _ = fderiv ℝ L W (cInv • y) := by rw [hfderiv_eq]
      _ = InnerProductSpace.toDual ℝ _ (gradient L W) (cInv • y) := by rw [hfd_W]
      _ = ⟪gradient L W, cInv • y⟫_ℝ := InnerProductSpace.toDual_apply_apply
      _ = ⟪R (gradient L W), R (cInv • y)⟫_ℝ :=
          (inner_real_complex_eucl_smul c hc (gradient L W) (cInv • y)).symm
      _ = ⟪c • gradient L W, y⟫_ℝ := by rw [hy]; rfl
  have hgrad_WStar : gradient L WStar = 0 := by
    rw [gradient, hstat, map_zero]
  have hgrad_zero_orbit : ∀ t : ℝ, gradient L (Complex.exp ((t : ℂ) * Complex.I) • WStar) = 0 :=
    fun t ↦ by rw [hgrad_equiv t WStar, hgrad_WStar, smul_zero]
  have hcurve_deriv : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) • WStar)
      (Complex.I • WStar) (0 : ℝ) := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) Complex.I (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I (0 : ℝ) := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I)
      simpa using h1.cexp
    simpa using hexp.smul_const WStar
  have hgrad_cd1 : ContDiff ℝ 1 (gradient L) := by
    rw [show gradient L = fun W ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ L W) by
      ext W; rfl]
    exact (InnerProductSpace.toDual ℝ _).symm.contDiff.comp
      ((hL_cd.fderiv_right (m := 1) (by norm_num)))
  have hgrad_diff : DifferentiableAt ℝ (gradient L) WStar :=
    hgrad_cd1.differentiable one_ne_zero WStar
  have hcomp_curve : HasDerivAt (fun t : ℝ ↦ gradient L (Complex.exp ((t : ℂ) * Complex.I) • WStar))
      (fderiv ℝ (gradient L) WStar (Complex.I • WStar)) (0 : ℝ) := by
    simpa only [Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hgrad_diff.hasFDerivAt hcurve_deriv (by simp)
  have hzero_curve : HasDerivAt (fun t : ℝ ↦ gradient L (Complex.exp ((t : ℂ) * Complex.I) • WStar))
      0 (0 : ℝ) := by
    simpa [hgrad_zero_orbit] using
      hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℂ (Fin (M * K)))
  have hker : fderiv ℝ (fun W' ↦ gradient L W') WStar (Complex.I • WStar) = 0 :=
    hcomp_curve.unique hzero_curve
  refine ⟨horth, hker, fun hWne ↦ ?_⟩
  have hIv_ne : Complex.I • WStar ≠ 0 := by
    intro h0; exact hWne ((smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero)
  refine ⟨?_, ?_, ?_⟩
  · intro hinv
    obtain ⟨e, he⟩ := hinv
    have he0 : e (Complex.I • WStar) = 0 := by
      change (e : EuclideanSpace ℂ (Fin (M * K)) →L[ℝ] EuclideanSpace ℂ (Fin (M * K)))
        (Complex.I • WStar) = 0
      rw [he]; exact hker
    exact hIv_ne (e.injective (he0.trans (map_zero e).symm))
  · intro hs
    rw [secondStageSSOSC_iff] at hs
    rcases hs with ⟨_, hW_le, _, _, hlam_lt, _, _, hinterior, htang⟩
    rcases lt_or_eq_of_le hW_le with hlt | heq
    · have hlam0 : lam = 0 := hlam_lt hlt
      have hinv := hinterior hlt
      let E_W := EuclideanSpace ℂ (Fin (M * K))
      let J : E_W × EuclideanSpace ℝ (Fin S) → ℝ :=
        fun p ↦ -sumrateUtility (M := M) α σ_sq p.1 (H p.2 w₀)
      let D : E_W → (E_W →L[ℝ] ℝ) := fun m' ↦ Optimization.paramPartialFDerivM J m' θ
      have hD_inv : ∀ (t : ℝ) (m' v : E_W),
          D (Complex.exp ((t : ℂ) * Complex.I) • m')
            (Complex.exp ((t : ℂ) * Complex.I) • v) = D m' v := by
        intro t m' v
        let c : ℂ := Complex.exp ((t : ℂ) * Complex.I)
        have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I t
        have hcc : c * star c = 1 := by
          have hsq : Complex.normSq c = 1 := by
            rw [Complex.normSq_eq_norm_sq, hc, one_pow]
          have hmc : c * starRingEnd ℂ c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
          change c * starRingEnd ℂ c = 1
          rw [hmc, hsq, Complex.ofReal_one]
        let R : E_W →L[ℝ] E_W := (c • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
        let Rinv : E_W →L[ℝ] E_W := (star c • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
        let eW : E_W ≃L[ℝ] E_W :=
          { toLinearEquiv :=
              { toFun := R
                map_add' := R.map_add
                map_smul' := R.map_smul
                invFun := Rinv
                left_inv := fun x ↦ by
                  change star c • (c • x) = x
                  rw [smul_smul, mul_comm (star c) c, hcc, one_smul]
                right_inv := fun x ↦ by
                  change c • (star c • x) = x
                  rw [smul_smul, hcc, one_smul] }
            continuous_toFun := R.continuous
            continuous_invFun := Rinv.continuous }
        let S_map : (E_W × EuclideanSpace ℝ (Fin S)) ≃L[ℝ] (E_W × EuclideanSpace ℝ (Fin S)) :=
          eW.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin S)))
        have hJ_inv : ∀ p, J (S_map p) = J p := fun p ↦ by
          have hS1 : (S_map p).1 = Complex.exp ((t : ℂ) * Complex.I) • p.1 := rfl
          have hS2 : (S_map p).2 = p.2 := rfl
          dsimp only [J]
          rw [hS1, hS2, sumrateUtility_exp_I_smul]
        have hS_pt : S_map (m', θ) = (Complex.exp ((t : ℂ) * Complex.I) • m', θ) := rfl
        by_cases hdiff : DifferentiableAt ℝ J (m', θ)
        · have hdiff_S : DifferentiableAt ℝ J (S_map (m', θ)) := by
            have hinv_eq : J = fun q ↦ J (S_map.symm q) := by
              ext q; rw [← hJ_inv (S_map.symm q), S_map.apply_symm_apply]
            have hdiff' : DifferentiableAt ℝ J (S_map.symm (S_map (m', θ))) := by
              rwa [S_map.symm_apply_apply]
            have hcomp : DifferentiableAt ℝ (fun q ↦ J (S_map.symm q)) (S_map (m', θ)) :=
              hdiff'.comp (S_map (m', θ)) S_map.symm.differentiableAt
            exact hinv_eq ▸ hcomp
          have hchain : HasFDerivAt (fun p ↦ J (S_map p))
              ((fderiv ℝ J (S_map (m', θ))).comp S_map.toContinuousLinearMap) (m', θ) :=
            hdiff_S.hasFDerivAt.comp (m', θ) S_map.hasFDerivAt
          have hf_eq : (fun p ↦ J (S_map p)) = J := funext hJ_inv
          rw [hf_eq] at hchain
          have hfd_eq := DFunLike.congr_fun hchain.fderiv (v, 0)
          simpa [D, Optimization.paramPartialFDerivM_apply, S_map, eW, R] using hfd_eq.symm
        · have hnot_S : ¬ DifferentiableAt ℝ J (Complex.exp ((t : ℂ) * Complex.I) • m', θ) := by
            rw [← hS_pt]
            intro hS
            exact hdiff (((funext hJ_inv : (fun p ↦ J (S_map p)) = J) ▸
              (hS.comp (m', θ) S_map.differentiableAt)))
          simp only [D, Optimization.paramPartialFDerivM_apply,
            fderiv_zero_of_not_differentiableAt hdiff,
            fderiv_zero_of_not_differentiableAt hnot_S, zero_apply]
      have hDW_zero : D WStar = 0 := by
        by_cases hdiff : DifferentiableAt ℝ J (WStar, θ)
        · have hpar := Optimization.paramPartialFDerivM_eq_fderiv hdiff
          have hL_fn : L = fun W ↦ -J (W, θ) := by
            ext W; simp [L, ssrmLagrangian_apply, hlam0, J]
          have hL_diff : DifferentiableAt ℝ L WStar := hL_cd.differentiable (by norm_num) WStar
          have hfd_J : fderiv ℝ (fun m' ↦ J (m', θ)) WStar = -fderiv ℝ L WStar := by
            rw [show (fun m' ↦ J (m', θ)) = fun m' ↦ -L m' by ext m'; rw [hL_fn]; ring]
            exact hL_diff.hasFDerivAt.neg.fderiv
          change Optimization.paramPartialFDerivM J WStar θ = 0
          rw [hpar, hfd_J, hstat, neg_zero]
        · simp [D, Optimization.paramPartialFDerivM_def, fderiv_zero_of_not_differentiableAt hdiff]
      have hD_orbit_zero : ∀ t : ℝ, D (Complex.exp ((t : ℂ) * Complex.I) • WStar) = 0 := by
        intro t
        let c : ℂ := Complex.exp ((t : ℂ) * Complex.I)
        have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I t
        have hcc : c * star c = 1 := by
          have hsq : Complex.normSq c = 1 := by
            rw [Complex.normSq_eq_norm_sq, hc, one_pow]
          have hmc : c * starRingEnd ℂ c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
          change c * starRingEnd ℂ c = 1
          rw [hmc, hsq, Complex.ofReal_one]
        ext y
        have hy : y = c • (star c • y) := by rw [smul_smul, hcc, one_smul]
        conv_lhs => rw [hy, hD_inv t WStar (star c • y)]
        rw [hDW_zero]; simp
      by_cases hD_diff : DifferentiableAt ℝ D WStar
      · have hcomp_D : HasDerivAt (fun t : ℝ ↦ D (Complex.exp ((t : ℂ) * Complex.I) • WStar))
            (fderiv ℝ D WStar (Complex.I • WStar)) (0 : ℝ) := by
          simpa only [Function.comp_def] using
            HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD_diff.hasFDerivAt hcurve_deriv (by simp)
        have hconst_D : HasDerivAt (fun t : ℝ ↦ D (Complex.exp ((t : ℂ) * Complex.I) • WStar))
            0 (0 : ℝ) := by
          simpa [hD_orbit_zero] using hasDerivAt_const (0 : ℝ) (0 : E_W →L[ℝ] ℝ)
        have hkerD : Optimization.paramHessianM J WStar θ (Complex.I • WStar) = 0 := by
          rw [Optimization.paramHessianM_def]
          change fderiv ℝ D WStar (Complex.I • WStar) = 0
          exact hcomp_D.unique hconst_D
        obtain ⟨e, he⟩ := hinv
        have he0 : e (Complex.I • WStar) = 0 := by
          change (e : E_W →L[ℝ] (E_W →L[ℝ] ℝ)) (Complex.I • WStar) = 0
          rw [he]; exact hkerD
        exact hIv_ne (e.injective (he0.trans (map_zero e).symm))
      · have hzeroD : Optimization.paramHessianM J WStar θ = 0 := by
          rw [Optimization.paramHessianM_def]
          change fderiv ℝ D WStar = 0
          exact fderiv_zero_of_not_differentiableAt hD_diff
        obtain ⟨e, he⟩ := hinv
        have he0 : e (Complex.I • WStar) = 0 := by
          change (e : E_W →L[ℝ] (E_W →L[ℝ] ℝ)) (Complex.I • WStar) = 0
          rw [he, hzeroD]; rfl
        exact hIv_ne (e.injective (he0.trans (map_zero e).symm))
    · have hneg := htang heq (Complex.I • WStar) hIv_ne horth
      rw [hker, inner_zero_left] at hneg
      exact lt_irrefl 0 hneg
  · intro hlit
    rw [secondStageSSOSCLiteral_iff] at hlit
    obtain ⟨e, he⟩ := hlit.2.2.2.2.2.2.2
    have he0 : e (Complex.I • WStar) = 0 := by
      change (e : EuclideanSpace ℂ (Fin (M * K)) →L[ℝ] EuclideanSpace ℂ (Fin (M * K)))
        (Complex.I • WStar) = 0
      rw [he]; exact hker
    exact hIv_ne (e.injective (he0.trans (map_zero e).symm))

/-- **Refutation of Appendix B Case 2 SSOSC on `(2SSRM)` (`L791, 918–953`)**:
for ALL positive dimensions `0 < M`, `0 < K`, ALL power budgets `0 < P`, ALL nonnegative weights
`0 ≤ α`, ALL positive noise variances `0 < σ_sq`, ANY channel map `H`, parameter `θ`, realization
`w₀`, ANY maximizer `WStar ∈ secondStageArgmax (sumrateUtility α σ_sq) (powerBall M K P) H θ w₀`,
and ANY multiplier `lam : ℝ`, BOTH `SecondStageSSOSC` and `SecondStageSSOSCLiteral` fail
unconditionally. Hence source Case 2 Theorem 3 (`L918–953`) is vacuous/refuted on `(2SSRM)`. -/
theorem case2_sumrate_ssosc_refuted {S M K : ℕ} {Ω : Type*}
    (hM : 0 < M) (hK : 0 < K) {P : ℝ} (hP : 0 < P)
    {α σ_sq : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K)))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    {WStar : EuclideanSpace ℂ (Fin (M * K))}
    (hWStar : WStar ∈ secondStageArgmax (sumrateUtility (M := M) α σ_sq)
      (powerBall M K P) H θ w₀)
    (lam : ℝ) :
    ¬ SecondStageSSOSC (sumrateUtility (M := M) α σ_sq) H P θ w₀ WStar lam ∧
      ¬ SecondStageSSOSCLiteral (sumrateUtility (M := M) α σ_sq) H P θ w₀ WStar lam := by
  let E_W := EuclideanSpace ℂ (Fin (M * K))
  let F := sumrateUtility (M := M) α σ_sq
  let L := fun W ↦ ssrmLagrangian F H P θ w₀ W lam
  by_cases hnd : ∃ k₀ : Fin K, 0 < α k₀ ∧ userSlice (H θ w₀) k₀ ≠ 0
  · rcases mem_secondStageArgmax_iff.1 hWStar with ⟨hmem, hmax⟩
    have hnorm : ‖WStar‖ ^ 2 = P :=
      norm_sq_eq_of_isMaxOn_sumrateUtility hP hα hσ hnd hmem hmax
    have hWne : WStar ≠ 0 := by
      intro h0; have : (0 : ℝ) = P := by simpa [h0] using hnorm
      linarith
    refine ⟨?_, ?_⟩
    · intro hs
      have hstat : fderiv ℝ L WStar = 0 := (secondStageSSOSC_iff.1 hs).2.2.2.2.2.1
      exact ((sumrate_phase_singularity hσ H P θ w₀ hstat).2.2 hWne).2.1 hs
    · intro hlit
      have hstat : fderiv ℝ L WStar = 0 := (secondStageSSOSCLiteral_iff.1 hlit).2.2.2.2.2.1
      exact ((sumrate_phase_singularity hσ H P θ w₀ hstat).2.2 hWne).2.2 hlit
  · have hF_zero : ∀ W : E_W, F W (H θ w₀) = 0 := by
      intro W
      rw [show F W (H θ w₀) = sumrateUtility (M := M) α σ_sq W (H θ w₀) from rfl,
        sumrateUtility_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : α k = 0
      · simp [hk]
      · have hkpos : 0 < α k := lt_of_le_of_ne (hα k) (Ne.symm hk)
        have hH0 : userSlice (H θ w₀) k = 0 := by
          by_contra hne
          exact hnd ⟨k, hkpos, hne⟩
        have hsum0 : ∑ m : Fin M, star (userSlice (H θ w₀) k m) * userSlice W k m = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hm : (H θ w₀) (finProdFinEquiv (m, k)) = 0 := by
            rw [← userSlice_apply]; exact congrFun hH0 m
          simp [userSlice_apply, hm]
        rw [sumrateSINR_apply, hsum0, norm_zero, zero_pow two_ne_zero, zero_div, add_zero,
          Real.log_one, zero_div, mul_zero]
    have hMK_pos : 0 < M * K := Nat.mul_pos hM hK
    let idx0 : Fin (M * K) := ⟨0, hMK_pos⟩
    let v₀ : E_W := EuclideanSpace.single idx0 (1 : ℂ)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hc := congrArg (fun x : E_W ↦ x idx0) h0
      simp [v₀, EuclideanSpace.single] at hc
    have hL_eq : L = fun W ↦ -lam * (‖W‖ ^ 2 - P) := by
      ext W; simp only [L, ssrmLagrangian_apply, hF_zero W]; ring
    have hasFDeriv_norm_sq : ∀ x : E_W,
        HasFDerivAt (fun W : E_W ↦ ‖W‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
      fun x ↦ (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hL_fd : fderiv ℝ L WStar = (-lam) • ((2 : ℕ) • innerSL ℝ WStar) := by
      rw [hL_eq]
      exact (((hasFDeriv_norm_sq WStar).sub_const P).const_mul (-lam)).fderiv
    have hstat_not_active : ‖WStar‖ ^ 2 = P → 0 < lam → fderiv ℝ L WStar ≠ 0 := by
      intro hnorm hlam_pos hstat
      have hev := DFunLike.congr_fun (hL_fd.symm.trans hstat) WStar
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hnorm, zero_apply] at hev
      nlinarith
    have hD_zero : ∀ m' : E_W,
        Optimization.paramPartialFDerivM (fun p : E_W × EuclideanSpace ℝ (Fin S) ↦
          -F p.1 (H p.2 w₀)) m' θ = 0 := fun m' ↦ by
      let J : E_W × EuclideanSpace ℝ (Fin S) → ℝ := fun p ↦ -F p.1 (H p.2 w₀)
      by_cases hdiff : DifferentiableAt ℝ J (m', θ)
      · rw [Optimization.paramPartialFDerivM_eq_fderiv hdiff]
        have hconst : (fun m'' ↦ J (m'', θ)) = fun _ ↦ (0 : ℝ) := by
          ext m''; simp [J, hF_zero m'']
        rw [hconst, (hasFDerivAt_const (0 : ℝ) m').fderiv]
      · simp only [Optimization.paramPartialFDerivM_def]
        rw [show fderiv ℝ J (m', θ) = 0 from fderiv_zero_of_not_differentiableAt hdiff,
          ContinuousLinearMap.zero_comp]
    have hHess_zero : Optimization.paramHessianM (fun p : E_W × EuclideanSpace ℝ (Fin S) ↦
        -F p.1 (H p.2 w₀)) WStar θ = 0 := by
      rw [Optimization.paramHessianM_def, show (fun m' ↦ Optimization.paramPartialFDerivM
        (fun p ↦ -F p.1 (H p.2 w₀)) m' θ) = fun _ ↦ 0 from funext hD_zero]
      exact (hasFDerivAt_const (0 : E_W →L[ℝ] ℝ) WStar).fderiv
    refine ⟨?_, ?_⟩
    · intro hs
      rw [secondStageSSOSC_iff] at hs
      rcases hs with ⟨_, hW_le, _, _, hlam_lt, hstat, hlam_pos_of_eq, hinterior, _⟩
      rcases lt_or_eq_of_le hW_le with hlt | heq
      · have hinv := hinterior hlt
        rw [hHess_zero] at hinv
        obtain ⟨e, he⟩ := hinv
        have he0 : e v₀ = 0 := by
          change (e : E_W →L[ℝ] (E_W →L[ℝ] ℝ)) v₀ = 0
          rw [he]; rfl
        exact hv₀_ne (e.injective (he0.trans (map_zero e).symm))
      · exact hstat_not_active heq (hlam_pos_of_eq heq) hstat
    · intro hlit
      rw [secondStageSSOSCLiteral_iff] at hlit
      rcases hlit with ⟨_, hW_le, _, _, hlam_lt, hstat, hlam_pos_of_eq, hinv⟩
      rcases lt_or_eq_of_le hW_le with hlt | heq
      · have hlam0 : lam = 0 := hlam_lt hlt
        have hL0 : L = fun _ ↦ (0 : ℝ) := by
          ext W; simp [L, ssrmLagrangian_apply, hF_zero W, hlam0]
        have hgrad0 : (fun W' ↦ gradient L W') = fun _ ↦ 0 := by
          ext W'; rw [gradient, hL0, (hasFDerivAt_const (0 : ℝ) W').fderiv, map_zero]
        rw [hgrad0, (hasFDerivAt_const (0 : E_W) WStar).fderiv] at hinv
        obtain ⟨e, he⟩ := hinv
        have he0 : e v₀ = 0 := by
          change (e : E_W →L[ℝ] E_W) v₀ = 0
          rw [he]; rfl
        exact hv₀_ne (e.injective (he0.trans (map_zero e).symm))
      · exact hstat_not_active heq (hlam_pos_of_eq heq) hstat

/-- **Non-vacuity of `case2_sumrate_ssosc_refuted`**: on the concrete `(2SSRM)` instance `M = 1`,
`K = 1`, `P = 1`, `α ≡ 1`, `σ_sq ≡ 1`, `H _ _ = 1`, the boundary point `WStar = 1` is an active
second-stage maximizer admitting a strictly positive KKT multiplier `lam* = (2 * Real.log 2)⁻¹`,
while `SecondStageSSOSC` and `SecondStageSSOSCLiteral` fail for every multiplier `lam : ℝ`. -/
theorem case2_sumrate_ssosc_refuted_nonvacuous :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let σ_sq : Fin 1 → ℝ := fun _ ↦ 1
    let F := sumrateUtility (M := 1) α σ_sq
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) :=
      fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let WStar : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    WStar ∈ secondStageArgmax F (powerBall 1 1 1) H 0 () ∧
      ‖WStar‖ ^ 2 = 1 ∧
      (∃ lamStar : ℝ, 0 < lamStar ∧
        fderiv ℝ (fun W ↦ ssrmLagrangian F H 1 0 () W lamStar) WStar = 0) ∧
      ∀ lam : ℝ,
        ¬ SecondStageSSOSC F H 1 0 () WStar lam ∧
        ¬ SecondStageSSOSCLiteral F H 1 0 () WStar lam := by
  intro α σ_sq F H WStar
  obtain ⟨hmem, hmax, _, hnorm, hlam_pos, hstat⟩ := exists_sumrate_strict_complementarity_witness
  have harg : WStar ∈ secondStageArgmax F (powerBall 1 1 1) H 0 () :=
    mem_secondStageArgmax_iff.2 ⟨hmem, hmax⟩
  exact ⟨harg, hnorm, ⟨(2 * Real.log 2)⁻¹, hlam_pos, hstat⟩, fun lam ↦
    case2_sumrate_ssosc_refuted zero_lt_one zero_lt_one zero_lt_one
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) H 0 () harg lam⟩

end Case2SumrateRefutation

end Papers.arxiv_2304_11464

end
