module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Blessing, J. D. Mireles James,
   "Weighted Birkhoff Averages and the Parameterization Method", arXiv:2306.16597 (v1),
   https://arxiv.org/abs/2306.16597, DOI: https://doi.org/10.1137/23m1579546. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.SkewShift
public import Papers.arxiv_2306_16597.AreaPreservingLoop

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unfolded Parameterization Operator $\Psi$ and Sharp Unfolding Theorem (Lemma 2.3)

Formalization under standard Lean axioms of Section 2.4.1 of *Weighted Birkhoff Averages and the
Parameterization Method* (`invCirclesSubmission.tex`,
`arXiv:2306.16597v1`, `\label{sec:parmMethodInvCirc}`), building on
`Papers.«arxiv-2306.16597».AreaPreservingLoop`:

- **Unfolded parameterization operator $\Psi$ (`\eqref{eq:defPsi}`)**: `paramPhaseDefect`,
  `paramConjDefect`, `paramUnfoldedOp`, and `paramUnfoldedOp_eq_zero_iff`.
- **Counterexamples to Lemma 2.3 as printed (`\label{lem:unfolding}`)**:
  `erratum_unfolding_spurious_neg_two` ($\beta_* = -2$),
  `erratum_unfolding_zero_enclosed_area` ($A_1(K_*) = 0$), and
  `erratum_annulus_nonexact_area` (failure of $A_3(K) = A_1(K)$ on a non-simply-connected annulus).
- **Sharp repaired Lemma 2.3**: `unfolding_beta_eq_zero_or_neg_two_of_starConvex`,
  `IsAreaPreserving.unfolding_beta_eq_zero_or_neg_two`, `unfolding_eq_zero_of_starConvex`,
  `IsAreaPreserving.unfolding_eq_zero`, `IsAreaPreserving.unfolding_eq_zero_of_neg_one_lt`,
  `IsAreaPreserving.unfolding_homeomorph_conj`, and the joint Diophantine witness
  `unfolding_nonvacuity_diophantine_rotation`.

## Main declarations

- `Papers.«arxiv-2306.16597».paramPhaseDefect`, `Papers.«arxiv-2306.16597».paramConjDefect`,
  `Papers.«arxiv-2306.16597».paramUnfoldedOp`,
  `Papers.«arxiv-2306.16597».paramUnfoldedOp_eq_zero_iff`.
- `Papers.«arxiv-2306.16597».erratum_unfolding_spurious_neg_two`,
  `Papers.«arxiv-2306.16597».erratum_unfolding_zero_enclosed_area`,
  `Papers.«arxiv-2306.16597».erratum_annulus_nonexact_area`.
- `Papers.«arxiv-2306.16597».unfolding_beta_eq_zero_or_neg_two_of_starConvex`,
  `Papers.«arxiv-2306.16597».IsAreaPreserving.unfolding_beta_eq_zero_or_neg_two`,
  `Papers.«arxiv-2306.16597».unfolding_eq_zero_of_starConvex`,
  `Papers.«arxiv-2306.16597».IsAreaPreserving.unfolding_eq_zero`,
  `Papers.«arxiv-2306.16597».IsAreaPreserving.unfolding_homeomorph_conj`,
  `Papers.«arxiv-2306.16597».unfolding_nonvacuity_diophantine_rotation`.

## Source correspondence

Corresponds to `invCirclesSubmission.tex`, Section 2.4.1
(`\label{sec:parmMethodInvCirc}`, `\label{eq:defPsi}`, `\label{lem:unfolding}`, `\label{eq:lemEq1}`,
lines 1001–1197).

## Formalization notes

Three statement discrepancies in Lemma 2.3 (`\label{lem:unfolding}`, lines 1079–1166) are
documented under standard Lean axioms and repaired with sharp hypotheses:
1. Line 1153 writes $A_3(K_*) = (1 + \beta_*) A_2(K_*)$ instead of $A_3(K_*) = (1 + \beta_*)^2
   A_2(K_*)$, overlooking the root $\beta_* = -2$ (`erratum_unfolding_spurious_neg_two`).
2. Line 1156 cancels $A_1(K_*)$ without assuming $A_1(K_*) \ne 0$, which fails on zero-area
   closed curves (`erratum_unfolding_zero_enclosed_area`).
3. Line 1148 invokes Green's theorem on an open set $\Omega \subseteq \mathbb{R}^2$ without
   simple-connectivity or star-convexity, which fails on an open annulus
   (`erratum_annulus_nonexact_area`).
-/

@[expose] public section

namespace Papers.arxiv_2306_16597

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff Topology

section Unfolding

/-- Scalar phase-isolation defect $\langle \bar{p} - K(0), \eta \rangle$. -/
def paramPhaseDefect (pBar η : ℝ × ℝ) (K : ℝ → ℝ × ℝ) : ℝ := planarDot (pBar - K 0) η

lemma paramPhaseDefect_def (pBar η : ℝ × ℝ) (K : ℝ → ℝ × ℝ) :
    paramPhaseDefect pBar η K = planarDot (pBar - K 0) η := rfl

@[simp, grind =]
lemma paramPhaseDefect_apply (pBar η : ℝ × ℝ) (K : ℝ → ℝ × ℝ) :
    paramPhaseDefect pBar η K = planarDot (pBar - K 0) η := rfl

/-- Unfolded conjugacy defect $\theta \mapsto F(K(\theta)) - (1 + \beta) K(\theta + \rho)$. -/
def paramConjDefect (F : ℝ × ℝ → ℝ × ℝ) (ρ β : ℝ) (K : ℝ → ℝ × ℝ) (θ : ℝ) : ℝ × ℝ :=
  F (K θ) - (1 + β) • K (θ + ρ)

lemma paramConjDefect_def (F : ℝ × ℝ → ℝ × ℝ) (ρ β : ℝ) (K : ℝ → ℝ × ℝ) :
    paramConjDefect F ρ β K = fun θ ↦ F (K θ) - (1 + β) • K (θ + ρ) := rfl

@[simp, grind =]
lemma paramConjDefect_apply (F : ℝ × ℝ → ℝ × ℝ) (ρ β : ℝ) (K : ℝ → ℝ × ℝ) (θ : ℝ) :
    paramConjDefect F ρ β K θ = F (K θ) - (1 + β) • K (θ + ρ) := rfl

/-- Unfolded parameterization operator $\Psi(\beta, K) = (\langle \bar{p} - K(0), \eta \rangle,
\theta \mapsto F(K(\theta)) - (1 + \beta) K(\theta + \rho))$. -/
def paramUnfoldedOp (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ) (ρ β : ℝ) (K : ℝ → ℝ × ℝ) :
    ℝ × (ℝ → ℝ × ℝ) := (paramPhaseDefect pBar η K, paramConjDefect F ρ β K)

lemma paramUnfoldedOp_def (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ) (ρ β : ℝ) (K : ℝ → ℝ × ℝ) :
    paramUnfoldedOp F pBar η ρ β K = (paramPhaseDefect pBar η K, paramConjDefect F ρ β K) := rfl

@[simp, grind =]
lemma paramUnfoldedOp_fst (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ) (ρ β : ℝ) (K : ℝ → ℝ × ℝ) :
    (paramUnfoldedOp F pBar η ρ β K).1 = paramPhaseDefect pBar η K := rfl

@[simp, grind =]
lemma paramUnfoldedOp_snd (F : ℝ × ℝ → ℝ × ℝ) (pBar η : ℝ × ℝ) (ρ β : ℝ) (K : ℝ → ℝ × ℝ) :
    (paramUnfoldedOp F pBar η ρ β K).2 = paramConjDefect F ρ β K := rfl

/-- Characterization of zeros of `paramUnfoldedOp`. -/
theorem paramUnfoldedOp_eq_zero_iff {F : ℝ × ℝ → ℝ × ℝ} {pBar η : ℝ × ℝ} {ρ β : ℝ}
    {K : ℝ → ℝ × ℝ} :
    paramUnfoldedOp F pBar η ρ β K = (0, 0) ↔
      planarDot (pBar - K 0) η = 0 ∧ ∀ θ : ℝ, F (K θ) = (1 + β) • K (θ + ρ) := by
  rw [paramUnfoldedOp_def, Prod.mk.injEq, funext_iff]; simp [sub_eq_zero]

/-- **Spurious reflected root $\beta_* = -2$**: for the Diophantine rotation
number $\rho = \sqrt{2} - 1$, $F = -R_{2\pi\rho}$ is smooth, bijective, and area-preserving, and
$(\beta_* = -2, \mathrm{unitCircleParam})$ is a zero of $\Psi$, yet $\beta_* \ne 0$ and
$F(K_*(0)) \ne K_*(\rho)$. -/
theorem erratum_unfolding_spurious_neg_two :
    let ρ : ℝ := Real.sqrt 2 - 1
    let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ -planarRotation (2 * Real.pi * ρ) z
    Real.IsDiophantineWith (2 / 7) 2 ρ ∧
      ContDiff ℝ ∞ F ∧ Bijective F ∧ IsAreaPreserving F ∧
      Periodic unitCircleParam 1 ∧ ContDiff ℝ ∞ unitCircleParam ∧
      signedLoopArea unitCircleParam = Real.pi ∧
      paramUnfoldedOp F (1, 0) (0, 1) ρ (-2) unitCircleParam = (0, 0) ∧
      (-2 : ℝ) ≠ 0 ∧ F (unitCircleParam 0) ≠ unitCircleParam ρ := by
  intro ρ F
  have hF_rot : F = planarRotation (2 * Real.pi * ρ + Real.pi) := by
    ext z <;> simp [F, planarRotation_apply, Real.cos_add_pi, Real.sin_add_pi] <;> ring
  obtain ⟨hcdF, hbijF, hareaF⟩ :=
    hF_rot ▸ isAreaPreserving_planarRotation (2 * Real.pi * ρ + Real.pi)
  refine ⟨Real.isDiophantineWith_sqrt_two_sub_one (by norm_num), hcdF, hbijF, hareaF,
    periodic_unitCircleParam, contDiff_unitCircleParam, signedLoopArea_unitCircleParam, ?_,
    by norm_num, ?_⟩
  · rw [paramUnfoldedOp_eq_zero_iff]
    refine ⟨by simp [unitCircleParam_apply], fun θ ↦ ?_⟩
    ext <;> simp only [F, Prod.fst_neg, Prod.snd_neg, planarRotation_apply, unitCircleParam_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [show 2 * Real.pi * (θ + ρ) = 2 * Real.pi * θ + 2 * Real.pi * ρ by ring, Real.cos_add]
      ring
    · rw [show 2 * Real.pi * (θ + ρ) = 2 * Real.pi * θ + 2 * Real.pi * ρ by ring, Real.sin_add]
      ring
  · intro heq
    have h0 : F (unitCircleParam 0) = -unitCircleParam ρ := by
      ext <;> simp [F, planarRotation_apply, unitCircleParam_apply]
    rw [h0] at heq
    have hc0 : Real.cos (2 * Real.pi * ρ) = 0 := by
      have := congrArg Prod.fst heq; simp [unitCircleParam_apply] at this; linarith
    have hs0 : Real.sin (2 * Real.pi * ρ) = 0 := by
      have := congrArg Prod.snd heq; simp [unitCircleParam_apply] at this; linarith
    have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * ρ); rw [hc0, hs0] at h1; norm_num at h1

/-- **Zero enclosed area boundary case ($A_1(K_*) = 0$)**: $F(x, y) = (2x, y/2)$ and
$K_*(\theta) = (\cos(2\pi\theta), 0)$ satisfy $\Psi(1, K_*) = (0, 0)$ with $1 + \beta_* = 2 > 0$,
yet $\beta_* = 1 \ne 0$ and $F(K_*(0)) \ne K_*(0)$. -/
theorem erratum_unfolding_zero_enclosed_area :
    let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ (2 * z.1, z.2 / 2)
    let K : ℝ → ℝ × ℝ := fun θ ↦ (Real.cos (2 * Real.pi * θ), 0)
    ContDiff ℝ ∞ F ∧ Bijective F ∧ IsAreaPreserving F ∧
      Periodic K 1 ∧ ContDiff ℝ ∞ K ∧ K 0 ≠ K (1 / 2) ∧ signedLoopArea K = 0 ∧
      0 < 1 + (1 : ℝ) ∧ paramUnfoldedOp F (1, 0) (0, 1) 0 1 K = (0, 0) ∧
      (1 : ℝ) ≠ 0 ∧ F (K 0) ≠ K 0 := by
  intro F K
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := F
        map_add' u v := by ext <;> simp [F] <;> ring
        map_smul' c u := by ext <;> simp [F] <;> ring }
  have hFL : F = L := rfl
  have hcdF : ContDiff ℝ ∞ F := hFL ▸ L.contDiff
  have hbijF : Bijective F := (Function.bijective_iff_has_inverse).mpr
    ⟨fun w ↦ (w.1 / 2, 2 * w.2),
      fun z ↦ by ext <;> dsimp only [F] <;> ring,
      fun w ↦ by ext <;> dsimp only [F] <;> ring⟩
  have hareaF : IsAreaPreserving F := ⟨hcdF.of_le (by simp), fun z ↦ by
    rw [det_fderiv_planar_eq, hFL, L.fderiv]
    change planarDet (F (1, 0)) (F (0, 1)) = 1
    dsimp only [F, planarDet_apply]
    norm_num⟩
  have hperK : Periodic K 1 := fun θ ↦ by
    ext
    · simp only [K, mul_add, mul_one]; exact Real.cos_add_two_pi (2 * Real.pi * θ)
    · rfl
  have hcdK : ContDiff ℝ ∞ K :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk contDiff_const
  have hneK : K 0 ≠ K (1 / 2) := fun h ↦ by
    have := congrArg Prod.fst h
    simp only [K, mul_zero, Real.cos_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      Real.cos_pi] at this
    norm_num at this
  have hareaK : signedLoopArea K = 0 := by
    rw [signedLoopArea_def]
    have h0 (θ : ℝ) : planarDet (K θ) (deriv K θ) = 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
      have h1 := (Real.hasDerivAt_cos (2 * Real.pi * θ)).comp θ hlin
      have hd : HasDerivAt K (-Real.sin (2 * Real.pi * θ) * (2 * Real.pi), 0) θ :=
        h1.prodMk (hasDerivAt_const θ (0 : ℝ))
      rw [hd.deriv]; simp [K]
    simp only [h0, intervalIntegral.integral_zero, mul_zero]
  refine ⟨hcdF, hbijF, hareaF, hperK, hcdK, hneK, hareaK, by norm_num, ?_, by norm_num, ?_⟩
  · rw [paramUnfoldedOp_eq_zero_iff]
    refine ⟨by simp [K], fun θ ↦ ?_⟩
    ext
    · change 2 * Real.cos (2 * Real.pi * θ) = (1 + (1 : ℝ)) * Real.cos (2 * Real.pi * (θ + 0))
      ring_nf
    · change (0 : ℝ) / 2 = (1 + (1 : ℝ)) * 0
      ring
  · intro h; have := congrArg Prod.fst h; simp [F, K] at this

/-- **Non-exact area change on a non-simply-connected annulus**:
on $\Omega = \{z : 1 < \|z\|^2 < 4\}$, the smooth involution $F(x, y) = (\sqrt{(5 - r^2)/r^2}\, x,
-\sqrt{(5 - r^2)/r^2}\, y)$ is an area-preserving bijection $\Omega \to \Omega$, yet
$K(\theta) = \frac{3}{2}(\cos 2\pi\theta, \sin 2\pi\theta) \subset \Omega$ satisfies
$A_3(K) = -\frac{11}{4}\pi \ne \frac{9}{4}\pi = A_1(K)$. -/
theorem erratum_annulus_nonexact_area :
    let Ω : Set (ℝ × ℝ) := {z : ℝ × ℝ | 1 < z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 < 4}
    let F : ℝ × ℝ → ℝ × ℝ := fun z ↦
      (Real.sqrt ((5 - (z.1 ^ 2 + z.2 ^ 2)) / (z.1 ^ 2 + z.2 ^ 2)) * z.1,
        -Real.sqrt ((5 - (z.1 ^ 2 + z.2 ^ 2)) / (z.1 ^ 2 + z.2 ^ 2)) * z.2)
    let K : ℝ → ℝ × ℝ := fun θ ↦ (3 / 2 : ℝ) • unitCircleParam θ
    IsOpen Ω ∧ IsAreaPreservingOn F Ω ∧ BijOn F Ω Ω ∧
      Periodic K 1 ∧ ContDiff ℝ 2 K ∧ (∀ θ : ℝ, K θ ∈ Ω) ∧
      mappedLoopArea F K ≠ signedLoopArea K := by
  intro Ω F K
  let rSq : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 + z.2 ^ 2
  have hrSq_cd : ContDiff ℝ 2 rSq := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const hrSq_cd.continuous).inter
      (isOpen_lt hrSq_cd.continuous continuous_const)
  let g : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt ((5 - rSq z) / rSq z)
  have hg_pos : ∀ z ∈ Ω, 0 < (5 - rSq z) / rSq z := fun z hz ↦
    div_pos (by linarith [hz.2]) (by linarith [hz.1])
  have hg_cd : ∀ z ∈ Ω, ContDiffAt ℝ 2 g z := fun z hz ↦
    (Real.contDiffAt_sqrt (hg_pos z hz).ne').comp z
      ((contDiffAt_const.sub hrSq_cd.contDiffAt).div hrSq_cd.contDiffAt (by linarith [hz.1]))
  have hF_cdOn : ContDiffOn ℝ 2 F Ω := fun z hz ↦
    (((hg_cd z hz).mul contDiffAt_fst).prodMk
      ((hg_cd z hz).neg.mul contDiffAt_snd)).contDiffWithinAt
  have hF_det : ∀ z ∈ Ω, LinearMap.det (fderiv ℝ F z).toLinearMap = 1 := by
    intro z hz
    have hu_pos : 0 < rSq z := by linarith [hz.1]
    have h5u_pos : 0 < 5 - rSq z := by linarith [hz.2]
    have hq_pos : 0 < (5 - rSq z) / rSq z := div_pos h5u_pos hu_pos
    have hgz_pos : 0 < g z := Real.sqrt_pos.mpr hq_pos
    let g' : ℝ := -5 / (2 * rSq z ^ 2 * g z)
    have hdg_x : HasDerivAt (fun x : ℝ ↦ g (x, z.2)) (2 * z.1 * g') z.1 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ rSq (x, z.2)) (2 * z.1) z.1 := by
        simpa [rSq] using (hasDerivAt_pow 2 z.1).add_const (z.2 ^ 2)
      have h2 : HasDerivAt (fun x : ℝ ↦ (5 - rSq (x, z.2)) / rSq (x, z.2))
          (-5 * (2 * z.1) / rSq z ^ 2) z.1 := by
        refine (((hasDerivAt_const z.1 (5 : ℝ)).sub h1).div h1 hu_pos.ne').congr_deriv ?_
        have hnum : (0 - 2 * z.1) * rSq z - (5 - rSq z) * (2 * z.1) = -5 * (2 * z.1) := by ring
        exact congrArg (· / rSq z ^ 2) hnum
      refine (h2.sqrt hq_pos.ne').congr_deriv ?_
      change (-5 * (2 * z.1) / rSq z ^ 2) / (2 * g z) = 2 * z.1 * (-5 / (2 * rSq z ^ 2 * g z))
      field_simp [hgz_pos.ne', hu_pos.ne']
    have hdg_y : HasDerivAt (fun y : ℝ ↦ g (z.1, y)) (2 * z.2 * g') z.2 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ rSq (z.1, y)) (2 * z.2) z.2 := by
        simpa [rSq] using ((hasDerivAt_pow 2 z.2).const_add (z.1 ^ 2))
      have h2 : HasDerivAt (fun y : ℝ ↦ (5 - rSq (z.1, y)) / rSq (z.1, y))
          (-5 * (2 * z.2) / rSq z ^ 2) z.2 := by
        refine (((hasDerivAt_const z.2 (5 : ℝ)).sub h1).div h1 hu_pos.ne').congr_deriv ?_
        have hnum : (0 - 2 * z.2) * rSq z - (5 - rSq z) * (2 * z.2) = -5 * (2 * z.2) := by ring
        exact congrArg (· / rSq z ^ 2) hnum
      refine (h2.sqrt hq_pos.ne').congr_deriv ?_
      change (-5 * (2 * z.2) / rSq z ^ 2) / (2 * g z) = 2 * z.2 * (-5 / (2 * rSq z ^ 2 * g z))
      field_simp [hgz_pos.ne', hu_pos.ne']
    have hdF : DifferentiableAt ℝ F z :=
      ((hF_cdOn z hz).contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt two_ne_zero
    have hFx : fderiv ℝ F z (1, 0) =
        (2 * z.1 * g' * z.1 + g z * 1, -(2 * z.1 * g') * z.2 + -g z * 0) := by
      have hin : HasDerivAt (fun x : ℝ ↦ (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
        (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
      have h1 : HasDerivAt (fun x ↦ F (x, z.2)) (fderiv ℝ F z (1, 0)) z.1 :=
        hdF.hasFDerivAt.comp_hasDerivAt z.1 hin
      have h2 : HasDerivAt (fun x ↦ F (x, z.2))
          (2 * z.1 * g' * z.1 + g z * 1, -(2 * z.1 * g') * z.2 + -g z * 0) z.1 := by
        have hx1 : HasDerivAt (fun x ↦ g (x, z.2) * x) (2 * z.1 * g' * z.1 + g z * 1) z.1 :=
          hdg_x.mul (hasDerivAt_id z.1)
        have hx2 : HasDerivAt (fun x ↦ -g (x, z.2) * z.2)
            (-(2 * z.1 * g') * z.2 + -g z * 0) z.1 :=
          hdg_x.neg.mul (hasDerivAt_const z.1 z.2)
        exact hx1.prodMk hx2
      exact h1.unique h2
    have hFy : fderiv ℝ F z (0, 1) =
        (2 * z.2 * g' * z.1 + g z * 0, -(2 * z.2 * g') * z.2 + -g z * 1) := by
      have hin : HasDerivAt (fun y : ℝ ↦ (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
      have h1 : HasDerivAt (fun y ↦ F (z.1, y)) (fderiv ℝ F z (0, 1)) z.2 :=
        hdF.hasFDerivAt.comp_hasDerivAt z.2 hin
      have h2 : HasDerivAt (fun y ↦ F (z.1, y))
          (2 * z.2 * g' * z.1 + g z * 0, -(2 * z.2 * g') * z.2 + -g z * 1) z.2 := by
        have hy1 : HasDerivAt (fun y ↦ g (z.1, y) * z.1) (2 * z.2 * g' * z.1 + g z * 0) z.2 :=
          hdg_y.mul (hasDerivAt_const z.2 z.1)
        have hy2 : HasDerivAt (fun y ↦ -g (z.1, y) * y)
            (-(2 * z.2 * g') * z.2 + -g z * 1) z.2 :=
          hdg_y.neg.mul (hasDerivAt_id z.2)
        exact hy1.prodMk hy2
      exact h1.unique h2
    rw [det_fderiv_planar_eq, hFx, hFy, planarDet_apply]
    have hgsq : g z ^ 2 = (5 - rSq z) / rSq z := Real.sq_sqrt hq_pos.le
    have hg_prod : 2 * rSq z * g z * g' = -5 / rSq z := by
      simp only [g']; field_simp [hu_pos.ne', hgz_pos.ne']
    have halg :
        (2 * z.1 * g' * z.1 + g z * 1) * (-(2 * z.2 * g') * z.2 + -g z * 1) -
          (-(2 * z.1 * g') * z.2 + -g z * 0) * (2 * z.2 * g' * z.1 + g z * 0) =
        -(g z ^ 2 + 2 * rSq z * g z * g') := by simp only [rSq]; ring
    rw [halg, hgsq, hg_prod]; field_simp [hu_pos.ne']; ring
  have hF_maps : MapsTo F Ω Ω := fun z hz ↦ by
    have hu_pos : 0 < rSq z := by linarith [hz.1]
    have hrF : (F z).1 ^ 2 + (F z).2 ^ 2 = 5 - rSq z := by
      change (g z * z.1) ^ 2 + (-g z * z.2) ^ 2 = 5 - rSq z
      calc (g z * z.1) ^ 2 + (-g z * z.2) ^ 2 = g z ^ 2 * rSq z := by simp only [rSq]; ring
        _ = (5 - rSq z) / rSq z * rSq z := by rw [Real.sq_sqrt (hg_pos z hz).le]
        _ = 5 - rSq z := div_mul_cancel₀ _ hu_pos.ne'
    exact ⟨by rw [hrF]; linarith [hz.2], by rw [hrF]; linarith [hz.1]⟩
  have hF_inv : InvOn F F Ω Ω := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;> {
      have hu_pos : 0 < rSq z := by linarith [hz.1]
      have h5u_pos : 0 < 5 - rSq z := by linarith [hz.2]
      have hrF : rSq (F z) = 5 - rSq z := by
        change (g z * z.1) ^ 2 + (-g z * z.2) ^ 2 = 5 - rSq z
        rw [show (g z * z.1) ^ 2 + (-g z * z.2) ^ 2 = g z ^ 2 * rSq z by simp only [rSq]; ring,
          Real.sq_sqrt (hg_pos z hz).le, div_mul_cancel₀ _ hu_pos.ne']
      have hg_mul : g (F z) * g z = 1 := by
        have h1 : (5 - rSq (F z)) / rSq (F z) = rSq z / (5 - rSq z) := by rw [hrF]; ring
        change Real.sqrt ((5 - rSq (F z)) / rSq (F z)) * Real.sqrt ((5 - rSq z) / rSq z) = 1
        rw [h1, ← Real.sqrt_mul (div_pos hu_pos h5u_pos).le,
          show rSq z / (5 - rSq z) * ((5 - rSq z) / rSq z) = 1 by
            field_simp [hu_pos.ne', h5u_pos.ne'], Real.sqrt_one]
      ext
      · change g (F z) * (g z * z.1) = z.1; rw [← mul_assoc, hg_mul, one_mul]
      · change -g (F z) * (-g z * z.2) = z.2
        rw [show -g (F z) * (-g z * z.2) = (g (F z) * g z) * z.2 by ring, hg_mul, one_mul] }
  have hK_per : Periodic K 1 := fun θ ↦ by simp only [K, periodic_unitCircleParam θ]
  have hK_cd : ContDiff ℝ 2 K := (contDiff_const (c := (3 / 2 : ℝ))).smul contDiff_unitCircleParam
  have hK_norm (θ : ℝ) : (K θ).1 ^ 2 + (K θ).2 ^ 2 = 9 / 4 := by
    simp only [K, unitCircleParam_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (9 / 4 : ℝ) * Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  have hK_mem : ∀ θ : ℝ, K θ ∈ Ω := fun θ ↦ by
    change 1 < (K θ).1 ^ 2 + (K θ).2 ^ 2 ∧ (K θ).1 ^ 2 + (K θ).2 ^ 2 < 4
    rw [hK_norm θ]; constructor <;> norm_num
  have harea_K : signedLoopArea K = (9 / 4 : ℝ) * Real.pi := by
    rw [signedLoopArea_smul contDiff_unitCircleParam (3 / 2), signedLoopArea_unitCircleParam]; ring
  have harea_FK : mappedLoopArea F K = -(11 / 4 : ℝ) * Real.pi := by
    let c : ℝ := Real.sqrt (11 / 9) * (3 / 2)
    have hc_sq : c ^ 2 = 11 / 4 := by
      simp only [c, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 9)]; norm_num
    have hFK_eq : F ∘ K = fun θ ↦
        (c * Real.cos (2 * Real.pi * θ), -(c * Real.sin (2 * Real.pi * θ))) := by
      ext θ
      · have hnr := hK_norm θ
        change Real.sqrt ((5 - ((K θ).1 ^ 2 + (K θ).2 ^ 2)) /
          ((K θ).1 ^ 2 + (K θ).2 ^ 2)) * (K θ).1 = c * Real.cos (2 * Real.pi * θ)
        rw [hnr, show (5 - 9 / 4 : ℝ) / (9 / 4) = 11 / 9 by norm_num]
        simp only [K, unitCircleParam_apply, Prod.smul_fst, smul_eq_mul, c]; ring
      · have hnr := hK_norm θ
        change -Real.sqrt ((5 - ((K θ).1 ^ 2 + (K θ).2 ^ 2)) /
          ((K θ).1 ^ 2 + (K θ).2 ^ 2)) * (K θ).2 = -(c * Real.sin (2 * Real.pi * θ))
        rw [hnr, show (5 - 9 / 4 : ℝ) / (9 / 4) = 11 / 9 by norm_num]
        simp only [K, unitCircleParam_apply, Prod.smul_snd, smul_eq_mul, c]; ring
    rw [mappedLoopArea_def, hFK_eq, signedLoopArea_def]
    have hterm (θ : ℝ) :
        planarDet (c * Real.cos (2 * Real.pi * θ), -(c * Real.sin (2 * Real.pi * θ)))
          (deriv (fun s ↦
            (c * Real.cos (2 * Real.pi * s), -(c * Real.sin (2 * Real.pi * s)))) θ) =
        -2 * Real.pi * c ^ 2 := by
      let S : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hd0 := hasDerivAt_circle_scaled c θ
      have hd : HasDerivAt (fun s ↦
          (c * Real.cos (2 * Real.pi * s), -(c * Real.sin (2 * Real.pi * s))))
          (-2 * Real.pi * c * Real.sin (2 * Real.pi * θ),
            -(2 * Real.pi * c * Real.cos (2 * Real.pi * θ))) θ :=
        S.hasFDerivAt.comp_hasDerivAt θ hd0
      rw [hd.deriv, planarDet_apply]
      linear_combination -2 * Real.pi * c ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
    simp_rw [hterm]; rw [intervalIntegral.integral_const, hc_sq]
    simp only [sub_zero, smul_eq_mul]; ring
  refine ⟨hΩ_open, ⟨hF_cdOn, hF_det⟩, hF_inv.bijOn hF_maps hF_maps, hK_per, hK_cd, hK_mem, ?_⟩
  rw [harea_FK, harea_K]; linarith [Real.pi_pos]

/-- **Quadratic unfolding dichotomy on star-convex open domains**: if $K_*$ is a $1$-periodic $C^2$
curve in a star-convex open domain $\Omega$ with nonzero signed enclosed area $A_1(K_*) \ne 0$, and
$F$ is area-preserving on $\Omega$, then any zero $(\beta_*, K_*)$ of $\Psi$ satisfies
$\beta_* = 0$ or $\beta_* = -2$. -/
theorem unfolding_beta_eq_zero_or_neg_two_of_starConvex
    {F : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ pBar η : ℝ × ℝ} {ρ βstar : ℝ}
    {Kstar : ℝ → ℝ × ℝ}
    (hΩ : IsOpen Ω) (hstar : StarConvex ℝ p₀ Ω) (hF : IsAreaPreservingOn F Ω)
    (hper : Periodic Kstar 1) (hK : ContDiff ℝ 2 Kstar) (hK_mem : ∀ θ : ℝ, Kstar θ ∈ Ω)
    (harea : signedLoopArea Kstar ≠ 0) (hzero : paramUnfoldedOp F pBar η ρ βstar Kstar = (0, 0)) :
    βstar = 0 ∨ βstar = -2 := by
  obtain ⟨_, hconj⟩ := paramUnfoldedOp_eq_zero_iff.mp hzero
  have h1 := mappedLoopArea_eq_sq_mul_shiftedLoopArea (hK.of_le one_le_two) hconj
  rw [shiftedLoopArea_eq_signedLoopArea hper (hK.of_le one_le_two) ρ,
    mappedLoopArea_eq_signedLoopArea_of_starConvex hΩ hstar hF hper hK hK_mem] at h1
  have hsq : (1 + βstar) ^ 2 = 1 ^ 2 := mul_right_cancel₀ harea (by linarith)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **Global quadratic unfolding dichotomy**: for any globally area-preserving planar map $F$ and
$1$-periodic $C^2$ curve $K_*$ with $A_1(K_*) \ne 0$, $\Psi(\beta_*, K_*) = (0, 0)$ implies
$\beta_* = 0$ or $\beta_* = -2$. -/
theorem IsAreaPreserving.unfolding_beta_eq_zero_or_neg_two
    {F : ℝ × ℝ → ℝ × ℝ} {pBar η : ℝ × ℝ} {ρ βstar : ℝ} {Kstar : ℝ → ℝ × ℝ}
    (hF : IsAreaPreserving F) (hper : Periodic Kstar 1) (hK : ContDiff ℝ 2 Kstar)
    (harea : signedLoopArea Kstar ≠ 0) (hzero : paramUnfoldedOp F pBar η ρ βstar Kstar = (0, 0)) :
    βstar = 0 ∨ βstar = -2 :=
  unfolding_beta_eq_zero_or_neg_two_of_starConvex isOpen_univ (starConvex_univ (0 : ℝ × ℝ))
    (hF.isAreaPreservingOn univ) hper hK (fun _ ↦ mem_univ _) harea hzero

/-- **Sharp Repaired Unfolding Theorem on Star-Convex Open Domains**: under star-convexity of
$\Omega$, $A_1(K_*) \ne 0$, and $\beta_* \ne -2$, $\Psi(\beta_*, K_*) = (0, 0)$ forces
$\beta_* = 0$, $F(K_*(\theta)) = K_*(\theta + \rho)$, invariance of $\mathrm{range}(K_*)$, and
circle semiconjugacy with `circleRotation ρ`. -/
theorem unfolding_eq_zero_of_starConvex
    {F : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ pBar η : ℝ × ℝ} {ρ βstar : ℝ}
    {Kstar : ℝ → ℝ × ℝ}
    (hΩ : IsOpen Ω) (hstar : StarConvex ℝ p₀ Ω) (hF : IsAreaPreservingOn F Ω)
    (hper : Periodic Kstar 1) (hK : ContDiff ℝ 2 Kstar) (hK_mem : ∀ θ : ℝ, Kstar θ ∈ Ω)
    (harea : signedLoopArea Kstar ≠ 0) (hβ : βstar ≠ -2)
    (hzero : paramUnfoldedOp F pBar η ρ βstar Kstar = (0, 0)) :
    βstar = 0 ∧ planarDot (pBar - Kstar 0) η = 0 ∧ (∀ θ : ℝ, F (Kstar θ) = Kstar (θ + ρ)) ∧
      F '' range Kstar = range Kstar ∧ Semiconj (circleParam Kstar) (circleRotation ρ) F := by
  have hβ0 : βstar = 0 :=
    (unfolding_beta_eq_zero_or_neg_two_of_starConvex hΩ hstar hF hper hK hK_mem harea
      hzero).resolve_right hβ
  obtain ⟨hphase, hconj0⟩ := paramUnfoldedOp_eq_zero_iff.mp hzero
  have hconj : ∀ θ : ℝ, F (Kstar θ) = Kstar (θ + ρ) := fun θ ↦ by simpa [hβ0] using hconj0 θ
  have hrange : F '' range Kstar = range Kstar := by
    ext y
    refine ⟨?_, fun ⟨θ, hθ⟩ ↦ ⟨Kstar (θ - ρ), ⟨θ - ρ, rfl⟩, by
      rw [hconj (θ - ρ), sub_add_cancel, hθ]⟩⟩
    rintro ⟨_, ⟨θ, rfl⟩, rfl⟩; exact ⟨θ + ρ, (hconj θ).symm⟩
  have hsemi : Semiconj (circleParam Kstar) (circleRotation ρ) F := fun z ↦ by
    induction z using QuotientAddGroup.induction_on with | H θ =>
    rw [circleRotation_coe, circleParam_coe hper, circleParam_coe hper, hconj, add_comm]
  exact ⟨hβ0, hphase, hconj, hrange, hsemi⟩

/-- **Global Sharp Repaired Unfolding Theorem**: under `IsAreaPreserving F`, $1$-periodic $C^2$
regularity of $K_*$, $A_1(K_*) \ne 0$, and $\beta_* \ne -2$, $\Psi(\beta_*, K_*) = (0, 0)$ forces
$\beta_* = 0$, $F(K_*(\theta)) = K_*(\theta + \rho)$, invariance of $\mathrm{range}(K_*)$, and
circle semiconjugacy with `circleRotation ρ`. -/
theorem IsAreaPreserving.unfolding_eq_zero
    {F : ℝ × ℝ → ℝ × ℝ} {pBar η : ℝ × ℝ} {ρ βstar : ℝ} {Kstar : ℝ → ℝ × ℝ}
    (hF : IsAreaPreserving F) (hper : Periodic Kstar 1) (hK : ContDiff ℝ 2 Kstar)
    (harea : signedLoopArea Kstar ≠ 0) (hβ : βstar ≠ -2)
    (hzero : paramUnfoldedOp F pBar η ρ βstar Kstar = (0, 0)) :
    βstar = 0 ∧ planarDot (pBar - Kstar 0) η = 0 ∧ (∀ θ : ℝ, F (Kstar θ) = Kstar (θ + ρ)) ∧
      F '' range Kstar = range Kstar ∧ Semiconj (circleParam Kstar) (circleRotation ρ) F :=
  unfolding_eq_zero_of_starConvex isOpen_univ (starConvex_univ (0 : ℝ × ℝ))
    (hF.isAreaPreservingOn univ) hper hK (fun _ ↦ mem_univ _) harea hβ hzero

/-- Convenience corollary of `IsAreaPreserving.unfolding_eq_zero` for $-1 < \beta_*$. -/
theorem IsAreaPreserving.unfolding_eq_zero_of_neg_one_lt
    {F : ℝ × ℝ → ℝ × ℝ} {pBar η : ℝ × ℝ} {ρ βstar : ℝ} {Kstar : ℝ → ℝ × ℝ}
    (hF : IsAreaPreserving F) (hper : Periodic Kstar 1) (hK : ContDiff ℝ 2 Kstar)
    (harea : signedLoopArea Kstar ≠ 0) (hβ : -1 < βstar)
    (hzero : paramUnfoldedOp F pBar η ρ βstar Kstar = (0, 0)) :
    βstar = 0 ∧ planarDot (pBar - Kstar 0) η = 0 ∧ (∀ θ : ℝ, F (Kstar θ) = Kstar (θ + ρ)) ∧
      F '' range Kstar = range Kstar ∧ Semiconj (circleParam Kstar) (circleRotation ρ) F :=
  hF.unfolding_eq_zero hper hK harea (by linarith) hzero

/-- **Topological conjugacy on embedded invariant circles**: when `circleParam K_*` is injective, an
unfolded zero $(\beta_*, K_*)$ with $\beta_* \ne -2$ and $A_1(K_*) \ne 0$ induces a homeomorphism
`circleParamHomeomorph : UnitAddCircle ≃ₜ Set.range K_*` topologically conjugating
`circleRotation ρ` to the restricted dynamics of $F$ on `Set.range K_*`. -/
theorem IsAreaPreserving.unfolding_homeomorph_conj
    {F : ℝ × ℝ → ℝ × ℝ} {pBar η : ℝ × ℝ} {ρ βstar : ℝ} {Kstar : ℝ → ℝ × ℝ}
    (hF : IsAreaPreserving F) (hper : Periodic Kstar 1) (hK : ContDiff ℝ 2 Kstar)
    (hinj : Injective (circleParam Kstar))
    (harea : signedLoopArea Kstar ≠ 0) (hβ : βstar ≠ -2)
    (hzero : paramUnfoldedOp F pBar η ρ βstar Kstar = (0, 0)) :
    ∃ hmaps : MapsTo F (range Kstar) (range Kstar),
      βstar = 0 ∧
      Semiconj (circleParamHomeomorph hper hK.continuous hinj) (circleRotation ρ)
        (hmaps.restrict F (range Kstar) (range Kstar)) := by
  obtain ⟨hβ0, _, _, hrange, hsemi⟩ := hF.unfolding_eq_zero hper hK harea hβ hzero
  have hmaps : MapsTo F (range Kstar) (range Kstar) := mapsTo_iff_image_subset.mpr hrange.le
  exact ⟨hmaps, hβ0, fun z ↦ Subtype.ext (hsemi z)⟩

/-- **Intended-domain joint non-vacuity witness**: rigid planar rotation by $2\pi(\sqrt{2} - 1)$
and `unitCircleParam` simultaneously satisfy every hypothesis of
`IsAreaPreserving.unfolding_eq_zero` and `IsAreaPreserving.unfolding_homeomorph_conj` with
Diophantine irrational rotation number $\rho = \sqrt{2} - 1$ and enclosed area $\pi \ne 0$. -/
theorem unfolding_nonvacuity_diophantine_rotation :
    let ρ : ℝ := Real.sqrt 2 - 1
    let F : ℝ × ℝ → ℝ × ℝ := planarRotation (2 * Real.pi * ρ)
    Real.IsDiophantineWith (2 / 7) 2 ρ ∧ Irrational ρ ∧
      IsAreaPreserving F ∧ Periodic unitCircleParam 1 ∧ ContDiff ℝ 2 unitCircleParam ∧
      Injective (circleParam unitCircleParam) ∧ signedLoopArea unitCircleParam ≠ 0 ∧
      (0 : ℝ) ≠ -2 ∧ paramUnfoldedOp F (1, 0) (0, 1) ρ 0 unitCircleParam = (0, 0) := by
  intro ρ F
  have hdio := Real.isDiophantineWith_sqrt_two_sub_one (τ := 2) (by norm_num)
  obtain ⟨_, _, hareaF⟩ := isAreaPreserving_planarRotation (2 * Real.pi * ρ)
  refine ⟨hdio, hdio.irrational, hareaF, periodic_unitCircleParam, contDiff_unitCircleParam,
    injective_circleParam_unitCircleParam, ?_, by norm_num, ?_⟩
  · rw [signedLoopArea_unitCircleParam]; exact Real.pi_ne_zero
  · rw [paramUnfoldedOp_eq_zero_iff]
    refine ⟨by simp [unitCircleParam_apply], fun θ ↦ ?_⟩
    ext
    · simp only [F, planarRotation_apply, unitCircleParam_apply, add_zero, one_smul]
      rw [show 2 * Real.pi * (θ + ρ) = 2 * Real.pi * θ + 2 * Real.pi * ρ by ring, Real.cos_add]
    · simp only [F, planarRotation_apply, unitCircleParam_apply, add_zero, one_smul]
      rw [show 2 * Real.pi * (θ + ρ) = 2 * Real.pi * θ + 2 * Real.pi * ρ by ring, Real.sin_add]
      ring

end Unfolding

end Papers.arxiv_2306_16597
