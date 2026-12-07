module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10913.SemiGeostrophicPV

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Non-Vacuity Witnesses for the Semi-Geostrophic System (Example 2)

Explicit joint non-vacuity witnesses for Subsection 2.2 (Example 2) of Elizabeth L. Mansfield,
*On discrete analogues of potential vorticity for variational shallow water systems*
(`arXiv:2304.10913v1`, `PotVortPrePr-FEMv2.tex` lines 387–448):

1. **Parabolic Shear Flow (`sg_parabolic_shear_witness`)**:
   Steady non-constant-depth flow `h = 1 + b^2`, `u_g = -2 b`, `v_g = 0` solving the momentum
   equations, classical form, potential form, all four Hydon Euler–Lagrange equations
   (`\label{eq:7.1}`–`\label{eq:7.2}`),
   and `Ω* = 3 / 2 ≠ 0` with `D_t Ω* = 0`.
2. **Rotating Nonlinear Vortex (`sg_nonlinear_vortex_witness`)**:
   Exact rotating vortex flow with `h = 2(1 + x^2 + y^2)`, `u_g = -4 y`, `v_g = 4 x`,
   nonzero nonlinear velocity Jacobian `∂(u_g, v_g)/∂(x, y) = 16 ≠ 0`, and `Ω* = 25 / 2` with
   `D_t Ω* = 0`.

## Main declarations

* `Papers.arxiv_2304_10913.sg_parabolic_shear_witness`
* `Papers.arxiv_2304_10913.sg_nonlinear_vortex_witness`
-/

public section

namespace Papers.arxiv_2304_10913

open Filter Real Topology

section SemiGeostrophicWitnesses

private lemma curl_half_eq (z : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ ↦ w.1 / 2) z (1, 0) +
      fderiv ℝ (fun w : ℝ × ℝ ↦ w.2 / 2) z (0, 1) = 1 := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 / 2)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa only [div_eq_inv_mul] using
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / 2)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa only [div_eq_inv_mul] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
  rw [h1.fderiv, h2.fderiv]; simp; norm_num

/-- **Parabolic Shear Flow Joint Witness**:
`x(a,b,t) = a / (1 + b^2) - 2 b t`, `y(a,b,t) = b` with `f = 1, g = 1`, `u_g = -2 b`, `v_g = 0`,
`P(x,y) = x/2`, `R(x,y) = y/2`, `p(u,v) = u/2`, `r(u,v) = v/2` satisfies the momentum balance,
classical form, potential form, all four Hydon Euler–Lagrange equations, `Ω* = 3 / 2 ≠ 0`, and
`D_t Ω* = 0` at `pt = (1, 1, 1)`. -/
theorem sg_parabolic_shear_witness :
    let f : ℝ := 1
    let g : ℝ := 1
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 / (1 + q.2.1 ^ 2) - 2 * q.2.1 * q.2.2
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1
    let ug : ℝ × ℝ × ℝ → ℝ := fun q ↦ -2 * q.2.1
    let vg : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let P : ℝ × ℝ → ℝ := fun z ↦ z.1 / 2
    let R : ℝ × ℝ → ℝ := fun z ↦ z.2 / 2
    let p : ℝ × ℝ → ℝ := fun z ↦ z.1 / 2
    let r : ℝ × ℝ → ℝ := fun z ↦ z.2 / 2
    let pt : ℝ × ℝ × ℝ := (1, 1, 1)
    jacDelta x y pt ≠ 0 ∧
    (∀ q, sgMomentumEqX g f x y ug q = 0 ∧ sgMomentumEqY g f x y vg q = 0) ∧
    sgClassicalForm f g x y pt ∧
    sgPotentialFormSystem g f x y ug vg pt ∧
    (eulerLagrange3D4X (hydonLagrangian g P R p r) x y ug vg pt = 0 ∧
     eulerLagrange3D4Y (hydonLagrangian g P R p r) x y ug vg pt = 0 ∧
     eulerLagrange3D4U (hydonLagrangian g P R p r) x y ug vg pt = 0 ∧
     eulerLagrange3D4V (hydonLagrangian g P R p r) x y ug vg pt = 0) ∧
    sgPotentialVorticity f x y ug vg pt = 3 / 2 ∧
    pdT (sgPotentialVorticity f x y ug vg) pt = 0 := by
  intro f g x y ug vg P R p r pt
  have h1b : ∀ b : ℝ, (1 : ℝ) + b ^ 2 ≠ 0 := fun b ↦ by positivity
  have hx_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt x _ q := fun q ↦ by
    have hden : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ (1 + s.2.1 ^ 2)⁻¹) _ q :=
      (hasDerivAt_inv (h1b q.2.1)).comp_hasFDerivAt q
        ((hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2))
    have hfull := ((hasFDerivAt_projA q).mul hden).sub
      (((hasFDerivAt_const (2 : ℝ) q).mul (hasFDerivAt_projB q)).mul (hasFDerivAt_projT q))
    exact hfull.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, x, div_eq_mul_inv])
  have hxa : ∀ q, pdA x q = (1 + q.2.1 ^ 2)⁻¹ := fun q ↦ by
    simp [pdA_def, (hx_fd q).fderiv]
  have hxb : ∀ q, pdB x q = -(2 * q.1 * q.2.1) / (1 + q.2.1 ^ 2) ^ 2 - 2 * q.2.2 :=
    fun q ↦ by simp [pdB_def, (hx_fd q).fderiv]; field_simp [h1b q.2.1]
  have hxt : ∀ q, pdT x q = -2 * q.2.1 := fun q ↦ by simp [pdT_def, (hx_fd q).fderiv]
  have hya : ∀ q, pdA y q = 0 := fun q ↦ by simp [y, pdA_def, (hasFDerivAt_projB q).fderiv]
  have hyb : ∀ q, pdB y q = 1 := fun q ↦ by simp [y, pdB_def, (hasFDerivAt_projB q).fderiv]
  have hyt : ∀ q, pdT y q = 0 := fun q ↦ by simp [y, pdT_def, (hasFDerivAt_projB q).fderiv]
  have hΔ : ∀ q, jacDelta x y q = (1 + q.2.1 ^ 2)⁻¹ := fun q ↦ by
    simp [jacDelta_def, hxa, hxb, hya, hyb]
  have hh_eq : swDepth x y = fun q ↦ 1 + q.2.1 ^ 2 := funext fun q ↦ by
    simp [swDepth_def, hΔ]
  have hh_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ 1 + s.2.1 ^ 2)
      ((2 * q.2.1) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
    fun q ↦ by
      have hfd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ 1 + s.2.1 ^ 2) _ q :=
        ((hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp only [Pi.add_apply])
      exact hfd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])
  have hha : ∀ q, pdA (swDepth x y) q = 0 := fun q ↦ by
    rw [hh_eq, pdA_def, (hh_fd q).fderiv]; simp
  have hhb : ∀ q, pdB (swDepth x y) q = 2 * q.2.1 := fun q ↦ by
    rw [hh_eq, pdB_def, (hh_fd q).fderiv]; simp
  have hug_fd : ∀ q, HasFDerivAt ug _ q := fun q ↦
    (hasFDerivAt_const (-2 : ℝ) q).mul (hasFDerivAt_projB q)
  have huga : ∀ q, pdA ug q = 0 := fun q ↦ by simp [pdA_def, (hug_fd q).fderiv]
  have hugb : ∀ q, pdB ug q = -2 := fun q ↦ by simp [pdB_def, (hug_fd q).fderiv]
  have hugt : ∀ q, pdT ug q = 0 := fun q ↦ by simp [pdT_def, (hug_fd q).fderiv]
  have hvgt : ∀ q, pdT vg q = 0 := fun q ↦ by simp [vg, pdT_def]
  have hinv_x : ∀ q, invDerivX x y (swDepth x y) q = 0 := fun q ↦ by
    simp [invDerivX_def, hha, hhb, hya, hyb]
  have hinv_y : ∀ q, invDerivY x y (swDepth x y) q = 2 * q.2.1 := fun q ↦ by
    simp only [invDerivY_def, hha, hhb, hxa, hxb, hΔ]; field_simp [h1b q.2.1]; ring
  have hug_eq : ug = geostrophicVelX g f x y := funext fun q ↦ by
    simp [geostrophicVelX_def, hinv_y, ug, f, g]
  have hvg_eq : vg = geostrophicVelY g f x y := funext fun q ↦ by
    simp [geostrophicVelY_def, hinv_x, vg, f, g]
  have hmom : ∀ q, sgMomentumEqX g f x y ug q = 0 ∧ sgMomentumEqY g f x y vg q = 0 := fun q ↦
    ⟨by simp [sgMomentumEqX_def, hugt, hinv_x, hyt],
     by simp [sgMomentumEqY_def, hvgt, hinv_y, hxt, f, g]⟩
  have hx3 : ContDiff ℝ 3 x :=
    (contDiff_fst.div (contDiff_const.add ((contDiff_fst.comp contDiff_snd).pow 2))
      fun q ↦ h1b q.2.1).sub ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd))
  have hy3 : ContDiff ℝ 3 y := by dsimp [y]; fun_prop
  have hug3 : ContDiff ℝ 3 ug := by dsimp [ug]; fun_prop
  have hvg3 : ContDiff ℝ 3 vg := by dsimp [vg]; fun_prop
  have hP1 : ContDiffAt ℝ 1 P (x pt, y pt) := by dsimp [P]; fun_prop
  have hR1 : ContDiffAt ℝ 1 R (x pt, y pt) := by dsimp [R]; fun_prop
  have hp1 : ContDiffAt ℝ 1 p (ug pt, vg pt) := by dsimp [p]; fun_prop
  have hr1 : ContDiffAt ℝ 1 r (ug pt, vg pt) := by dsimp [r]; fun_prop
  have hΔp : jacDelta x y pt ≠ 0 := by rw [hΔ]; norm_num [pt]
  have hclas : sgClassicalForm f g x y pt :=
    (sgClassicalForm_iff_momentum one_ne_zero one_ne_zero
      hx3.contDiffAt hy3.contDiffAt hΔp).mpr (by rw [← hug_eq, ← hvg_eq]; exact hmom pt)
  have hpf_all : ∀ q, sgPotentialFormSystem g f x y ug vg q := fun q ↦
    (sgPotentialForm_iff_momentum hug_eq hvg_eq).mpr (hmom q)
  have hel := (hydon_el_iff_potentialForm (g := g) one_ne_zero
    hP1 hR1 hp1 hr1
    (curl_half_eq (x pt, y pt)) (by simpa [f] using curl_half_eq (ug pt, vg pt))
    (hx3.contDiffAt.of_le (by decide)) (hy3.contDiffAt.of_le (by decide))
    (hug3.contDiffAt.differentiableAt (by decide))
    (hvg3.contDiffAt.differentiableAt (by decide)) hΔp).mpr (hpf_all pt)
  have hpv_eq : sgPotentialVorticity f x y ug vg pt = 3 / 2 := by
    have hvx : invDerivX x y vg pt = 0 := by simp [invDerivX_def, vg, pdA_def, pdB_def]
    have hvy : invDerivY x y vg pt = 0 := by simp [invDerivY_def, vg, pdA_def, pdB_def]
    have hux : invDerivX x y ug pt = 0 := by simp [invDerivX_def, huga, hugb, hya, hyb]
    have huy : invDerivY x y ug pt = -2 := by
      simp only [invDerivY_def, huga, hugb, hxa, hxb, hΔ]; field_simp [h1b pt.2.1]; ring
    simp only [sgPotentialVorticity_def, hvx, hvy, hux, huy, hh_eq, f, pt]; norm_num
  have hcons := sgPotentialVorticity_conserved (g := g) (f := f) one_ne_zero
    hx3.contDiffAt hy3.contDiffAt hug3.contDiffAt hvg3.contDiffAt hΔp
    (Eventually.of_forall hpf_all)
  exact ⟨hΔp, hmom, hclas, hpf_all pt, hel, hpv_eq, hcons⟩

/-- **Rotating Nonlinear Vortex Joint Witness**:
with `f = 1`, `g = 1`, `ω = 4 / 5`, `s(a,b) = √(1 + a^2 + b^2)`, `w(a,b) = √(s + 1)`,
`A = a / w`, `B = b / w`, `x = cos(ω t) A - sin(ω t) B`, `y = sin(ω t) A + cos(ω t) B`,
`u_g = -4 y`, `v_g = 4 x`, and `P = x/2`, `R = y/2`, `p = u_g/2`, `r = v_g/2`:
`Δ = (2 s)⁻¹ ≠ 0`, `h = 2(1 + x^2 + y^2)`, all momentum and Hydon Euler–Lagrange equations hold,
the nonlinear velocity Jacobian equals `16 ≠ 0`, `Ω*(0,0,0) = 25 / 2`, and `D_t Ω*(0,0,0) = 0`. -/
theorem sg_nonlinear_vortex_witness :
    let f : ℝ := 1
    let g : ℝ := 1
    let ω : ℝ := 4 / 5
    let s : ℝ × ℝ → ℝ := fun z ↦ √(1 + z.1 ^ 2 + z.2 ^ 2)
    let w : ℝ × ℝ → ℝ := fun z ↦ √(s z + 1)
    let A : ℝ × ℝ → ℝ := fun z ↦ z.1 / w z
    let B : ℝ × ℝ → ℝ := fun z ↦ z.2 / w z
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦
      Real.cos (ω * q.2.2) * A (q.1, q.2.1) - Real.sin (ω * q.2.2) * B (q.1, q.2.1)
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦
      Real.sin (ω * q.2.2) * A (q.1, q.2.1) + Real.cos (ω * q.2.2) * B (q.1, q.2.1)
    let ug : ℝ × ℝ × ℝ → ℝ := fun q ↦ -4 * y q
    let vg : ℝ × ℝ × ℝ → ℝ := fun q ↦ 4 * x q
    let P : ℝ × ℝ → ℝ := fun z ↦ z.1 / 2
    let R : ℝ × ℝ → ℝ := fun z ↦ z.2 / 2
    let p : ℝ × ℝ → ℝ := fun z ↦ z.1 / 2
    let r : ℝ × ℝ → ℝ := fun z ↦ z.2 / 2
    let pt : ℝ × ℝ × ℝ := (0, 0, 0)
    (∀ q, jacDelta x y q = (2 * s (q.1, q.2.1))⁻¹ ∧ jacDelta x y q ≠ 0) ∧
    (∀ q, sgMomentumEqX g f x y ug q = 0 ∧ sgMomentumEqY g f x y vg q = 0) ∧
    (∀ q, sgPotentialFormSystem g f x y ug vg q) ∧
    (eulerLagrange3D4X (hydonLagrangian g P R p r) x y ug vg pt = 0 ∧
     eulerLagrange3D4Y (hydonLagrangian g P R p r) x y ug vg pt = 0 ∧
     eulerLagrange3D4U (hydonLagrangian g P R p r) x y ug vg pt = 0 ∧
     eulerLagrange3D4V (hydonLagrangian g P R p r) x y ug vg pt = 0) ∧
    invDerivX x y ug pt * invDerivY x y vg pt - invDerivY x y ug pt * invDerivX x y vg pt = 16 ∧
    sgPotentialVorticity f x y ug vg pt = 25 / 2 ∧
    pdT (sgPotentialVorticity f x y ug vg) pt = 0 := by
  intro f g ω s w A B x y ug vg P R p r pt
  have hs_pos : ∀ z : ℝ × ℝ, 0 < 1 + z.1 ^ 2 + z.2 ^ 2 := fun z ↦ by positivity
  have hs_sq : ∀ z : ℝ × ℝ, s z ^ 2 = 1 + z.1 ^ 2 + z.2 ^ 2 := fun z ↦ Real.sq_sqrt (hs_pos z).le
  have hs_ge1 : ∀ z : ℝ × ℝ, 1 ≤ s z := fun z ↦ by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
  have hw_pos : ∀ z : ℝ × ℝ, 0 < s z + 1 := fun z ↦ by linarith [hs_ge1 z]
  have hw_sq : ∀ z : ℝ × ℝ, w z ^ 2 = s z + 1 := fun z ↦ Real.sq_sqrt (hw_pos z).le
  have hs_ne : ∀ z : ℝ × ℝ, s z ≠ 0 := fun z ↦ by linarith [hs_ge1 z]
  have hw_ne : ∀ z : ℝ × ℝ, w z ≠ 0 := fun z ↦ (Real.sqrt_pos.mpr (hw_pos z)).ne'
  have hs_sm : ContDiff ℝ 3 s :=
    (by fun_prop : ContDiff ℝ 3 (fun z : ℝ × ℝ ↦ 1 + z.1 ^ 2 + z.2 ^ 2)).sqrt
      fun z ↦ (hs_pos z).ne'
  have hw_sm : ContDiff ℝ 3 w := (hs_sm.add contDiff_const).sqrt fun z ↦ (hw_pos z).ne'
  have hAB_sm : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) := by fun_prop
  have hA3 : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ A (q.1, q.2.1)) :=
    (contDiff_fst.div hw_sm hw_ne).comp hAB_sm
  have hB3 : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ B (q.1, q.2.1)) :=
    (contDiff_snd.div hw_sm hw_ne).comp hAB_sm
  have hx3 : ContDiff ℝ 3 x := by
    dsimp [x]
    exact (((contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hA3).sub
      ((contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hB3))
  have hy3 : ContDiff ℝ 3 y := by
    dsimp [y]
    exact (((contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hA3).add
      ((contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hB3))
  have hug3 : ContDiff ℝ 3 ug := contDiff_const.mul hy3
  have hvg3 : ContDiff ℝ 3 vg := contDiff_const.mul hx3
  have hs_fd : ∀ z : ℝ × ℝ, HasFDerivAt s _ z := fun z ↦
    have hrad : HasFDerivAt (fun u : ℝ × ℝ ↦ 1 + u.1 ^ 2 + u.2 ^ 2) _ z :=
      ((hasFDerivAt_const (1 : ℝ) z).add (((hasFDerivAt_fst (𝕜 := ℝ)).pow 2).add
        ((hasFDerivAt_snd (𝕜 := ℝ)).pow 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply, add_assoc])
    hrad.sqrt (hs_pos z).ne'
  have hw_fd : ∀ z : ℝ × ℝ, HasFDerivAt w _ z := fun z ↦
    have hrad : HasFDerivAt (fun u : ℝ × ℝ ↦ s u + 1) _ z :=
      ((hs_fd z).add (hasFDerivAt_const (1 : ℝ) z)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply])
    hrad.sqrt (hw_pos z).ne'
  have hwi_fd : ∀ z : ℝ × ℝ, HasFDerivAt (fun u : ℝ × ℝ ↦ (w u)⁻¹) _ z := fun z ↦
    (hasDerivAt_inv (hw_ne z)).comp_hasFDerivAt z (hw_fd z)
  have hA_fd : ∀ z : ℝ × ℝ, HasFDerivAt A _ z := fun z ↦
    ((hasFDerivAt_fst (𝕜 := ℝ)).mul (hwi_fd z)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [A, div_eq_mul_inv])
  have hB_fd : ∀ z : ℝ × ℝ, HasFDerivAt B _ z := fun z ↦
    ((hasFDerivAt_snd (𝕜 := ℝ)).mul (hwi_fd z)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [B, div_eq_mul_inv])
  have hAB_jac : ∀ z : ℝ × ℝ,
      fderiv ℝ A z (1, 0) * fderiv ℝ B z (0, 1) -
        fderiv ℝ A z (0, 1) * fderiv ℝ B z (1, 0) = (2 * s z)⁻¹ := by
    intro z
    have hA1 : fderiv ℝ A z (1, 0) = (2 * s z * w z ^ 2 - z.1 ^ 2) / (2 * s z * w z ^ 3) := by
      simp only [(hA_fd z).fderiv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, mul_zero, add_zero, zero_add, mul_one]
      rw [show √(1 + z.1 ^ 2 + z.2 ^ 2) = s z from rfl, show √(s z + 1) = w z from rfl]
      field_simp [hs_ne z, hw_ne z]; ring
    have hA2 : fderiv ℝ A z (0, 1) = -(z.1 * z.2) / (2 * s z * w z ^ 3) := by
      simp only [(hA_fd z).fderiv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, mul_zero, add_zero, zero_add, mul_one]
      rw [show √(1 + z.1 ^ 2 + z.2 ^ 2) = s z from rfl, show √(s z + 1) = w z from rfl]
      field_simp [hs_ne z, hw_ne z]
    have hB1 : fderiv ℝ B z (1, 0) = -(z.1 * z.2) / (2 * s z * w z ^ 3) := by
      simp only [(hB_fd z).fderiv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, mul_zero, add_zero, zero_add, mul_one]
      rw [show √(1 + z.1 ^ 2 + z.2 ^ 2) = s z from rfl, show √(s z + 1) = w z from rfl]
      field_simp [hs_ne z, hw_ne z]
    have hB2 : fderiv ℝ B z (0, 1) = (2 * s z * w z ^ 2 - z.2 ^ 2) / (2 * s z * w z ^ 3) := by
      simp only [(hB_fd z).fderiv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, mul_zero, add_zero, zero_add, mul_one]
      rw [show √(1 + z.1 ^ 2 + z.2 ^ 2) = s z from rfl, show √(s z + 1) = w z from rfl]
      field_simp [hs_ne z, hw_ne z]; ring
    have hw6 : w z ^ 6 = (s z + 1) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hw_sq]
    have ha2b2 : z.1 ^ 2 + z.2 ^ 2 = s z ^ 2 - 1 := by linarith [hs_sq z]
    have hnum : (2 * s z * w z ^ 2 - z.1 ^ 2) * (2 * s z * w z ^ 2 - z.2 ^ 2) -
        (-(z.1 * z.2)) * (-(z.1 * z.2)) = 2 * s z * w z ^ 6 := by
      calc (2 * s z * w z ^ 2 - z.1 ^ 2) * (2 * s z * w z ^ 2 - z.2 ^ 2) -
            (-(z.1 * z.2)) * (-(z.1 * z.2))
          = 2 * s z * w z ^ 2 * (2 * s z * w z ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) := by ring
        _ = 2 * s z * (s z + 1) * (2 * s z * (s z + 1) - (s z ^ 2 - 1)) := by
            rw [hw_sq, ha2b2]
        _ = 2 * s z * (s z + 1) ^ 3 := by ring
        _ = 2 * s z * w z ^ 6 := by rw [← hw6]
    calc fderiv ℝ A z (1, 0) * fderiv ℝ B z (0, 1) -
          fderiv ℝ A z (0, 1) * fderiv ℝ B z (1, 0)
        = ((2 * s z * w z ^ 2 - z.1 ^ 2) * (2 * s z * w z ^ 2 - z.2 ^ 2) -
            (-(z.1 * z.2)) * (-(z.1 * z.2))) / (4 * s z ^ 2 * w z ^ 6) := by
          rw [hA1, hB2, hA2, hB1]; ring
      _ = (2 * s z * w z ^ 6) / (4 * s z ^ 2 * w z ^ 6) := by rw [hnum]
      _ = (2 * s z)⁻¹ := by field_simp [hs_ne z, hw_ne z]; ring
  have hAB_proj : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1)) _ q :=
    fun q ↦ (hasFDerivAt_projA q).prodMk (hasFDerivAt_projB q)
  have hcos_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.cos (ω * r.2.2)) _ q :=
    fun q ↦ HasDerivAt.comp_hasFDerivAt q (h₂ := Real.cos) (Real.hasDerivAt_cos (ω * q.2.2))
      ((hasFDerivAt_projT q).const_mul ω)
  have hsin_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.sin (ω * r.2.2)) _ q :=
    fun q ↦ HasDerivAt.comp_hasFDerivAt q (h₂ := Real.sin) (Real.hasDerivAt_sin (ω * q.2.2))
      ((hasFDerivAt_projT q).const_mul ω)
  have hx_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt x _ q := fun q ↦
    (((hcos_fd q).mul (((hA_fd (q.1, q.2.1)).differentiableAt.hasFDerivAt).comp q
      (hAB_proj q))).sub ((hsin_fd q).mul
        (((hB_fd (q.1, q.2.1)).differentiableAt.hasFDerivAt).comp q
          (hAB_proj q)))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        simp only [x, Pi.sub_apply, Pi.mul_apply, Function.comp_apply])
  have hy_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt y _ q := fun q ↦
    (((hsin_fd q).mul (((hA_fd (q.1, q.2.1)).differentiableAt.hasFDerivAt).comp q
      (hAB_proj q))).add ((hcos_fd q).mul
        (((hB_fd (q.1, q.2.1)).differentiableAt.hasFDerivAt).comp q
          (hAB_proj q)))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        simp only [y, Pi.add_apply, Pi.mul_apply, Function.comp_apply])
  have hxa : ∀ q, pdA x q = Real.cos (ω * q.2.2) * fderiv ℝ A (q.1, q.2.1) (1, 0) -
      Real.sin (ω * q.2.2) * fderiv ℝ B (q.1, q.2.1) (1, 0) :=
    fun q ↦ by simp [pdA_def, (hx_fd q).fderiv]
  have hxb : ∀ q, pdB x q = Real.cos (ω * q.2.2) * fderiv ℝ A (q.1, q.2.1) (0, 1) -
      Real.sin (ω * q.2.2) * fderiv ℝ B (q.1, q.2.1) (0, 1) :=
    fun q ↦ by simp [pdB_def, (hx_fd q).fderiv]
  have hxt : ∀ q, pdT x q = -ω * y q := fun q ↦ by
    simp [pdT_def, (hx_fd q).fderiv, Prod.mk_zero_zero, y]; ring
  have hya : ∀ q, pdA y q = Real.sin (ω * q.2.2) * fderiv ℝ A (q.1, q.2.1) (1, 0) +
      Real.cos (ω * q.2.2) * fderiv ℝ B (q.1, q.2.1) (1, 0) :=
    fun q ↦ by simp [pdA_def, (hy_fd q).fderiv]
  have hyb : ∀ q, pdB y q = Real.sin (ω * q.2.2) * fderiv ℝ A (q.1, q.2.1) (0, 1) +
      Real.cos (ω * q.2.2) * fderiv ℝ B (q.1, q.2.1) (0, 1) :=
    fun q ↦ by simp [pdB_def, (hy_fd q).fderiv]
  have hyt : ∀ q, pdT y q = ω * x q := fun q ↦ by
    simp [pdT_def, (hy_fd q).fderiv, Prod.mk_zero_zero, x]; ring
  have hΔ_all : ∀ q, jacDelta x y q = (2 * s (q.1, q.2.1))⁻¹ ∧ jacDelta x y q ≠ 0 := fun q ↦ by
    have hval : jacDelta x y q = (2 * s (q.1, q.2.1))⁻¹ := by
      calc jacDelta x y q
          = (Real.cos (ω * q.2.2) ^ 2 + Real.sin (ω * q.2.2) ^ 2) *
              (fderiv ℝ A (q.1, q.2.1) (1, 0) * fderiv ℝ B (q.1, q.2.1) (0, 1) -
                fderiv ℝ A (q.1, q.2.1) (0, 1) * fderiv ℝ B (q.1, q.2.1) (1, 0)) := by
            simp only [jacDelta_def, hxa, hxb, hya, hyb]; ring
        _ = (2 * s (q.1, q.2.1))⁻¹ := by rw [Real.cos_sq_add_sin_sq, one_mul, hAB_jac]
    exact ⟨hval, by rw [hval]; exact inv_ne_zero (mul_ne_zero two_ne_zero (hs_ne _))⟩
  have hh_eq : swDepth x y = fun q ↦ 2 * (1 + x q ^ 2 + y q ^ 2) := funext fun q ↦ by
    have hsq_xy : x q ^ 2 + y q ^ 2 = s (q.1, q.2.1) - 1 := by
      have h1 : x q ^ 2 + y q ^ 2 = (Real.cos (ω * q.2.2) ^ 2 + Real.sin (ω * q.2.2) ^ 2) *
          (A (q.1, q.2.1) ^ 2 + B (q.1, q.2.1) ^ 2) := by dsimp [x, y]; ring
      rw [h1, Real.cos_sq_add_sin_sq, one_mul]
      dsimp [A, B]; field_simp [hw_ne (q.1, q.2.1)]
      rw [hw_sq,
        show (s (q.1, q.2.1) + 1) * (s (q.1, q.2.1) - 1) = s (q.1, q.2.1) ^ 2 - 1 by ring,
        hs_sq (q.1, q.2.1)]
      ring
    rw [swDepth_def, (hΔ_all q).1, inv_inv, add_assoc, hsq_xy]; ring
  have hinv_h : ∀ q, invDerivX x y (swDepth x y) q = 4 * x q ∧
      invDerivY x y (swDepth x y) q = 4 * y q := fun q ↦ by
    let H : ℝ × ℝ → ℝ := fun z ↦ 2 * (1 + z.1 ^ 2 + z.2 ^ 2)
    have hH_fd : HasFDerivAt H _ (x q, y q) :=
      ((((hasFDerivAt_const (1 : ℝ) (x q, y q)).add
        ((hasFDerivAt_fst (𝕜 := ℝ)).pow 2)).add
          ((hasFDerivAt_snd (𝕜 := ℝ)).pow 2)).const_mul 2).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by simp only [H, Pi.add_apply, add_assoc])
    obtain ⟨hx_c, hy_c⟩ := invDeriv_comp hH_fd.differentiableAt
      (hx3.contDiffAt.differentiableAt (by decide))
      (hy3.contDiffAt.differentiableAt (by decide)) (hΔ_all q).2
    have hsw : (fun r ↦ H (x r, y r)) = swDepth x y := hh_eq.symm
    rw [hsw] at hx_c hy_c
    simp only [hH_fd.fderiv, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, mul_zero, add_zero, zero_add, mul_one] at hx_c hy_c
    exact ⟨by linarith, by linarith⟩
  have hug_eq : ug = geostrophicVelX g f x y := funext fun q ↦ by
    simp [geostrophicVelX_def, (hinv_h q).2, ug, f, g]
  have hvg_eq : vg = geostrophicVelY g f x y := funext fun q ↦ by
    simp [geostrophicVelY_def, (hinv_h q).1, vg, f, g]
  have hugt : ∀ q, pdT ug q = -4 * ω * x q := fun q ↦ by
    have hfd : HasFDerivAt ug _ q :=
      ((hy_fd q).const_mul (-4 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp only [ug])
    rw [pdT_def, hfd.fderiv]
    simp only [smul_apply, smul_eq_mul, ← (hy_fd q).fderiv, ← pdT_def, hyt]; ring
  have hvgt : ∀ q, pdT vg q = -4 * ω * y q := fun q ↦ by
    have hfd := (hx_fd q).const_mul (4 : ℝ)
    rw [show vg = fun r ↦ 4 * x r from rfl, pdT_def, hfd.fderiv]
    simp only [smul_apply, smul_eq_mul, ← (hx_fd q).fderiv, ← pdT_def, hxt]; ring
  have hmom : ∀ q, sgMomentumEqX g f x y ug q = 0 ∧ sgMomentumEqY g f x y vg q = 0 := fun q ↦
    ⟨by simp [sgMomentumEqX_def, hugt, (hinv_h q).1, hyt, f, g, ω]; ring,
     by simp [sgMomentumEqY_def, hvgt, (hinv_h q).2, hxt, f, g, ω]; ring⟩
  have hpf_all : ∀ q, sgPotentialFormSystem g f x y ug vg q := fun q ↦
    (sgPotentialForm_iff_momentum hug_eq hvg_eq).mpr (hmom q)
  have hP1 : ContDiffAt ℝ 1 P (x pt, y pt) := by dsimp [P]; fun_prop
  have hR1 : ContDiffAt ℝ 1 R (x pt, y pt) := by dsimp [R]; fun_prop
  have hp1 : ContDiffAt ℝ 1 p (ug pt, vg pt) := by dsimp [p]; fun_prop
  have hr1 : ContDiffAt ℝ 1 r (ug pt, vg pt) := by dsimp [r]; fun_prop
  have hel := (hydon_el_iff_potentialForm (g := g) one_ne_zero
    hP1 hR1 hp1 hr1
    (curl_half_eq (x pt, y pt)) (by simpa [f] using curl_half_eq (ug pt, vg pt))
    (hx3.contDiffAt.of_le (by decide)) (hy3.contDiffAt.of_le (by decide))
    (hug3.contDiffAt.differentiableAt (by decide))
    (hvg3.contDiffAt.differentiableAt (by decide)) (hΔ_all pt).2).mpr (hpf_all pt)
  have hinv_ug : invDerivX x y ug pt = 0 ∧ invDerivY x y ug pt = -4 := by
    have hF_fd : HasFDerivAt (fun z : ℝ × ℝ ↦ -4 * z.2)
        ((-4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x pt, y pt) :=
      (hasFDerivAt_snd (𝕜 := ℝ)).const_mul (-4 : ℝ)
    obtain ⟨hx_c, hy_c⟩ := invDeriv_comp hF_fd.differentiableAt
      (hx3.contDiffAt.differentiableAt (by decide))
      (hy3.contDiffAt.differentiableAt (by decide)) (hΔ_all pt).2
    have heq : (fun q ↦ (-4 : ℝ) * (x q, y q).2) = ug :=
      funext fun q ↦ by simp only [ug]
    rw [heq, hF_fd.fderiv] at hx_c hy_c
    simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one]
      at hx_c hy_c
    exact ⟨hx_c, hy_c⟩
  have hinv_vg : invDerivX x y vg pt = 4 ∧ invDerivY x y vg pt = 0 := by
    have hF_fd : HasFDerivAt (fun z : ℝ × ℝ ↦ 4 * z.1)
        ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x pt, y pt) :=
      (hasFDerivAt_fst (𝕜 := ℝ)).const_mul (4 : ℝ)
    obtain ⟨hx_c, hy_c⟩ := invDeriv_comp hF_fd.differentiableAt
      (hx3.contDiffAt.differentiableAt (by decide))
      (hy3.contDiffAt.differentiableAt (by decide)) (hΔ_all pt).2
    have heq : (fun q ↦ (4 : ℝ) * (x q, y q).1) = vg := rfl
    rw [heq, hF_fd.fderiv] at hx_c hy_c
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero, mul_one]
      at hx_c hy_c
    exact ⟨hx_c, hy_c⟩
  have hjac_16 :
      invDerivX x y ug pt * invDerivY x y vg pt -
        invDerivY x y ug pt * invDerivX x y vg pt = 16 := by
    rw [hinv_ug.1, hinv_ug.2, hinv_vg.1, hinv_vg.2]; norm_num
  have hpv_25 : sgPotentialVorticity f x y ug vg pt = 25 / 2 := by
    have hh0 : swDepth x y pt = 2 := by
      have hs0 : s (0, 0) = 1 := by simp [s]
      simp [swDepth_def, (hΔ_all pt).1, pt, hs0]
    rw [sgPotentialVorticity_def, hh0, hinv_ug.1, hinv_ug.2, hinv_vg.1, hinv_vg.2]
    norm_num [f]
  have hcons := sgPotentialVorticity_conserved (g := g) (f := f) one_ne_zero
    hx3.contDiffAt hy3.contDiffAt hug3.contDiffAt hvg3.contDiffAt (hΔ_all pt).2
    (Eventually.of_forall hpf_all)
  exact ⟨hΔ_all, hmom, hpf_all, hel, hjac_16, hpv_25, hcons⟩

end SemiGeostrophicWitnesses

end Papers.arxiv_2304_10913
