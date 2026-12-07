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

public import Papers.arxiv_2304_10913.VariationalCalculus
public import Papers.arxiv_2304_10913.SemiGeostrophicPV

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples and Sharp Repairs for Compiled Source Discrepancies

Formal verification of genuine-carrier counterexamples and exact algebraic/analytic repairs for
all seven compiled discrepancies in `PotVortPrePr-FEMv2.tex`
(lines 1–604, up to `\end{document}`):

1. **Erratum 1 (Section 2, lines 150 and 160 — $SE(2)$ second-order prolongation sign)**:
   The source writes `-3 u_x u_{xx}` instead of `+3 u_x u_{xx}` in the $\theta$-row of the
   infinitesimal table and $\theta$-invariance PDE. Witnessed on $u(x) = x^2 / 2$ at $x = 1$ with
   the locally $SE(2)$-invariant curvature 1-form $L = u_{xx} / (1 + u_x^2)$.
2. **Erratum 2 (Section 2.1, Example `\ref{SWWone}`, lines 227–228 — omitted divergence term)**:
   The $(2+1)$-dimensional infinitesimal criterion omits `+ L (D_a ξ + D_b τ + D_t χ)`.
   Witnessed on $L \equiv 1$, $x = a$, $y = b$, and $\xi(a, b, t) = a$.
3. **Erratum 3 (Section 2.1.1, lines 283–286 — smooth linear momenta signs)**:
   The smooth linear momenta identities print `+ Δ ∂L/∂Δ` and `+ d/dt(x_a L_{x_t} + y_a L_{y_t})`
   instead of `- Δ ∂L/∂Δ` and `- d/dt(x_a L_{x_t} + y_a L_{y_t})`. Witnessed on
   $L_{\mathrm{red}} = (x_t^2 + y_t^2)/2 - \Delta$, $x(a, b, t) = a t^2 / 2$, $y(a, b, t) = b$.
4. **Erratum 4 (Section 2.1.1, lines 290 and 294, `\label{potvortsmoothoneTWO}` — dropped `Δ`)**:
   Passing from `\label{potvortsmoothone}` to `\label{potvortsmoothoneTWO}` drops the Jacobian
   factor `Δ` inside `d/dt(Δ (∂_y^{inv} L_{x_t} - ∂_x^{inv} L_{y_t})) = 0`. Witnessed on the
   exact rotating, stretching shallow water flow $x = a(1 + \sin t)$, $y = a \cos t + b$.
5. **Erratum 5 (Section 2.2, line 444 — sign error in `∂_x (∂L/∂u̇_g)` for Hydon's Lagrangian)**:
   Line 444 prints `∂/∂x (∂L/∂u̇_g) = +∂r/∂x` instead of `-∂r/∂x` from `\label{eq:7.1}`
   (`L_{u̇_g} = -r`). On the exact nonlinear vortex (`sg_nonlinear_vortex_witness`), using `+r`
   annihilates `f⁻¹ ∂(u_g, v_g)/∂(x, y) = 16` and gives cross-differentiated density
   `-9 / 2 ≠ -25 / 2 = -Ω*`.
6. **Erratum 6 (Section 3, line 512 — streamfunction generator sign)**:
   The source prints `ξ^b = -∂_a φ = φ_a`; with `+φ_a` the divergence `∂_a ξ^a + ∂_b ξ^b` fails
   to vanish on $\varphi(a, b) = a b$, whereas `ξ^b = -∂_a φ` is identically divergence-free.
7. **Erratum 7 (Section 3, lines 519 and 541, `\label{mainFEPV}` & `\label{mainFEPV2}`)**:
   The spatial facet jump integrand writes `[[L + Δ ∂L/∂Δ]]` instead of `[[L - Δ ∂L/∂Δ]]`.
   Witnessed on the shallow water potential energy $L_{\mathrm{red}} = -g / (2 \Delta)$.

## Main declarations

* `Papers.arxiv_2304_10913.erratum1_se2_prolongation2_counterexample`
* `Papers.arxiv_2304_10913.erratum2_noetherCrit3D_divergence_counterexample`
* `Papers.arxiv_2304_10913.erratum3_smooth_linear_momentum_counterexample`
* `Papers.arxiv_2304_10913.erratum4_potvortsmoothoneTWO_delta_counterexample`
* `Papers.arxiv_2304_10913.erratum5_hydon_ut_partial_sign_counterexample`
* `Papers.arxiv_2304_10913.erratum6_streamfunction_generator_counterexample`
* `Papers.arxiv_2304_10913.erratum7_fe_facet_jump_sign_counterexample`
-/

public section

namespace Papers.arxiv_2304_10913

open Filter Real Topology

section Helpers

private lemma hasFDerivAt_redLag_projs (r : RedLagSpace) :
    HasFDerivAt (fun s : RedLagSpace ↦ s.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)) r ∧
    HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))) r ∧
    HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))) r ∧
    HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))) r := by
  have hs1 : HasFDerivAt (fun s : RedLagSpace ↦ s.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)) r := hasFDerivAt_snd
  have hs2 := hasFDerivAt_snd.comp r hs1
  have hs3 := hasFDerivAt_snd.comp r hs2
  exact ⟨hasFDerivAt_fst.comp r hs1, hasFDerivAt_fst.comp r hs2,
    hasFDerivAt_fst.comp r hs3, hasFDerivAt_snd.comp r hs3⟩

private lemma differentiableAt_erratum5_mom {dx dy dug dvg ug vg x y : ℝ × ℝ × ℝ → ℝ}
    {pt : ℝ × ℝ × ℝ} {P R p r : ℝ × ℝ → ℝ}
    (hdx : DifferentiableAt ℝ dx pt) (hdy : DifferentiableAt ℝ dy pt)
    (hdu : DifferentiableAt ℝ dug pt) (hdv : DifferentiableAt ℝ dvg pt)
    (hx : DifferentiableAt ℝ x pt) (hy : DifferentiableAt ℝ y pt)
    (hu : DifferentiableAt ℝ ug pt) (hv : DifferentiableAt ℝ vg pt)
    (hP : DifferentiableAt ℝ P (x pt, y pt)) (hR : DifferentiableAt ℝ R (x pt, y pt))
    (hp : DifferentiableAt ℝ p (ug pt, vg pt)) (hr : DifferentiableAt ℝ r (ug pt, vg pt)) :
    DifferentiableAt ℝ (fun q ↦ dx q * (ug q - R (x q, y q)) +
      dy q * (vg q + P (x q, y q)) + dug q * (-r (ug q, vg q)) +
      dvg q * p (ug q, vg q)) pt := by
  have ht1 : DifferentiableAt ℝ (fun q ↦ dx q * (ug q - R (x q, y q))) pt :=
    hdx.mul (hu.sub (hR.comp pt (hx.prodMk hy)))
  have ht2 : DifferentiableAt ℝ (fun q ↦ dy q * (vg q + P (x q, y q))) pt :=
    hdy.mul (hv.add (hP.comp pt (hx.prodMk hy)))
  have ht3 : DifferentiableAt ℝ (fun q ↦ dug q * (-r (ug q, vg q))) pt :=
    hdu.mul (hr.comp pt (hu.prodMk hv)).neg
  have ht4 : DifferentiableAt ℝ (fun q ↦ dvg q * p (ug q, vg q)) pt :=
    hdv.mul (hp.comp pt (hu.prodMk hv))
  exact ((ht1.add ht2).add ht3).add ht4

private lemma diffAt_pdA_2 {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (pt : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (pdA f) pt := by
  rw [funext (pdA_def f)]
  exact ((hf.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).differentiable
    one_ne_zero pt).clm_apply (differentiableAt_const (1, 0, 0))

private lemma diffAt_pdB_2 {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (pt : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (pdB f) pt := by
  rw [funext (pdB_def f)]
  exact ((hf.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).differentiable
    one_ne_zero pt).clm_apply (differentiableAt_const (0, 1, 0))

end Helpers

/-! ### Erratum 1: $SE(2)$ Second-Order Prolongation Sign (L150, L160) -/

/-- **Erratum 1 Counterexample & Repair** (`PotVortPrePr-FEMv2.tex`, Section 2, lines 150 & 160):
for the parabola $u(x) = x^2 / 2$ at $x = 1$ (where $u_x(1) = 1$, $u_{xx}(1) = 1$) and the locally
$SE(2)$-invariant curvature 1-form $L(x, u, u_x, u_{xx}) = u_{xx} / (1 + u_x^2)$, the true
infinitesimal variation `se2_infinitesimals_theta` equals `+3 u_x u_{xx} = 3` and `L` satisfies
the repaired `se2_invariant_lagrangian_pdes`, whereas the printed `-3 u_x u_{xx}` PDE evaluates
to `-3 ≠ 0`. -/
theorem erratum1_se2_prolongation2_counterexample :
    let u : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let ux : ℝ := deriv u 1
    let uxx : ℝ := deriv (deriv u) 1
    let L : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2 / (1 + q.2.2.1 ^ 2)
    HasDerivAt (fun θ ↦ se2Prolong2 θ ux uxx) (3 * ux * uxx) 0 ∧
    (-3 : ℝ) * ux * uxx = -3 ∧ 3 * ux * uxx = 3 ∧
    (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0),
      L ((se2Transform p.1 p.2.1 p.2.2 (1, u 1)).1, (se2Transform p.1 p.2.1 p.2.2 (1, u 1)).2,
        se2Prolong1 p.1 ux, se2Prolong2 p.1 ux uxx) * (Real.cos p.1 - Real.sin p.1 * ux) =
      L (1, u 1, ux, uxx)) ∧
    (-(u 1) * fderiv ℝ L (1, u 1, ux, uxx) (1, 0, 0, 0) +
      1 * fderiv ℝ L (1, u 1, ux, uxx) (0, 1, 0, 0) +
      (1 + ux ^ 2) * fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 1, 0) +
      3 * ux * uxx * fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 0, 1) -
      ux * L (1, u 1, ux, uxx) = 0) ∧
    (-(u 1) * fderiv ℝ L (1, u 1, ux, uxx) (1, 0, 0, 0) +
      1 * fderiv ℝ L (1, u 1, ux, uxx) (0, 1, 0, 0) +
      (1 + ux ^ 2) * fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 1, 0) -
      3 * ux * uxx * fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 0, 1) -
      ux * L (1, u 1, ux, uxx) = -3) := by
  intro u ux uxx L
  have hdu : deriv u = fun x : ℝ ↦ x := funext fun x ↦
    (by simpa [u] using ((hasDerivAt_pow 2 x).div_const (2 : ℝ)) : HasDerivAt u x x).deriv
  have hddu : deriv (deriv u) = fun _ : ℝ ↦ (1 : ℝ) := by
    rw [hdu]; exact funext fun x ↦ (hasDerivAt_id x).deriv
  have hux : ux = 1 := by simp [ux, hdu]
  have huxx : uxx = 1 := by simp [uxx, hddu]
  have hu1 : u 1 = 1 / 2 := by norm_num [u]
  have hL_d : DifferentiableAt ℝ L (1, u 1, ux, uxx) := by
    dsimp [L]; rw [hux]; fun_prop (disch := norm_num)
  have hinv : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0),
      L ((se2Transform p.1 p.2.1 p.2.2 (1, u 1)).1, (se2Transform p.1 p.2.1 p.2.2 (1, u 1)).2,
        se2Prolong1 p.1 ux, se2Prolong2 p.1 ux uxx) * (Real.cos p.1 - Real.sin p.1 * ux) =
      L (1, u 1, ux, uxx) := by
    have hcont_cs : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.1 - Real.sin p.1 * ux) :=
      (Real.continuous_cos.comp continuous_fst).sub
        ((Real.continuous_sin.comp continuous_fst).mul continuous_const)
    filter_upwards [hcont_cs.continuousAt.eventually_ne
      (by simp [hux] : Real.cos 0 - Real.sin 0 * ux ≠ 0)] with p hp
    have hcs : Real.cos p.1 - Real.sin p.1 ≠ 0 := by simpa [hux] using hp
    have htrig : (Real.cos p.1 - Real.sin p.1) ^ 2 + (Real.sin p.1 + Real.cos p.1) ^ 2 = 2 := by
      nlinarith [Real.sin_sq_add_cos_sq p.1]
    simp only [L, se2Prolong1_def, se2Prolong2_def, hux, huxx, mul_one]
    rw [div_pow, one_add_div (pow_ne_zero 2 hcs), htrig]
    field_simp [hcs]; norm_num
  have hpde := (se2_invariant_lagrangian_pdes hL_d hinv).2.2
  have hL4 : fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 0, 1) = 1 / 2 := by
    have hfd : HasDerivAt (fun ε : ℝ ↦ L (1, u 1, ux, uxx + ε))
        (fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 0, 1)) 0 := by
      have hline : HasDerivAt (fun ε : ℝ ↦ ((1 : ℝ), u 1, ux, uxx + ε)) (0, 0, 0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
          ((hasDerivAt_const (0 : ℝ) (u 1)).prodMk
            ((hasDerivAt_const (0 : ℝ) ux).prodMk ((hasDerivAt_id (0 : ℝ)).const_add uxx)))
      have hL_d' : HasFDerivAt L (fderiv ℝ L (1, u 1, ux, uxx)) (1, u 1, ux, uxx + 0) := by
        simpa using hL_d.hasFDerivAt
      exact hL_d'.comp_hasDerivAt 0 hline
    have hline2 : HasDerivAt (fun ε : ℝ ↦ (uxx + ε) / (1 + ux ^ 2)) ((1 + ux ^ 2)⁻¹) 0 := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).const_add uxx).div_const (1 + ux ^ 2)
    have heq := hfd.unique (hline2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    rw [heq, hux]; norm_num
  have hpr : -(u 1) * fderiv ℝ L (1, u 1, ux, uxx) (1, 0, 0, 0) +
      1 * fderiv ℝ L (1, u 1, ux, uxx) (0, 1, 0, 0) +
      (1 + ux ^ 2) * fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 1, 0) -
      3 * ux * uxx * fderiv ℝ L (1, u 1, ux, uxx) (0, 0, 0, 1) -
      ux * L (1, u 1, ux, uxx) = -3 := by
    rw [hux, huxx] at hpde hL4 ⊢
    linear_combination hpde - 6 * hL4
  exact ⟨(se2_infinitesimals_theta 1 (u 1) ux uxx).2.2.2.1, by rw [hux, huxx]; norm_num,
    by rw [hux, huxx]; norm_num, hinv, hpde, hpr⟩

/-! ### Erratum 2: Omitted Volume-Form Divergence Term in `noetherCrit3D` (L227–228) -/

/-- **Erratum 2 Counterexample & Repair** (`PotVortPrePr-FEMv2.tex`, Section 2.1, lines 227–228):
for $L \equiv 1$, $x(a,b,t) = a$, $y(a,b,t) = b$, and $\xi(a,b,t) = a$, $\tau = \chi = \phi^x =
\phi^y = 0$, the printed criterion without $+ L(D_a \xi + D_b \tau + D_t \chi)$ evaluates to `0`,
whereas `noetherCrit3D` evaluates to `1 ≠ 0` (matching `\label{caseabtxy}`). -/
theorem erratum2_noetherCrit3D_divergence_counterexample :
    let L : Jet3DSpace → ℝ := fun _ ↦ 1
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1
    let ξ : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1
    let z : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let p : ℝ × ℝ × ℝ := (0, 0, 0)
    (noetherCrit3D L ξ z z z z x y p -
      L (jet3D x y p) * (pdA ξ p + pdB z p + pdT z p) = 0) ∧
    noetherCrit3D L ξ z z z z x y p = 1 := by
  intro L x y ξ z p
  have hL_const : ∀ q, fderiv ℝ L q = 0 := fun q ↦ by
    change fderiv ℝ (fun _ : Jet3DSpace ↦ (1 : ℝ)) q = 0
    exact fderiv_const_apply (1 : ℝ)
  have hξ_fd : HasFDerivAt ξ (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have hz_fd : HasFDerivAt z (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p := hasFDerivAt_const (0 : ℝ) p
  have hξa : pdA ξ p = 1 := by simp [pdA_def, hξ_fd.fderiv]
  have hza : pdA z p = 0 := by simp [pdA_def, hz_fd.fderiv]
  have hzb : pdB z p = 0 := by simp [pdB_def, hz_fd.fderiv]
  have hzt : pdT z p = 0 := by simp [pdT_def, hz_fd.fderiv]
  have hcrit : noetherCrit3D L ξ z z z z x y p = 1 := by
    simp [noetherCrit3D_def, swPartialA_def, swPartialB_def, swPartialT_def,
      swPartialX_def, swPartialY_def, swPartialXa_def, swPartialXb_def, swPartialXt_def,
      swPartialYa_def, swPartialYb_def, swPartialYt_def, hL_const, L, hξa, hzb, hzt]
  rw [hcrit, hξa, hzb, hzt]
  simp [L]

/-! ### Erratum 3: Sign Error in Smooth Linear Momenta Identities (L283–286) -/

/-- **Erratum 3 Counterexample & Repair** (`PotVortPrePr-FEMv2.tex`, Section 2.1.1, lines 283–286):
for $L_{\mathrm{red}}(x, y, \Delta, x_t, y_t) = \frac{1}{2}(x_t^2 + y_t^2) - \Delta$ and
$x(a, b, t) = \frac{1}{2} a t^2$, $y(a, b, t) = b$ at $p = (1, 0, 1)$, the left-hand side
`x_a E^x + y_a E^y` equals `-1/2`, the repaired formula `smooth_linear_momentum_a` equals `-1/2`,
and the printed `+`-sign formula equals `5/2 ≠ -1/2`. -/
theorem erratum3_smooth_linear_momentum_counterexample :
    let L_red : RedLagSpace → ℝ := fun r ↦
      (r.2.2.2.1 ^ 2 + r.2.2.2.2 ^ 2) / 2 - r.2.2.1
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2.2 ^ 2 / 2
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1
    let p : ℝ × ℝ × ℝ := (1, 0, 1)
    let L := reducedLagrangianLift L_red
    pdA x p * eulerLagrange3DX L x y p + pdA y p * eulerLagrange3DY L x y p = -1 / 2 ∧
    pdA (fun q ↦ L_red (redJet x y q) +
      jacDelta x y q * redPartialDelta L_red (redJet x y q)) p +
    pdT (fun q ↦ pdA x q * redPartialXt L_red (redJet x y q) +
      pdA y q * redPartialYt L_red (redJet x y q)) p = 5 / 2 := by
  intro L_red x y p L
  have hx_fd : ∀ q, HasFDerivAt x _ q := fun q ↦
    ((hasFDerivAt_projA q).mul ((hasFDerivAt_projT q).pow 2)).mul_const ((2 : ℝ)⁻¹)
  have hxa : ∀ q, pdA x q = q.2.2 ^ 2 / 2 := fun q ↦ by
    simp [pdA_def, (hx_fd q).fderiv]; ring
  have hxb : ∀ q, pdB x q = 0 := fun q ↦ by simp [pdB_def, (hx_fd q).fderiv]
  have hxt : ∀ q, pdT x q = q.1 * q.2.2 := fun q ↦ by
    simp [pdT_def, (hx_fd q).fderiv]; ring
  have hya : ∀ q, pdA y q = 0 := fun q ↦ by simp [y, pdA_def, (hasFDerivAt_projB q).fderiv]
  have hyb : ∀ q, pdB y q = 1 := fun q ↦ by simp [y, pdB_def, (hasFDerivAt_projB q).fderiv]
  have hyt : ∀ q, pdT y q = 0 := fun q ↦ by simp [y, pdT_def, (hasFDerivAt_projB q).fderiv]
  have hΔ : ∀ q, jacDelta x y q = q.2.2 ^ 2 / 2 := fun q ↦ by
    simp [jacDelta_def, hxa, hxb, hya, hyb]
  have hL_fd : ∀ r : RedLagSpace, HasFDerivAt L_red _ r := fun r ↦ by
    obtain ⟨_, hΔ_r, hxt_r, hyt_r⟩ := hasFDerivAt_redLag_projs r
    exact ((hxt_r.pow 2).add (hyt_r.pow 2)).mul_const ((2 : ℝ)⁻¹) |>.sub hΔ_r
  have hrΔ : ∀ r, redPartialDelta L_red r = -1 := fun r ↦ by
    simp [redPartialDelta_def, (hL_fd r).fderiv]
  have hrxt : ∀ r, redPartialXt L_red r = r.2.2.2.1 := fun r ↦ by
    simp [redPartialXt_def, (hL_fd r).fderiv]
  have hryt : ∀ r, redPartialYt L_red r = r.2.2.2.2 := fun r ↦ by
    simp [redPartialYt_def, (hL_fd r).fderiv]
  have hL_smooth : ContDiff ℝ 3 L_red := by dsimp [L_red]; fun_prop
  have hx_smooth : ContDiff ℝ 3 x := by dsimp [x]; fun_prop
  have hy_smooth : ContDiff ℝ 3 y := by dsimp [y]; fun_prop
  have hdiff_rΔ : DifferentiableAt ℝ (fun q ↦ redPartialDelta L_red (redJet x y q)) p := by
    have heq : (fun q ↦ redPartialDelta L_red (redJet x y q)) = fun _ ↦ (-1 : ℝ) :=
      funext fun q ↦ hrΔ _
    rw [heq]; fun_prop
  have hdiff_rxt : DifferentiableAt ℝ (fun q ↦ redPartialXt L_red (redJet x y q)) p := by
    have heq : (fun q ↦ redPartialXt L_red (redJet x y q)) = fun q ↦ q.1 * q.2.2 :=
      funext fun q ↦ by simp [hrxt, redJet_def, hxt]
    rw [heq]; fun_prop
  have hdiff_ryt : DifferentiableAt ℝ (fun q ↦ redPartialYt L_red (redJet x y q)) p := by
    have heq : (fun q ↦ redPartialYt L_red (redJet x y q)) = fun _ ↦ (0 : ℝ) :=
      funext fun q ↦ by simp [hryt, redJet_def, hyt]
    rw [heq]; fun_prop
  have hmom := smooth_linear_momentum_a (L_red := L_red) (x := x) (y := y) (p := p)
    (hL_smooth.contDiffAt.of_le (by decide))
    (hx_smooth.contDiffAt.of_le (by decide))
    (hy_smooth.contDiffAt.of_le (by decide))
    hdiff_rΔ hdiff_rxt hdiff_ryt
  have hterm1_eq : (fun q ↦ L_red (redJet x y q) -
      jacDelta x y q * redPartialDelta L_red (redJet x y q)) =
      fun q ↦ (q.1 * q.2.2) ^ 2 / 2 :=
    funext fun q ↦ by
      simp only [L_red, redJet_def, hxt, hyt, hΔ, hrΔ]; ring
  have hterm1_plus_eq : (fun q ↦ L_red (redJet x y q) +
      jacDelta x y q * redPartialDelta L_red (redJet x y q)) =
      fun q ↦ (q.1 * q.2.2) ^ 2 / 2 - q.2.2 ^ 2 :=
    funext fun q ↦ by
      simp only [L_red, redJet_def, hxt, hyt, hΔ, hrΔ]; ring
  have hterm2_eq : (fun q ↦ pdA x q * redPartialXt L_red (redJet x y q) +
      pdA y q * redPartialYt L_red (redJet x y q)) =
      fun q ↦ q.1 * q.2.2 ^ 3 / 2 :=
    funext fun q ↦ by
      simp only [hxa, hya, hrxt, hryt, redJet_def, hxt, hyt]; ring
  have hd1 : pdA (fun q ↦ L_red (redJet x y q) -
      jacDelta x y q * redPartialDelta L_red (redJet x y q)) p = 1 := by
    rw [hterm1_eq]
    have hfd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1 * q.2.2) ^ 2 / 2) _ p :=
      (((hasFDerivAt_projA p).mul (hasFDerivAt_projT p)).pow 2).mul_const ((2 : ℝ)⁻¹)
    simp [pdA_def, hfd.fderiv, p]
  have hd1_plus : pdA (fun q ↦ L_red (redJet x y q) +
      jacDelta x y q * redPartialDelta L_red (redJet x y q)) p = 1 := by
    rw [hterm1_plus_eq]
    have hfd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1 * q.2.2) ^ 2 / 2 - q.2.2 ^ 2) _ p :=
      ((((hasFDerivAt_projA p).mul (hasFDerivAt_projT p)).pow 2).mul_const ((2 : ℝ)⁻¹)).sub
        ((hasFDerivAt_projT p).pow 2)
    simp [pdA_def, hfd.fderiv, p]
  have hd2 : pdT (fun q ↦ pdA x q * redPartialXt L_red (redJet x y q) +
      pdA y q * redPartialYt L_red (redJet x y q)) p = 3 / 2 := by
    rw [hterm2_eq]
    have hfd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.2 ^ 3 / 2) _ p :=
      ((hasFDerivAt_projA p).mul ((hasFDerivAt_projT p).pow 3)).mul_const ((2 : ℝ)⁻¹)
    simp [pdT_def, hfd.fderiv, p]; norm_num
  have hLHS : pdA x p * eulerLagrange3DX L x y p + pdA y p * eulerLagrange3DY L x y p = -1 / 2 := by
    rw [hmom, hd1, hd2]; norm_num
  have hRHS_plus : pdA (fun q ↦ L_red (redJet x y q) +
      jacDelta x y q * redPartialDelta L_red (redJet x y q)) p +
    pdT (fun q ↦ pdA x q * redPartialXt L_red (redJet x y q) +
      pdA y q * redPartialYt L_red (redJet x y q)) p = 5 / 2 := by
    rw [hd1_plus, hd2]; norm_num
  exact ⟨hLHS, hRHS_plus⟩

/-! ### Erratum 4: Dropped Jacobian Factor `Δ` in `\label{potvortsmoothoneTWO}` (L290, L294) -/

/-- **Erratum 4 Counterexample & Repair**
(`PotVortPrePr-FEMv2.tex`, Section 2.1.1, lines 290 & 294):
on the exact rotating, stretching shallow water Euler–Lagrange solution
$x(a, b, t) = a(1 + \sin t)$, $y(a, b, t) = a \cos t + b$ for
$L_{\mathrm{red}} = \frac{1}{2}(x_t^2 + y_t^2) - y x_t$ at $p = (0, 0, 0)$, the unscaled
invariant curl satisfies
`D_t (∂_y^{inv} L_{x_t} - ∂_x^{inv} L_{y_t}) (0, 0, 0) = 1 ≠ 0`, whereas restoring the
Jacobian factor `Δ` (`potvortsmoothoneTWO`) gives
`D_t (Δ * (∂_y^{inv} L_{x_t} - ∂_x^{inv} L_{y_t})) (0, 0, 0) = 0`. -/
theorem erratum4_potvortsmoothoneTWO_delta_counterexample :
    let L_red : RedLagSpace → ℝ := fun r ↦
      (r.2.2.2.1 ^ 2 + r.2.2.2.2 ^ 2) / 2 - r.2.1 * r.2.2.2.1
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * (1 + Real.sin q.2.2)
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * Real.cos q.2.2 + q.2.1
    (∀ q, eulerLagrange3DX (reducedLagrangianLift L_red) x y q = 0) ∧
    (∀ q, eulerLagrange3DY (reducedLagrangianLift L_red) x y q = 0) ∧
    pdT (fun q ↦
      invDerivY x y (fun r ↦ redPartialXt L_red (redJet x y r)) q -
      invDerivX x y (fun r ↦ redPartialYt L_red (redJet x y r)) q) (0, 0, 0) = 1 ∧
    pdT (fun q ↦ jacDelta x y q *
      (invDerivY x y (fun r ↦ redPartialXt L_red (redJet x y r)) q -
       invDerivX x y (fun r ↦ redPartialYt L_red (redJet x y r)) q)) (0, 0, 0) = 0 := by
  intro L_red x y
  obtain ⟨_, hELx, hELy, hpv_repaired⟩ := rotating_shallow_water_pv_witness
  refine ⟨hELx, hELy, ?_, hpv_repaired⟩
  have hsin_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.sin r.2.2)
      (Real.cos q.2.2 •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
    fun q ↦ HasDerivAt.comp_hasFDerivAt q (h₂ := Real.sin) (Real.hasDerivAt_sin q.2.2)
      (hasFDerivAt_projT q)
  have hcos_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.cos r.2.2)
      ((-Real.sin q.2.2) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
    fun q ↦ HasDerivAt.comp_hasFDerivAt q (h₂ := Real.cos) (Real.hasDerivAt_cos q.2.2)
      (hasFDerivAt_projT q)
  have hx_fd : ∀ q, HasFDerivAt x _ q := fun q ↦
    (hasFDerivAt_projA q).mul ((hasFDerivAt_const (1 : ℝ) q).add (hsin_fd q))
  have hy_fd : ∀ q, HasFDerivAt y _ q := fun q ↦
    ((hasFDerivAt_projA q).mul (hcos_fd q)).add (hasFDerivAt_projB q)
  have hxa : ∀ q, pdA x q = 1 + Real.sin q.2.2 := fun q ↦ by simp [pdA_def, (hx_fd q).fderiv]
  have hxb : ∀ q, pdB x q = 0 := fun q ↦ by simp [pdB_def, (hx_fd q).fderiv]
  have hxt : ∀ q, pdT x q = q.1 * Real.cos q.2.2 := fun q ↦ by simp [pdT_def, (hx_fd q).fderiv]
  have hya : ∀ q, pdA y q = Real.cos q.2.2 := fun q ↦ by simp [pdA_def, (hy_fd q).fderiv]
  have hyb : ∀ q, pdB y q = 1 := fun q ↦ by simp [pdB_def, (hy_fd q).fderiv]
  have hyt : ∀ q, pdT y q = -(q.1 * Real.sin q.2.2) := fun q ↦ by
    simp [pdT_def, (hy_fd q).fderiv]
  have hΔ : ∀ q, jacDelta x y q = 1 + Real.sin q.2.2 := fun q ↦ by
    simp [jacDelta_def, hxa, hxb, hya, hyb]
  have hL_fd : ∀ r : RedLagSpace, HasFDerivAt L_red _ r := fun r ↦ by
    obtain ⟨hy_r, _, hxt_r, hyt_r⟩ := hasFDerivAt_redLag_projs r
    exact (((hxt_r.pow 2).add (hyt_r.pow 2)).mul_const ((2 : ℝ)⁻¹)).sub (hy_r.mul hxt_r)
  have hrxt : ∀ r, redPartialXt L_red r = r.2.2.2.1 - r.2.1 := fun r ↦ by
    simp [redPartialXt_def, (hL_fd r).fderiv]
  have hryt : ∀ r, redPartialYt L_red r = r.2.2.2.2 := fun r ↦ by
    simp [redPartialYt_def, (hL_fd r).fderiv]
  have hP_eq : (fun r ↦ redPartialXt L_red (redJet x y r)) = fun s ↦ -s.2.1 :=
    funext fun s ↦ by simp [hrxt, redJet_def, hxt, y]
  have hR_eq : (fun r ↦ redPartialYt L_red (redJet x y r)) =
      fun s ↦ -(s.1 * Real.sin s.2.2) :=
    funext fun s ↦ by simp [hryt, redJet_def, hyt]
  have hPa : ∀ q, pdA (fun r ↦ redPartialXt L_red (redJet x y r)) q = 0 := fun q ↦ by
    rw [hP_eq]; simp [pdA_def, (hasFDerivAt_projB q).fderiv]
  have hPb : ∀ q, pdB (fun r ↦ redPartialXt L_red (redJet x y r)) q = -1 := fun q ↦ by
    rw [hP_eq]; simp [pdB_def, (hasFDerivAt_projB q).fderiv]
  have hR_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.1 * Real.sin s.2.2) _ q :=
    fun q ↦ (hasFDerivAt_projA q).mul (hsin_fd q)
  have hRa : ∀ q, pdA (fun r ↦ redPartialYt L_red (redJet x y r)) q = -Real.sin q.2.2 := fun q ↦ by
    rw [hR_eq]; simp [pdA_def, (hR_fd q).fderiv]
  have hRb : ∀ q, pdB (fun r ↦ redPartialYt L_red (redJet x y r)) q = 0 := fun q ↦ by
    rw [hR_eq]; simp [pdB_def, (hR_fd q).fderiv]
  have hcurl_eq : (fun q ↦
      invDerivY x y (fun r ↦ redPartialXt L_red (redJet x y r)) q -
      invDerivX x y (fun r ↦ redPartialYt L_red (redJet x y r)) q) =
      fun q ↦ -(1 + Real.sin q.2.2)⁻¹ := by
    ext q
    simp only [invDerivX_def, invDerivY_def, hxa, hxb, hya, hyb, hPa, hPb, hRa, hRb, hΔ]
    ring
  rw [hcurl_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 + Real.sin t)⁻¹) 1 0 := by
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.sin t) (0 + Real.cos 0) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).add (Real.hasDerivAt_sin 0)
    have hinv : HasDerivAt (fun t : ℝ ↦ -(1 + Real.sin t)⁻¹)
        (-(-((1 + Real.sin 0) ^ 2)⁻¹ * (0 + Real.cos 0))) 0 :=
      ((hasDerivAt_inv (by norm_num : (1 + Real.sin 0 : ℝ) ≠ 0)).comp 0 hden).neg
    convert hinv using 1
    norm_num
  have hfd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ -(1 + Real.sin q.2.2)⁻¹)
      ((1 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (0, 0, 0) :=
    HasDerivAt.comp_hasFDerivAt (0, 0, 0) (h₂ := fun t : ℝ ↦ -(1 + Real.sin t)⁻¹) h1
      (hasFDerivAt_projT (0, 0, 0))
  simp [pdT_def, hfd.fderiv]

/-! ### Erratum 5: Sign Error in `∂_x (∂L/∂u̇_g)` for Hydon's Lagrangian (L444) -/

/-- **Erratum 5 Counterexample & Repair** (`PotVortPrePr-FEMv2.tex`, Section 2.2, line 444):
on Hydon's Lagrangian `\label{eq:7.1}`, differentiating `-r u̇_g` with respect to `u̇_g` yields
`∂L/∂u̇_g = -r`, NOT `+r`. On the exact nonlinear rotating vortex (`sg_nonlinear_vortex_witness`,
with `f = g = 1`, `P = x/2`, `R = y/2`, `p = u_g/2`, `r = v_g/2` at `(0, 0, 0)`), we have
`∂_x^{inv} (∂L/∂u̇_g) = -2 ≠ 2 = ∂_x^{inv} r`, and using `+r` annihilates the nonlinear
Jacobian term `f⁻¹ ∂(u_g, v_g)/∂(x, y) = 16`, giving `-9 / 2 ≠ -25 / 2 = -Ω*`. -/
theorem erratum5_hydon_ut_partial_sign_counterexample :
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
    (∀ q, jacDelta x y q ≠ 0 →
      sw4PartialUt (hydonLagrangian g P R p r) (jet3D4 x y ug vg q) = -r (ug q, vg q)) ∧
    invDerivX x y (fun q ↦
      sw4PartialUt (hydonLagrangian g P R p r) (jet3D4 x y ug vg q)) pt = -2 ∧
    invDerivX x y (fun q ↦ r (ug q, vg q)) pt = 2 ∧
    (-2 : ℝ) ≠ 2 ∧
    (pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) pt -
      pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) pt = -25 / 2) ∧
    (pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) pt -
      pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) pt = -9 / 2) ∧
    (-25 / 2 : ℝ) ≠ -9 / 2 := by
  intro g ω s w A B x y ug vg P R p r pt
  let f : ℝ := 1
  have hs_pos : ∀ z : ℝ × ℝ, 0 < 1 + z.1 ^ 2 + z.2 ^ 2 := fun z ↦ by positivity
  have hw_pos : ∀ z : ℝ × ℝ, 0 < s z + 1 := fun z ↦
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  have hs_sm : ContDiff ℝ 2 s :=
    (by fun_prop : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ 1 + z.1 ^ 2 + z.2 ^ 2)).sqrt
      fun z ↦ (hs_pos z).ne'
  have hw_sm : ContDiff ℝ 2 w := (hs_sm.add contDiff_const).sqrt fun z ↦ (hw_pos z).ne'
  have hAB_sm : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) := by fun_prop
  have hA2 : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ A (q.1, q.2.1)) :=
    (contDiff_fst.div hw_sm fun z ↦ (Real.sqrt_pos.mpr (hw_pos z)).ne').comp hAB_sm
  have hB2 : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ B (q.1, q.2.1)) :=
    (contDiff_snd.div hw_sm fun z ↦ (Real.sqrt_pos.mpr (hw_pos z)).ne').comp hAB_sm
  have hx2 : ContDiff ℝ 2 x :=
    ((contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hA2).sub
      ((contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hB2)
  have hy2 : ContDiff ℝ 2 y :=
    ((contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hA2).add
      ((contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul hB2)
  have hug2 : ContDiff ℝ 2 ug := contDiff_const.mul hy2
  have hvg2 : ContDiff ℝ 2 vg := contDiff_const.mul hx2
  have hx_diff := hx2.differentiable (by decide)
  have hy_diff := hy2.differentiable (by decide)
  let eUt : Jet3D4Space := ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 0))
  have hut_all : ∀ q, jacDelta x y q ≠ 0 →
      sw4PartialUt (hydonLagrangian g P R p r) (jet3D4 x y ug vg q) = -r (ug q, vg q) := by
    intro q hΔq
    have hL_d : DifferentiableAt ℝ (hydonLagrangian g P R p r) (jet3D4 x y ug vg q) := by
      rw [funext (hydonLagrangian_def g P R p r)]
      dsimp only [P, R, p, r]
      fun_prop (disch := simpa [jet3D4_def, jacDelta_def] using hΔq)
    have hline : HasDerivAt (fun ε : ℝ ↦ jet3D4 x y ug vg q + ε • eUt) eUt 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eUt).const_add (jet3D4 x y ug vg q)
    have hL_d' : HasFDerivAt (hydonLagrangian g P R p r)
        (fderiv ℝ (hydonLagrangian g P R p r) (jet3D4 x y ug vg q))
        (jet3D4 x y ug vg q + (0 : ℝ) • eUt) := by
      simpa using hL_d.hasFDerivAt
    have h1 : HasDerivAt (fun ε : ℝ ↦ hydonLagrangian g P R p r (jet3D4 x y ug vg q + ε • eUt))
        (sw4PartialUt (hydonLagrangian g P R p r) (jet3D4 x y ug vg q)) 0 := by
      rw [sw4PartialUt_def]
      exact (hL_d'.comp_hasDerivAt 0 hline).congr_deriv (by simp [eUt])
    have hline2 : HasDerivAt
        (fun ε : ℝ ↦
          ((ug q - R (x q, y q)) * pdT x q + (vg q + P (x q, y q)) * pdT y q -
            (1 / 2 : ℝ) * (ug q ^ 2 + vg q ^ 2 + g * (jacDelta x y q)⁻¹) +
            p (ug q, vg q) * pdT vg q) - r (ug q, vg q) * (pdT ug q + ε))
        (-r (ug q, vg q)) 0 := by
      have hsub := ((hasDerivAt_id (0 : ℝ)).const_add (pdT ug q)).const_mul (r (ug q, vg q))
      have hfull := (hasDerivAt_const (0 : ℝ)
        ((ug q - R (x q, y q)) * pdT x q + (vg q + P (x q, y q)) * pdT y q -
          (1 / 2 : ℝ) * (ug q ^ 2 + vg q ^ 2 + g * (jacDelta x y q)⁻¹) +
          p (ug q, vg q) * pdT vg q)).sub hsub
      exact hfull.congr_deriv (by ring)
    have hfeq : (fun ε : ℝ ↦ hydonLagrangian g P R p r (jet3D4 x y ug vg q + ε • eUt)) =
        (fun ε : ℝ ↦
          ((ug q - R (x q, y q)) * pdT x q + (vg q + P (x q, y q)) * pdT y q -
            (1 / 2 : ℝ) * (ug q ^ 2 + vg q ^ 2 + g * (jacDelta x y q)⁻¹) +
            p (ug q, vg q) * pdT vg q) - r (ug q, vg q) * (pdT ug q + ε)) := by
      ext ε
      simp only [hydonLagrangian_def, jet3D4_def, jacDelta_def, eUt, smul_eq_mul,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mul_zero, mul_one, add_zero]
      ring
    exact h1.unique (hfeq ▸ hline2)
  have h1d : HasDerivAt (fun t : ℝ ↦ t / √(√(1 + t ^ 2) + 1)) (√2)⁻¹ 0 := by
    have hs0 : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) 0 0 := by
      have hr := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)).sqrt
        (by norm_num : (1 + (0 : ℝ) ^ 2 : ℝ) ≠ 0)
      exact hr.congr_deriv (by simp)
    have hw0 : HasDerivAt (fun t : ℝ ↦ √(√(1 + t ^ 2) + 1)) 0 0 := by
      have hr := (hs0.add (hasDerivAt_const (0 : ℝ) (1 : ℝ))).sqrt
        (by norm_num : √(1 + (0 : ℝ) ^ 2) + 1 ≠ 0)
      exact hr.congr_deriv (by simp)
    have hd := (hasDerivAt_id (0 : ℝ)).div hw0 (by norm_num)
    refine hd.congr_deriv ?_
    simp only [id_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, one_mul, mul_zero, sub_zero]
    rw [one_add_one_eq_two, Real.sq_sqrt (by norm_num), Real.sqrt_div_self]
  have pdA_slice : ∀ (f : ℝ × ℝ × ℝ → ℝ) {v : ℝ}, DifferentiableAt ℝ f pt →
      HasDerivAt (fun t : ℝ ↦ f (t, 0, 0)) v 0 → pdA f pt = v := fun f {v} hf hd ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ ((t, 0, 0) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    simpa [pdA_def] using (hf.hasFDerivAt.comp_hasDerivAt 0 hline).unique hd
  have pdB_slice : ∀ (f : ℝ × ℝ × ℝ → ℝ) {v : ℝ}, DifferentiableAt ℝ f pt →
      HasDerivAt (fun t : ℝ ↦ f (0, t, 0)) v 0 → pdB f pt = v := fun f {v} hf hd ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ ((0, t, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    simpa [pdB_def] using (hf.hasFDerivAt.comp_hasDerivAt 0 hline).unique hd
  have hxa0 : pdA x pt = (√2)⁻¹ := pdA_slice x (hx_diff pt)
    (by simpa [x, A, B, w, s, mul_zero, sub_zero] using h1d)
  have hxb0 : pdB x pt = 0 := pdB_slice x (hx_diff pt)
    (by simpa [x, A, B, mul_zero, sub_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hya0 : pdA y pt = 0 := pdA_slice y (hy_diff pt)
    (by simpa [y, A, B, mul_zero, add_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hyb0 : pdB y pt = (√2)⁻¹ := pdB_slice y (hy_diff pt)
    (by simpa [y, A, B, w, s, mul_zero, zero_add] using h1d)
  have hΔ0 : jacDelta x y pt = 1 / 2 := by
    rw [jacDelta_def, hxa0, hxb0, hya0, hyb0, mul_zero, sub_zero, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hΔ_ne : jacDelta x y pt ≠ 0 := by rw [hΔ0]; norm_num
  have hΔ_cont : ContinuousAt (jacDelta x y) pt := by
    have hx_c := (hx2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).continuous
    have hy_c := (hy2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).continuous
    have hxa_c : Continuous (pdA x) :=
      (funext (pdA_def x)).symm ▸ hx_c.clm_apply (continuous_const (y := (1, 0, 0)))
    have hxb_c : Continuous (pdB x) :=
      (funext (pdB_def x)).symm ▸ hx_c.clm_apply (continuous_const (y := (0, 1, 0)))
    have hya_c : Continuous (pdA y) :=
      (funext (pdA_def y)).symm ▸ hy_c.clm_apply (continuous_const (y := (1, 0, 0)))
    have hyb_c : Continuous (pdB y) :=
      (funext (pdB_def y)).symm ▸ hy_c.clm_apply (continuous_const (y := (0, 1, 0)))
    have hc : Continuous (jacDelta x y) := by
      rw [funext (jacDelta_def x y)]
      exact (hxa_c.mul hyb_c).sub (hxb_c.mul hya_c)
    exact hc.continuousAt
  have hΔ_ev : ∀ᶠ q in 𝓝 pt, jacDelta x y q ≠ 0 := hΔ_cont.eventually_ne hΔ_ne
  have hut_ev : (fun q ↦ sw4PartialUt (hydonLagrangian g P R p r) (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ -r (ug q, vg q) := hΔ_ev.mono hut_all
  have huga0 : pdA ug pt = 0 := by
    have : ug = fun q ↦ (-4 : ℝ) * y q := rfl
    rw [this, pdA_def, (hy_diff pt).hasFDerivAt.const_mul (-4 : ℝ) |>.fderiv]
    simp [← pdA_def, hya0]
  have hugb0 : pdB ug pt = -4 * (√2)⁻¹ := by
    have : ug = fun q ↦ (-4 : ℝ) * y q := rfl
    rw [this, pdB_def, (hy_diff pt).hasFDerivAt.const_mul (-4 : ℝ) |>.fderiv]
    simp [← pdB_def, hyb0]
  have hvga0 : pdA vg pt = 4 * (√2)⁻¹ := by
    have : vg = fun q ↦ (4 : ℝ) * x q := rfl
    rw [this, pdA_def, (hx_diff pt).hasFDerivAt.const_mul (4 : ℝ) |>.fderiv]
    simp [← pdA_def, hxa0]
  have hvgb0 : pdB vg pt = 0 := by
    have : vg = fun q ↦ (4 : ℝ) * x q := rfl
    rw [this, pdB_def, (hx_diff pt).hasFDerivAt.const_mul (4 : ℝ) |>.fderiv]
    simp [← pdB_def, hxb0]
  have hr_eq : (fun q ↦ r (ug q, vg q)) = fun q ↦ 2 * x q := funext fun q ↦ by
    dsimp [r, vg]; ring
  have hnr_eq : (fun q ↦ -r (ug q, vg q)) = fun q ↦ -2 * x q := funext fun q ↦ by
    dsimp [r, vg]; ring
  have hra0 : pdA (fun q ↦ r (ug q, vg q)) pt = 2 * (√2)⁻¹ := by
    rw [hr_eq, pdA_def, (hx_diff pt).hasFDerivAt.const_mul (2 : ℝ) |>.fderiv]
    simp [← pdA_def, hxa0]
  have hrb0 : pdB (fun q ↦ r (ug q, vg q)) pt = 0 := by
    rw [hr_eq, pdB_def, (hx_diff pt).hasFDerivAt.const_mul (2 : ℝ) |>.fderiv]
    simp [← pdB_def, hxb0]
  have hinv_r : invDerivX x y (fun q ↦ r (ug q, vg q)) pt = 2 := by
    rw [invDerivX_def, hya0, hyb0, hra0, hrb0, hΔ0]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hinv_ut : invDerivX x y
      (fun q ↦ sw4PartialUt (hydonLagrangian g P R p r) (jet3D4 x y ug vg q)) pt = -2 := by
    have hfd_eq : invDerivX x y
        (fun q ↦ sw4PartialUt (hydonLagrangian g P R p r) (jet3D4 x y ug vg q)) pt =
        invDerivX x y (fun q ↦ -r (ug q, vg q)) pt := by
      simp only [invDerivX_def, pdA_def, pdB_def, hut_ev.fderiv_eq]
    rw [hfd_eq, hnr_eq]
    have hnra : pdA (fun q ↦ -2 * x q) pt = -2 * (√2)⁻¹ := by
      rw [pdA_def, (hx_diff pt).hasFDerivAt.const_mul (-2 : ℝ) |>.fderiv]
      simp [← pdA_def, hxa0]
    have hnrb : pdB (fun q ↦ -2 * x q) pt = 0 := by
      rw [pdB_def, (hx_diff pt).hasFDerivAt.const_mul (-2 : ℝ) |>.fderiv]
      simp [← pdB_def, hxb0]
    rw [invDerivX_def, hya0, hyb0, hnra, hnrb, hΔ0]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hinv_ugx : invDerivX x y ug pt = 0 := by
    rw [invDerivX_def, hya0, hyb0, huga0, hugb0, hΔ0]; ring
  have hinv_ugy : invDerivY x y ug pt = -4 := by
    rw [invDerivY_def, hxa0, hxb0, huga0, hugb0, hΔ0]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hinv_vgx : invDerivX x y vg pt = 4 := by
    rw [invDerivX_def, hya0, hyb0, hvga0, hvgb0, hΔ0]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hinv_vgy : invDerivY x y vg pt = 0 := by
    rw [invDerivY_def, hxa0, hxb0, hvga0, hvgb0, hΔ0]; ring
  have hpv_25 : sgPotentialVorticity f x y ug vg pt = 25 / 2 := by
    rw [sgPotentialVorticity_def, swDepth_def, hΔ0, hinv_ugx, hinv_ugy, hinv_vgx, hinv_vgy]
    norm_num [f]
  have htrue : pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) pt -
      pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) pt = -25 / 2 := by
    have hcurl : ∀ z : ℝ × ℝ,
        fderiv ℝ (fun w : ℝ × ℝ ↦ w.1 / 2) z (1, 0) +
          fderiv ℝ (fun w : ℝ × ℝ ↦ w.2 / 2) z (0, 1) = 1 := fun z ↦ by
      have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 / 2)
          ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
        simpa only [div_eq_inv_mul] using
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
      have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / 2)
          ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
        simpa only [div_eq_inv_mul] using
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
      rw [h1.fderiv, h2.fderiv]; simp; norm_num
    rw [hydon_extended_pv_density_eq_neg_sgPV (f := f) (P := P) (R := R) (p := p) (r := r)
      one_ne_zero (by dsimp [P]; fun_prop) (by dsimp [R]; fun_prop)
      (by dsimp [p]; fun_prop) (by dsimp [r]; fun_prop)
      (hcurl _) (by simpa [f] using hcurl _)
      hx2.contDiffAt hy2.contDiffAt hug2.contDiffAt hvg2.contDiffAt hΔ_ne, hpv_25]
    norm_num
  have hprinted : pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) pt -
      pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) pt = -9 / 2 := by
    let Ma_m : ℝ × ℝ × ℝ → ℝ := fun q ↦ pdA x q * (ug q - R (x q, y q)) +
      pdA y q * (vg q + P (x q, y q)) + pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)
    let Mb_m : ℝ × ℝ × ℝ → ℝ := fun q ↦ pdB x q * (ug q - R (x q, y q)) +
      pdB y q * (vg q + P (x q, y q)) + pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)
    let Da : ℝ × ℝ × ℝ → ℝ := fun q ↦ 2 * (pdA ug q * r (ug q, vg q))
    let Db : ℝ × ℝ × ℝ → ℝ := fun q ↦ 2 * (pdB ug q * r (ug q, vg q))
    have hP_d : DifferentiableAt ℝ P (x pt, y pt) := by dsimp [P]; fun_prop
    have hR_d : DifferentiableAt ℝ R (x pt, y pt) := by dsimp [R]; fun_prop
    have hp_d : DifferentiableAt ℝ p (ug pt, vg pt) := by dsimp [p]; fun_prop
    have hr_d0 : DifferentiableAt ℝ r (ug pt, vg pt) := by dsimp [r]; fun_prop
    have hu_d := hug2.differentiable (by decide) pt
    have hv_d := hvg2.differentiable (by decide) pt
    have hMa_d : DifferentiableAt ℝ Ma_m pt := differentiableAt_erratum5_mom
      (diffAt_pdA_2 hx2 pt) (diffAt_pdA_2 hy2 pt) (diffAt_pdA_2 hug2 pt) (diffAt_pdA_2 hvg2 pt)
      (hx_diff pt) (hy_diff pt) hu_d hv_d hP_d hR_d hp_d hr_d0
    have hMb_d : DifferentiableAt ℝ Mb_m pt := differentiableAt_erratum5_mom
      (diffAt_pdB_2 hx2 pt) (diffAt_pdB_2 hy2 pt) (diffAt_pdB_2 hug2 pt) (diffAt_pdB_2 hvg2 pt)
      (hx_diff pt) (hy_diff pt) hu_d hv_d hP_d hR_d hp_d hr_d0
    have huga_d : DifferentiableAt ℝ (pdA ug) pt := diffAt_pdA_2 hug2 pt
    have hugb_d : DifferentiableAt ℝ (pdB ug) pt := diffAt_pdB_2 hug2 pt
    have hr_d : DifferentiableAt ℝ (fun q ↦ r (ug q, vg q)) pt := by
      rw [hr_eq]; exact (hx_diff pt).const_mul 2
    have hDa_d : DifferentiableAt ℝ Da pt := (huga_d.mul hr_d).const_mul 2
    have hDb_d : DifferentiableAt ℝ Db pt := (hugb_d.mul hr_d).const_mul 2
    have hsplit_B : pdB (fun q ↦ Ma_m q + Da q) pt = pdB Ma_m pt + pdB Da pt := by
      have hfd := (hMa_d.hasFDerivAt.add hDa_d.hasFDerivAt).fderiv
      rw [pdB_def, show (fun q ↦ Ma_m q + Da q) = Ma_m + Da from rfl, hfd]
      simp [pdB_def]
    have hsplit_A : pdA (fun q ↦ Mb_m q + Db q) pt = pdA Mb_m pt + pdA Db pt := by
      have hfd := (hMb_d.hasFDerivAt.add hDb_d.hasFDerivAt).fderiv
      rw [pdA_def, show (fun q ↦ Mb_m q + Db q) = Mb_m + Db from rfl, hfd]
      simp [pdA_def]
    have hDa_val : pdB Da pt = 2 * (pdB (pdA ug) pt * r (ug pt, vg pt) +
        pdA ug pt * pdB (fun q ↦ r (ug q, vg q)) pt) := by
      have hfd : fderiv ℝ Da pt = _ :=
        ((huga_d.hasFDerivAt.mul hr_d.hasFDerivAt).const_mul 2).fderiv
      rw [pdB_def, hfd]
      simp [pdB_def]; ring
    have hDb_val : pdA Db pt = 2 * (pdA (pdB ug) pt * r (ug pt, vg pt) +
        pdB ug pt * pdA (fun q ↦ r (ug q, vg q)) pt) := by
      have hfd : fderiv ℝ Db pt = _ :=
        ((hugb_d.hasFDerivAt.mul hr_d.hasFDerivAt).const_mul 2).fderiv
      rw [pdA_def, hfd]
      simp [pdA_def]; ring
    have hdiff_val : pdB Da pt - pdA Db pt = 8 := by
      rw [hDa_val, hDb_val, pdA_comm_pdB (hug2.contDiffAt), huga0, hugb0, hra0, hrb0]
      have hsq : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      linarith [hsq]
    have hfn_B : (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) = fun q ↦ Ma_m q + Da q :=
      funext fun q ↦ by dsimp [Ma_m, Da]; ring
    have hfn_A : (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) = fun q ↦ Mb_m q + Db q :=
      funext fun q ↦ by dsimp [Mb_m, Db]; ring
    rw [hfn_B, hfn_A, hsplit_B, hsplit_A]
    linarith [htrue, hdiff_val]
  exact ⟨hut_all, hinv_ut, hinv_r, by norm_num, htrue, hprinted, by norm_num⟩

/-! ### Erratum 6: Streamfunction Relabelling Generator Sign Typo (L512) -/

/-- **Erratum 6 Counterexample & Repair** (`PotVortPrePr-FEMv2.tex`, Section 3, line 512):
for the streamfunction $\varphi(a, b) = a b$, setting $\xi^a = \partial_b \varphi$ and the
printed `+∂_a φ` for $\xi^b$ yields $\partial_a \xi^a + \partial_b \xi^b = 2 ≠ 0$, whereas
$\xi^b = -\partial_a \varphi$ satisfies $\partial_a \xi^a + \partial_b \xi^b = 0$. -/
theorem erratum6_streamfunction_generator_counterexample :
    let φ : ℝ × ℝ → ℝ := fun z ↦ z.1 * z.2
    let ξa : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (0, 1)
    let ξb_printed : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (1, 0)
    let ξb_repaired : ℝ × ℝ → ℝ := fun z ↦ -fderiv ℝ φ z (1, 0)
    fderiv ℝ ξa (0, 0) (1, 0) + fderiv ℝ ξb_printed (0, 0) (0, 1) = 2 ∧
    fderiv ℝ ξa (0, 0) (1, 0) + fderiv ℝ ξb_repaired (0, 0) (0, 1) = 0 := by
  intro φ ξa ξb_printed ξb_repaired
  have hφ_fd : ∀ z : ℝ × ℝ, HasFDerivAt φ
      (z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    fun z ↦ hasFDerivAt_fst.mul hasFDerivAt_snd
  have hξa_eq : ξa = fun z : ℝ × ℝ ↦ z.1 := funext fun z ↦ by simp [ξa, (hφ_fd z).fderiv]
  have hξbp_eq : ξb_printed = fun z : ℝ × ℝ ↦ z.2 :=
    funext fun z ↦ by simp [ξb_printed, (hφ_fd z).fderiv]
  have hξbr_eq : ξb_repaired = fun z : ℝ × ℝ ↦ -z.2 :=
    funext fun z ↦ by simp [ξb_repaired, (hφ_fd z).fderiv]
  rw [hξa_eq, hξbp_eq, hξbr_eq]
  have hf1 : fderiv ℝ (fun z : ℝ × ℝ ↦ z.1) (0, 0) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    hasFDerivAt_fst.fderiv
  have hf2 : fderiv ℝ (fun z : ℝ × ℝ ↦ z.2) (0, 0) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    hasFDerivAt_snd.fderiv
  have hf3 : fderiv ℝ (fun z : ℝ × ℝ ↦ -z.2) (0, 0) = -ContinuousLinearMap.snd ℝ ℝ ℝ :=
    hasFDerivAt_snd.neg.fderiv
  rw [hf1, hf2, hf3]
  simp; norm_num

/-! ### Erratum 7: Spatial Facet Jump Sign in `\label{mainFEPV}` & `\label{mainFEPV2}` -/

/-- **Erratum 7 Counterexample & Repair** (`PotVortPrePr-FEMv2.tex`, Section 3, lines 519 & 541):
for the shallow water potential energy density $L_{\mathrm{red}}(x, y, \Delta, x_t, y_t) =
-g / (2 \Delta)$ with $g = 2$ at $r = (0, 0, 1, 0, 0)$, we have $L_{\mathrm{red}}(r) = -1$ and
$\Delta \partial L_{\mathrm{red}}/\partial\Delta = +1$, so the printed integrand
`L + Δ ∂L/∂Δ = 0` disagrees with the true Legendre-transformed flux density
`L - Δ ∂L/∂Δ = -2`. -/
theorem erratum7_fe_facet_jump_sign_counterexample :
    let L_red : RedLagSpace → ℝ := fun r ↦ -r.2.2.1⁻¹
    let r : RedLagSpace := (0, 0, 1, 0, 0)
    L_red r + r.2.2.1 * redPartialDelta L_red r = 0 ∧
    L_red r - r.2.2.1 * redPartialDelta L_red r = -2 ∧
    (0 : ℝ) ≠ -2 := by
  intro L_red r
  obtain ⟨_, hΔ_r, _, _⟩ := hasFDerivAt_redLag_projs r
  have hL_fd : HasFDerivAt L_red _ r :=
    ((hasDerivAt_inv (by norm_num [r] : (r.2.2.1 : ℝ) ≠ 0)).comp_hasFDerivAt r hΔ_r).neg
  have hrΔ : redPartialDelta L_red r = 1 := by
    simp [redPartialDelta_def, hL_fd.fderiv, r]
  rw [hrΔ]
  refine ⟨by norm_num [L_red, r], by norm_num [L_red, r], by norm_num⟩

end Papers.arxiv_2304_10913
