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

public import Papers.arxiv_2304_10913.Noether3D

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth Linear Momenta and Potential Vorticity Conservation

Formalization of the reduced shallow water variational identities and smooth potential vorticity
conservation law from Section 2.1.1 of Elizabeth L. Mansfield, *On discrete analogues of potential
vorticity for variational shallow water systems* (`arXiv:2304.10913`, lines 271–295):

1. **Reduced Lagrangians $L_{\mathrm{red}}(x, y, \Delta, x_t, y_t)$**:
   Chain-rule partial derivatives of `reducedLagrangianLift L_red` on `Jet3DSpace` in terms of the
   five reduced partials.
2. **Smooth Linear Momenta Identities (lines 282–286)**:
   Repaired identities
   $x_a E^x + y_a E^y = D_a(L - \Delta \partial L/\partial\Delta) - D_t(x_a L_{x_t} + y_a L_{y_t})$
   and
   $x_b E^x + y_b E^y = D_b(L - \Delta \partial L/\partial\Delta) - D_t(x_b L_{x_t} + y_b L_{y_t})$.
3. **Smooth Potential Vorticity Conservation (`\label{potvortsmoothone}`, lines 287–294)**:
   Cross-differentiation of the linear momenta identities eliminating $L - \Delta L_\Delta$,
   algebraic conversion from label-space curl to invariant physical-space curl with the $\Delta$
   factor, and joint non-vacuity witness on an exact rotating shallow water flow.

## Main declarations

* `Papers.arxiv_2304_10913.RedLagSpace`, `Papers.arxiv_2304_10913.reducedLagrangianLift`,
  `Papers.arxiv_2304_10913.redJet`, `Papers.arxiv_2304_10913.reduced_lagrangian_partials`.
* `Papers.arxiv_2304_10913.smooth_linear_momentum_a`,
  `Papers.arxiv_2304_10913.smooth_linear_momentum_b`.
* `Papers.arxiv_2304_10913.potvortsmoothone`,
  `Papers.arxiv_2304_10913.label_curl_eq_jacDelta_invCurl`,
  `Papers.arxiv_2304_10913.potvortsmoothoneTWO`,
  `Papers.arxiv_2304_10913.rotating_shallow_water_pv_witness`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 271–273: `RedLagSpace`, `reducedLagrangianLift`, `redJet`,
    `reduced_lagrangian_partials`.
  * Lines 280–286: `smooth_linear_momentum_a`, `smooth_linear_momentum_b`.
  * Lines 287–294:
    `potvortsmoothone`, `label_curl_eq_jacDelta_invCurl`, `potvortsmoothoneTWO`,
    `rotating_shallow_water_pv_witness`.

## Formalization Notes

* Lines 283–286 (`PotVortPrePr-FEMv2.tex`): the smooth linear momenta identities print
  $+ \Delta \frac{\partial L}{\partial \Delta}$ and $+ \frac{\mathrm{d}}{\mathrm{d}t}(\cdots)$
  instead of $- \Delta \frac{\partial L}{\partial \Delta}$ and
  $- \frac{\mathrm{d}}{\mathrm{d}t}(\cdots)$. Repaired in `smooth_linear_momentum_a` and
  `smooth_linear_momentum_b`.
* Lines 290, 294 (`PotVortPrePr-FEMv2.tex`): passing from Equation
  to Equation drops the Jacobian factor $\Delta$ inside
  $\frac{\mathrm{d}}{\mathrm{d}t}(\Delta (\partial_y L_{x_t} - \partial_x L_{y_t})) = 0$.
  Repaired in `potvortsmoothoneTWO`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter Real Topology

/-! ### 4. Reduced Lagrangians, Linear Momenta, and Potential Vorticity (L271–295) -/

section ReducedPotentialVorticity

/-- Reduced Lagrangian argument space `(x, y, Δ, x_t, y_t)`. -/
abbrev RedLagSpace := ℝ × ℝ × ℝ × ℝ × ℝ

/-- Lift of a relabelling-invariant Lagrangian `L_red(x, y, Δ, x_t, y_t)` to `Jet3DSpace`. -/
def reducedLagrangianLift (L_red : RedLagSpace → ℝ) : Jet3DSpace → ℝ :=
  fun q ↦ L_red (q.2.1.1, q.2.1.2,
    q.2.2.1.1 * q.2.2.2.2.1 - q.2.2.1.2.1 * q.2.2.2.1,
    q.2.2.1.2.2, q.2.2.2.2.2)

/-- Reduced jet evaluation `(x, y, Δ, x_t, y_t)` at `(a, b, t)`. -/
noncomputable def redJet (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : RedLagSpace :=
  (x p, y p, jacDelta x y p, pdT x p, pdT y p)

/-- Partial derivative `∂L_red/∂x`. -/
noncomputable def redPartialX (L_red : RedLagSpace → ℝ) (r : RedLagSpace) : ℝ :=
  fderiv ℝ L_red r (1, 0, 0, 0, 0)
/-- Partial derivative `∂L_red/∂y`. -/
noncomputable def redPartialY (L_red : RedLagSpace → ℝ) (r : RedLagSpace) : ℝ :=
  fderiv ℝ L_red r (0, 1, 0, 0, 0)
/-- Partial derivative `∂L_red/∂Δ`. -/
noncomputable def redPartialDelta (L_red : RedLagSpace → ℝ) (r : RedLagSpace) : ℝ :=
  fderiv ℝ L_red r (0, 0, 1, 0, 0)
/-- Partial derivative `∂L_red/∂x_t`. -/
noncomputable def redPartialXt (L_red : RedLagSpace → ℝ) (r : RedLagSpace) : ℝ :=
  fderiv ℝ L_red r (0, 0, 0, 1, 0)
/-- Partial derivative `∂L_red/∂y_t`. -/
noncomputable def redPartialYt (L_red : RedLagSpace → ℝ) (r : RedLagSpace) : ℝ :=
  fderiv ℝ L_red r (0, 0, 0, 0, 1)

lemma reducedLagrangianLift_def (L_red : RedLagSpace → ℝ) (q : Jet3DSpace) :
    reducedLagrangianLift L_red q =
      L_red (q.2.1.1, q.2.1.2,
        q.2.2.1.1 * q.2.2.2.2.1 - q.2.2.1.2.1 * q.2.2.2.1,
        q.2.2.1.2.2, q.2.2.2.2.2) := by rfl
lemma redJet_def (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    redJet x y p = (x p, y p, jacDelta x y p, pdT x p, pdT y p) := by rfl
lemma redPartialX_def (L_red : RedLagSpace → ℝ) (r : RedLagSpace) :
    redPartialX L_red r = fderiv ℝ L_red r (1, 0, 0, 0, 0) := by rfl
lemma redPartialY_def (L_red : RedLagSpace → ℝ) (r : RedLagSpace) :
    redPartialY L_red r = fderiv ℝ L_red r (0, 1, 0, 0, 0) := by rfl
lemma redPartialDelta_def (L_red : RedLagSpace → ℝ) (r : RedLagSpace) :
    redPartialDelta L_red r = fderiv ℝ L_red r (0, 0, 1, 0, 0) := by rfl
lemma redPartialXt_def (L_red : RedLagSpace → ℝ) (r : RedLagSpace) :
    redPartialXt L_red r = fderiv ℝ L_red r (0, 0, 0, 1, 0) := by rfl
lemma redPartialYt_def (L_red : RedLagSpace → ℝ) (r : RedLagSpace) :
    redPartialYt L_red r = fderiv ℝ L_red r (0, 0, 0, 0, 1) := by rfl

lemma reducedLagrangianLift_jet3D (L_red : RedLagSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    reducedLagrangianLift L_red (jet3D x y p) = L_red (redJet x y p) := by
  simp only [reducedLagrangianLift_def, jet3D_def, redJet_def, jacDelta_def]

private noncomputable def redMapFDeriv (q : Jet3DSpace) : Jet3DSpace →L[ℝ] RedLagSpace :=
  let dp1 : Jet3DSpace →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _
  let dpx : Jet3DSpace →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _).comp dp1
  let dpd : Jet3DSpace →L[ℝ] (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) _).comp dp1
  let dpdx : Jet3DSpace →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)).comp dpd
  let dpdy : Jet3DSpace →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)).comp dpd
  let dxa : Jet3DSpace →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp dpdx
  let dxb : Jet3DSpace →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp dpdx)
  let dxt : Jet3DSpace →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp dpdx)
  let dya : Jet3DSpace →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp dpdy
  let dyb : Jet3DSpace →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp dpdy)
  let dyt : Jet3DSpace →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp dpdy)
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp dpx).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp dpx).prod
      (((q.2.2.1.1 • dyb + q.2.2.2.2.1 • dxa) -
        (q.2.2.1.2.1 • dya + q.2.2.2.1 • dxb)).prod (dxt.prod dyt)))

private lemma hasFDerivAt_redMap (q : Jet3DSpace) :
    HasFDerivAt (𝕜 := ℝ)
      (fun u : Jet3DSpace ↦
        (u.2.1.1, u.2.1.2,
          u.2.2.1.1 * u.2.2.2.2.1 - u.2.2.1.2.1 * u.2.2.2.1,
          u.2.2.1.2.2, u.2.2.2.2.2)) (redMapFDeriv q) q := by
  have hp1 : HasFDerivAt (fun u : Jet3DSpace ↦ u.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _) q := hasFDerivAt_snd
  have hpx := hasFDerivAt_fst.comp q hp1
  have hpd := hasFDerivAt_snd.comp q hp1
  have hpdx := hasFDerivAt_fst.comp q hpd
  have hpdy := hasFDerivAt_snd.comp q hpd
  have hxa := hasFDerivAt_fst.comp q hpdx
  have hxb := hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hpdx)
  have hxt := hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hpdx)
  have hya := hasFDerivAt_fst.comp q hpdy
  have hyb := hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hpdy)
  have hyt := hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hpdy)
  exact (hasFDerivAt_fst.comp q hpx).prodMk
    ((hasFDerivAt_snd.comp q hpx).prodMk
      (((hxa.mul hyb).sub (hxb.mul hya)).prodMk (hxt.prodMk hyt)))

private lemma redMapFDeriv_apply (q v : Jet3DSpace) :
    redMapFDeriv q v =
      (v.2.1.1, v.2.1.2,
        q.2.2.1.1 * v.2.2.2.2.1 + q.2.2.2.2.1 * v.2.2.1.1 -
          (q.2.2.1.2.1 * v.2.2.2.1 + q.2.2.2.1 * v.2.2.1.2.1),
        v.2.2.1.2.2, v.2.2.2.2.2) := by
  simp [redMapFDeriv]

/-- **Chain-rule partial derivatives of `L_red(x, y, Δ, x_t, y_t)`** (L273):
expresses all 11 jet partials of `reducedLagrangianLift L_red` in terms of `L_red`'s 5 partials. -/
theorem reduced_lagrangian_partials {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : DifferentiableAt ℝ L_red (redJet x y p)) :
    let L := reducedLagrangianLift L_red
    let r := redJet x y p
    swPartialA L (jet3D x y p) = 0 ∧
    swPartialB L (jet3D x y p) = 0 ∧
    swPartialT L (jet3D x y p) = 0 ∧
    swPartialX L (jet3D x y p) = redPartialX L_red r ∧
    swPartialY L (jet3D x y p) = redPartialY L_red r ∧
    swPartialXa L (jet3D x y p) = pdB y p * redPartialDelta L_red r ∧
    swPartialXb L (jet3D x y p) = -pdA y p * redPartialDelta L_red r ∧
    swPartialXt L (jet3D x y p) = redPartialXt L_red r ∧
    swPartialYa L (jet3D x y p) = -pdB x p * redPartialDelta L_red r ∧
    swPartialYb L (jet3D x y p) = pdA x p * redPartialDelta L_red r ∧
    swPartialYt L (jet3D x y p) = redPartialYt L_red r := by
  intro L r
  have hL' : DifferentiableAt ℝ L_red
      ((jet3D x y p).2.1.1, (jet3D x y p).2.1.2,
        (jet3D x y p).2.2.1.1 * (jet3D x y p).2.2.2.2.1 -
          (jet3D x y p).2.2.1.2.1 * (jet3D x y p).2.2.2.1,
        (jet3D x y p).2.2.1.2.2, (jet3D x y p).2.2.2.2.2) := by
    simpa only [redJet_def, jet3D_def, jacDelta_def] using hL
  have hc := hL'.hasFDerivAt.comp (jet3D x y p) (hasFDerivAt_redMap (jet3D x y p))
  have hL_comp : reducedLagrangianLift L_red =
      L_red ∘ (fun u : Jet3DSpace ↦
        (u.2.1.1, u.2.1.2,
          u.2.2.1.1 * u.2.2.2.2.1 - u.2.2.1.2.1 * u.2.2.2.1,
          u.2.2.1.2.2, u.2.2.2.2.2)) := rfl
  dsimp only [L]
  rw [hL_comp]
  simp only [swPartialA_def, swPartialB_def, swPartialT_def, swPartialX_def, swPartialY_def,
    swPartialXa_def, swPartialXb_def, swPartialXt_def, swPartialYa_def, swPartialYb_def,
    swPartialYt_def, hc.fderiv]
  have hL_pt : (x p, y p, pdA x p * pdB y p - pdB x p * pdA y p, pdT x p, pdT y p) =
      redJet x y p := by
    simp only [redJet_def, jacDelta_def]
  have hvec : ∀ c : ℝ, (0, 0, c, 0, 0) = c • ((0, 0, 1, 0, 0) : RedLagSpace) :=
    fun c ↦ by ext <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [r, ContinuousLinearMap.comp_apply, redMapFDeriv_apply,
        redPartialX_def, redPartialY_def, redPartialDelta_def,
        redPartialXt_def, redPartialYt_def, jet3D_def]
      rw [hL_pt]
      try rw [hvec, map_smul, smul_eq_mul]
      ring

private lemma pdA_eq_dirDeriv (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdA f p = dirDeriv3D f (1, 0, 0) p := by
  rw [pdA_def, dirDeriv3D_def]

private lemma pdB_eq_dirDeriv (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdB f p = dirDeriv3D f (0, 1, 0) p := by
  rw [pdB_def, dirDeriv3D_def]

private lemma pdT_eq_dirDeriv (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdT f p = dirDeriv3D f (0, 0, 1) p := by
  rw [pdT_def, dirDeriv3D_def]

private lemma pdA_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdA f = dirDeriv3D f (1, 0, 0) :=
  funext fun q ↦ pdA_eq_dirDeriv f q

private lemma pdB_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdB f = dirDeriv3D f (0, 1, 0) :=
  funext fun q ↦ pdB_eq_dirDeriv f q

private lemma pdT_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdT f = dirDeriv3D f (0, 0, 1) :=
  funext fun q ↦ pdT_eq_dirDeriv f q

private lemma jacDelta_eq_dirDeriv (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    jacDelta x y p = dirDeriv3D x (1, 0, 0) p * dirDeriv3D y (0, 1, 0) p -
      dirDeriv3D x (0, 1, 0) p * dirDeriv3D y (1, 0, 0) p := by
  rw [jacDelta_def, pdA_eq_dirDeriv, pdB_eq_dirDeriv, pdA_eq_dirDeriv, pdB_eq_dirDeriv]

private lemma redJet_continuousAt {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) :
    ContinuousAt (redJet x y) p := by
  have h1 : redJet x y = fun q ↦
      (x q, y q, dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
        dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q,
        dirDeriv3D x (0, 0, 1) q, dirDeriv3D y (0, 0, 1) q) := by
    ext q <;> simp only [redJet_def, jacDelta_eq_dirDeriv, pdT_eq_dirDeriv]
  rw [h1]
  exact (hx.differentiableAt (by decide)).continuousAt.prodMk
    ((hy.differentiableAt (by decide)).continuousAt.prodMk
      ((((diffAt_dirDeriv3D (1, 0, 0) hx).continuousAt.mul
          (diffAt_dirDeriv3D (0, 1, 0) hy).continuousAt).sub
        ((diffAt_dirDeriv3D (0, 1, 0) hx).continuousAt.mul
          (diffAt_dirDeriv3D (1, 0, 0) hy).continuousAt)).prodMk
        ((diffAt_dirDeriv3D (0, 0, 1) hx).continuousAt.prodMk
          (diffAt_dirDeriv3D (0, 0, 1) hy).continuousAt)))

private lemma reduced_el_identities {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ 1 L_red (redJet x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) :
    let L := reducedLagrangianLift L_red
    eulerLagrange3DX L x y p =
      redPartialX L_red (redJet x y p) -
        pdA (fun q ↦ pdB y q * redPartialDelta L_red (redJet x y q)) p -
        pdB (fun q ↦ -pdA y q * redPartialDelta L_red (redJet x y q)) p -
        pdT (fun q ↦ redPartialXt L_red (redJet x y q)) p ∧
    eulerLagrange3DY L x y p =
      redPartialY L_red (redJet x y p) -
        pdA (fun q ↦ -pdB x q * redPartialDelta L_red (redJet x y q)) p -
        pdB (fun q ↦ pdA x q * redPartialDelta L_red (redJet x y q)) p -
        pdT (fun q ↦ redPartialYt L_red (redJet x y q)) p := by
  intro L
  have hL_nhds : {r | ContDiffAt ℝ 1 L_red r} ∈ 𝓝 (redJet x y p) := hL.eventually (by decide)
  have hL_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ L_red (redJet x y q) :=
    (Filter.Tendsto.eventually (redJet_continuousAt hx hy) hL_nhds).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  obtain ⟨_, _, _, hpx, hpy, _, _, _, _, _, _⟩ :=
    reduced_lagrangian_partials (hL.differentiableAt one_ne_zero)
  have h1 : (fun q ↦ swPartialXa L (jet3D x y q)) =ᶠ[𝓝 p]
      fun q ↦ pdB y q * redPartialDelta L_red (redJet x y q) :=
    hL_ev.mono fun q hq ↦ (reduced_lagrangian_partials hq).2.2.2.2.2.1
  have h2 : (fun q ↦ swPartialXb L (jet3D x y q)) =ᶠ[𝓝 p]
      fun q ↦ -pdA y q * redPartialDelta L_red (redJet x y q) :=
    hL_ev.mono fun q hq ↦ (reduced_lagrangian_partials hq).2.2.2.2.2.2.1
  have h3 : (fun q ↦ swPartialXt L (jet3D x y q)) =ᶠ[𝓝 p]
      fun q ↦ redPartialXt L_red (redJet x y q) :=
    hL_ev.mono fun q hq ↦ (reduced_lagrangian_partials hq).2.2.2.2.2.2.2.1
  have h4 : (fun q ↦ swPartialYa L (jet3D x y q)) =ᶠ[𝓝 p]
      fun q ↦ -pdB x q * redPartialDelta L_red (redJet x y q) :=
    hL_ev.mono fun q hq ↦ (reduced_lagrangian_partials hq).2.2.2.2.2.2.2.2.1
  have h5 : (fun q ↦ swPartialYb L (jet3D x y q)) =ᶠ[𝓝 p]
      fun q ↦ pdA x q * redPartialDelta L_red (redJet x y q) :=
    hL_ev.mono fun q hq ↦ (reduced_lagrangian_partials hq).2.2.2.2.2.2.2.2.2.1
  have h6 : (fun q ↦ swPartialYt L (jet3D x y q)) =ᶠ[𝓝 p]
      fun q ↦ redPartialYt L_red (redJet x y q) :=
    hL_ev.mono fun q hq ↦ (reduced_lagrangian_partials hq).2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · simp only [L, eulerLagrange3DX_def, pdA_def, pdB_def, pdT_def,
      h1.fderiv_eq, h2.fderiv_eq, h3.fderiv_eq, hpx]
  · simp only [L, eulerLagrange3DY_def, pdA_def, pdB_def, pdT_def,
      h4.fderiv_eq, h5.fderiv_eq, h6.fderiv_eq, hpy]

private lemma redJet_dirDeriv_comp {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {v p : ℝ × ℝ × ℝ}
    (hL : DifferentiableAt ℝ L_red (redJet x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) :
    dirDeriv3D (fun q ↦ L_red (redJet x y q)) v p =
      redPartialX L_red (redJet x y p) * dirDeriv3D x v p +
      redPartialY L_red (redJet x y p) * dirDeriv3D y v p +
      redPartialDelta L_red (redJet x y p) * dirDeriv3D (jacDelta x y) v p +
      redPartialXt L_red (redJet x y p) * dirDeriv3D (pdT x) v p +
      redPartialYt L_red (redJet x y p) * dirDeriv3D (pdT y) v p := by
  have hL_at' : DifferentiableAt ℝ L_red
      ((jet3D x y p).2.1.1, (jet3D x y p).2.1.2,
        (jet3D x y p).2.2.1.1 * (jet3D x y p).2.2.2.2.1 -
          (jet3D x y p).2.2.1.2.1 * (jet3D x y p).2.2.2.1,
        (jet3D x y p).2.2.1.2.2, (jet3D x y p).2.2.2.2.2) := by
    simpa only [redJet_def, jet3D_def, jacDelta_def] using hL
  have hL_lift : DifferentiableAt ℝ (reducedLagrangianLift L_red) (jet3D x y p) :=
    hL_at'.comp (jet3D x y p) (hasFDerivAt_redMap (jet3D x y p)).differentiableAt
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx
  have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy
  have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have hΔ_fun : jacDelta x y =
      dirDeriv3D x (1, 0, 0) * dirDeriv3D y (0, 1, 0) -
        dirDeriv3D x (0, 1, 0) * dirDeriv3D y (1, 0, 0) :=
    funext fun q ↦ jacDelta_eq_dirDeriv x y q
  have hΔ_dir : dirDeriv3D (jacDelta x y) v p =
      dirDeriv3D (pdA x) v p * pdB y p + pdA x p * dirDeriv3D (pdB y) v p -
        (dirDeriv3D (pdB x) v p * pdA y p + pdB x p * dirDeriv3D (pdA y) v p) := by
    rw [hΔ_fun]
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hxa.hasFDerivAt.mul hyb.hasFDerivAt).sub (hxb.hasFDerivAt.mul hya.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def,
      pdA_fun_eq, pdB_fun_eq, pdA_def, pdB_def]
    ring
  have hparts := reduced_lagrangian_partials hL
  have hcomp := dirDeriv3D_lag_comp hL_lift hx hy (v := v)
  have hfun_eq : (fun q ↦ reducedLagrangianLift L_red (jet3D x y q)) =
      fun q ↦ L_red (redJet x y q) := funext fun q ↦ reducedLagrangianLift_jet3D L_red x y q
  rw [hfun_eq] at hcomp
  rw [hcomp, hΔ_dir, hparts.1, hparts.2.1, hparts.2.2.1, hparts.2.2.2.1, hparts.2.2.2.2.1,
    hparts.2.2.2.2.2.1, hparts.2.2.2.2.2.2.1, hparts.2.2.2.2.2.2.2.1,
    hparts.2.2.2.2.2.2.2.2.1, hparts.2.2.2.2.2.2.2.2.2.1, hparts.2.2.2.2.2.2.2.2.2.2]
  ring

private lemma smooth_linear_momentum_dir {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {v p : ℝ × ℝ × ℝ} (hv : v.2.2 = 0)
    (hL : ContDiffAt ℝ 1 L_red (redJet x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hpΔ : DifferentiableAt ℝ (fun q ↦ redPartialDelta L_red (redJet x y q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ redPartialXt L_red (redJet x y q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ redPartialYt L_red (redJet x y q)) p) :
    let L := reducedLagrangianLift L_red
    dirDeriv3D x v p * eulerLagrange3DX L x y p + dirDeriv3D y v p * eulerLagrange3DY L x y p =
      dirDeriv3D (fun q ↦ L_red (redJet x y q) -
        jacDelta x y q * redPartialDelta L_red (redJet x y q)) v p -
      pdT (fun q ↦ dirDeriv3D x v q * redPartialXt L_red (redJet x y q) +
        dirDeriv3D y v q * redPartialYt L_red (redJet x y q)) p := by
  intro L
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx
  have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy
  have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have hxv := diffAt_dirDeriv3D v hx
  have hyv := diffAt_dirDeriv3D v hy
  have hL_at := hL.differentiableAt one_ne_zero
  have hL_at' : DifferentiableAt ℝ L_red
      ((jet3D x y p).2.1.1, (jet3D x y p).2.1.2,
        (jet3D x y p).2.2.1.1 * (jet3D x y p).2.2.2.2.1 -
          (jet3D x y p).2.2.1.2.1 * (jet3D x y p).2.2.2.1,
        (jet3D x y p).2.2.1.2.2, (jet3D x y p).2.2.2.2.2) := by
    simpa only [redJet_def, jet3D_def, jacDelta_def] using hL_at
  have hL_lift : DifferentiableAt ℝ L (jet3D x y p) :=
    hL_at'.comp (jet3D x y p) (hasFDerivAt_redMap (jet3D x y p)).differentiableAt
  have hLj_d : DifferentiableAt ℝ (fun q ↦ L_red (redJet x y q)) p := by
    have hjet_eq : jet3D x y = fun q ↦
        (q, (x q, y q),
          (dirDeriv3D x (1, 0, 0) q, dirDeriv3D x (0, 1, 0) q, dirDeriv3D x (0, 0, 1) q),
          dirDeriv3D y (1, 0, 0) q, dirDeriv3D y (0, 1, 0) q, dirDeriv3D y (0, 0, 1) q) := by
      ext q <;> simp only [jet3D_def, pdA_eq_dirDeriv, pdB_eq_dirDeriv, pdT_eq_dirDeriv]
    have hjet_d : DifferentiableAt ℝ (jet3D x y) p := by
      rw [hjet_eq]
      exact differentiableAt_id.prodMk
        (((hx.differentiableAt (by decide)).prodMk (hy.differentiableAt (by decide))).prodMk
          ((hxa.prodMk (hxb.prodMk (diffAt_dirDeriv3D (0, 0, 1) hx))).prodMk
            (hya.prodMk (hyb.prodMk (diffAt_dirDeriv3D (0, 0, 1) hy)))))
    have h1 := hL_lift.comp p hjet_d
    have hfun : (L ∘ jet3D x y) = fun q ↦ L_red (redJet x y q) :=
      funext fun q ↦ reducedLagrangianLift_jet3D L_red x y q
    exact hfun ▸ h1
  have hΔ_fun : jacDelta x y =
      dirDeriv3D x (1, 0, 0) * dirDeriv3D y (0, 1, 0) -
        dirDeriv3D x (0, 1, 0) * dirDeriv3D y (1, 0, 0) :=
    funext fun q ↦ jacDelta_eq_dirDeriv x y q
  have hΔ_d : DifferentiableAt ℝ (jacDelta x y) p := by
    rw [hΔ_fun]; exact (hxa.mul hyb).sub (hxb.mul hya)
  obtain ⟨hELx, hELy⟩ := reduced_el_identities hL hx hy
  rw [hELx, hELy]
  have h1 : pdA (fun q ↦ pdB y q * redPartialDelta L_red (redJet x y q)) p =
      pdA (pdB y) p * redPartialDelta L_red (redJet x y p) +
        pdB y p * pdA (fun q ↦ redPartialDelta L_red (redJet x y q)) p := by
    simpa only [pdA_fun_eq, pdB_fun_eq] using dirDeriv3D_mul hyb hpΔ
  have h2 : pdB (fun q ↦ -pdA y q * redPartialDelta L_red (redJet x y q)) p =
      -pdB (pdA y) p * redPartialDelta L_red (redJet x y p) +
        -pdA y p * pdB (fun q ↦ redPartialDelta L_red (redJet x y q)) p := by
    have hfun : (fun q ↦ -pdA y q * redPartialDelta L_red (redJet x y q)) =
        (-dirDeriv3D y (1, 0, 0)) * (fun q ↦ redPartialDelta L_red (redJet x y q)) :=
      funext fun q ↦ by simp only [pdA_eq_dirDeriv, Pi.mul_apply, Pi.neg_apply]
    rw [pdB_eq_dirDeriv, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt (hya.hasFDerivAt.neg.mul hpΔ.hasFDerivAt)).trans ?_
    simp only [add_apply, neg_apply, Pi.neg_apply, smul_apply, smul_eq_mul, dirDeriv3D_def,
      pdA_fun_eq, pdA_def, pdB_def]
    ring
  have h3 : pdA (fun q ↦ -pdB x q * redPartialDelta L_red (redJet x y q)) p =
      -pdA (pdB x) p * redPartialDelta L_red (redJet x y p) +
        -pdB x p * pdA (fun q ↦ redPartialDelta L_red (redJet x y q)) p := by
    have hfun : (fun q ↦ -pdB x q * redPartialDelta L_red (redJet x y q)) =
        (-dirDeriv3D x (0, 1, 0)) * (fun q ↦ redPartialDelta L_red (redJet x y q)) :=
      funext fun q ↦ by simp only [pdB_eq_dirDeriv, Pi.mul_apply, Pi.neg_apply]
    rw [pdA_eq_dirDeriv, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt (hxb.hasFDerivAt.neg.mul hpΔ.hasFDerivAt)).trans ?_
    simp only [add_apply, neg_apply, Pi.neg_apply, smul_apply, smul_eq_mul, dirDeriv3D_def,
      pdB_fun_eq, pdA_def, pdB_def]
    ring
  have h4 : pdB (fun q ↦ pdA x q * redPartialDelta L_red (redJet x y q)) p =
      pdB (pdA x) p * redPartialDelta L_red (redJet x y p) +
        pdA x p * pdB (fun q ↦ redPartialDelta L_red (redJet x y q)) p := by
    simpa only [pdA_fun_eq, pdB_fun_eq] using dirDeriv3D_mul hxa hpΔ
  have h5 : dirDeriv3D (fun q ↦ L_red (redJet x y q) -
        jacDelta x y q * redPartialDelta L_red (redJet x y q)) v p =
      dirDeriv3D (fun q ↦ L_red (redJet x y q)) v p -
        (dirDeriv3D (jacDelta x y) v p * redPartialDelta L_red (redJet x y p) +
          jacDelta x y p * dirDeriv3D (fun q ↦ redPartialDelta L_red (redJet x y q)) v p) := by
    refine (dirDeriv3D_eq_of_hasFDerivAt
      (hLj_d.hasFDerivAt.sub (hΔ_d.hasFDerivAt.mul hpΔ.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def]; ring
  have h6 : pdT (fun q ↦ dirDeriv3D x v q * redPartialXt L_red (redJet x y q) +
        dirDeriv3D y v q * redPartialYt L_red (redJet x y q)) p =
      (pdT (dirDeriv3D x v) p * redPartialXt L_red (redJet x y p) +
        dirDeriv3D x v p * pdT (fun q ↦ redPartialXt L_red (redJet x y q)) p) +
      (pdT (dirDeriv3D y v) p * redPartialYt L_red (redJet x y p) +
        dirDeriv3D y v p * pdT (fun q ↦ redPartialYt L_red (redJet x y q)) p) := by
    have hfun : (fun q ↦ dirDeriv3D x v q * redPartialXt L_red (redJet x y q) +
        dirDeriv3D y v q * redPartialYt L_red (redJet x y q)) =
        dirDeriv3D x v * (fun q ↦ redPartialXt L_red (redJet x y q)) +
        dirDeriv3D y v * (fun q ↦ redPartialYt L_red (redJet x y q)) := rfl
    rw [pdT_eq_dirDeriv, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt ((hxv.hasFDerivAt.mul hpxt.hasFDerivAt).add
      (hyv.hasFDerivAt.mul hpyt.hasFDerivAt))).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def, pdT_def]; ring
  have hcx : pdT (dirDeriv3D x v) p = dirDeriv3D (pdT x) v p := by
    simpa only [pdT_fun_eq] using dirDeriv3D_comm hx
  have hcy : pdT (dirDeriv3D y v) p = dirDeriv3D (pdT y) v p := by
    simpa only [pdT_fun_eq] using dirDeriv3D_comm hy
  rw [h1, h2, h3, h4, h5, h6, hcx, hcy, redJet_dirDeriv_comp hL_at hx hy (v := v),
    pdA_comm_pdB hx, pdA_comm_pdB hy]
  have hv_split : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp [hv]
  have hlin : ∀ Lf : ℝ × ℝ × ℝ →L[ℝ] ℝ, Lf v = v.1 * Lf (1, 0, 0) + v.2.1 * Lf (0, 1, 0) :=
    fun Lf ↦ by
      calc Lf v = Lf (v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0)) := by rw [← hv_split]
        _ = v.1 * Lf (1, 0, 0) + v.2.1 * Lf (0, 1, 0) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [jacDelta_def, pdA_def, pdB_def, pdT_def, dirDeriv3D_def]
  rw [hlin (fderiv ℝ x p), hlin (fderiv ℝ y p),
    hlin (fderiv ℝ (fun q ↦ redPartialDelta L_red (redJet x y q)) p)]
  ring

/-- **Repaired Smooth Linear Momentum Identity in `a`** (L283):
`x_a E^x + y_a E^y = D_a (L - Δ ∂L/∂Δ) - D_t (x_a ∂L/∂x_t + y_a ∂L/∂y_t)`. -/
theorem smooth_linear_momentum_a {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ 1 L_red (redJet x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hpΔ : DifferentiableAt ℝ (fun q ↦ redPartialDelta L_red (redJet x y q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ redPartialXt L_red (redJet x y q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ redPartialYt L_red (redJet x y q)) p) :
    let L := reducedLagrangianLift L_red
    pdA x p * eulerLagrange3DX L x y p + pdA y p * eulerLagrange3DY L x y p =
      pdA (fun q ↦ L_red (redJet x y q) -
        jacDelta x y q * redPartialDelta L_red (redJet x y q)) p -
      pdT (fun q ↦ pdA x q * redPartialXt L_red (redJet x y q) +
        pdA y q * redPartialYt L_red (redJet x y q)) p := by
  simpa only [pdA_eq_dirDeriv] using
    smooth_linear_momentum_dir (v := (1, 0, 0)) rfl hL hx hy hpΔ hpxt hpyt

/-- **Repaired Smooth Linear Momentum Identity in `b`** (L285):
`x_b E^x + y_b E^y = D_b (L - Δ ∂L/∂Δ) - D_t (x_b ∂L/∂x_t + y_b ∂L/∂y_t)`. -/
theorem smooth_linear_momentum_b {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ 1 L_red (redJet x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hpΔ : DifferentiableAt ℝ (fun q ↦ redPartialDelta L_red (redJet x y q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ redPartialXt L_red (redJet x y q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ redPartialYt L_red (redJet x y q)) p) :
    let L := reducedLagrangianLift L_red
    pdB x p * eulerLagrange3DX L x y p + pdB y p * eulerLagrange3DY L x y p =
      pdB (fun q ↦ L_red (redJet x y q) -
        jacDelta x y q * redPartialDelta L_red (redJet x y q)) p -
      pdT (fun q ↦ pdB x q * redPartialXt L_red (redJet x y q) +
        pdB y q * redPartialYt L_red (redJet x y q)) p := by
  simpa only [pdB_eq_dirDeriv] using
    smooth_linear_momentum_dir (v := (0, 1, 0)) rfl hL hx hy hpΔ hpxt hpyt

private lemma contDiffAt_redPartial {L_red : RedLagSpace → ℝ} {r : RedLagSpace}
    (hL : ContDiffAt ℝ 3 L_red r) (v : RedLagSpace) :
    ContDiffAt ℝ 2 (fun u ↦ fderiv ℝ L_red u v) r :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp r (hL.fderiv_right (by decide))

private lemma contDiffAt_redJet {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 3 x p) (hy : ContDiffAt ℝ 3 y p) :
    ContDiffAt ℝ 2 (redJet x y) p := by
  have h1 : redJet x y = fun q ↦
      (x q, y q, dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
        dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q,
        dirDeriv3D x (0, 0, 1) q, dirDeriv3D y (0, 0, 1) q) := by
    ext q <;> simp only [redJet_def, jacDelta_eq_dirDeriv, pdT_eq_dirDeriv]
  rw [h1]
  exact (hx.of_le (by decide)).prodMk ((hy.of_le (by decide)).prodMk
    ((((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
      ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))).prodMk
      ((contDiffAt_dirDeriv3D (0, 0, 1) hx).prodMk (contDiffAt_dirDeriv3D (0, 0, 1) hy))))

/-- **Smooth Potential Vorticity Conservation by Cross-Differentiation**
(`\label{potvortsmoothone}`, L288): on Euler–Lagrange solutions of `L_red(x, y, Δ, x_t, y_t)`,
cross-differentiating the linear momenta identities eliminates `L - Δ ∂L/∂Δ` and yields
`D_t (D_b (x_a L_{xt} + y_a L_{yt}) - D_a (x_b L_{xt} + y_b L_{yt})) = 0`. -/
theorem potvortsmoothone {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ 3 L_red (redJet x y p))
    (hx : ContDiffAt ℝ 3 x p) (hy : ContDiffAt ℝ 3 y p)
    (hELx : ∀ᶠ q in 𝓝 p, eulerLagrange3DX (reducedLagrangianLift L_red) x y q = 0)
    (hELy : ∀ᶠ q in 𝓝 p, eulerLagrange3DY (reducedLagrangianLift L_red) x y q = 0) :
    pdT (fun q ↦
      pdB (fun r ↦ pdA x r * redPartialXt L_red (redJet x y r) +
        pdA y r * redPartialYt L_red (redJet x y r)) q -
      pdA (fun r ↦ pdB x r * redPartialXt L_red (redJet x y r) +
        pdB y r * redPartialYt L_red (redJet x y r)) q) p = 0 := by
  let H : ℝ × ℝ × ℝ → ℝ := fun q ↦
    L_red (redJet x y q) - jacDelta x y q * redPartialDelta L_red (redJet x y q)
  let Ma : ℝ × ℝ × ℝ → ℝ := fun q ↦
    pdA x q * redPartialXt L_red (redJet x y q) + pdA y q * redPartialYt L_red (redJet x y q)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun q ↦
    pdB x q * redPartialXt L_red (redJet x y q) + pdB y q * redPartialYt L_red (redJet x y q)
  have hjet2 := contDiffAt_redJet hx hy
  have hpΔ2 := (contDiffAt_redPartial hL (0, 0, 1, 0, 0)).comp p hjet2
  have hpxt2 := (contDiffAt_redPartial hL (0, 0, 0, 1, 0)).comp p hjet2
  have hpyt2 := (contDiffAt_redPartial hL (0, 0, 0, 0, 1)).comp p hjet2
  have hH_eq : H = fun q ↦ (L_red ∘ redJet x y) q -
      (dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
        dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q) *
        ((fun u ↦ fderiv ℝ L_red u (0, 0, 1, 0, 0)) ∘ redJet x y) q :=
    funext fun q ↦ by
      simp only [H, jacDelta_eq_dirDeriv, redPartialDelta_def, Function.comp_apply]
  have hMa_eq : Ma = fun q ↦
      dirDeriv3D x (1, 0, 0) q * ((fun u ↦ fderiv ℝ L_red u (0, 0, 0, 1, 0)) ∘ redJet x y) q +
      dirDeriv3D y (1, 0, 0) q * ((fun u ↦ fderiv ℝ L_red u (0, 0, 0, 0, 1)) ∘ redJet x y) q :=
    funext fun q ↦ by
      simp only [Ma, pdA_eq_dirDeriv, redPartialXt_def, redPartialYt_def, Function.comp_apply]
  have hMb_eq : Mb = fun q ↦
      dirDeriv3D x (0, 1, 0) q * ((fun u ↦ fderiv ℝ L_red u (0, 0, 0, 1, 0)) ∘ redJet x y) q +
      dirDeriv3D y (0, 1, 0) q * ((fun u ↦ fderiv ℝ L_red u (0, 0, 0, 0, 1)) ∘ redJet x y) q :=
    funext fun q ↦ by
      simp only [Mb, pdB_eq_dirDeriv, redPartialXt_def, redPartialYt_def, Function.comp_apply]
  have hH2 : ContDiffAt ℝ 2 H p := by
    rw [hH_eq]
    exact ((hL.of_le (by decide)).comp p hjet2).sub
      ((((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
        ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))).mul hpΔ2)
  have hMa2 : ContDiffAt ℝ 2 Ma p := by
    rw [hMa_eq]
    exact ((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul hpxt2).add
      ((contDiffAt_dirDeriv3D (1, 0, 0) hy).mul hpyt2)
  have hMb2 : ContDiffAt ℝ 2 Mb p := by
    rw [hMb_eq]
    exact ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul hpxt2).add
      ((contDiffAt_dirDeriv3D (0, 1, 0) hy).mul hpyt2)
  have hL1 : ContDiffAt ℝ 1 L_red (redJet x y p) := hL.of_le (by decide)
  have hx2 : ContDiffAt ℝ 2 x p := hx.of_le (by decide)
  have hy2 : ContDiffAt ℝ 2 y p := hy.of_le (by decide)
  have hL_nhds : {r | ContDiffAt ℝ 1 L_red r} ∈ 𝓝 (redJet x y p) := hL1.eventually (by decide)
  have hL_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 L_red (redJet x y q) :=
    (ContinuousAt.tendsto (redJet_continuousAt hx2 hy2) hL_nhds)
  have hx_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 x q := hx2.eventually (by decide)
  have hy_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 y q := hy2.eventually (by decide)
  have hpΔ_ev := (hpΔ2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have hpxt_ev := (hpxt2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have hpyt_ev := (hpyt2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have hmA_ev : pdA H =ᶠ[𝓝 p] pdT Ma := by
    filter_upwards [hL_ev, hx_ev, hy_ev, hpΔ_ev, hpxt_ev, hpyt_ev, hELx, hELy] with
      q hLq hxq hyq hpΔq hpxtq hpytq hExq hEyq
    have hm : pdA x q * eulerLagrange3DX (reducedLagrangianLift L_red) x y q +
        pdA y q * eulerLagrange3DY (reducedLagrangianLift L_red) x y q = pdA H q - pdT Ma q :=
      smooth_linear_momentum_a hLq hxq hyq hpΔq hpxtq hpytq
    rw [hExq, hEyq, mul_zero, mul_zero, add_zero] at hm
    linarith
  have hmB_ev : pdB H =ᶠ[𝓝 p] pdT Mb := by
    filter_upwards [hL_ev, hx_ev, hy_ev, hpΔ_ev, hpxt_ev, hpyt_ev, hELx, hELy] with
      q hLq hxq hyq hpΔq hpxtq hpytq hExq hEyq
    have hm : pdB x q * eulerLagrange3DX (reducedLagrangianLift L_red) x y q +
        pdB y q * eulerLagrange3DY (reducedLagrangianLift L_red) x y q = pdB H q - pdT Mb q :=
      smooth_linear_momentum_b hLq hxq hyq hpΔq hpxtq hpytq
    rw [hExq, hEyq, mul_zero, mul_zero, add_zero] at hm
    linarith
  have hstep1 : pdB (pdA H) p = pdB (pdT Ma) p := by simp only [pdB_def, hmA_ev.fderiv_eq]
  have hstep2 : pdA (pdB H) p = pdA (pdT Mb) p := by simp only [pdA_def, hmB_ev.fderiv_eq]
  have hcomm_eq : pdT (pdB Ma) p = pdT (pdA Mb) p := by
    rw [← pdB_comm_pdT hMa2, ← hstep1, ← pdA_comm_pdB hH2, hstep2, pdA_comm_pdT hMb2]
  have hsub := dirDeriv3D_sub (v := (0, 0, 1))
    (diffAt_dirDeriv3D (0, 1, 0) hMa2) (diffAt_dirDeriv3D (1, 0, 0) hMb2)
  have hsub' : pdT (fun q ↦ pdB Ma q - pdA Mb q) p = pdT (pdB Ma) p - pdT (pdA Mb) p := by
    simpa only [pdA_fun_eq, pdB_fun_eq, pdT_fun_eq] using hsub
  linarith

/-- Algebraic curl identity relating label-space cross-differentiation to physical-space
invariant curl (`\label{invDiffOps}`, L288–290):
`D_b(x_a P + y_a R) - D_a(x_b P + y_b R) = Δ * (∂_y^{inv} P - ∂_x^{inv} R)`. -/
theorem label_curl_eq_jacDelta_invCurl {x y P R : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hP : DifferentiableAt ℝ P p) (hR : DifferentiableAt ℝ R p)
    (hΔ : jacDelta x y p ≠ 0) :
    pdB (fun q ↦ pdA x q * P q + pdA y q * R q) p -
      pdA (fun q ↦ pdB x q * P q + pdB y q * R q) p =
      jacDelta x y p * (invDerivY x y P p - invDerivX x y R p) := by
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx
  have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy
  have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have h1 : pdB (fun q ↦ pdA x q * P q + pdA y q * R q) p =
      (pdB (pdA x) p * P p + pdA x p * pdB P p) +
        (pdB (pdA y) p * R p + pdA y p * pdB R p) := by
    have hfun : (fun q ↦ pdA x q * P q + pdA y q * R q) =
        dirDeriv3D x (1, 0, 0) * P + dirDeriv3D y (1, 0, 0) * R :=
      funext fun q ↦ by simp only [pdA_eq_dirDeriv, Pi.add_apply, Pi.mul_apply]
    rw [pdB_eq_dirDeriv, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hxa.hasFDerivAt.mul hP.hasFDerivAt).add (hya.hasFDerivAt.mul hR.hasFDerivAt))).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def, pdA_fun_eq, pdA_def, pdB_def]
    ring
  have h2 : pdA (fun q ↦ pdB x q * P q + pdB y q * R q) p =
      (pdA (pdB x) p * P p + pdB x p * pdA P p) +
        (pdA (pdB y) p * R p + pdB y p * pdA R p) := by
    have hfun : (fun q ↦ pdB x q * P q + pdB y q * R q) =
        dirDeriv3D x (0, 1, 0) * P + dirDeriv3D y (0, 1, 0) * R :=
      funext fun q ↦ by simp only [pdB_eq_dirDeriv, Pi.add_apply, Pi.mul_apply]
    rw [pdA_eq_dirDeriv, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hxb.hasFDerivAt.mul hP.hasFDerivAt).add (hyb.hasFDerivAt.mul hR.hasFDerivAt))).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def, pdB_fun_eq, pdA_def, pdB_def]
    ring
  rw [h1, h2, pdA_comm_pdB hx, pdA_comm_pdB hy]
  simp only [invDerivX_def, invDerivY_def, jacDelta_def]
  have hΔ' : pdA x p * pdB y p - pdB x p * pdA y p ≠ 0 := by
    simpa only [jacDelta_def] using hΔ
  rw [div_sub_div_same, ← mul_div_assoc, mul_div_cancel_left₀ _ hΔ']
  ring

/-- **Repaired Invariant-Operator Potential Vorticity Conservation Law**
(`\label{potvortsmoothoneTWO}`, L290, 294): restoring the missing Jacobian factor `Δ`,
`D_t (Δ * (∂_y^{inv} L_{xt} - ∂_x^{inv} L_{yt})) = 0` on Euler–Lagrange solutions. -/
theorem potvortsmoothoneTWO {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ 3 L_red (redJet x y p))
    (hx : ContDiffAt ℝ 3 x p) (hy : ContDiffAt ℝ 3 y p)
    (hΔ : jacDelta x y p ≠ 0)
    (hELx : ∀ᶠ q in 𝓝 p, eulerLagrange3DX (reducedLagrangianLift L_red) x y q = 0)
    (hELy : ∀ᶠ q in 𝓝 p, eulerLagrange3DY (reducedLagrangianLift L_red) x y q = 0) :
    pdT (fun q ↦ jacDelta x y q *
      (invDerivY x y (fun r ↦ redPartialXt L_red (redJet x y r)) q -
       invDerivX x y (fun r ↦ redPartialYt L_red (redJet x y r)) q)) p = 0 := by
  let P : ℝ × ℝ × ℝ → ℝ := fun r ↦ redPartialXt L_red (redJet x y r)
  let R : ℝ × ℝ × ℝ → ℝ := fun r ↦ redPartialYt L_red (redJet x y r)
  have hjet2 := contDiffAt_redJet hx hy
  have hP2 := (contDiffAt_redPartial hL (0, 0, 0, 1, 0)).comp p hjet2
  have hR2 := (contDiffAt_redPartial hL (0, 0, 0, 0, 1)).comp p hjet2
  have hx2 : ContDiffAt ℝ 2 x p := hx.of_le (by decide)
  have hy2 : ContDiffAt ℝ 2 y p := hy.of_le (by decide)
  have hΔ_eq : jacDelta x y = fun q ↦
      dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
        dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q :=
    funext fun q ↦ jacDelta_eq_dirDeriv x y q
  have hΔ_cont : ContinuousAt (jacDelta x y) p := by
    rw [hΔ_eq]
    exact (((diffAt_dirDeriv3D (1, 0, 0) hx2).continuousAt.mul
      (diffAt_dirDeriv3D (0, 1, 0) hy2).continuousAt).sub
      ((diffAt_dirDeriv3D (0, 1, 0) hx2).continuousAt.mul
        (diffAt_dirDeriv3D (1, 0, 0) hy2).continuousAt))
  have hcurl_ev :
      (fun q ↦ pdB (fun r ↦ pdA x r * P r + pdA y r * R r) q -
        pdA (fun r ↦ pdB x r * P r + pdB y r * R r) q) =ᶠ[𝓝 p]
      fun q ↦ jacDelta x y q * (invDerivY x y P q - invDerivX x y R q) := by
    filter_upwards [hx2.eventually (by decide), hy2.eventually (by decide),
      (hP2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      (hR2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      hΔ_cont.eventually_ne hΔ] with q hxq hyq hPq hRq hΔq
    exact label_curl_eq_jacDelta_invCurl hxq hyq hPq hRq hΔq
  have hpv1 := potvortsmoothone hL hx hy hELx hELy
  have hfd_eq : pdT (fun q ↦ pdB (fun r ↦ pdA x r * P r + pdA y r * R r) q -
      pdA (fun r ↦ pdB x r * P r + pdB y r * R r) q) p =
      pdT (fun q ↦ jacDelta x y q * (invDerivY x y P q - invDerivX x y R q)) p := by
    simp only [pdT_def, hcurl_ev.fderiv_eq]
  rw [hfd_eq] at hpv1
  exact hpv1

/-- **Joint Non-Vacuity Witness for Smooth Potential Vorticity Conservation**:
for `L_red(x, y, Δ, x_t, y_t) = (x_t^2 + y_t^2) / 2 - y * x_t` and the rotating, stretching
flow `x(a, b, t) = a * (1 + sin t)`, `y(a, b, t) = a * cos t + b` at `p = (0, 0, 0)`:
`Δ(p) = 1 ≠ 0`, `E^x = 0` and `E^y = 0` everywhere on `ℝ³`, and `potvortsmoothoneTWO` holds. -/
theorem rotating_shallow_water_pv_witness :
    let L_red : RedLagSpace → ℝ := fun r ↦
      (r.2.2.2.1 ^ 2 + r.2.2.2.2 ^ 2) / 2 - r.2.1 * r.2.2.2.1
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * (1 + Real.sin q.2.2)
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * Real.cos q.2.2 + q.2.1
    jacDelta x y (0, 0, 0) = 1 ∧
    (∀ q, eulerLagrange3DX (reducedLagrangianLift L_red) x y q = 0) ∧
    (∀ q, eulerLagrange3DY (reducedLagrangianLift L_red) x y q = 0) ∧
    pdT (fun q ↦ jacDelta x y q *
      (invDerivY x y (fun r ↦ redPartialXt L_red (redJet x y r)) q -
       invDerivX x y (fun r ↦ redPartialYt L_red (redJet x y r)) q)) (0, 0, 0) = 0 := by
  intro L_red x y
  have hL_smooth : ContDiff ℝ 3 L_red := by dsimp [L_red]; fun_prop
  have hx_smooth : ContDiff ℝ 3 x := by dsimp [x]; fun_prop
  have hy_smooth : ContDiff ℝ 3 y := by dsimp [y]; fun_prop
  have hsin_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.sin r.2.2)
      (Real.cos q.2.2 •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
    intro q
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t) (Real.cos q.2.2) q.2.2 :=
      Real.hasDerivAt_sin q.2.2
    exact h1.comp_hasFDerivAt q (hasFDerivAt_projT q)
  have hcos_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.cos r.2.2)
      ((-Real.sin q.2.2) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
    intro q
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t) (-Real.sin q.2.2) q.2.2 :=
      Real.hasDerivAt_cos q.2.2
    exact h1.comp_hasFDerivAt q (hasFDerivAt_projT q)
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
  have hΔ_all : ∀ q, jacDelta x y q = 1 + Real.sin q.2.2 := fun q ↦ by
    simp [jacDelta_def, hxa, hxb, hya, hyb]
  have hΔ0 : jacDelta x y (0, 0, 0) = 1 := by simp [hΔ_all]
  have hL_fd : ∀ r : RedLagSpace, HasFDerivAt L_red _ r := fun r ↦ by
    have hs1 : HasFDerivAt (fun s : RedLagSpace ↦ s.2)
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)) r := hasFDerivAt_snd
    have hs2 : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))) r := hasFDerivAt_snd.comp r hs1
    have hs3 : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)))) r := hasFDerivAt_snd.comp r hs2
    have hy_r : HasFDerivAt (fun s : RedLagSpace ↦ s.2.1) _ r := hasFDerivAt_fst.comp r hs1
    have hxt_r : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2.1) _ r := hasFDerivAt_fst.comp r hs3
    have hyt_r : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2.2) _ r := hasFDerivAt_snd.comp r hs3
    exact (((hxt_r.pow 2).add (hyt_r.pow 2)).mul_const ((2 : ℝ)⁻¹)).sub (hy_r.mul hxt_r)
  have hrx : ∀ r, redPartialX L_red r = 0 := fun r ↦ by simp [redPartialX_def, (hL_fd r).fderiv]
  have hry : ∀ r, redPartialY L_red r = -r.2.2.2.1 := fun r ↦ by
    simp [redPartialY_def, (hL_fd r).fderiv]
  have hrΔ : ∀ r, redPartialDelta L_red r = 0 := fun r ↦ by
    simp [redPartialDelta_def, (hL_fd r).fderiv]
  have hrxt : ∀ r, redPartialXt L_red r = r.2.2.2.1 - r.2.1 := fun r ↦ by
    simp [redPartialXt_def, (hL_fd r).fderiv]
  have hryt : ∀ r, redPartialYt L_red r = r.2.2.2.2 := fun r ↦ by
    simp [redPartialYt_def, (hL_fd r).fderiv]
  have hELx_all : ∀ q, eulerLagrange3DX (reducedLagrangianLift L_red) x y q = 0 := by
    intro q
    obtain ⟨hEx, _⟩ := reduced_el_identities (p := q) (hL_smooth.contDiffAt.of_le (by decide))
      (hx_smooth.contDiffAt.of_le (by decide)) (hy_smooth.contDiffAt.of_le (by decide))
    have h0a : (fun s ↦ pdB y s * redPartialDelta L_red (redJet x y s)) = fun _ ↦ 0 :=
      funext fun s ↦ by simp [hrΔ]
    have h0b : (fun s ↦ -pdA y s * redPartialDelta L_red (redJet x y s)) = fun _ ↦ 0 :=
      funext fun s ↦ by simp [hrΔ]
    have hxt_fun : (fun s ↦ redPartialXt L_red (redJet x y s)) = fun s ↦ -s.2.1 :=
      funext fun s ↦ by simp [hrxt, redJet_def, hxt, y]
    have hxt_t : pdT (fun s ↦ redPartialXt L_red (redJet x y s)) q = 0 := by
      have hfd : fderiv ℝ (fun s : ℝ × ℝ × ℝ ↦ -s.2.1) q = _ := (hasFDerivAt_projB q).neg.fderiv
      rw [hxt_fun, pdT_def, hfd]
      simp
    rw [hEx, hrx, h0a, h0b, hxt_t]
    simp [pdA_def, pdB_def]
  have hELy_all : ∀ q, eulerLagrange3DY (reducedLagrangianLift L_red) x y q = 0 := by
    intro q
    obtain ⟨_, hEy⟩ := reduced_el_identities (p := q) (hL_smooth.contDiffAt.of_le (by decide))
      (hx_smooth.contDiffAt.of_le (by decide)) (hy_smooth.contDiffAt.of_le (by decide))
    have h0a : (fun s ↦ -pdB x s * redPartialDelta L_red (redJet x y s)) = fun _ ↦ 0 :=
      funext fun s ↦ by simp [hrΔ]
    have h0b : (fun s ↦ pdA x s * redPartialDelta L_red (redJet x y s)) = fun _ ↦ 0 :=
      funext fun s ↦ by simp [hrΔ]
    have hyt_fun : (fun s ↦ redPartialYt L_red (redJet x y s)) =
        fun s ↦ -(s.1 * Real.sin s.2.2) :=
      funext fun s ↦ by simp [hryt, redJet_def, hyt]
    have hyt_t : pdT (fun s ↦ redPartialYt L_red (redJet x y s)) q = -(q.1 * Real.cos q.2.2) := by
      have hfd : fderiv ℝ (fun s : ℝ × ℝ × ℝ ↦ -(s.1 * Real.sin s.2.2)) q = _ :=
        ((hasFDerivAt_projA q).mul (hsin_fd q)).neg.fderiv
      rw [hyt_fun, pdT_def, hfd]
      simp
    rw [hEy, hry, redJet_def, hxt, h0a, h0b, hyt_t]
    simp [pdA_def, pdB_def]
  refine ⟨hΔ0, hELx_all, hELy_all, ?_⟩
  exact potvortsmoothoneTWO hL_smooth.contDiffAt hx_smooth.contDiffAt hy_smooth.contDiffAt
    (by rw [hΔ0]; exact one_ne_zero)
    (Eventually.of_forall hELx_all) (Eventually.of_forall hELy_all)

end ReducedPotentialVorticity

end Papers.arxiv_2304_10913
