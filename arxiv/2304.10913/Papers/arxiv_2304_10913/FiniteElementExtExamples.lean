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

public import Papers.arxiv_2304_10913.FiniteElementExtPV

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Extended 4-Field Finite Element PV Applications: Salmon and Hydon Lagrangians

Specialization of the Section 3 (line 546) extended 4-field Finite Element potential vorticity
identities and weak-to-strong equivalences to the potential-form examples of Subsection 2.2 from
Elizabeth L. Mansfield, *On discrete analogues of potential vorticity for variational shallow water
systems* (`arXiv:2304.10913v1`, `PotVortPrePr-FEMv2.tex`), proved unconditionally under standard
Lean axioms:

1. **Extended Reduced Lagrangians (`salmonExtRed`, `hydonExtRed`)**:
   9-variable reduced formulations on `ExtRedLagSpace` whose jet lifts equal
   `salmonLagrangian` and `hydonLagrangian`.
2. **Example 1: Salmon Rotating Shallow Water FE Identities & Weak↔Strong Equivalence**:
   `salmon_fe_relabelling_pv_continuum_limit` and `salmon_fe_pv_weak_iff_swPV` relating the
   4-field semi-discrete FE identity directly to conservation of shallow water potential vorticity
   `swPotentialVorticity`.
3. **Example 2: Hydon Semi-Geostrophic FE Identities & Weak↔Strong Equivalence**:
   `hydon_fe_relabelling_pv_continuum_limit` and `hydon_fe_pv_weak_iff_sgPV` relating the
   4-field semi-discrete FE identity directly to conservation of semi-geostrophic potential
   vorticity `sgPotentialVorticity`.
4. **Joint Non-Vacuity Witness (`fe_ext_relabelling_pv_witness`)**:
   Verified on `FiniteElement.refSimplex 2` for Hydon's Lagrangian on the exact parabolic shear
   flow with `φ(a, b) = a`.

## Main declarations

* `Papers.arxiv_2304_10913.salmonExtRed`,
  `Papers.arxiv_2304_10913.extRedLagrangianLift_salmonExtRed`,
  `Papers.arxiv_2304_10913.hydonExtRed`,
  `Papers.arxiv_2304_10913.extRedLagrangianLift_hydonExtRed`.
* `Papers.arxiv_2304_10913.salmon_fe_relabelling_pv_continuum_limit`,
  `Papers.arxiv_2304_10913.salmon_fe_pv_weak_iff_swPV`.
* `Papers.arxiv_2304_10913.hydon_fe_relabelling_pv_continuum_limit`,
  `Papers.arxiv_2304_10913.hydon_fe_pv_weak_iff_sgPV`.
* `Papers.arxiv_2304_10913.fe_ext_relabelling_pv_witness`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Section 3, line 546: `salmonExtRed`,
    `salmon_fe_relabelling_pv_continuum_limit`, `salmon_fe_pv_weak_iff_swPV`.
  * Section 3, line 546: `hydonExtRed`,
    `hydon_fe_relabelling_pv_continuum_limit`, `hydon_fe_pv_weak_iff_sgPV`,
    `fe_ext_relabelling_pv_witness`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Extended Reduced Formulations of Salmon and Hydon Lagrangians -/

section ExtendedLagrangians

/-- Extended reduced-space formulation of Salmon's first-order shallow water Lagrangian
(`\label{eq:6.1}`, Section 2.2 / Section 3 line 546):
`(u - R(x,y)) x_t + (v + P(x,y)) y_t - (1/2)(u^2 + v^2 + g / Δ)`. -/
noncomputable def salmonExtRed (g : ℝ) (P R : ℝ × ℝ → ℝ) (s : ExtRedLagSpace) : ℝ :=
  (s.2.2.2.2.2.1 - R (s.1, s.2.1)) * s.2.2.2.1 +
    (s.2.2.2.2.2.2.1 + P (s.1, s.2.1)) * s.2.2.2.2.1 -
    (1 / 2 : ℝ) * (s.2.2.2.2.2.1 ^ 2 + s.2.2.2.2.2.2.1 ^ 2 + g * s.2.2.1⁻¹)

lemma salmonExtRed_def (g : ℝ) (P R : ℝ × ℝ → ℝ) (s : ExtRedLagSpace) :
    salmonExtRed g P R s =
      (s.2.2.2.2.2.1 - R (s.1, s.2.1)) * s.2.2.2.1 +
        (s.2.2.2.2.2.2.1 + P (s.1, s.2.1)) * s.2.2.2.2.1 -
        (1 / 2 : ℝ) * (s.2.2.2.2.2.1 ^ 2 + s.2.2.2.2.2.2.1 ^ 2 + g * s.2.2.1⁻¹) := by rfl

lemma extRedLagrangianLift_salmonExtRed (g : ℝ) (P R : ℝ × ℝ → ℝ) :
    extRedLagrangianLift (salmonExtRed g P R) = salmonLagrangian g P R := by
  ext q; simp only [extRedLagrangianLift_def, salmonExtRed_def, salmonLagrangian_def]

/-- Extended reduced-space formulation of Hydon's first-order semi-geostrophic Lagrangian
(`\label{eq:7.1}`, Section 2.2 / Section 3 line 546):
`(u - R(x,y)) x_t + (v + P(x,y)) y_t - (1/2)(u^2 + v^2 + g / Δ) - r(u,v) u_t + p(u,v) v_t`.
-/
noncomputable def hydonExtRed (g : ℝ) (P R p r : ℝ × ℝ → ℝ) (s : ExtRedLagSpace) : ℝ :=
  (s.2.2.2.2.2.1 - R (s.1, s.2.1)) * s.2.2.2.1 +
    (s.2.2.2.2.2.2.1 + P (s.1, s.2.1)) * s.2.2.2.2.1 -
    (1 / 2 : ℝ) * (s.2.2.2.2.2.1 ^ 2 + s.2.2.2.2.2.2.1 ^ 2 + g * s.2.2.1⁻¹) -
    r (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) * s.2.2.2.2.2.2.2.1 +
    p (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) * s.2.2.2.2.2.2.2.2

lemma hydonExtRed_def (g : ℝ) (P R p r : ℝ × ℝ → ℝ) (s : ExtRedLagSpace) :
    hydonExtRed g P R p r s =
      (s.2.2.2.2.2.1 - R (s.1, s.2.1)) * s.2.2.2.1 +
        (s.2.2.2.2.2.2.1 + P (s.1, s.2.1)) * s.2.2.2.2.1 -
        (1 / 2 : ℝ) * (s.2.2.2.2.2.1 ^ 2 + s.2.2.2.2.2.2.1 ^ 2 + g * s.2.2.1⁻¹) -
        r (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) * s.2.2.2.2.2.2.2.1 +
        p (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) * s.2.2.2.2.2.2.2.2 := by rfl

lemma extRedLagrangianLift_hydonExtRed (g : ℝ) (P R p r : ℝ × ℝ → ℝ) :
    extRedLagrangianLift (hydonExtRed g P R p r) = hydonLagrangian g P R p r := by
  ext q; simp only [extRedLagrangianLift_def, hydonExtRed_def, hydonLagrangian_def]

end ExtendedLagrangians

section PrivateHelpers

private lemma salmonExtRed_eq_hydonExtRed (g : ℝ) (P R : ℝ × ℝ → ℝ) :
    salmonExtRed g P R = hydonExtRed g P R (fun _ ↦ 0) (fun _ ↦ 0) :=
  funext fun _ ↦ by simp only [salmonExtRed_def, hydonExtRed_def, zero_mul, sub_zero, add_zero]

private lemma contDiffAt_hydonExtRed {n : ℕ} {g : ℝ} {P R p r : ℝ × ℝ → ℝ}
    {s : ExtRedLagSpace} (hP : ContDiffAt ℝ n P (s.1, s.2.1))
    (hR : ContDiffAt ℝ n R (s.1, s.2.1))
    (hp : ContDiffAt ℝ n p (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1))
    (hr : ContDiffAt ℝ n r (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1))
    (hΔ : s.2.2.1 ≠ 0) :
    ContDiffAt ℝ n (hydonExtRed g P R p r) s := by
  have hxy : ContDiff ℝ n (fun z : ExtRedLagSpace ↦ (z.1, z.2.1)) := by fun_prop
  have huv : ContDiff ℝ n (fun z : ExtRedLagSpace ↦ (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1)) := by
    fun_prop
  have hP' : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ P (z.1, z.2.1)) s := hP.comp s hxy.contDiffAt
  have hR' : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ R (z.1, z.2.1)) s := hR.comp s hxy.contDiffAt
  have hp' : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ p (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1)) s :=
    hp.comp s huv.contDiffAt
  have hr' : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ r (z.2.2.2.2.2.1, z.2.2.2.2.2.2.1)) s :=
    hr.comp s huv.contDiffAt
  have hΔ_proj : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.1) s := by fun_prop
  have hinv : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.1⁻¹) s :=
    (contDiffAt_id.inv hΔ).comp s hΔ_proj
  have hxt : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.2.1) s := by fun_prop
  have hyt : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.2.2.1) s := by fun_prop
  have hu : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.2.2.2.1) s := by fun_prop
  have hv : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.2.2.2.2.1) s := by fun_prop
  have hut : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.2.2.2.2.2.1) s := by fun_prop
  have hvt : ContDiffAt ℝ n (fun z : ExtRedLagSpace ↦ z.2.2.2.2.2.2.2.2) s := by fun_prop
  rw [funext (hydonExtRed_def g P R p r)]
  exact (((((hu.sub hR').mul hxt).add ((hv.add hP').mul hyt)).sub
    (contDiffAt_const.mul (((hu.pow 2).add (hv.pow 2)).add
      (contDiffAt_const.mul hinv)))).sub (hr'.mul hut)).add (hp'.mul hvt)

private lemma contDiffAt_salmonExtRed {n : ℕ} {g : ℝ} {P R : ℝ × ℝ → ℝ}
    {s : ExtRedLagSpace} (hP : ContDiffAt ℝ n P (s.1, s.2.1))
    (hR : ContDiffAt ℝ n R (s.1, s.2.1)) (hΔ : s.2.2.1 ≠ 0) :
    ContDiffAt ℝ n (salmonExtRed g P R) s := by
  rw [salmonExtRed_eq_hydonExtRed]
  exact contDiffAt_hydonExtRed hP hR contDiffAt_const contDiffAt_const hΔ

private lemma hydonExtRed_partials {g : ℝ} {P R p r : ℝ × ℝ → ℝ} {s : ExtRedLagSpace}
    (hP : DifferentiableAt ℝ P (s.1, s.2.1)) (hR : DifferentiableAt ℝ R (s.1, s.2.1))
    (hp : DifferentiableAt ℝ p (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1))
    (hr : DifferentiableAt ℝ r (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1))
    (hΔ : s.2.2.1 ≠ 0) :
    extRedPartialDelta (hydonExtRed g P R p r) s = (1 / 2 : ℝ) * g * (s.2.2.1 ^ 2)⁻¹ ∧
    extRedPartialXt (hydonExtRed g P R p r) s = s.2.2.2.2.2.1 - R (s.1, s.2.1) ∧
    extRedPartialYt (hydonExtRed g P R p r) s = s.2.2.2.2.2.2.1 + P (s.1, s.2.1) ∧
    extRedPartialUt (hydonExtRed g P R p r) s = -r (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) ∧
    extRedPartialVt (hydonExtRed g P R p r) s = p (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) := by
  have hs1 := hasFDerivAt_snd (𝕜 := ℝ) (p := s)
  have hs2 := hasFDerivAt_snd.comp s hs1
  have hs3 := hasFDerivAt_snd.comp s hs2
  have hs4 := hasFDerivAt_snd.comp s hs3
  have hs5 := hasFDerivAt_snd.comp s hs4
  have hs6 := hasFDerivAt_snd.comp s hs5
  have hs7 := hasFDerivAt_snd.comp s hs6
  have hx_s := hasFDerivAt_fst (𝕜 := ℝ) (p := s)
  have hy_s := hasFDerivAt_fst.comp s hs1
  have hΔ_s := hasFDerivAt_fst.comp s hs2
  have hxt_s := hasFDerivAt_fst.comp s hs3
  have hyt_s := hasFDerivAt_fst.comp s hs4
  have hu_s := hasFDerivAt_fst.comp s hs5
  have hv_s := hasFDerivAt_fst.comp s hs6
  have hut_s := hasFDerivAt_fst.comp s hs7
  have hvt_s := hasFDerivAt_snd.comp s hs7
  have hfd_raw :=
    (((((hu_s.sub (hR.hasFDerivAt.comp s (hx_s.prodMk hy_s))).mul hxt_s).add
      ((hv_s.add (hP.hasFDerivAt.comp s (hx_s.prodMk hy_s))).mul hyt_s)).sub
      ((((hu_s.pow 2).add (hv_s.pow 2)).add
        (((hasDerivAt_inv hΔ).comp_hasFDerivAt s hΔ_s).const_mul g)).const_mul
          (1 / 2 : ℝ))).sub
      ((hr.hasFDerivAt.comp s (hu_s.prodMk hv_s)).mul hut_s)).add
      ((hp.hasFDerivAt.comp s (hu_s.prodMk hv_s)).mul hvt_s)
  have hd : fderiv ℝ (hydonExtRed g P R p r) s = _ :=
    (hfd_raw.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
        hydonExtRed_def])).fderiv
  have h0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [extRedPartialDelta_def, hd] | rw [extRedPartialXt_def, hd] |
      rw [extRedPartialYt_def, hd] | rw [extRedPartialUt_def, hd] |
      rw [extRedPartialVt_def, hd]) <;>
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Function.comp_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, mul_one, mul_neg,
      h0, map_zero];
    ring

private lemma salmonExtRed_partials {g : ℝ} {P R : ℝ × ℝ → ℝ} {s : ExtRedLagSpace}
    (hP : DifferentiableAt ℝ P (s.1, s.2.1)) (hR : DifferentiableAt ℝ R (s.1, s.2.1))
    (hΔ : s.2.2.1 ≠ 0) :
    extRedPartialXt (salmonExtRed g P R) s = s.2.2.2.2.2.1 - R (s.1, s.2.1) ∧
    extRedPartialYt (salmonExtRed g P R) s = s.2.2.2.2.2.2.1 + P (s.1, s.2.1) ∧
    extRedPartialUt (salmonExtRed g P R) s = 0 ∧
    extRedPartialVt (salmonExtRed g P R) s = 0 := by
  rw [salmonExtRed_eq_hydonExtRed]
  have hp := hydonExtRed_partials (g := g) hP hR (differentiableAt_const (0 : ℝ))
    (differentiableAt_const (0 : ℝ)) hΔ
  exact ⟨hp.2.1, hp.2.2.1, by simp [hp.2.2.2.1], hp.2.2.2.2⟩

private lemma salmon_curl_eq_neg_pv_uv {f : ℝ} {P R : ℝ × ℝ → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {q : ℝ × ℝ × ℝ}
    (hP : DifferentiableAt ℝ P (x q, y q)) (hR : DifferentiableAt ℝ R (x q, y q))
    (hcurl : fderiv ℝ P (x q, y q) (1, 0) + fderiv ℝ R (x q, y q) (0, 1) = f)
    (hx : ContDiffAt ℝ 2 x q) (hy : ContDiffAt ℝ 2 y q)
    (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q)
    (hΔ : jacDelta x y q ≠ 0) :
    pdB (fun r ↦ pdA x r * (u r - R (x r, y r)) + pdA y r * (v r + P (x r, y r))) q -
      pdA (fun r ↦ pdB x r * (u r - R (x r, y r)) + pdB y r * (v r + P (x r, y r))) q =
      -(jacDelta x y q * (invDerivX x y v q - invDerivY x y u q + f)) := by
  have hx1 := hx.differentiableAt (by decide)
  have hy1 := hy.differentiableAt (by decide)
  have hPxy : DifferentiableAt ℝ (fun r ↦ P (x r, y r)) q := hP.comp q (hx1.prodMk hy1)
  have hRxy : DifferentiableAt ℝ (fun r ↦ R (x r, y r)) q := hR.comp q (hx1.prodMk hy1)
  have hcurl_raw := label_curl_eq_jacDelta_invCurl hx hy (hu.sub hRxy) (hv.add hPxy) hΔ
  rw [show (u - fun r ↦ R (x r, y r)) = fun r ↦ u r - R (x r, y r) from rfl,
    show (v + fun r ↦ P (x r, y r)) = fun r ↦ v r + P (x r, y r) from rfl] at hcurl_raw
  have hRa : pdA (fun r ↦ u r - R (x r, y r)) q = pdA u q - pdA (fun r ↦ R (x r, y r)) q := by
    rw [pdA_def, pdA_def, pdA_def,
      show (fun r ↦ u r - R (x r, y r)) = u - fun r ↦ R (x r, y r) from rfl,
      (hu.hasFDerivAt.sub hRxy.hasFDerivAt).fderiv, sub_apply]
  have hRb : pdB (fun r ↦ u r - R (x r, y r)) q = pdB u q - pdB (fun r ↦ R (x r, y r)) q := by
    rw [pdB_def, pdB_def, pdB_def,
      show (fun r ↦ u r - R (x r, y r)) = u - fun r ↦ R (x r, y r) from rfl,
      (hu.hasFDerivAt.sub hRxy.hasFDerivAt).fderiv, sub_apply]
  have hPa : pdA (fun r ↦ v r + P (x r, y r)) q = pdA v q + pdA (fun r ↦ P (x r, y r)) q := by
    rw [pdA_def, pdA_def, pdA_def,
      show (fun r ↦ v r + P (x r, y r)) = v + fun r ↦ P (x r, y r) from rfl,
      (hv.hasFDerivAt.add hPxy.hasFDerivAt).fderiv, add_apply]
  have hPb : pdB (fun r ↦ v r + P (x r, y r)) q = pdB v q + pdB (fun r ↦ P (x r, y r)) q := by
    rw [pdB_def, pdB_def, pdB_def,
      show (fun r ↦ v r + P (x r, y r)) = v + fun r ↦ P (x r, y r) from rfl,
      (hv.hasFDerivAt.add hPxy.hasFDerivAt).fderiv, add_apply]
  obtain ⟨hPx, _⟩ := invDeriv_comp hP hx1 hy1 hΔ
  obtain ⟨_, hRy⟩ := invDeriv_comp hR hx1 hy1 hΔ
  have h1 : invDerivY x y (fun r ↦ u r - R (x r, y r)) q =
      invDerivY x y u q - invDerivY x y (fun r ↦ R (x r, y r)) q := by
    simp only [invDerivY_def, hRa, hRb]; ring
  have h2 : invDerivX x y (fun r ↦ v r + P (x r, y r)) q =
      invDerivX x y v q + invDerivX x y (fun r ↦ P (x r, y r)) q := by
    simp only [invDerivX_def, hPa, hPb]; ring
  rw [hcurl_raw, h1, h2, hPx, hRy]
  linear_combination -jacDelta x y q * hcurl

private lemma pdA_fun_eq_dd (f : ℝ × ℝ × ℝ → ℝ) : pdA f = dirDeriv3D f (1, 0, 0) :=
  funext fun p ↦ by rw [pdA_def, dirDeriv3D_def]
private lemma pdB_fun_eq_dd (f : ℝ × ℝ × ℝ → ℝ) : pdB f = dirDeriv3D f (0, 1, 0) :=
  funext fun p ↦ by rw [pdB_def, dirDeriv3D_def]
private lemma pdT_fun_eq_dd (f : ℝ × ℝ × ℝ → ℝ) : pdT f = dirDeriv3D f (0, 0, 1) :=
  funext fun p ↦ by rw [pdT_def, dirDeriv3D_def]

end PrivateHelpers

/-! ### 2. Example 1 (Salmon) & Example 2 (Hydon) Extended FE PV Theorems -/

section SalmonAndHydonFE

/-- **Semi-Discrete FE Potential Vorticity Identity for Salmon's Lagrangian** (Section 3,
line 546, extending `\label{mainFEPV2}` to `\label{eq:6.1}`): specializes
`fe_ext_relabelling_pv_continuum_limit` to `salmonExtRed g P R` under `P, R : C^2`, `X, Y, U, V`
piecewise `C^2`, and `Δ ≠ 0` on `T.closedInterior` at `t_n`. -/
theorem salmon_fe_relabelling_pv_continuum_limit
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (g : ℝ) {P R : ℝ × ℝ → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (t_n : ℝ)
    (hP : ContDiff ℝ 2 P) (hR : ContDiff ℝ 2 R)
    (hX : ∀ T ∈ mesh, ContDiff ℝ 2 (X T)) (hY : ∀ T ∈ mesh, ContDiff ℝ 2 (Y T))
    (hU : ∀ T ∈ mesh, ContDiff ℝ 2 (U T)) (hV : ∀ T ∈ mesh, ContDiff ℝ 2 (V T))
    (hφ : ContDiff ℝ 2 φ)
    (hΔ : ∀ T ∈ mesh, ∀ z ∈ T.closedInterior,
      jacDelta (X T) (Y T) (embed2DT z t_n) ≠ 0) :
    ∑ T ∈ mesh,
      ((∫ z in T.closedInterior,
          feExtPVResidualIntegrand (salmonExtRed g P R) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand (salmonExtRed g P R) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity (salmonExtRed g P R) (X S) (Y S) (U S) (V S))
               T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1])) = 0 :=
  fe_ext_relabelling_pv_continuum_limit hmesh t_n
    (fun T hT z hz ↦ contDiffAt_salmonExtRed hP.contDiffAt hR.contDiffAt
      (by simpa only [extRedJet_def] using hΔ T hT z hz))
    hX hY hU hV hφ

/-- **Weak-to-Strong Equivalence for Salmon's Shallow Water Lagrangian** (Section 3, line 546,
`\label{eq:6.1}` → `\label{eq:1.6}`): on a `C^3` potential-form shallow water solution on
`interior T.closedInterior` with `P_x + R_y = f`, `Δ ≠ 0` on `T.closedInterior`, and zero facet
jumps on `T`, the semi-discrete 4-field FE identity holds for all smooth compactly supported
`φ` in `interior T.closedInterior` if and only if strong shallow water potential vorticity
conservation `pdT (swPotentialVorticity f (X T) (Y T)) = 0` holds everywhere on
`interior T.closedInterior`. -/
theorem salmon_fe_pv_weak_iff_swPV
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {g f : ℝ} {P R : ℝ × ℝ → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (t_n : ℝ)
    (hP : ContDiff ℝ 3 P) (hR : ContDiff ℝ 3 R)
    (hcurl : ∀ w : ℝ × ℝ, fderiv ℝ P w (1, 0) + fderiv ℝ R w (0, 1) = f)
    (hX : ContDiff ℝ 3 (X T)) (hY : ContDiff ℝ 3 (Y T))
    (hU : ContDiff ℝ 3 (U T)) (hV : ContDiff ℝ 3 (V T))
    (hΔ : ∀ z ∈ T.closedInterior, jacDelta (X T) (Y T) (embed2DT z t_n) ≠ 0)
    (hUV_eq : ∀ z ∈ interior T.closedInterior,
      ∀ᶠ q in 𝓝 (embed2DT z t_n), U T q = pdT (X T) q ∧ V T q = pdT (Y T) q)
    (hSol : ∀ z ∈ interior T.closedInterior,
      swPotentialFormSystem g f (X T) (Y T) (U T) (V T) (embed2DT z t_n))
    (hjump : ∀ (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ FiniteElement.simplexFace T i →
      orientedFacetJump hmesh
        (fun S ↦ extHamDensity (salmonExtRed g P R) (X S) (Y S) (U S) (V S)) T i z t_n = 0) :
    (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
      tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆ interior T.closedInterior →
      (∫ z in T.closedInterior,
          feExtPVResidualIntegrand (salmonExtRed g P R) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand (salmonExtRed g P R) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity (salmonExtRed g P R) (X S) (Y S) (U S) (V S))
               T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1]) = 0) ↔
    (∀ z ∈ interior T.closedInterior,
      pdT (swPotentialVorticity f (X T) (Y T)) (embed2DT z t_n) = 0) := by
  have hL3 : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 3 (salmonExtRed g P R)
      (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t_n)) := fun z hz ↦
    contDiffAt_salmonExtRed hP.contDiffAt hR.contDiffAt
      (by simpa only [extRedJet_def] using hΔ z hz)
  have hEL : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3D4X (extRedLagrangianLift (salmonExtRed g P R))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 ∧
      eulerLagrange3D4Y (extRedLagrangianLift (salmonExtRed g P R))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 ∧
      eulerLagrange3D4U (extRedLagrangianLift (salmonExtRed g P R))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 ∧
      eulerLagrange3D4V (extRedLagrangianLift (salmonExtRed g P R))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 := fun z hz ↦ by
    rw [extRedLagrangianLift_salmonExtRed]
    exact (salmon_el_iff_potentialForm (g := g)
      (hP.of_le (m := 1) (by decide)).contDiffAt
      (hR.of_le (m := 1) (by decide)).contDiffAt
      (hcurl _) (hX.of_le (m := 2) (by decide)).contDiffAt
      (hY.of_le (m := 2) (by decide)).contDiffAt
      (hU.differentiable (by decide) _)
      (hV.differentiable (by decide) _)
      (hΔ z (interior_subset hz))).mpr (hSol z hz)
  rw [fe_ext_relabelling_pv_weak_iff_strong hmesh T t_n hL3 hX hY hU hV
    (fun z hz ↦ (hEL z hz).1) (fun z hz ↦ (hEL z hz).2.1)
    (fun z hz ↦ (hEL z hz).2.2.1) (fun z hz ↦ (hEL z hz).2.2.2) hjump]
  refine forall₂_congr fun z hz ↦ ?_
  let q₀ := embed2DT z t_n
  have hΔ0 : jacDelta (X T) (Y T) q₀ ≠ 0 := hΔ z (interior_subset hz)
  have hΔ_ev : ∀ᶠ q in 𝓝 q₀, jacDelta (X T) (Y T) q ≠ 0 :=
    (contDiffAt_jacDelta_ext (n := 1) (hX.of_le (by decide)).contDiffAt
      (hY.of_le (by decide)).contDiffAt).continuousAt.eventually_ne hΔ0
  let L_s := salmonExtRed g P R
  let Ma : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdA (X T) r * extRedPartialXt L_s (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdA (Y T) r * extRedPartialYt L_s (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdA (U T) r * extRedPartialUt L_s (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdA (V T) r * extRedPartialVt L_s (extRedJet (X T) (Y T) (U T) (V T) r)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdB (X T) r * extRedPartialXt L_s (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdB (Y T) r * extRedPartialYt L_s (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdB (U T) r * extRedPartialUt L_s (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdB (V T) r * extRedPartialVt L_s (extRedJet (X T) (Y T) (U T) (V T) r)
  have hMa_ev : Ma =ᶠ[𝓝 q₀] fun r ↦
      pdA (X T) r * (U T r - R (X T r, Y T r)) +
        pdA (Y T) r * (V T r + P (X T r, Y T r)) :=
    hΔ_ev.mono fun r hΔr ↦ by
      have hp := salmonExtRed_partials (g := g) (s := extRedJet (X T) (Y T) (U T) (V T) r)
        (hP.differentiable (by decide) _) (hR.differentiable (by decide) _)
        (by simpa only [extRedJet_def] using hΔr)
      dsimp only [Ma, L_s]
      rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      simp only [extRedJet_def]; ring
  have hMb_ev : Mb =ᶠ[𝓝 q₀] fun r ↦
      pdB (X T) r * (U T r - R (X T r, Y T r)) +
        pdB (Y T) r * (V T r + P (X T r, Y T r)) :=
    hΔ_ev.mono fun r hΔr ↦ by
      have hp := salmonExtRed_partials (g := g) (s := extRedJet (X T) (Y T) (U T) (V T) r)
        (hP.differentiable (by decide) _) (hR.differentiable (by decide) _)
        (by simpa only [extRedJet_def] using hΔr)
      dsimp only [Mb, L_s]
      rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      simp only [extRedJet_def]; ring
  let swPV_uv : ℝ × ℝ × ℝ → ℝ := fun q ↦
    jacDelta (X T) (Y T) q * (invDerivX (X T) (Y T) (V T) q - invDerivY (X T) (Y T) (U T) q + f)
  have hcurl_ev : (fun q ↦ pdB Ma q - pdA Mb q) =ᶠ[𝓝 q₀] fun q ↦ -swPV_uv q := by
    filter_upwards [hΔ_ev, hMa_ev.eventually_nhds, hMb_ev.eventually_nhds] with q hΔq hMaq hMbq
    rw [show pdB Ma q = pdB (fun r ↦ pdA (X T) r * (U T r - R (X T r, Y T r)) +
          pdA (Y T) r * (V T r + P (X T r, Y T r))) q by
        simp only [pdB_def, Filter.EventuallyEq.fderiv_eq hMaq],
      show pdA Mb q = pdA (fun r ↦ pdB (X T) r * (U T r - R (X T r, Y T r)) +
          pdB (Y T) r * (V T r + P (X T r, Y T r))) q by
        simp only [pdA_def, Filter.EventuallyEq.fderiv_eq hMbq]]
    exact salmon_curl_eq_neg_pv_uv (hP.differentiable (by decide) _)
      (hR.differentiable (by decide) _) (hcurl _)
      (hX.of_le (m := 2) (by decide)).contDiffAt (hY.of_le (m := 2) (by decide)).contDiffAt
      (hU.differentiable (by decide) _) (hV.differentiable (by decide) _) hΔq
  have hUV_ev := hUV_eq z hz
  have hU_ev : U T =ᶠ[𝓝 q₀] pdT (X T) := hUV_ev.mono fun _ h ↦ h.1
  have hV_ev : V T =ᶠ[𝓝 q₀] pdT (Y T) := hUV_ev.mono fun _ h ↦ h.2
  have hsw_ev : swPV_uv =ᶠ[𝓝 q₀] swPotentialVorticity f (X T) (Y T) := by
    filter_upwards [hU_ev.eventually_nhds, hV_ev.eventually_nhds] with q hUq hVq
    simp only [swPV_uv, swPotentialVorticity_def, swDepth_def, one_div, inv_inv,
      invDerivX_def, invDerivY_def, pdA_def, pdB_def,
      Filter.EventuallyEq.fderiv_eq hUq, Filter.EventuallyEq.fderiv_eq hVq]
  have hdiff_pv_uv : DifferentiableAt ℝ swPV_uv q₀ := by
    have hΔ1 : ContDiffAt ℝ 1 (jacDelta (X T) (Y T)) q₀ :=
      contDiffAt_jacDelta_ext (n := 1) (hX.of_le (by decide)).contDiffAt
        (hY.of_le (by decide)).contDiffAt
    have hinvV : ContDiffAt ℝ 1 (invDerivX (X T) (Y T) (V T)) q₀ := by
      have hx2 : ContDiffAt ℝ 2 (X T) q₀ := (hX.of_le (by decide)).contDiffAt
      have hy2 : ContDiffAt ℝ 2 (Y T) q₀ := (hY.of_le (by decide)).contDiffAt
      have hv2 : ContDiffAt ℝ 2 (V T) q₀ := (hV.of_le (by decide)).contDiffAt
      rw [show invDerivX (X T) (Y T) (V T) = fun q ↦
          (dirDeriv3D (Y T) (0, 1, 0) q * dirDeriv3D (V T) (1, 0, 0) q -
            dirDeriv3D (Y T) (1, 0, 0) q * dirDeriv3D (V T) (0, 1, 0) q) /
            jacDelta (X T) (Y T) q from
        funext fun q ↦ by simp only [invDerivX_def, pdA_def, pdB_def, dirDeriv3D_def]]
      exact (((contDiffAt_dirDeriv3D (0, 1, 0) hy2).mul
        (contDiffAt_dirDeriv3D (1, 0, 0) hv2)).sub
        ((contDiffAt_dirDeriv3D (1, 0, 0) hy2).mul
          (contDiffAt_dirDeriv3D (0, 1, 0) hv2))).div hΔ1 hΔ0
    have hinvU : ContDiffAt ℝ 1 (invDerivY (X T) (Y T) (U T)) q₀ := by
      have hx2 : ContDiffAt ℝ 2 (X T) q₀ := (hX.of_le (by decide)).contDiffAt
      have hy2 : ContDiffAt ℝ 2 (Y T) q₀ := (hY.of_le (by decide)).contDiffAt
      have hu2 : ContDiffAt ℝ 2 (U T) q₀ := (hU.of_le (by decide)).contDiffAt
      rw [show invDerivY (X T) (Y T) (U T) = fun q ↦
          (-dirDeriv3D (X T) (0, 1, 0) q * dirDeriv3D (U T) (1, 0, 0) q +
            dirDeriv3D (X T) (1, 0, 0) q * dirDeriv3D (U T) (0, 1, 0) q) /
            jacDelta (X T) (Y T) q from
        funext fun q ↦ by simp only [invDerivY_def, pdA_def, pdB_def, dirDeriv3D_def]]
      exact (((contDiffAt_dirDeriv3D (0, 1, 0) hx2).neg.mul
        (contDiffAt_dirDeriv3D (1, 0, 0) hu2)).add
        ((contDiffAt_dirDeriv3D (1, 0, 0) hx2).mul
          (contDiffAt_dirDeriv3D (0, 1, 0) hu2))).div hΔ1 hΔ0
    exact (hΔ1.differentiableAt one_ne_zero).mul
      (((hinvV.sub hinvU).add (contDiffAt_const (c := f))).differentiableAt one_ne_zero)
  have hdt_neg : pdT (fun q ↦ -swPV_uv q) q₀ = -pdT swPV_uv q₀ := by
    simpa only [pdT_fun_eq_dd] using dirDeriv3D_neg (v := (0, 0, 1)) hdiff_pv_uv
  have heq : pdT (fun q ↦ pdB Ma q - pdA Mb q) q₀ =
      -pdT (swPotentialVorticity f (X T) (Y T)) q₀ := by
    rw [show pdT (fun q ↦ pdB Ma q - pdA Mb q) q₀ = pdT (fun q ↦ -swPV_uv q) q₀ by
        simp only [pdT_def, hcurl_ev.fderiv_eq], hdt_neg,
      show pdT swPV_uv q₀ = pdT (swPotentialVorticity f (X T) (Y T)) q₀ by
        simp only [pdT_def, hsw_ev.fderiv_eq]]
  dsimp only [q₀] at heq
  rw [heq, neg_eq_zero]

/-- **Semi-Discrete FE Potential Vorticity Identity for Hydon's Lagrangian** (Section 3,
line 546, extending `\label{mainFEPV2}` to `\label{eq:7.1}`): specializes
`fe_ext_relabelling_pv_continuum_limit` to `hydonExtRed g P R p r` under `P, R, p, r : C^2`,
`X, Y, U, V` piecewise `C^2`, and `Δ ≠ 0` on `T.closedInterior` at `t_n`. -/
theorem hydon_fe_relabelling_pv_continuum_limit
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (g : ℝ) {P R p r : ℝ × ℝ → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (t_n : ℝ)
    (hP : ContDiff ℝ 2 P) (hR : ContDiff ℝ 2 R)
    (hp : ContDiff ℝ 2 p) (hr : ContDiff ℝ 2 r)
    (hX : ∀ T ∈ mesh, ContDiff ℝ 2 (X T)) (hY : ∀ T ∈ mesh, ContDiff ℝ 2 (Y T))
    (hU : ∀ T ∈ mesh, ContDiff ℝ 2 (U T)) (hV : ∀ T ∈ mesh, ContDiff ℝ 2 (V T))
    (hφ : ContDiff ℝ 2 φ)
    (hΔ : ∀ T ∈ mesh, ∀ z ∈ T.closedInterior,
      jacDelta (X T) (Y T) (embed2DT z t_n) ≠ 0) :
    ∑ T ∈ mesh,
      ((∫ z in T.closedInterior,
          feExtPVResidualIntegrand (hydonExtRed g P R p r) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand (hydonExtRed g P R p r) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity (hydonExtRed g P R p r) (X S) (Y S) (U S) (V S))
               T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1])) = 0 :=
  fe_ext_relabelling_pv_continuum_limit hmesh t_n
    (fun T hT z hz ↦
      contDiffAt_hydonExtRed hP.contDiffAt hR.contDiffAt hp.contDiffAt hr.contDiffAt
        (by simpa only [extRedJet_def] using hΔ T hT z hz))
    hX hY hU hV hφ

/-- **Weak-to-Strong Equivalence for Hydon's Semi-Geostrophic Lagrangian** (Section 3, line 546,
`\label{eq:7.1}` → `\label{eq:1.9}`): on a `C^3` potential-form semi-geostrophic solution on
`interior T.closedInterior` with `f ≠ 0`, `P_x + R_y = f`, `p_u + r_v = f⁻¹`, `Δ ≠ 0` on
`T.closedInterior`, and zero facet jumps on `T`, the semi-discrete 4-field FE identity holds for
all smooth compactly supported `φ` in `interior T.closedInterior` if and only if strong
semi-geostrophic potential vorticity conservation `pdT (sgPotentialVorticity f ...) = 0` holds
everywhere on `interior T.closedInterior`. -/
theorem hydon_fe_pv_weak_iff_sgPV
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {g f : ℝ} {P R p r : ℝ × ℝ → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (t_n : ℝ)
    (hf : f ≠ 0)
    (hP : ContDiff ℝ 3 P) (hR : ContDiff ℝ 3 R)
    (hp : ContDiff ℝ 3 p) (hr : ContDiff ℝ 3 r)
    (hcurlPR : ∀ w : ℝ × ℝ, fderiv ℝ P w (1, 0) + fderiv ℝ R w (0, 1) = f)
    (hcurlpr : ∀ w : ℝ × ℝ, fderiv ℝ p w (1, 0) + fderiv ℝ r w (0, 1) = f⁻¹)
    (hX : ContDiff ℝ 3 (X T)) (hY : ContDiff ℝ 3 (Y T))
    (hU : ContDiff ℝ 3 (U T)) (hV : ContDiff ℝ 3 (V T))
    (hΔ : ∀ z ∈ T.closedInterior, jacDelta (X T) (Y T) (embed2DT z t_n) ≠ 0)
    (hSol : ∀ z ∈ interior T.closedInterior,
      sgPotentialFormSystem g f (X T) (Y T) (U T) (V T) (embed2DT z t_n))
    (hjump : ∀ (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ FiniteElement.simplexFace T i →
      orientedFacetJump hmesh
        (fun S ↦ extHamDensity (hydonExtRed g P R p r) (X S) (Y S) (U S) (V S)) T i z t_n =
        0) :
    (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
      tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆ interior T.closedInterior →
      (∫ z in T.closedInterior,
          feExtPVResidualIntegrand (hydonExtRed g P R p r) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand (hydonExtRed g P R p r) (X T) (Y T) (U T) (V T) φ
            (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity (hydonExtRed g P R p r) (X S) (Y S) (U S) (V S))
               T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1]) = 0) ↔
    (∀ z ∈ interior T.closedInterior,
      pdT (sgPotentialVorticity f (X T) (Y T) (U T) (V T)) (embed2DT z t_n) = 0) := by
  have hL3 : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 3 (hydonExtRed g P R p r)
      (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t_n)) := fun z hz ↦
    contDiffAt_hydonExtRed hP.contDiffAt hR.contDiffAt hp.contDiffAt hr.contDiffAt
      (by simpa only [extRedJet_def] using hΔ z hz)
  have hEL : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3D4X (extRedLagrangianLift (hydonExtRed g P R p r))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 ∧
      eulerLagrange3D4Y (extRedLagrangianLift (hydonExtRed g P R p r))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 ∧
      eulerLagrange3D4U (extRedLagrangianLift (hydonExtRed g P R p r))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 ∧
      eulerLagrange3D4V (extRedLagrangianLift (hydonExtRed g P R p r))
        (X T) (Y T) (U T) (V T) (embed2DT z t_n) = 0 := fun z hz ↦ by
    rw [extRedLagrangianLift_hydonExtRed]
    exact (hydon_el_iff_potentialForm (g := g) hf
      (hP.of_le (m := 1) (by decide)).contDiffAt
      (hR.of_le (m := 1) (by decide)).contDiffAt
      (hp.of_le (m := 1) (by decide)).contDiffAt
      (hr.of_le (m := 1) (by decide)).contDiffAt
      (hcurlPR _) (hcurlpr _)
      (hX.of_le (m := 2) (by decide)).contDiffAt
      (hY.of_le (m := 2) (by decide)).contDiffAt
      (hU.differentiable (by decide) _)
      (hV.differentiable (by decide) _)
      (hΔ z (interior_subset hz))).mpr (hSol z hz)
  rw [fe_ext_relabelling_pv_weak_iff_strong hmesh T t_n hL3 hX hY hU hV
    (fun z hz ↦ (hEL z hz).1) (fun z hz ↦ (hEL z hz).2.1)
    (fun z hz ↦ (hEL z hz).2.2.1) (fun z hz ↦ (hEL z hz).2.2.2) hjump]
  refine forall₂_congr fun z hz ↦ ?_
  let q₀ := embed2DT z t_n
  have hΔ0 : jacDelta (X T) (Y T) q₀ ≠ 0 := hΔ z (interior_subset hz)
  have hΔ_ev : ∀ᶠ q in 𝓝 q₀, jacDelta (X T) (Y T) q ≠ 0 :=
    (contDiffAt_jacDelta_ext (n := 1) (hX.of_le (by decide)).contDiffAt
      (hY.of_le (by decide)).contDiffAt).continuousAt.eventually_ne hΔ0
  let L_h := hydonExtRed g P R p r
  let Ma : ℝ × ℝ × ℝ → ℝ := fun s ↦
    pdA (X T) s * extRedPartialXt L_h (extRedJet (X T) (Y T) (U T) (V T) s) +
      pdA (Y T) s * extRedPartialYt L_h (extRedJet (X T) (Y T) (U T) (V T) s) +
      pdA (U T) s * extRedPartialUt L_h (extRedJet (X T) (Y T) (U T) (V T) s) +
      pdA (V T) s * extRedPartialVt L_h (extRedJet (X T) (Y T) (U T) (V T) s)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun s ↦
    pdB (X T) s * extRedPartialXt L_h (extRedJet (X T) (Y T) (U T) (V T) s) +
      pdB (Y T) s * extRedPartialYt L_h (extRedJet (X T) (Y T) (U T) (V T) s) +
      pdB (U T) s * extRedPartialUt L_h (extRedJet (X T) (Y T) (U T) (V T) s) +
      pdB (V T) s * extRedPartialVt L_h (extRedJet (X T) (Y T) (U T) (V T) s)
  have hMa_ev : Ma =ᶠ[𝓝 q₀] fun s ↦
      pdA (X T) s * (U T s - R (X T s, Y T s)) +
        pdA (Y T) s * (V T s + P (X T s, Y T s)) +
        pdA (U T) s * (-r (U T s, V T s)) + pdA (V T) s * p (U T s, V T s) :=
    hΔ_ev.mono fun s hΔs ↦ by
      have hpar := hydonExtRed_partials (g := g) (s := extRedJet (X T) (Y T) (U T) (V T) s)
        (hP.differentiable (by decide) _) (hR.differentiable (by decide) _)
        (hp.differentiable (by decide) _) (hr.differentiable (by decide) _)
        (by simpa only [extRedJet_def] using hΔs)
      dsimp only [Ma, L_h]
      rw [hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, hpar.2.2.2.2]
      simp only [extRedJet_def]
  have hMb_ev : Mb =ᶠ[𝓝 q₀] fun s ↦
      pdB (X T) s * (U T s - R (X T s, Y T s)) +
        pdB (Y T) s * (V T s + P (X T s, Y T s)) +
        pdB (U T) s * (-r (U T s, V T s)) + pdB (V T) s * p (U T s, V T s) :=
    hΔ_ev.mono fun s hΔs ↦ by
      have hpar := hydonExtRed_partials (g := g) (s := extRedJet (X T) (Y T) (U T) (V T) s)
        (hP.differentiable (by decide) _) (hR.differentiable (by decide) _)
        (hp.differentiable (by decide) _) (hr.differentiable (by decide) _)
        (by simpa only [extRedJet_def] using hΔs)
      dsimp only [Mb, L_h]
      rw [hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, hpar.2.2.2.2]
      simp only [extRedJet_def]
  have hcurl_ev : (fun q ↦ pdB Ma q - pdA Mb q) =ᶠ[𝓝 q₀]
      fun q ↦ -sgPotentialVorticity f (X T) (Y T) (U T) (V T) q := by
    filter_upwards [hΔ_ev, hMa_ev.eventually_nhds, hMb_ev.eventually_nhds] with q hΔq hMaq hMbq
    rw [show pdB Ma q = pdB (fun s ↦ pdA (X T) s * (U T s - R (X T s, Y T s)) +
          pdA (Y T) s * (V T s + P (X T s, Y T s)) +
          pdA (U T) s * (-r (U T s, V T s)) + pdA (V T) s * p (U T s, V T s)) q by
        simp only [pdB_def, Filter.EventuallyEq.fderiv_eq hMaq],
      show pdA Mb q = pdA (fun s ↦ pdB (X T) s * (U T s - R (X T s, Y T s)) +
          pdB (Y T) s * (V T s + P (X T s, Y T s)) +
          pdB (U T) s * (-r (U T s, V T s)) + pdB (V T) s * p (U T s, V T s)) q by
        simp only [pdA_def, Filter.EventuallyEq.fderiv_eq hMbq]]
    exact hydon_extended_pv_density_eq_neg_sgPV hf
      (hP.differentiable (by decide) _) (hR.differentiable (by decide) _)
      (hp.differentiable (by decide) _) (hr.differentiable (by decide) _)
      (hcurlPR _) (hcurlpr _)
      (hX.of_le (by decide)).contDiffAt (hY.of_le (by decide)).contDiffAt
      (hU.of_le (by decide)).contDiffAt (hV.of_le (by decide)).contDiffAt hΔq
  have hdiff_sg : DifferentiableAt ℝ (sgPotentialVorticity f (X T) (Y T) (U T) (V T)) q₀ := by
    have hΔ1 : ContDiffAt ℝ 1 (jacDelta (X T) (Y T)) q₀ :=
      contDiffAt_jacDelta_ext (n := 1) (hX.of_le (by decide)).contDiffAt
        (hY.of_le (by decide)).contDiffAt
    have hinv : ∀ (F : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ 3 F →
        ContDiffAt ℝ 1 (invDerivX (X T) (Y T) F) q₀ ∧
        ContDiffAt ℝ 1 (invDerivY (X T) (Y T) F) q₀ := fun F hF ↦ by
      have hx2 : ContDiffAt ℝ 2 (X T) q₀ := (hX.of_le (by decide)).contDiffAt
      have hy2 : ContDiffAt ℝ 2 (Y T) q₀ := (hY.of_le (by decide)).contDiffAt
      have hf2 : ContDiffAt ℝ 2 F q₀ := (hF.of_le (by decide)).contDiffAt
      constructor
      · rw [show invDerivX (X T) (Y T) F = fun q ↦
            (dirDeriv3D (Y T) (0, 1, 0) q * dirDeriv3D F (1, 0, 0) q -
              dirDeriv3D (Y T) (1, 0, 0) q * dirDeriv3D F (0, 1, 0) q) /
              jacDelta (X T) (Y T) q from
          funext fun q ↦ by simp only [invDerivX_def, pdA_def, pdB_def, dirDeriv3D_def]]
        exact (((contDiffAt_dirDeriv3D (0, 1, 0) hy2).mul
          (contDiffAt_dirDeriv3D (1, 0, 0) hf2)).sub
          ((contDiffAt_dirDeriv3D (1, 0, 0) hy2).mul
            (contDiffAt_dirDeriv3D (0, 1, 0) hf2))).div hΔ1 hΔ0
      · rw [show invDerivY (X T) (Y T) F = fun q ↦
            (-dirDeriv3D (X T) (0, 1, 0) q * dirDeriv3D F (1, 0, 0) q +
              dirDeriv3D (X T) (1, 0, 0) q * dirDeriv3D F (0, 1, 0) q) /
              jacDelta (X T) (Y T) q from
          funext fun q ↦ by simp only [invDerivY_def, pdA_def, pdB_def, dirDeriv3D_def]]
        exact (((contDiffAt_dirDeriv3D (0, 1, 0) hx2).neg.mul
          (contDiffAt_dirDeriv3D (1, 0, 0) hf2)).add
          ((contDiffAt_dirDeriv3D (1, 0, 0) hx2).mul
            (contDiffAt_dirDeriv3D (0, 1, 0) hf2))).div hΔ1 hΔ0
    obtain ⟨hux, huy⟩ := hinv (U T) hU
    obtain ⟨hvx, hvy⟩ := hinv (V T) hV
    rw [show sgPotentialVorticity f (X T) (Y T) (U T) (V T) = fun q ↦ jacDelta (X T) (Y T) q *
        (f + invDerivX (X T) (Y T) (V T) q - invDerivY (X T) (Y T) (U T) q +
          (1 / f) * (invDerivX (X T) (Y T) (U T) q * invDerivY (X T) (Y T) (V T) q -
            invDerivY (X T) (Y T) (U T) q * invDerivX (X T) (Y T) (V T) q)) from
      funext fun q ↦ by simp only [sgPotentialVorticity_def, swDepth_def, one_div, inv_inv]]
    exact (hΔ1.differentiableAt one_ne_zero).mul
      (((((contDiffAt_const (c := f).add hvx).sub huy).add
        (contDiffAt_const.mul ((hux.mul hvy).sub (huy.mul hvx))))).differentiableAt one_ne_zero)
  have hdt_neg : pdT (fun q ↦ -sgPotentialVorticity f (X T) (Y T) (U T) (V T) q) q₀ =
      -pdT (sgPotentialVorticity f (X T) (Y T) (U T) (V T)) q₀ := by
    simpa only [pdT_fun_eq_dd] using dirDeriv3D_neg (v := (0, 0, 1)) hdiff_sg
  have heq : pdT (fun q ↦ pdB Ma q - pdA Mb q) q₀ =
      -pdT (sgPotentialVorticity f (X T) (Y T) (U T) (V T)) q₀ := by
    rw [show pdT (fun q ↦ pdB Ma q - pdA Mb q) q₀ =
        pdT (fun q ↦ -sgPotentialVorticity f (X T) (Y T) (U T) (V T) q) q₀ by
      simp only [pdT_def, hcurl_ev.fderiv_eq]]
    exact hdt_neg
  dsimp only [q₀] at heq
  rw [heq, neg_eq_zero]

end SalmonAndHydonFE

/-! ### 3. Joint Non-Vacuity Witness for Extended 4-Field FE PV Identities -/

section ExtendedFEWitness

/-- **Joint Non-Vacuity Witness for Extended 4-Field FE PV Identities** (Section 3, line 546):
on `T = FiniteElement.refSimplex 2` (`mesh = {T}`, `Ω = interior T.closedInterior`) with
Hydon's Lagrangian `L_ext = hydonExtRed 1 P R p r` (`P(x,y) = x/2`, `R(x,y) = y/2`,
`p(u,v) = u/2`, `r(u,v) = v/2`), the exact parabolic shear semi-geostrophic solution
`X(a,b,t) = a/(1+b^2) - 2bt`, `Y(a,b,t) = b`, `U(a,b,t) = -2b`, `V(a,b,t) = 0`, and test
potential `φ(a,b) = a`, the 4-field Euler–Lagrange residual vanishes everywhere, the time
derivative of the momentum integral at `t_n = 0` equals `4 ∫_T b > 0`, the boundary facet jump
term is strictly negative (`= -4 ∫_T b < 0`), `hydon_fe_relabelling_pv_continuum_limit` holds at
`t_n = 0`, `fe_ext_relabelling_pv_identity` holds on `[0, 1]`, and `D_t Ω* = 0`. -/
theorem fe_ext_relabelling_pv_witness :
    let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := FiniteElement.refSimplex 2
    let mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) := {T}
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := interior T.closedInterior
    let P : ℝ × ℝ → ℝ := fun z ↦ z.1 / 2
    let R : ℝ × ℝ → ℝ := fun z ↦ z.2 / 2
    let p : ℝ × ℝ → ℝ := fun z ↦ z.1 / 2
    let r : ℝ × ℝ → ℝ := fun z ↦ z.2 / 2
    let L_ext : ExtRedLagSpace → ℝ := hydonExtRed 1 P R p r
    let X : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ :=
      fun _ q ↦ q.1 / (1 + q.2.1 ^ 2) - 2 * q.2.1 * q.2.2
    let Y : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ :=
      fun _ q ↦ q.2.1
    let U : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ :=
      fun _ q ↦ -2 * q.2.1
    let V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ :=
      fun _ _ ↦ 0
    let φ : ℝ × ℝ → ℝ := fun z ↦ z.1
    ∃ (σ Q : ℝ) (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q),
      (∀ q : ℝ × ℝ × ℝ, feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ q = 0) ∧
      0 < deriv (fun t ↦ ∫ z in T.closedInterior,
        feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) 0 ∧
      (∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
        orientedFacetJump hmesh
            (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z 0 *
          ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) < 0 ∧
      (∑ S ∈ mesh,
        ((∫ z in S.closedInterior,
            feExtPVResidualIntegrand L_ext (X S) (Y S) (U S) (V S) φ (embed2DT z 0)) +
         deriv (fun t ↦ ∫ z in S.closedInterior,
            feExtPVMomentumIntegrand L_ext (X S) (Y S) (U S) (V S) φ (embed2DT z t)) 0 +
         (∑ i : Fin 3,
           ∫ z in FiniteElement.simplexFace S i,
             orientedFacetJump hmesh
                 (fun S' ↦ extHamDensity L_ext (X S') (Y S') (U S') (V S')) S i z 0 *
               ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal S i⟫
               ∂μHE[1]))) = 0 ∧
      (∑ S ∈ mesh,
        ((∫ t in (0 : ℝ)..1, ∫ z in S.closedInterior,
            feExtPVResidualIntegrand L_ext (X S) (Y S) (U S) (V S) φ (embed2DT z t)) +
         ((∫ z in S.closedInterior,
            feExtPVMomentumIntegrand L_ext (X S) (Y S) (U S) (V S) φ (embed2DT z 1)) -
          (∫ z in S.closedInterior,
            feExtPVMomentumIntegrand L_ext (X S) (Y S) (U S) (V S) φ (embed2DT z 0))) +
         (∫ t in (0 : ℝ)..1, ∑ i : Fin 3,
           ∫ z in FiniteElement.simplexFace S i,
             orientedFacetJump hmesh
                 (fun S' ↦ extHamDensity L_ext (X S') (Y S') (U S') (V S')) S i z t *
               ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal S i⟫
               ∂μHE[1]))) = 0 ∧
      (∀ z ∈ interior T.closedInterior,
        pdT (sgPotentialVorticity 1 (X T) (Y T) (U T) (V T)) (embed2DT z 0) = 0) := by
  intro T mesh Ω P R p r L_ext X Y U V φ
  let σ : ℝ := Metric.diam T.closedInterior / FiniteElement.simplexInradius T
  have hmesh : FiniteElement.IsConformingMesh Ω mesh σ 1 :=
    FiniteElement.isConformingMesh_singleton T
  have h1b : ∀ b : ℝ, (1 : ℝ) + b ^ 2 ≠ 0 := fun b ↦ by positivity
  have hP3 : ContDiff ℝ 3 P := by dsimp only [P]; fun_prop
  have hR3 : ContDiff ℝ 3 R := by dsimp only [R]; fun_prop
  have hp3 : ContDiff ℝ 3 p := by dsimp only [p]; fun_prop
  have hr3 : ContDiff ℝ 3 r := by dsimp only [r]; fun_prop
  have hX3_pt : ContDiff ℝ 3 (X T) :=
    (contDiff_fst.div (contDiff_const.add ((contDiff_fst.comp contDiff_snd).pow 2))
      fun q ↦ h1b q.2.1).sub ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd))
  have hY3_pt : ContDiff ℝ 3 (Y T) := by dsimp only [Y]; fun_prop
  have hU3_pt : ContDiff ℝ 3 (U T) := by dsimp only [U]; fun_prop
  have hV3_pt : ContDiff ℝ 3 (V T) := by dsimp only [V]; fun_prop
  have hX2 : ∀ S ∈ mesh, ContDiff ℝ 2 (X S) := fun S _ ↦ by
    change ContDiff ℝ 2 (X T); exact hX3_pt.of_le (by decide)
  have hY2 : ∀ S ∈ mesh, ContDiff ℝ 2 (Y S) := fun S _ ↦ by
    change ContDiff ℝ 2 (Y T); exact hY3_pt.of_le (by decide)
  have hU2 : ∀ S ∈ mesh, ContDiff ℝ 2 (U S) := fun S _ ↦ by
    change ContDiff ℝ 2 (U T); exact hU3_pt.of_le (by decide)
  have hV2 : ∀ S ∈ mesh, ContDiff ℝ 2 (V S) := fun S _ ↦ by
    change ContDiff ℝ 2 (V T); exact hV3_pt.of_le (by decide)
  have hφ2 : ContDiff ℝ 2 φ := by dsimp only [φ]; fun_prop
  have hx_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (X T) _ q := fun q ↦ by
    have hden : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ (1 + s.2.1 ^ 2)⁻¹) _ q :=
      (hasDerivAt_inv (h1b q.2.1)).comp_hasFDerivAt q
        ((hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2))
    have hfull := ((hasFDerivAt_projA q).mul hden).sub
      (((hasFDerivAt_const (2 : ℝ) q).mul (hasFDerivAt_projB q)).mul (hasFDerivAt_projT q))
    exact hfull.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, X, div_eq_mul_inv])
  have hxa : ∀ q, pdA (X T) q = (1 + q.2.1 ^ 2)⁻¹ := fun q ↦ by
    simp [pdA_def, (hx_fd q).fderiv]
  have hxb : ∀ q, pdB (X T) q = -(2 * q.1 * q.2.1) / (1 + q.2.1 ^ 2) ^ 2 - 2 * q.2.2 :=
    fun q ↦ by simp [pdB_def, (hx_fd q).fderiv]; field_simp [h1b q.2.1]
  have hxt : ∀ q, pdT (X T) q = -2 * q.2.1 := fun q ↦ by simp [pdT_def, (hx_fd q).fderiv]
  have hya : ∀ q, pdA (Y T) q = 0 := fun q ↦ by simp [Y, pdA_def, (hasFDerivAt_projB q).fderiv]
  have hyb : ∀ q, pdB (Y T) q = 1 := fun q ↦ by simp [Y, pdB_def, (hasFDerivAt_projB q).fderiv]
  have hyt : ∀ q, pdT (Y T) q = 0 := fun q ↦ by simp [Y, pdT_def, (hasFDerivAt_projB q).fderiv]
  have hΔ_eq : ∀ q, jacDelta (X T) (Y T) q = (1 + q.2.1 ^ 2)⁻¹ := fun q ↦ by
    simp [jacDelta_def, hxa, hxb, hya, hyb]
  have hΔ_all : ∀ q, jacDelta (X T) (Y T) q = (1 + q.2.1 ^ 2)⁻¹ ∧ jacDelta (X T) (Y T) q ≠ 0 :=
    fun q ↦ ⟨hΔ_eq q, by rw [hΔ_eq q]; positivity⟩
  have hh_eq : swDepth (X T) (Y T) = fun q ↦ 1 + q.2.1 ^ 2 := funext fun q ↦ by
    simp [swDepth_def, (hΔ_all q).1]
  have hha : ∀ q, pdA (swDepth (X T) (Y T)) q = 0 := fun q ↦ by
    rw [hh_eq]
    have hfd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ 1 + s.2.1 ^ 2) _ q :=
      (hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2)
    simp [pdA_def, hfd.fderiv]
  have hhb : ∀ q, pdB (swDepth (X T) (Y T)) q = 2 * q.2.1 := fun q ↦ by
    rw [hh_eq]
    have hfd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ 1 + s.2.1 ^ 2) _ q :=
      (hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2)
    simp [pdB_def, hfd.fderiv]
  have hu_fd : ∀ q, HasFDerivAt (U T) _ q := fun q ↦
    (hasFDerivAt_const (-2 : ℝ) q).mul (hasFDerivAt_projB q)
  have hua : ∀ q, pdA (U T) q = 0 := fun q ↦ by simp [pdA_def, (hu_fd q).fderiv]
  have hub : ∀ q, pdB (U T) q = -2 := fun q ↦ by simp [pdB_def, (hu_fd q).fderiv]
  have hut : ∀ q, pdT (U T) q = 0 := fun q ↦ by simp [pdT_def, (hu_fd q).fderiv]
  have hva : ∀ q, pdA (V T) q = 0 := fun q ↦ by simp [V, pdA_def]
  have hvb : ∀ q, pdB (V T) q = 0 := fun q ↦ by simp [V, pdB_def]
  have hvt : ∀ q, pdT (V T) q = 0 := fun q ↦ by simp [V, pdT_def]
  have hcurl_half : ∀ w : ℝ × ℝ,
      fderiv ℝ (fun z : ℝ × ℝ ↦ z.1 / 2) w (1, 0) +
        fderiv ℝ (fun z : ℝ × ℝ ↦ z.2 / 2) w (0, 1) = 1 := fun w ↦ by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 / 2)
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) w := by
      simpa only [div_eq_inv_mul] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 / 2)
        ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
      simpa only [div_eq_inv_mul] using
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
    rw [h1.fderiv, h2.fderiv]; simp; norm_num
  have hSol : ∀ q : ℝ × ℝ × ℝ, sgPotentialFormSystem 1 1 (X T) (Y T) (U T) (V T) q :=
    fun q ↦ by
      simp only [sgPotentialFormSystem_def, hha q, hhb q, hxa q, hxb q, hya q, hyb q,
        hut q, hvt q, hxt q, hyt q]
      rw [hh_eq]
      dsimp only [U, V]
      refine ⟨?_, by simp, by simp, ?_⟩ <;> (field_simp [h1b q.2.1]; ring)
  have hEL_all : ∀ q : ℝ × ℝ × ℝ,
      eulerLagrange3D4X (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T) q = 0 ∧
      eulerLagrange3D4Y (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T) q = 0 ∧
      eulerLagrange3D4U (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T) q = 0 ∧
      eulerLagrange3D4V (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T) q = 0 :=
    fun q ↦ by
      dsimp only [L_ext]; rw [extRedLagrangianLift_hydonExtRed]
      exact (hydon_el_iff_potentialForm (g := 1) one_ne_zero
        (hP3.of_le (m := 1) (by decide)).contDiffAt
        (hR3.of_le (m := 1) (by decide)).contDiffAt
        (hp3.of_le (m := 1) (by decide)).contDiffAt
        (hr3.of_le (m := 1) (by decide)).contDiffAt
        (hcurl_half _) (by simpa using hcurl_half (U T q, V T q))
        (hX3_pt.of_le (m := 2) (by decide)).contDiffAt
        (hY3_pt.of_le (m := 2) (by decide)).contDiffAt
        (hU3_pt.differentiable (by decide) _)
        (hV3_pt.differentiable (by decide) _)
        (hΔ_all q).2).mpr (hSol q)
  have hres_pt : ∀ q, feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ q = 0 :=
    fun q ↦ by
      simp [feExtPVResidualIntegrand_def, (hEL_all q).1, (hEL_all q).2.1,
        (hEL_all q).2.2.1, (hEL_all q).2.2.2]
  have hφ_partials : ∀ z : ℝ × ℝ, labelPartialA φ z = 1 ∧ labelPartialB φ z = 0 := fun z ↦ by
    have hfd : HasFDerivAt φ (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
    exact ⟨by simp [labelPartialA_def, hfd.fderiv], by simp [labelPartialB_def, hfd.fderiv]⟩
  let M : ℝ × ℝ × ℝ → ℝ := fun q ↦
    (5 * q.1 * q.2.1 ^ 2 / (1 + q.2.1 ^ 2) ^ 2 + q.1 / (2 * (1 + q.2.1 ^ 2))) +
      4 * q.2.1 * q.2.2
  have hmom_eq : feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ = M := by
    ext q
    have hp := hydonExtRed_partials (g := 1) (s := extRedJet (X T) (Y T) (U T) (V T) q)
      (hP3.differentiable (by decide) _) (hR3.differentiable (by decide) _)
      (hp3.differentiable (by decide) _) (hr3.differentiable (by decide) _)
      (by simpa only [extRedJet_def] using (hΔ_all q).2)
    rw [feExtPVMomentumIntegrand_def]
    dsimp only [L_ext]
    rw [hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    simp only [(hφ_partials (q.1, q.2.1)).1, (hφ_partials (q.1, q.2.1)).2, extRedJet_def,
      hxb q, hxa q, hyb q, hya q, hub q, hua q, hvb q, hva q, X, Y, U, V, P, R, p, r, M]
    field_simp [h1b q.2.1]; ring
  have hM_c1 : ContDiff ℝ 1 M := by
    dsimp only [M]
    have hnum1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ 5 * q.1 * q.2.1 ^ 2) := by fun_prop
    have hden1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (1 + q.2.1 ^ 2) ^ 2) := by fun_prop
    have hden2 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ 2 * (1 + q.2.1 ^ 2)) := by fun_prop
    exact ((hnum1.div hden1 fun q ↦ pow_ne_zero 2 (h1b q.2.1)).add
      (contDiff_fst.div hden2 fun q ↦ mul_ne_zero two_ne_zero (h1b q.2.1))).add
      (by fun_prop)
  have hmom_val :
      deriv (fun t ↦ ∫ z in T.closedInterior,
        feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) 0 =
      4 * ∫ z in T.closedInterior, z 1 := by
    rw [show (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) =
        fun t ↦ ∫ z in T.closedInterior, M (embed2DT z t) by simp only [hmom_eq],
      (hasDerivAt_setIntegral_compact_embed2DT_of_contDiffAt
        (FiniteElement.isCompact_closedInterior T) fun _ _ ↦ hM_c1.contDiffAt).deriv]
    have hpdT_m : ∀ z : EuclideanSpace ℝ (Fin 2), pdT M (embed2DT z 0) = 4 * z 1 := fun z ↦ by
      rw [embed2DT_def]
      refine pdT_eq_of_hasDerivAt (hM_c1.differentiable one_ne_zero _) ?_
      have hd := (hasDerivAt_const (0 : ℝ)
            (5 * z 0 * z 1 ^ 2 / (1 + z 1 ^ 2) ^ 2 + z 0 / (2 * (1 + z 1 ^ 2)))).add
          ((hasDerivAt_id (0 : ℝ)).const_mul (4 * z 1))
      exact hd.congr_deriv (by ring)
    rw [setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet
      fun z _ ↦ hpdT_m z, integral_const_mul]
  have hmem_iff : ∀ w : EuclideanSpace ℝ (Fin 2),
      w ∈ T.closedInterior ↔ 0 ≤ 1 - w 0 - w 1 ∧ 0 ≤ w 0 ∧ 0 ≤ w 1 := fun w ↦ by
    simp only [T, FiniteElement.refSimplex_two_eq_refTriangle2D,
      FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
    exact ⟨fun h ↦ ⟨(FiniteElement.barycentricCoord_refTriangle2D w).1 ▸ h 0,
        (FiniteElement.barycentricCoord_refTriangle2D w).2.1 ▸ h 1,
        (FiniteElement.barycentricCoord_refTriangle2D w).2.2 ▸ h 2⟩,
      fun ⟨h0, h1, h2⟩ i ↦ by
        fin_cases i <;> simp [FiniteElement.barycentricCoord_refTriangle2D, h0, h1, h2]⟩
  have hy_pos : 0 < ∫ z in T.closedInterior, z 1 := by
    rw [← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T),
      setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le
        (isOpen_interior.measure_pos volume (FiniteElement.nonempty_interior_closedInterior T))
        (measure_mono fun z hz ↦ ?_)
      obtain ⟨rad, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
      have hball : z - (rad / 2) • EuclideanSpace.single (1 : Fin 2) 1 ∈
          interior T.closedInterior := by
        have hnorm1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2))‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp
        refine hr_sub ?_
        rw [mem_ball, dist_self_sub_left, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
          hnorm1, mul_one]; exact half_lt_self hr_pos
      refine ⟨fun h1 ↦ ?_, hz⟩
      have hm := (hmem_iff _).mp (interior_subset hball)
      simp [h1] at hm; linarith
    · rw [Filter.EventuallyLE, ae_restrict_iff' isOpen_interior.measurableSet]
      exact Eventually.of_forall fun z hz ↦ ((hmem_iff z).mp (interior_subset hz)).2.2
    · exact (integrableOn_closedInterior_of_continuous T (by fun_prop)).mono_set interior_subset
  have hlim_zero := hydon_fe_relabelling_pv_continuum_limit hmesh 1 (0 : ℝ)
    (hP3.of_le (by decide)) (hR3.of_le (by decide))
    (hp3.of_le (by decide)) (hr3.of_le (by decide))
    hX2 hY2 hU2 hV2 hφ2 (fun _ _ q _ ↦ (hΔ_all _).2)
  have hslab_zero := fe_ext_relabelling_pv_identity hmesh (L_ext := L_ext)
    (t_n := (0 : ℝ)) (t_np1 := 1)
    (fun S _ t _ z _ ↦ contDiffAt_hydonExtRed (g := 1)
      (hP3.of_le (by decide)).contDiffAt (hR3.of_le (by decide)).contDiffAt
      (hp3.of_le (by decide)).contDiffAt (hr3.of_le (by decide)).contDiffAt
      (by simpa [extRedJet_def] using (hΔ_all _).2))
    hX2 hY2 hU2 hV2 hφ2
  have hres0_int : (∫ z in T.closedInterior,
      feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z 0)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ hres_pt (embed2DT z 0)
  have hlim_single : (∫ z in T.closedInterior,
        feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z 0)) +
      deriv (fun t ↦ ∫ z in T.closedInterior,
        feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) 0 +
      (∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
        orientedFacetJump hmesh
            (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z 0 *
          ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) = 0 := by
    have hlim' := hlim_zero
    dsimp only [mesh] at hlim'
    rw [Finset.sum_singleton] at hlim'
    exact hlim'
  have hsg_cons : ∀ z ∈ interior T.closedInterior,
      pdT (sgPotentialVorticity 1 (X T) (Y T) (U T) (V T)) (embed2DT z 0) = 0 := fun z _ ↦
    sgPotentialVorticity_conserved (g := 1) (f := 1) one_ne_zero
      hX3_pt.contDiffAt hY3_pt.contDiffAt hU3_pt.contDiffAt hV3_pt.contDiffAt
      (hΔ_all _).2 (Eventually.of_forall hSol)
  exact ⟨σ, 1, hmesh, hres_pt, by linarith [hmom_val, hy_pos],
    by linarith [hlim_single, hres0_int, hmom_val, hy_pos], hlim_zero, hslab_zero, hsg_cons⟩

end ExtendedFEWitness

end Papers.arxiv_2304_10913
