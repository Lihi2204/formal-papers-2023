module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10913.SemiGeostrophicFormulation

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

/-!
# Semi-Geostrophic Potential Vorticity Conservation (Example 2)

Formalization of the extended reduced Lagrangian variational identities and conservation of
semi-geostrophic potential vorticity from Subsection 2.2 (Example 2) of Elizabeth L. Mansfield,
*On discrete analogues of potential vorticity for variational shallow water systems*
(`arXiv:2304.10913v2`, `PotVortPrePr-FEMv2.tex` lines 438–448):

1. **Extended reduced Lagrangians `L_ext(x, y, Δ, x_t, y_t, u, v, u_t, v_t)`**:
   Jet lift `extRedLagrangianLift`, 9-variable partial accessors, and chain-rule decomposition
   for all 16 jet partials of `extRedLagrangianLift L_ext`.
2. **Extended smooth linear momentum & cross-differentiation (`\label{potvortsmoothoneSGPOT}`,
   lines 438–442)**:
   Four-variable linear momentum identities `ext_smooth_linear_momentum_a` and
   `ext_smooth_linear_momentum_b`, eliminating `L_ext - Δ ∂L_ext/∂Δ` to yield
   `potvortsmoothoneSGPOT`.
3. **Semi-geostrophic potential vorticity density & conservation (`\label{eq:1.9}`,
   lines 443–448)**:
   Evaluation of the extended cross-differentiated momentum density for Hydon's Lagrangian
   (using the true partials `L_{ut} = -r`, `L_{vt} = p`, avoiding the sign typo on line 444)
   equals `-Ω*`, implying particle conservation `D_t Ω* = 0` on potential-form solutions under
   standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_10913.ExtRedLagSpace`,
  `Papers.arxiv_2304_10913.extRedLagrangianLift`,
  `Papers.arxiv_2304_10913.extRedJet`,
  `Papers.arxiv_2304_10913.extRed_lagrangian_partials`,
  `Papers.arxiv_2304_10913.extRed_el_identities`.
* `Papers.arxiv_2304_10913.ext_smooth_linear_momentum_a`,
  `Papers.arxiv_2304_10913.ext_smooth_linear_momentum_b`,
  `Papers.arxiv_2304_10913.potvortsmoothoneSGPOT`.
* `Papers.arxiv_2304_10913.hydon_vel_curl_eq_jacDelta_invJac`,
  `Papers.arxiv_2304_10913.hydon_extended_pv_density_eq_neg_sgPV`,
  `Papers.arxiv_2304_10913.sgPotentialVorticity_conserved`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 438–442: `ExtRedLagSpace`, `extRedLagrangianLift`,
    `extRed_lagrangian_partials`, `ext_smooth_linear_momentum_a`, `ext_smooth_linear_momentum_b`,
    `potvortsmoothoneSGPOT`.
  * Lines 443–448: `hydon_vel_curl_eq_jacDelta_invJac`,
    `hydon_extended_pv_density_eq_neg_sgPV`, `sgPotentialVorticity_conserved`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter Real Topology

/-! ### 1. Extended Reduced Lagrangians and Linear Momenta (L438–442) -/

section ExtendedReducedPV

/-- Extended reduced Lagrangian argument space `(x, y, Δ, x_t, y_t, u, v, u_t, v_t)`. -/
abbrev ExtRedLagSpace := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Lift of an extended relabelling-invariant Lagrangian `L_ext` to `Jet3D4Space`. -/
def extRedLagrangianLift (L_ext : ExtRedLagSpace → ℝ) : Jet3D4Space → ℝ :=
  fun q ↦ L_ext (q.2.1.1, q.2.1.2.1,
    q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1,
    q.2.2.1.2.2, q.2.2.2.1.2.2,
    q.2.1.2.2.1, q.2.1.2.2.2,
    q.2.2.2.2.1.2.2, q.2.2.2.2.2.2.2)

/-- Extended reduced jet evaluation `(x, y, Δ, x_t, y_t, u, v, u_t, v_t)` at `(a, b, t)`. -/
noncomputable def extRedJet (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ExtRedLagSpace :=
  (x p, y p, jacDelta x y p, pdT x p, pdT y p, u p, v p, pdT u p, pdT v p)

/-- Partial derivative `∂L_ext/∂x`. -/
noncomputable def extRedPartialX (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (1, 0, 0, 0, 0, 0, 0, 0, 0)
/-- Partial derivative `∂L_ext/∂y`. -/
noncomputable def extRedPartialY (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 1, 0, 0, 0, 0, 0, 0, 0)
/-- Partial derivative `∂L_ext/∂Δ`. -/
noncomputable def extRedPartialDelta (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 0, 1, 0, 0, 0, 0, 0, 0)
/-- Partial derivative `∂L_ext/∂x_t`. -/
noncomputable def extRedPartialXt (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 0, 0, 1, 0, 0, 0, 0, 0)
/-- Partial derivative `∂L_ext/∂y_t`. -/
noncomputable def extRedPartialYt (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 0, 0, 0, 1, 0, 0, 0, 0)
/-- Partial derivative `∂L_ext/∂u`. -/
noncomputable def extRedPartialU (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 0, 0, 0, 0, 1, 0, 0, 0)
/-- Partial derivative `∂L_ext/∂v`. -/
noncomputable def extRedPartialV (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 1, 0, 0)
/-- Partial derivative `∂L_ext/∂u_t`. -/
noncomputable def extRedPartialUt (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 1, 0)
/-- Partial derivative `∂L_ext/∂v_t`. -/
noncomputable def extRedPartialVt (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) : ℝ :=
  fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 0, 1)

lemma extRedLagrangianLift_def (L_ext : ExtRedLagSpace → ℝ) (q : Jet3D4Space) :
    extRedLagrangianLift L_ext q = L_ext (q.2.1.1, q.2.1.2.1,
      q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1,
      q.2.2.1.2.2, q.2.2.2.1.2.2,
      q.2.1.2.2.1, q.2.1.2.2.2,
      q.2.2.2.2.1.2.2, q.2.2.2.2.2.2.2) := by rfl

lemma extRedJet_def (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    extRedJet x y u v p =
      (x p, y p, jacDelta x y p, pdT x p, pdT y p, u p, v p, pdT u p, pdT v p) := by rfl

lemma extRedPartialX_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialX L_ext r = fderiv ℝ L_ext r (1, 0, 0, 0, 0, 0, 0, 0, 0) := by rfl
lemma extRedPartialY_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialY L_ext r = fderiv ℝ L_ext r (0, 1, 0, 0, 0, 0, 0, 0, 0) := by rfl
lemma extRedPartialDelta_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialDelta L_ext r = fderiv ℝ L_ext r (0, 0, 1, 0, 0, 0, 0, 0, 0) := by rfl
lemma extRedPartialXt_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialXt L_ext r = fderiv ℝ L_ext r (0, 0, 0, 1, 0, 0, 0, 0, 0) := by rfl
lemma extRedPartialYt_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialYt L_ext r = fderiv ℝ L_ext r (0, 0, 0, 0, 1, 0, 0, 0, 0) := by rfl
lemma extRedPartialU_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialU L_ext r = fderiv ℝ L_ext r (0, 0, 0, 0, 0, 1, 0, 0, 0) := by rfl
lemma extRedPartialV_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialV L_ext r = fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 1, 0, 0) := by rfl
lemma extRedPartialUt_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialUt L_ext r = fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 1, 0) := by rfl
lemma extRedPartialVt_def (L_ext : ExtRedLagSpace → ℝ) (r : ExtRedLagSpace) :
    extRedPartialVt L_ext r = fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 0, 1) := by rfl

lemma extRedLagrangianLift_jet3D4 (L_ext : ExtRedLagSpace → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    extRedLagrangianLift L_ext (jet3D4 x y u v p) = L_ext (extRedJet x y u v p) := by
  simp only [extRedLagrangianLift_def, jet3D4_def, extRedJet_def, jacDelta_def]

private lemma pdA_eq_dd (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdA f p = dirDeriv3D f (1, 0, 0) p := by rw [pdA_def, dirDeriv3D_def]
private lemma pdB_eq_dd (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdB f p = dirDeriv3D f (0, 1, 0) p := by rw [pdB_def, dirDeriv3D_def]
private lemma pdT_eq_dd (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdT f p = dirDeriv3D f (0, 0, 1) p := by rw [pdT_def, dirDeriv3D_def]
private lemma pdA_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdA f = dirDeriv3D f (1, 0, 0) :=
  funext (pdA_eq_dd f)
private lemma pdB_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdB f = dirDeriv3D f (0, 1, 0) :=
  funext (pdB_eq_dd f)
private lemma pdT_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdT f = dirDeriv3D f (0, 0, 1) :=
  funext (pdT_eq_dd f)

private lemma jacDelta_eq_dd (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    jacDelta x y p = dirDeriv3D x (1, 0, 0) p * dirDeriv3D y (0, 1, 0) p -
      dirDeriv3D x (0, 1, 0) p * dirDeriv3D y (1, 0, 0) p := by
  rw [jacDelta_def, pdA_eq_dd, pdB_eq_dd, pdA_eq_dd, pdB_eq_dd]

private noncomputable def extRedMapFDeriv (q : Jet3D4Space) :
    Jet3D4Space →L[ℝ] ExtRedLagSpace :=
  let hs : Jet3D4Space →L[ℝ] (ℝ × ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _
  let hf := (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ) _).comp hs
  let hd := (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ × ℝ) _).comp hs
  let hdx := (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) _).comp hd
  let hdy := (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp hd)
  let hdu := (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp hd))
  let hdv := (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp hd))
  let hx := (ContinuousLinearMap.fst ℝ ℝ _).comp hf
  let hy := (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hf)
  let hu := (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hf))
  let hv := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hf))
  let hxa := (ContinuousLinearMap.fst ℝ ℝ _).comp hdx
  let hxb := (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hdx)
  let hxt := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hdx)
  let hya := (ContinuousLinearMap.fst ℝ ℝ _).comp hdy
  let hyb := (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hdy)
  let hyt := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hdy)
  let hut := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hdu)
  let hvt := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp hdv)
  let hΔ := (q.2.2.1.1 • hyb + q.2.2.2.1.2.1 • hxa) - (q.2.2.1.2.1 • hya + q.2.2.2.1.1 • hxb)
  hx.prod (hy.prod (hΔ.prod (hxt.prod (hyt.prod (hu.prod (hv.prod (hut.prod hvt)))))))

private lemma hasFDerivAt_extRedMap (q : Jet3D4Space) :
    HasFDerivAt (𝕜 := ℝ)
      (fun u : Jet3D4Space ↦ (u.2.1.1, u.2.1.2.1,
        u.2.2.1.1 * u.2.2.2.1.2.1 - u.2.2.1.2.1 * u.2.2.2.1.1,
        u.2.2.1.2.2, u.2.2.2.1.2.2, u.2.1.2.2.1, u.2.1.2.2.2,
        u.2.2.2.2.1.2.2, u.2.2.2.2.2.2.2))
      (extRedMapFDeriv q) q := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hf := (hasFDerivAt_fst (𝕜 := ℝ)).comp q hs
  have hd := (hasFDerivAt_snd (𝕜 := ℝ)).comp q hs
  have hdx := (hasFDerivAt_fst (𝕜 := ℝ)).comp q hd
  have hdy := (hasFDerivAt_fst (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hd)
  have hdu := (hasFDerivAt_fst (𝕜 := ℝ)).comp q
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hd))
  have hdv := (hasFDerivAt_snd (𝕜 := ℝ)).comp q
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hd))
  have hx := (hasFDerivAt_fst (𝕜 := ℝ)).comp q hf
  have hy := (hasFDerivAt_fst (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hf)
  have hu := (hasFDerivAt_fst (𝕜 := ℝ)).comp q
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hf))
  have hv := (hasFDerivAt_snd (𝕜 := ℝ)).comp q
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hf))
  have hxa := (hasFDerivAt_fst (𝕜 := ℝ)).comp q hdx
  have hxb := (hasFDerivAt_fst (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hdx)
  have hxt := (hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hdx)
  have hya := (hasFDerivAt_fst (𝕜 := ℝ)).comp q hdy
  have hyb := (hasFDerivAt_fst (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hdy)
  have hyt := (hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hdy)
  have hut := (hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hdu)
  have hvt := (hasFDerivAt_snd (𝕜 := ℝ)).comp q ((hasFDerivAt_snd (𝕜 := ℝ)).comp q hdv)
  exact hx.prodMk (hy.prodMk (((hxa.mul hyb).sub (hxb.mul hya)).prodMk
    (hxt.prodMk (hyt.prodMk (hu.prodMk (hv.prodMk (hut.prodMk hvt)))))))

private lemma extRedMapFDeriv_apply (q w : Jet3D4Space) :
    extRedMapFDeriv q w = (w.2.1.1, w.2.1.2.1,
      q.2.2.1.1 * w.2.2.2.1.2.1 + q.2.2.2.1.2.1 * w.2.2.1.1 -
        (q.2.2.1.2.1 * w.2.2.2.1.1 + q.2.2.2.1.1 * w.2.2.1.2.1),
      w.2.2.1.2.2, w.2.2.2.1.2.2, w.2.1.2.2.1, w.2.1.2.2.2,
      w.2.2.2.2.1.2.2, w.2.2.2.2.2.2.2) := by
  simp [extRedMapFDeriv]

/-- **Chain-rule partial derivatives of `L_ext(x, y, Δ, x_t, y_t, u, v, u_t, v_t)`** (L438–442):
expresses all 16 jet partials of `extRedLagrangianLift L_ext` in terms of `L_ext`'s 9 partials. -/
theorem extRed_lagrangian_partials {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : DifferentiableAt ℝ L_ext (extRedJet x y u v p)) :
    let L := extRedLagrangianLift L_ext
    let r := extRedJet x y u v p
    sw4PartialX L (jet3D4 x y u v p) = extRedPartialX L_ext r ∧
    sw4PartialY L (jet3D4 x y u v p) = extRedPartialY L_ext r ∧
    sw4PartialU L (jet3D4 x y u v p) = extRedPartialU L_ext r ∧
    sw4PartialV L (jet3D4 x y u v p) = extRedPartialV L_ext r ∧
    sw4PartialXa L (jet3D4 x y u v p) = pdB y p * extRedPartialDelta L_ext r ∧
    sw4PartialXb L (jet3D4 x y u v p) = -pdA y p * extRedPartialDelta L_ext r ∧
    sw4PartialXt L (jet3D4 x y u v p) = extRedPartialXt L_ext r ∧
    sw4PartialYa L (jet3D4 x y u v p) = -pdB x p * extRedPartialDelta L_ext r ∧
    sw4PartialYb L (jet3D4 x y u v p) = pdA x p * extRedPartialDelta L_ext r ∧
    sw4PartialYt L (jet3D4 x y u v p) = extRedPartialYt L_ext r ∧
    sw4PartialUa L (jet3D4 x y u v p) = 0 ∧
    sw4PartialUb L (jet3D4 x y u v p) = 0 ∧
    sw4PartialUt L (jet3D4 x y u v p) = extRedPartialUt L_ext r ∧
    sw4PartialVa L (jet3D4 x y u v p) = 0 ∧
    sw4PartialVb L (jet3D4 x y u v p) = 0 ∧
    sw4PartialVt L (jet3D4 x y u v p) = extRedPartialVt L_ext r := by
  intro L r
  have hL' : DifferentiableAt ℝ L_ext
      ((jet3D4 x y u v p).2.1.1, (jet3D4 x y u v p).2.1.2.1,
        (jet3D4 x y u v p).2.2.1.1 * (jet3D4 x y u v p).2.2.2.1.2.1 -
          (jet3D4 x y u v p).2.2.1.2.1 * (jet3D4 x y u v p).2.2.2.1.1,
        (jet3D4 x y u v p).2.2.1.2.2, (jet3D4 x y u v p).2.2.2.1.2.2,
        (jet3D4 x y u v p).2.1.2.2.1, (jet3D4 x y u v p).2.1.2.2.2,
        (jet3D4 x y u v p).2.2.2.2.1.2.2, (jet3D4 x y u v p).2.2.2.2.2.2.2) := by
    simpa only [extRedJet_def, jet3D4_def, jacDelta_def] using hL
  have hc := hL'.hasFDerivAt.comp (jet3D4 x y u v p) (hasFDerivAt_extRedMap (jet3D4 x y u v p))
  have hL_comp : extRedLagrangianLift L_ext =
      L_ext ∘ fun w : Jet3D4Space ↦ (w.2.1.1, w.2.1.2.1,
        w.2.2.1.1 * w.2.2.2.1.2.1 - w.2.2.1.2.1 * w.2.2.2.1.1,
        w.2.2.1.2.2, w.2.2.2.1.2.2, w.2.1.2.2.1, w.2.1.2.2.2,
        w.2.2.2.2.1.2.2, w.2.2.2.2.2.2.2) := by
    ext w; exact extRedLagrangianLift_def L_ext w
  dsimp only [L]
  rw [hL_comp]
  simp only [sw4PartialX_def, sw4PartialY_def, sw4PartialU_def, sw4PartialV_def,
    sw4PartialXa_def, sw4PartialXb_def, sw4PartialXt_def, sw4PartialYa_def,
    sw4PartialYb_def, sw4PartialYt_def, sw4PartialUa_def, sw4PartialUb_def,
    sw4PartialUt_def, sw4PartialVa_def, sw4PartialVb_def, sw4PartialVt_def, hc.fderiv]
  have hL_pt : (x p, y p, pdA x p * pdB y p - pdB x p * pdA y p, pdT x p, pdT y p,
      u p, v p, pdT u p, pdT v p) = extRedJet x y u v p := by
    simp only [extRedJet_def, jacDelta_def]
  have hvec : ∀ c : ℝ,
      (0, 0, c, 0, 0, 0, 0, 0, 0) = c • ((0, 0, 1, 0, 0, 0, 0, 0, 0) : ExtRedLagSpace) :=
    fun c ↦ by ext <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [r, ContinuousLinearMap.comp_apply, extRedMapFDeriv_apply,
        extRedPartialX_def, extRedPartialY_def, extRedPartialDelta_def, extRedPartialXt_def,
        extRedPartialYt_def, extRedPartialU_def, extRedPartialV_def, extRedPartialUt_def,
        extRedPartialVt_def, jet3D4_def]
      rw [hL_pt]
      try rw [hvec, map_smul, smul_eq_mul]
      ring

lemma contDiffAt_extRedJet {n : ℕ} {x y u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u p) (hv : ContDiffAt ℝ (n + 1 : ℕ) v p) :
    ContDiffAt ℝ n (extRedJet x y u v) p := by
  have hfn : extRedJet x y u v = fun q ↦ (x q, y q,
      dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
        dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q,
      dirDeriv3D x (0, 0, 1) q, dirDeriv3D y (0, 0, 1) q, u q, v q,
      dirDeriv3D u (0, 0, 1) q, dirDeriv3D v (0, 0, 1) q) := by
    ext q <;> simp only [extRedJet_def, jacDelta_eq_dd, pdT_eq_dd]
  rw [hfn]
  have hle : (n : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by norm_cast; omega
  exact (hx.of_le hle).prodMk ((hy.of_le hle).prodMk
    ((((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
      ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))).prodMk
      ((contDiffAt_dirDeriv3D (0, 0, 1) hx).prodMk ((contDiffAt_dirDeriv3D (0, 0, 1) hy).prodMk
        ((hu.of_le hle).prodMk ((hv.of_le hle).prodMk
          ((contDiffAt_dirDeriv3D (0, 0, 1) hu).prodMk
            (contDiffAt_dirDeriv3D (0, 0, 1) hv))))))))

private lemma extRedJet_continuousAt {x y u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ContinuousAt (extRedJet x y u v) p :=
  (contDiffAt_extRedJet (n := 1) hx hy hu hv).continuousAt

lemma contDiffAt_extRedPartial {n : ℕ} {L_ext : ExtRedLagSpace → ℝ} {r : ExtRedLagSpace}
    (hL : ContDiffAt ℝ (n + 1 : ℕ) L_ext r) (v : ExtRedLagSpace) :
    ContDiffAt ℝ n (fun u ↦ fderiv ℝ L_ext u v) r :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp r
    (hL.fderiv_right (by norm_cast))

lemma extRed_el_identities {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : ContDiffAt ℝ 1 L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    let L := extRedLagrangianLift L_ext
    eulerLagrange3D4X L x y u v p =
      extRedPartialX L_ext (extRedJet x y u v p) -
        pdA (fun q ↦ pdB y q * extRedPartialDelta L_ext (extRedJet x y u v q)) p -
        pdB (fun q ↦ -pdA y q * extRedPartialDelta L_ext (extRedJet x y u v q)) p -
        pdT (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p ∧
    eulerLagrange3D4Y L x y u v p =
      extRedPartialY L_ext (extRedJet x y u v p) -
        pdA (fun q ↦ -pdB x q * extRedPartialDelta L_ext (extRedJet x y u v q)) p -
        pdB (fun q ↦ pdA x q * extRedPartialDelta L_ext (extRedJet x y u v q)) p -
        pdT (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p ∧
    eulerLagrange3D4U L x y u v p =
      extRedPartialU L_ext (extRedJet x y u v p) -
        pdT (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p ∧
    eulerLagrange3D4V L x y u v p =
      extRedPartialV L_ext (extRedJet x y u v p) -
        pdT (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p := by
  intro L
  have hL_nhds : {r | ContDiffAt ℝ 1 L_ext r} ∈ 𝓝 (extRedJet x y u v p) :=
    hL.eventually (by decide)
  have hL_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ L_ext (extRedJet x y u v q) :=
    (Filter.Tendsto.eventually (extRedJet_continuousAt hx hy hu hv) hL_nhds).mono
      fun _ h ↦ h.differentiableAt one_ne_zero
  obtain ⟨hpX, hpY, hpU, hpV, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    extRed_lagrangian_partials (hL.differentiableAt one_ne_zero)
  let e := fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)
  have hXa : (fun q ↦ sw4PartialXa L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun q ↦ pdB y q * e q :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.1
  have hXb : (fun q ↦ sw4PartialXb L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun q ↦ -pdA y q * e q :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.1
  have hXt : (fun q ↦ sw4PartialXt L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q) :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.1
  have hYa : (fun q ↦ sw4PartialYa L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun q ↦ -pdB x q * e q :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.1
  have hYb : (fun q ↦ sw4PartialYb L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun q ↦ pdA x q * e q :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.1
  have hYt : (fun q ↦ sw4PartialYt L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q) :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.2.1
  have hUa : (fun q ↦ sw4PartialUa L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.2.2.1
  have hUb : (fun q ↦ sw4PartialUb L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.2.2.2.1
  have hUt : (fun q ↦ sw4PartialUt L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q) :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVa : (fun q ↦ sw4PartialVa L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVb : (fun q ↦ sw4PartialVb L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVt : (fun q ↦ sw4PartialVt L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q) :=
    hL_ev.mono fun _ h ↦ (extRed_lagrangian_partials h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [L, eulerLagrange3D4X_def, pdA_def, pdB_def, pdT_def,
      hXa.fderiv_eq, hXb.fderiv_eq, hXt.fderiv_eq, hpX, e]
  · simp only [L, eulerLagrange3D4Y_def, pdA_def, pdB_def, pdT_def,
      hYa.fderiv_eq, hYb.fderiv_eq, hYt.fderiv_eq, hpY, e]
  · simp only [L, eulerLagrange3D4U_def, pdA_def, pdB_def, pdT_def,
      hUa.fderiv_eq, hUb.fderiv_eq, hUt.fderiv_eq, fderiv_const_apply, zero_apply, hpU, sub_zero]
  · simp only [L, eulerLagrange3D4V_def, pdA_def, pdB_def, pdT_def,
      hVa.fderiv_eq, hVb.fderiv_eq, hVt.fderiv_eq, fderiv_const_apply, zero_apply, hpV, sub_zero]

private lemma fderiv_extRed_apply (L_ext : ExtRedLagSpace → ℝ) (r w : ExtRedLagSpace) :
    fderiv ℝ L_ext r w =
      extRedPartialX L_ext r * w.1 + extRedPartialY L_ext r * w.2.1 +
      extRedPartialDelta L_ext r * w.2.2.1 + extRedPartialXt L_ext r * w.2.2.2.1 +
      extRedPartialYt L_ext r * w.2.2.2.2.1 + extRedPartialU L_ext r * w.2.2.2.2.2.1 +
      extRedPartialV L_ext r * w.2.2.2.2.2.2.1 + extRedPartialUt L_ext r * w.2.2.2.2.2.2.2.1 +
      extRedPartialVt L_ext r * w.2.2.2.2.2.2.2.2 := by
  have hw : w = w.1 • ((1, 0, 0, 0, 0, 0, 0, 0, 0) : ExtRedLagSpace) +
      w.2.1 • (0, 1, 0, 0, 0, 0, 0, 0, 0) +
      w.2.2.1 • (0, 0, 1, 0, 0, 0, 0, 0, 0) +
      w.2.2.2.1 • (0, 0, 0, 1, 0, 0, 0, 0, 0) +
      w.2.2.2.2.1 • (0, 0, 0, 0, 1, 0, 0, 0, 0) +
      w.2.2.2.2.2.1 • (0, 0, 0, 0, 0, 1, 0, 0, 0) +
      w.2.2.2.2.2.2.1 • (0, 0, 0, 0, 0, 0, 1, 0, 0) +
      w.2.2.2.2.2.2.2.1 • (0, 0, 0, 0, 0, 0, 0, 1, 0) +
      w.2.2.2.2.2.2.2.2 • (0, 0, 0, 0, 0, 0, 0, 0, 1) := by ext <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul, extRedPartialX_def, extRedPartialY_def,
    extRedPartialDelta_def, extRedPartialXt_def, extRedPartialYt_def, extRedPartialU_def,
    extRedPartialV_def, extRedPartialUt_def, extRedPartialVt_def]
  ring

private lemma extRedJet_dirDeriv_comp {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {w p : ℝ × ℝ × ℝ} (hL : DifferentiableAt ℝ L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    dirDeriv3D (fun q ↦ L_ext (extRedJet x y u v q)) w p =
      extRedPartialX L_ext (extRedJet x y u v p) * dirDeriv3D x w p +
      extRedPartialY L_ext (extRedJet x y u v p) * dirDeriv3D y w p +
      extRedPartialDelta L_ext (extRedJet x y u v p) * dirDeriv3D (jacDelta x y) w p +
      extRedPartialXt L_ext (extRedJet x y u v p) * dirDeriv3D (pdT x) w p +
      extRedPartialYt L_ext (extRedJet x y u v p) * dirDeriv3D (pdT y) w p +
      extRedPartialU L_ext (extRedJet x y u v p) * dirDeriv3D u w p +
      extRedPartialV L_ext (extRedJet x y u v p) * dirDeriv3D v w p +
      extRedPartialUt L_ext (extRedJet x y u v p) * dirDeriv3D (pdT u) w p +
      extRedPartialVt L_ext (extRedJet x y u v p) * dirDeriv3D (pdT v) w p := by
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx
  have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy
  have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have hΔ_eq : jacDelta x y = dirDeriv3D x (1, 0, 0) * dirDeriv3D y (0, 1, 0) -
      dirDeriv3D x (0, 1, 0) * dirDeriv3D y (1, 0, 0) := funext (jacDelta_eq_dd x y)
  have hΔ_d : DifferentiableAt ℝ (jacDelta x y) p := by
    rw [hΔ_eq]; exact (hxa.mul hyb).sub (hxb.mul hya)
  have hxt_d : DifferentiableAt ℝ (pdT x) p := by
    simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hx
  have hyt_d : DifferentiableAt ℝ (pdT y) p := by
    simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hy
  have hut_d : DifferentiableAt ℝ (pdT u) p := by
    simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hu
  have hvt_d : DifferentiableAt ℝ (pdT v) p := by
    simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hv
  have hjet_fd := ((hx.differentiableAt (by decide)).hasFDerivAt).prodMk
    (((hy.differentiableAt (by decide)).hasFDerivAt).prodMk (hΔ_d.hasFDerivAt.prodMk
      (hxt_d.hasFDerivAt.prodMk (hyt_d.hasFDerivAt.prodMk
        (((hu.differentiableAt (by decide)).hasFDerivAt).prodMk
          (((hv.differentiableAt (by decide)).hasFDerivAt).prodMk
            (hut_d.hasFDerivAt.prodMk hvt_d.hasFDerivAt)))))))
  have hc : HasFDerivAt (fun q ↦ L_ext (extRedJet x y u v q)) _ p :=
    hL.hasFDerivAt.comp p hjet_fd
  refine (dirDeriv3D_eq_of_hasFDerivAt hc).trans ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_extRed_apply]
  simp only [ContinuousLinearMap.prod_apply, ← dirDeriv3D_def]

private lemma ext_smooth_linear_momentum_dir {L_ext : ExtRedLagSpace → ℝ}
    {x y u v : ℝ × ℝ × ℝ → ℝ} {w p : ℝ × ℝ × ℝ} (hw : w.2.2 = 0)
    (hL : ContDiffAt ℝ 1 L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hpΔ : DifferentiableAt ℝ (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p)
    (hput : DifferentiableAt ℝ (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p)
    (hpvt : DifferentiableAt ℝ (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p) :
    let L := extRedLagrangianLift L_ext
    dirDeriv3D x w p * eulerLagrange3D4X L x y u v p +
      dirDeriv3D y w p * eulerLagrange3D4Y L x y u v p +
      dirDeriv3D u w p * eulerLagrange3D4U L x y u v p +
      dirDeriv3D v w p * eulerLagrange3D4V L x y u v p =
      dirDeriv3D (fun q ↦ L_ext (extRedJet x y u v q) -
        jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q)) w p -
      pdT (fun q ↦
        dirDeriv3D x w q * extRedPartialXt L_ext (extRedJet x y u v q) +
        dirDeriv3D y w q * extRedPartialYt L_ext (extRedJet x y u v q) +
        dirDeriv3D u w q * extRedPartialUt L_ext (extRedJet x y u v q) +
        dirDeriv3D v w q * extRedPartialVt L_ext (extRedJet x y u v q)) p := by
  intro L
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx
  have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy
  have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have hxw := diffAt_dirDeriv3D w hx
  have hyw := diffAt_dirDeriv3D w hy
  have huw := diffAt_dirDeriv3D w hu
  have hvw := diffAt_dirDeriv3D w hv
  have hL_at := hL.differentiableAt one_ne_zero
  have hΔ_eq : jacDelta x y = dirDeriv3D x (1, 0, 0) * dirDeriv3D y (0, 1, 0) -
      dirDeriv3D x (0, 1, 0) * dirDeriv3D y (1, 0, 0) := funext (jacDelta_eq_dd x y)
  have hΔ_d : DifferentiableAt ℝ (jacDelta x y) p := by
    rw [hΔ_eq]; exact (hxa.mul hyb).sub (hxb.mul hya)
  have hLj_d : DifferentiableAt ℝ (fun q ↦ L_ext (extRedJet x y u v q)) p := by
    have hxt_d : DifferentiableAt ℝ (pdT x) p := by
      simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hx
    have hyt_d : DifferentiableAt ℝ (pdT y) p := by
      simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hy
    have hut_d : DifferentiableAt ℝ (pdT u) p := by
      simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hu
    have hvt_d : DifferentiableAt ℝ (pdT v) p := by
      simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hv
    exact hL_at.comp p (((hx.differentiableAt (by decide)).prodMk
      ((hy.differentiableAt (by decide)).prodMk (hΔ_d.prodMk
        (hxt_d.prodMk (hyt_d.prodMk ((hu.differentiableAt (by decide)).prodMk
          ((hv.differentiableAt (by decide)).prodMk (hut_d.prodMk hvt_d)))))))))
  have hΔ_dir : dirDeriv3D (jacDelta x y) w p =
      dirDeriv3D (pdA x) w p * pdB y p + pdA x p * dirDeriv3D (pdB y) w p -
        (dirDeriv3D (pdB x) w p * pdA y p + pdB x p * dirDeriv3D (pdA y) w p) := by
    rw [hΔ_eq]
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hxa.hasFDerivAt.mul hyb.hasFDerivAt).sub (hxb.hasFDerivAt.mul hya.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def,
      pdA_fun_eq, pdB_fun_eq, pdA_def, pdB_def]; ring
  obtain ⟨hELx, hELy, hELu, hELv⟩ := extRed_el_identities hL hx hy hu hv
  rw [hELx, hELy, hELu, hELv]
  have h1 : pdA (fun q ↦ pdB y q * extRedPartialDelta L_ext (extRedJet x y u v q)) p =
      pdA (pdB y) p * extRedPartialDelta L_ext (extRedJet x y u v p) +
        pdB y p * pdA (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p := by
    simpa only [pdA_fun_eq, pdB_fun_eq] using dirDeriv3D_mul hyb hpΔ
  have h2 : pdB (fun q ↦ -pdA y q * extRedPartialDelta L_ext (extRedJet x y u v q)) p =
      -pdB (pdA y) p * extRedPartialDelta L_ext (extRedJet x y u v p) +
        -pdA y p * pdB (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p := by
    have hfun : (fun q ↦ -pdA y q * extRedPartialDelta L_ext (extRedJet x y u v q)) =
        (-dirDeriv3D y (1, 0, 0)) * (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) :=
      funext fun q ↦ by simp only [pdA_eq_dd, Pi.mul_apply, Pi.neg_apply]
    rw [pdB_eq_dd, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt (hya.hasFDerivAt.neg.mul hpΔ.hasFDerivAt)).trans ?_
    simp only [add_apply, neg_apply, Pi.neg_apply, smul_apply, smul_eq_mul, dirDeriv3D_def,
      pdA_fun_eq, pdA_def, pdB_def]; ring
  have h3 : pdA (fun q ↦ -pdB x q * extRedPartialDelta L_ext (extRedJet x y u v q)) p =
      -pdA (pdB x) p * extRedPartialDelta L_ext (extRedJet x y u v p) +
        -pdB x p * pdA (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p := by
    have hfun : (fun q ↦ -pdB x q * extRedPartialDelta L_ext (extRedJet x y u v q)) =
        (-dirDeriv3D x (0, 1, 0)) * (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) :=
      funext fun q ↦ by simp only [pdB_eq_dd, Pi.mul_apply, Pi.neg_apply]
    rw [pdA_eq_dd, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt (hxb.hasFDerivAt.neg.mul hpΔ.hasFDerivAt)).trans ?_
    simp only [add_apply, neg_apply, Pi.neg_apply, smul_apply, smul_eq_mul, dirDeriv3D_def,
      pdB_fun_eq, pdA_def, pdB_def]; ring
  have h4 : pdB (fun q ↦ pdA x q * extRedPartialDelta L_ext (extRedJet x y u v q)) p =
      pdB (pdA x) p * extRedPartialDelta L_ext (extRedJet x y u v p) +
        pdA x p * pdB (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p := by
    simpa only [pdA_fun_eq, pdB_fun_eq] using dirDeriv3D_mul hxa hpΔ
  have h5 : dirDeriv3D (fun q ↦ L_ext (extRedJet x y u v q) -
        jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q)) w p =
      dirDeriv3D (fun q ↦ L_ext (extRedJet x y u v q)) w p -
        (dirDeriv3D (jacDelta x y) w p * extRedPartialDelta L_ext (extRedJet x y u v p) +
          jacDelta x y p * dirDeriv3D (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q))
            w p) := by
    refine (dirDeriv3D_eq_of_hasFDerivAt
      (hLj_d.hasFDerivAt.sub (hΔ_d.hasFDerivAt.mul hpΔ.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def]; ring
  have h6 : pdT (fun q ↦
        dirDeriv3D x w q * extRedPartialXt L_ext (extRedJet x y u v q) +
        dirDeriv3D y w q * extRedPartialYt L_ext (extRedJet x y u v q) +
        dirDeriv3D u w q * extRedPartialUt L_ext (extRedJet x y u v q) +
        dirDeriv3D v w q * extRedPartialVt L_ext (extRedJet x y u v q)) p =
      (pdT (dirDeriv3D x w) p * extRedPartialXt L_ext (extRedJet x y u v p) +
        dirDeriv3D x w p * pdT (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p) +
      (pdT (dirDeriv3D y w) p * extRedPartialYt L_ext (extRedJet x y u v p) +
        dirDeriv3D y w p * pdT (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p) +
      (pdT (dirDeriv3D u w) p * extRedPartialUt L_ext (extRedJet x y u v p) +
        dirDeriv3D u w p * pdT (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p) +
      (pdT (dirDeriv3D v w) p * extRedPartialVt L_ext (extRedJet x y u v p) +
        dirDeriv3D v w p * pdT (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p) := by
    have hfun : (fun q ↦
        dirDeriv3D x w q * extRedPartialXt L_ext (extRedJet x y u v q) +
        dirDeriv3D y w q * extRedPartialYt L_ext (extRedJet x y u v q) +
        dirDeriv3D u w q * extRedPartialUt L_ext (extRedJet x y u v q) +
        dirDeriv3D v w q * extRedPartialVt L_ext (extRedJet x y u v q)) =
        dirDeriv3D x w * (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) +
        dirDeriv3D y w * (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) +
        dirDeriv3D u w * (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) +
        dirDeriv3D v w * (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) := rfl
    rw [pdT_eq_dd, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((((hxw.hasFDerivAt.mul hpxt.hasFDerivAt).add (hyw.hasFDerivAt.mul hpyt.hasFDerivAt)).add
        (huw.hasFDerivAt.mul hput.hasFDerivAt)).add
        (hvw.hasFDerivAt.mul hpvt.hasFDerivAt))).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def, pdT_def]; ring
  have hcx : pdT (dirDeriv3D x w) p = dirDeriv3D (pdT x) w p := by
    simpa only [pdT_fun_eq] using dirDeriv3D_comm hx
  have hcy : pdT (dirDeriv3D y w) p = dirDeriv3D (pdT y) w p := by
    simpa only [pdT_fun_eq] using dirDeriv3D_comm hy
  have hcu : pdT (dirDeriv3D u w) p = dirDeriv3D (pdT u) w p := by
    simpa only [pdT_fun_eq] using dirDeriv3D_comm hu
  have hcv : pdT (dirDeriv3D v w) p = dirDeriv3D (pdT v) w p := by
    simpa only [pdT_fun_eq] using dirDeriv3D_comm hv
  rw [h1, h2, h3, h4, h5, h6, hcx, hcy, hcu, hcv,
    extRedJet_dirDeriv_comp hL_at hx hy hu hv, hΔ_dir, pdA_comm_pdB hx, pdA_comm_pdB hy]
  have hw_split : w = w.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + w.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp [hw]
  have hlin : ∀ Lf : ℝ × ℝ × ℝ →L[ℝ] ℝ, Lf w = w.1 * Lf (1, 0, 0) + w.2.1 * Lf (0, 1, 0) :=
    fun Lf ↦ by
      calc Lf w = Lf (w.1 • (1, 0, 0) + w.2.1 • (0, 1, 0)) := by rw [← hw_split]
        _ = w.1 * Lf (1, 0, 0) + w.2.1 * Lf (0, 1, 0) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [jacDelta_def, pdA_def, pdB_def, pdT_def, dirDeriv3D_def]
  rw [hlin (fderiv ℝ x p), hlin (fderiv ℝ y p),
    hlin (fderiv ℝ (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p)]
  ring

/-- **Extended Smooth Linear Momentum Identity in `a`** (L438–442):
`x_a E^x + y_a E^y + u_a E^u + v_a E^v = D_a(L_ext - Δ L_Δ) - D_t(x_a L_{xt} + y_a L_{yt} +`
`u_a L_{ut} + v_a L_{vt})`. -/
theorem ext_smooth_linear_momentum_a {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : ContDiffAt ℝ 1 L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hpΔ : DifferentiableAt ℝ (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p)
    (hput : DifferentiableAt ℝ (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p)
    (hpvt : DifferentiableAt ℝ (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p) :
    let L := extRedLagrangianLift L_ext
    pdA x p * eulerLagrange3D4X L x y u v p + pdA y p * eulerLagrange3D4Y L x y u v p +
      pdA u p * eulerLagrange3D4U L x y u v p + pdA v p * eulerLagrange3D4V L x y u v p =
      pdA (fun q ↦ L_ext (extRedJet x y u v q) -
        jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q)) p -
      pdT (fun q ↦ pdA x q * extRedPartialXt L_ext (extRedJet x y u v q) +
        pdA y q * extRedPartialYt L_ext (extRedJet x y u v q) +
        pdA u q * extRedPartialUt L_ext (extRedJet x y u v q) +
        pdA v q * extRedPartialVt L_ext (extRedJet x y u v q)) p := by
  simpa only [pdA_eq_dd] using
    ext_smooth_linear_momentum_dir (w := (1, 0, 0)) rfl hL hx hy hu hv hpΔ hpxt hpyt hput hpvt

/-- **Extended Smooth Linear Momentum Identity in `b`** (L438–442):
`x_b E^x + y_b E^y + u_b E^u + v_b E^v = D_b(L_ext - Δ L_Δ) - D_t(x_b L_{xt} + y_b L_{yt} +`
`u_b L_{ut} + v_b L_{vt})`. -/
theorem ext_smooth_linear_momentum_b {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : ContDiffAt ℝ 1 L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hpΔ : DifferentiableAt ℝ (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p)
    (hput : DifferentiableAt ℝ (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p)
    (hpvt : DifferentiableAt ℝ (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p) :
    let L := extRedLagrangianLift L_ext
    pdB x p * eulerLagrange3D4X L x y u v p + pdB y p * eulerLagrange3D4Y L x y u v p +
      pdB u p * eulerLagrange3D4U L x y u v p + pdB v p * eulerLagrange3D4V L x y u v p =
      pdB (fun q ↦ L_ext (extRedJet x y u v q) -
        jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q)) p -
      pdT (fun q ↦ pdB x q * extRedPartialXt L_ext (extRedJet x y u v q) +
        pdB y q * extRedPartialYt L_ext (extRedJet x y u v q) +
        pdB u q * extRedPartialUt L_ext (extRedJet x y u v q) +
        pdB v q * extRedPartialVt L_ext (extRedJet x y u v q)) p := by
  simpa only [pdB_eq_dd] using
    ext_smooth_linear_momentum_dir (w := (0, 1, 0)) rfl hL hx hy hu hv hpΔ hpxt hpyt hput hpvt

/-- **Extended Smooth Potential Vorticity Conservation by Cross-Differentiation**
(`\label{potvortsmoothoneSGPOT}`, L439–442): on four-variable Euler–Lagrange solutions of
`L_ext(x, y, Δ, x_t, y_t, u, v, u_t, v_t)`, cross-differentiating the extended linear momenta
identities yields `D_t(D_b(x_a L_{xt} + y_a L_{yt} + u_a L_{ut} + v_a L_{vt}) -`
`D_a(x_b L_{xt} + y_b L_{yt} + u_b L_{ut} + v_b L_{vt})) = 0`. -/
theorem potvortsmoothoneSGPOT {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : ContDiffAt ℝ 3 L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ 3 x p) (hy : ContDiffAt ℝ 3 y p)
    (hu : ContDiffAt ℝ 3 u p) (hv : ContDiffAt ℝ 3 v p)
    (hELx : ∀ᶠ q in 𝓝 p, eulerLagrange3D4X (extRedLagrangianLift L_ext) x y u v q = 0)
    (hELy : ∀ᶠ q in 𝓝 p, eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y u v q = 0)
    (hELu : ∀ᶠ q in 𝓝 p, eulerLagrange3D4U (extRedLagrangianLift L_ext) x y u v q = 0)
    (hELv : ∀ᶠ q in 𝓝 p, eulerLagrange3D4V (extRedLagrangianLift L_ext) x y u v q = 0) :
    pdT (fun q ↦
      pdB (fun r ↦ pdA x r * extRedPartialXt L_ext (extRedJet x y u v r) +
        pdA y r * extRedPartialYt L_ext (extRedJet x y u v r) +
        pdA u r * extRedPartialUt L_ext (extRedJet x y u v r) +
        pdA v r * extRedPartialVt L_ext (extRedJet x y u v r)) q -
      pdA (fun r ↦ pdB x r * extRedPartialXt L_ext (extRedJet x y u v r) +
        pdB y r * extRedPartialYt L_ext (extRedJet x y u v r) +
        pdB u r * extRedPartialUt L_ext (extRedJet x y u v r) +
        pdB v r * extRedPartialVt L_ext (extRedJet x y u v r)) q) p = 0 := by
  let H : ℝ × ℝ × ℝ → ℝ := fun q ↦
    L_ext (extRedJet x y u v q) - jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q)
  let Ma : ℝ × ℝ × ℝ → ℝ := fun q ↦
    pdA x q * extRedPartialXt L_ext (extRedJet x y u v q) +
      pdA y q * extRedPartialYt L_ext (extRedJet x y u v q) +
      pdA u q * extRedPartialUt L_ext (extRedJet x y u v q) +
      pdA v q * extRedPartialVt L_ext (extRedJet x y u v q)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun q ↦
    pdB x q * extRedPartialXt L_ext (extRedJet x y u v q) +
      pdB y q * extRedPartialYt L_ext (extRedJet x y u v q) +
      pdB u q * extRedPartialUt L_ext (extRedJet x y u v q) +
      pdB v q * extRedPartialVt L_ext (extRedJet x y u v q)
  have hjet2 := contDiffAt_extRedJet hx hy hu hv
  have hpΔ2 := (contDiffAt_extRedPartial hL (0, 0, 1, 0, 0, 0, 0, 0, 0)).comp p hjet2
  have hpxt2 := (contDiffAt_extRedPartial hL (0, 0, 0, 1, 0, 0, 0, 0, 0)).comp p hjet2
  have hpyt2 := (contDiffAt_extRedPartial hL (0, 0, 0, 0, 1, 0, 0, 0, 0)).comp p hjet2
  have hput2 := (contDiffAt_extRedPartial hL (0, 0, 0, 0, 0, 0, 0, 1, 0)).comp p hjet2
  have hpvt2 := (contDiffAt_extRedPartial hL (0, 0, 0, 0, 0, 0, 0, 0, 1)).comp p hjet2
  have hH2 : ContDiffAt ℝ 2 H p := by
    rw [show H = fun q ↦ (L_ext ∘ extRedJet x y u v) q -
        (dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
          dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q) *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 1, 0, 0, 0, 0, 0, 0)) ∘ extRedJet x y u v) q from
      funext fun q ↦ by simp only [H, jacDelta_eq_dd, extRedPartialDelta_def, Function.comp_apply]]
    exact ((hL.of_le (by decide)).comp p hjet2).sub
      ((((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
        ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))).mul hpΔ2)
  have hMa2 : ContDiffAt ℝ 2 Ma p := by
    rw [show Ma = fun q ↦
        dirDeriv3D x (1, 0, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 1, 0, 0, 0, 0, 0)) ∘ extRedJet x y u v) q +
        dirDeriv3D y (1, 0, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 0, 1, 0, 0, 0, 0)) ∘ extRedJet x y u v) q +
        dirDeriv3D u (1, 0, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 1, 0)) ∘ extRedJet x y u v) q +
        dirDeriv3D v (1, 0, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 0, 1)) ∘ extRedJet x y u v) q from
      funext fun q ↦ by
        simp only [Ma, pdA_eq_dd, extRedPartialXt_def, extRedPartialYt_def, extRedPartialUt_def,
          extRedPartialVt_def, Function.comp_apply]]
    exact (((((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul hpxt2).add
      ((contDiffAt_dirDeriv3D (1, 0, 0) hy).mul hpyt2)).add
      ((contDiffAt_dirDeriv3D (1, 0, 0) hu).mul hput2)).add
      ((contDiffAt_dirDeriv3D (1, 0, 0) hv).mul hpvt2))
  have hMb2 : ContDiffAt ℝ 2 Mb p := by
    rw [show Mb = fun q ↦
        dirDeriv3D x (0, 1, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 1, 0, 0, 0, 0, 0)) ∘ extRedJet x y u v) q +
        dirDeriv3D y (0, 1, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 0, 1, 0, 0, 0, 0)) ∘ extRedJet x y u v) q +
        dirDeriv3D u (0, 1, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 1, 0)) ∘ extRedJet x y u v) q +
        dirDeriv3D v (0, 1, 0) q *
          ((fun r ↦ fderiv ℝ L_ext r (0, 0, 0, 0, 0, 0, 0, 0, 1)) ∘ extRedJet x y u v) q from
      funext fun q ↦ by
        simp only [Mb, pdB_eq_dd, extRedPartialXt_def, extRedPartialYt_def, extRedPartialUt_def,
          extRedPartialVt_def, Function.comp_apply]]
    exact (((((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul hpxt2).add
      ((contDiffAt_dirDeriv3D (0, 1, 0) hy).mul hpyt2)).add
      ((contDiffAt_dirDeriv3D (0, 1, 0) hu).mul hput2)).add
      ((contDiffAt_dirDeriv3D (0, 1, 0) hv).mul hpvt2))
  have hx2 : ContDiffAt ℝ 2 x p := hx.of_le (by decide)
  have hy2 : ContDiffAt ℝ 2 y p := hy.of_le (by decide)
  have hu2 : ContDiffAt ℝ 2 u p := hu.of_le (by decide)
  have hv2 : ContDiffAt ℝ 2 v p := hv.of_le (by decide)
  have hL1 : ContDiffAt ℝ 1 L_ext (extRedJet x y u v p) := hL.of_le (by decide)
  have hL_nhds : {r | ContDiffAt ℝ 1 L_ext r} ∈ 𝓝 (extRedJet x y u v p) :=
    hL1.eventually (by decide)
  have hL_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 L_ext (extRedJet x y u v q) :=
    (extRedJet_continuousAt hx2 hy2 hu2 hv2).tendsto hL_nhds
  have hm_ev : ∀ᶠ q in 𝓝 p, pdA H q = pdT Ma q ∧ pdB H q = pdT Mb q := by
    filter_upwards [hL_ev, hx2.eventually (by decide), hy2.eventually (by decide),
      hu2.eventually (by decide), hv2.eventually (by decide),
      (hpΔ2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      (hpxt2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      (hpyt2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      (hput2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      (hpvt2.eventually (by decide)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      hELx, hELy, hELu, hELv] with
      q hLq hxq hyq huq hvq hpΔq hpxtq hpytq hputq hpvtq hExq hEyq hEuq hEvq
    have hmA := ext_smooth_linear_momentum_a hLq hxq hyq huq hvq hpΔq hpxtq hpytq hputq hpvtq
    have hmB := ext_smooth_linear_momentum_b hLq hxq hyq huq hvq hpΔq hpxtq hpytq hputq hpvtq
    dsimp only at hmA hmB
    rw [hExq, hEyq, hEuq, hEvq] at hmA hmB
    exact ⟨by dsimp [H, Ma] at hmA ⊢; linarith, by dsimp [H, Mb] at hmB ⊢; linarith⟩
  have hmA_ev : pdA H =ᶠ[𝓝 p] pdT Ma := hm_ev.mono fun _ h ↦ h.1
  have hmB_ev : pdB H =ᶠ[𝓝 p] pdT Mb := hm_ev.mono fun _ h ↦ h.2
  have hstep1 : pdB (pdA H) p = pdB (pdT Ma) p := by simp only [pdB_def, hmA_ev.fderiv_eq]
  have hstep2 : pdA (pdB H) p = pdA (pdT Mb) p := by simp only [pdA_def, hmB_ev.fderiv_eq]
  have hcomm_eq : pdT (pdB Ma) p = pdT (pdA Mb) p := by
    rw [← pdB_comm_pdT hMa2, ← hstep1, ← pdA_comm_pdB hH2, hstep2, pdA_comm_pdT hMb2]
  have hsub := dirDeriv3D_sub (v := (0, 0, 1))
    (diffAt_dirDeriv3D (0, 1, 0) hMa2) (diffAt_dirDeriv3D (1, 0, 0) hMb2)
  have hsub' : pdT (fun q ↦ pdB Ma q - pdA Mb q) p = pdT (pdB Ma) p - pdT (pdA Mb) p := by
    simpa only [pdA_fun_eq, pdB_fun_eq, pdT_fun_eq] using hsub
  linarith

end ExtendedReducedPV

/-! ### 2. Semi-Geostrophic Potential Vorticity Density & Conservation (L443–448) -/

section SemiGeostrophicPVConservation

private lemma dirDeriv3D_comp_pair_sg {F : ℝ × ℝ → ℝ} {u v : ℝ × ℝ × ℝ → ℝ} {w p : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (u p, v p)) (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) :
    dirDeriv3D (fun q ↦ F (u q, v q)) w p =
      fderiv ℝ F (u p, v p) (1, 0) * dirDeriv3D u w p +
        fderiv ℝ F (u p, v p) (0, 1) * dirDeriv3D v w p := by
  have hc := hF.hasFDerivAt.comp p (hu.hasFDerivAt.prodMk hv.hasFDerivAt)
  rw [show (fun q ↦ F (u q, v q)) = F ∘ fun q ↦ (u q, v q) from rfl,
    dirDeriv3D_eq_of_hasFDerivAt hc, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ← dirDeriv3D_def, ← dirDeriv3D_def]
  set z : ℝ × ℝ := (dirDeriv3D u w p, dirDeriv3D v w p)
  have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  change fderiv ℝ F (u p, v p) z = _
  rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [z]; ring

private lemma label_curl_raw {u v P R : ℝ × ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u q₀) (hv : ContDiffAt ℝ 2 v q₀)
    (hP : DifferentiableAt ℝ P q₀) (hR : DifferentiableAt ℝ R q₀) :
    pdB (fun q ↦ pdA u q * P q + pdA v q * R q) q₀ -
      pdA (fun q ↦ pdB u q * P q + pdB v q * R q) q₀ =
      jacDelta u P q₀ + jacDelta v R q₀ := by
  have hua := diffAt_dirDeriv3D (1, 0, 0) hu
  have hub := diffAt_dirDeriv3D (0, 1, 0) hu
  have hva := diffAt_dirDeriv3D (1, 0, 0) hv
  have hvb := diffAt_dirDeriv3D (0, 1, 0) hv
  have h1 : pdB (fun q ↦ pdA u q * P q + pdA v q * R q) q₀ =
      (pdB (pdA u) q₀ * P q₀ + pdA u q₀ * pdB P q₀) +
        (pdB (pdA v) q₀ * R q₀ + pdA v q₀ * pdB R q₀) := by
    have hfun : (fun q ↦ pdA u q * P q + pdA v q * R q) =
        dirDeriv3D u (1, 0, 0) * P + dirDeriv3D v (1, 0, 0) * R :=
      funext fun q ↦ by simp only [pdA_eq_dd, Pi.add_apply, Pi.mul_apply]
    rw [pdB_eq_dd, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hua.hasFDerivAt.mul hP.hasFDerivAt).add (hva.hasFDerivAt.mul hR.hasFDerivAt))).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def, pdA_fun_eq, pdA_def, pdB_def]
    ring
  have h2 : pdA (fun q ↦ pdB u q * P q + pdB v q * R q) q₀ =
      (pdA (pdB u) q₀ * P q₀ + pdB u q₀ * pdA P q₀) +
        (pdA (pdB v) q₀ * R q₀ + pdB v q₀ * pdA R q₀) := by
    have hfun : (fun q ↦ pdB u q * P q + pdB v q * R q) =
        dirDeriv3D u (0, 1, 0) * P + dirDeriv3D v (0, 1, 0) * R :=
      funext fun q ↦ by simp only [pdB_eq_dd, Pi.add_apply, Pi.mul_apply]
    rw [pdA_eq_dd, hfun]
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hub.hasFDerivAt.mul hP.hasFDerivAt).add (hvb.hasFDerivAt.mul hR.hasFDerivAt))).trans ?_
    simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def, pdB_fun_eq, pdA_def, pdB_def]
    ring
  rw [h1, h2, pdA_comm_pdB hu, pdA_comm_pdB hv]
  simp only [jacDelta_def]; ring

/-- **Velocity-Sector Invariant Jacobian Identity** (L443–446):
expresses `D_b(u_{g,a} (-r) + v_{g,a} p) - D_a(u_{g,b} (-r) + v_{g,b} p)` in terms of the
invariant spatial derivatives `∂_x^{inv}` and `∂_y^{inv}` via `Δ`. -/
theorem hydon_vel_curl_eq_jacDelta_invJac {p r : ℝ × ℝ → ℝ} {x y ug vg : ℝ × ℝ × ℝ → ℝ}
    {q₀ : ℝ × ℝ × ℝ}
    (hp : DifferentiableAt ℝ p (ug q₀, vg q₀)) (hr : DifferentiableAt ℝ r (ug q₀, vg q₀))
    (hug : ContDiffAt ℝ 2 ug q₀) (hvg : ContDiffAt ℝ 2 vg q₀)
    (hΔ : jacDelta x y q₀ ≠ 0) :
    pdB (fun q ↦ pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) q₀ -
      pdA (fun q ↦ pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) q₀ =
      jacDelta x y q₀ *
        ((invDerivX x y ug q₀ * invDerivY x y (fun s ↦ -r (ug s, vg s)) q₀ -
          invDerivY x y ug q₀ * invDerivX x y (fun s ↦ -r (ug s, vg s)) q₀) +
         (invDerivX x y vg q₀ * invDerivY x y (fun s ↦ p (ug s, vg s)) q₀ -
          invDerivY x y vg q₀ * invDerivX x y (fun s ↦ p (ug s, vg s)) q₀)) := by
  have hug1 := hug.differentiableAt (by decide)
  have hvg1 := hvg.differentiableAt (by decide)
  have hnr_d : DifferentiableAt ℝ (fun s ↦ -r (ug s, vg s)) q₀ :=
    (hr.comp q₀ (hug1.prodMk hvg1)).neg
  have hp_d : DifferentiableAt ℝ (fun s ↦ p (ug s, vg s)) q₀ := hp.comp q₀ (hug1.prodMk hvg1)
  rw [label_curl_raw hug hvg hnr_d hp_d,
    invJacobian_eq_jacDelta_inv x y ug (fun s ↦ -r (ug s, vg s)) q₀,
    invJacobian_eq_jacDelta_inv x y vg (fun s ↦ p (ug s, vg s)) q₀]
  field_simp [hΔ]

/-- **Hydon Extended Potential Vorticity Density Identity** (`\label{eq:1.9}`, L443–447):
using the true Hydon momentum partials `L_{ut} = -r(u_g, v_g)` and `L_{vt} = p(u_g, v_g)`
(avoiding the sign typo `+r` on L444) together with `P_x + R_y = f` and `p_{ug} + r_{vg} = f⁻¹`,
the cross-differentiated extended momentum density equals `-Ω*`. -/
theorem hydon_extended_pv_density_eq_neg_sgPV {f : ℝ} {P R p r : ℝ × ℝ → ℝ}
    {x y ug vg : ℝ × ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ × ℝ} (hf : f ≠ 0)
    (hP : DifferentiableAt ℝ P (x q₀, y q₀)) (hR : DifferentiableAt ℝ R (x q₀, y q₀))
    (hp : DifferentiableAt ℝ p (ug q₀, vg q₀)) (hr : DifferentiableAt ℝ r (ug q₀, vg q₀))
    (hcurlPR : fderiv ℝ P (x q₀, y q₀) (1, 0) + fderiv ℝ R (x q₀, y q₀) (0, 1) = f)
    (hcurlpr : fderiv ℝ p (ug q₀, vg q₀) (1, 0) + fderiv ℝ r (ug q₀, vg q₀) (0, 1) = f⁻¹)
    (hx : ContDiffAt ℝ 2 x q₀) (hy : ContDiffAt ℝ 2 y q₀)
    (hug : ContDiffAt ℝ 2 ug q₀) (hvg : ContDiffAt ℝ 2 vg q₀)
    (hΔ : jacDelta x y q₀ ≠ 0) :
    pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) q₀ -
      pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) q₀ =
      -sgPotentialVorticity f x y ug vg q₀ := by
  have hx1 := hx.differentiableAt (by decide)
  have hy1 := hy.differentiableAt (by decide)
  have hug1 := hug.differentiableAt (by decide)
  have hvg1 := hvg.differentiableAt (by decide)
  have hxa : DifferentiableAt ℝ (pdA x) q₀ :=
    (pdA_fun_eq x).symm ▸ diffAt_dirDeriv3D (1, 0, 0) hx
  have hxb : DifferentiableAt ℝ (pdB x) q₀ :=
    (pdB_fun_eq x).symm ▸ diffAt_dirDeriv3D (0, 1, 0) hx
  have hya : DifferentiableAt ℝ (pdA y) q₀ :=
    (pdA_fun_eq y).symm ▸ diffAt_dirDeriv3D (1, 0, 0) hy
  have hyb : DifferentiableAt ℝ (pdB y) q₀ :=
    (pdB_fun_eq y).symm ▸ diffAt_dirDeriv3D (0, 1, 0) hy
  have hua : DifferentiableAt ℝ (pdA ug) q₀ :=
    (pdA_fun_eq ug).symm ▸ diffAt_dirDeriv3D (1, 0, 0) hug
  have hub : DifferentiableAt ℝ (pdB ug) q₀ :=
    (pdB_fun_eq ug).symm ▸ diffAt_dirDeriv3D (0, 1, 0) hug
  have hva : DifferentiableAt ℝ (pdA vg) q₀ :=
    (pdA_fun_eq vg).symm ▸ diffAt_dirDeriv3D (1, 0, 0) hvg
  have hvb : DifferentiableAt ℝ (pdB vg) q₀ :=
    (pdB_fun_eq vg).symm ▸ diffAt_dirDeriv3D (0, 1, 0) hvg
  have hPxy : DifferentiableAt ℝ (fun q ↦ P (x q, y q)) q₀ := hP.comp q₀ (hx1.prodMk hy1)
  have hRxy : DifferentiableAt ℝ (fun q ↦ R (x q, y q)) q₀ := hR.comp q₀ (hx1.prodMk hy1)
  have hpuv : DifferentiableAt ℝ (fun q ↦ p (ug q, vg q)) q₀ := hp.comp q₀ (hug1.prodMk hvg1)
  have hruv : DifferentiableAt ℝ (fun q ↦ r (ug q, vg q)) q₀ := hr.comp q₀ (hug1.prodMk hvg1)
  have huR_d : DifferentiableAt ℝ (fun q ↦ ug q - R (x q, y q)) q₀ := hug1.sub hRxy
  have hvP_d : DifferentiableAt ℝ (fun q ↦ vg q + P (x q, y q)) q₀ := hvg1.add hPxy
  have hxyA_d : DifferentiableAt ℝ (fun q ↦
      pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q))) q₀ :=
    (hxa.mul huR_d).add (hya.mul hvP_d)
  have hxyB_d : DifferentiableAt ℝ (fun q ↦
      pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q))) q₀ :=
    (hxb.mul huR_d).add (hyb.mul hvP_d)
  have huvA_d : DifferentiableAt ℝ (fun q ↦
      pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) q₀ :=
    (hua.mul hruv.neg).add (hva.mul hpuv)
  have huvB_d : DifferentiableAt ℝ (fun q ↦
      pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) q₀ :=
    (hub.mul hruv.neg).add (hvb.mul hpuv)
  have hB_split :
      pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) q₀ =
      pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q))) q₀ +
      pdB (fun q ↦ pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) q₀ := by
    have hfn : (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) =
        fun q ↦ (pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q))) +
          (pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) :=
      funext fun _ ↦ by ring
    simpa only [pdB_eq_dd] using hfn ▸ dirDeriv3D_add (v := (0, 1, 0)) hxyA_d huvA_d
  have hA_split :
      pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) q₀ =
      pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q))) q₀ +
      pdA (fun q ↦ pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) q₀ := by
    have hfn : (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) =
        fun q ↦ (pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q))) +
          (pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) :=
      funext fun _ ↦ by ring
    simpa only [pdA_eq_dd] using hfn ▸ dirDeriv3D_add (v := (1, 0, 0)) hxyB_d huvB_d
  have hxy_curl := label_curl_eq_jacDelta_invCurl hx hy huR_d hvP_d hΔ
  have hRa : pdA (fun q ↦ ug q - R (x q, y q)) q₀ =
      pdA ug q₀ - pdA (fun q ↦ R (x q, y q)) q₀ := by
    simpa only [pdA_eq_dd] using dirDeriv3D_sub (v := (1, 0, 0)) hug1 hRxy
  have hRb : pdB (fun q ↦ ug q - R (x q, y q)) q₀ =
      pdB ug q₀ - pdB (fun q ↦ R (x q, y q)) q₀ := by
    simpa only [pdB_eq_dd] using dirDeriv3D_sub (v := (0, 1, 0)) hug1 hRxy
  have hPa : pdA (fun q ↦ vg q + P (x q, y q)) q₀ =
      pdA vg q₀ + pdA (fun q ↦ P (x q, y q)) q₀ := by
    simpa only [pdA_eq_dd] using dirDeriv3D_add (v := (1, 0, 0)) hvg1 hPxy
  have hPb : pdB (fun q ↦ vg q + P (x q, y q)) q₀ =
      pdB vg q₀ + pdB (fun q ↦ P (x q, y q)) q₀ := by
    simpa only [pdB_eq_dd] using dirDeriv3D_add (v := (0, 1, 0)) hvg1 hPxy
  obtain ⟨hPx, _⟩ := invDeriv_comp hP hx1 hy1 hΔ
  obtain ⟨_, hRy⟩ := invDeriv_comp hR hx1 hy1 hΔ
  have hxy_eval : invDerivY x y (fun q ↦ ug q - R (x q, y q)) q₀ -
      invDerivX x y (fun q ↦ vg q + P (x q, y q)) q₀ =
      invDerivY x y ug q₀ - invDerivX x y vg q₀ - f := by
    have h1 : invDerivY x y (fun q ↦ ug q - R (x q, y q)) q₀ =
        invDerivY x y ug q₀ - invDerivY x y (fun q ↦ R (x q, y q)) q₀ := by
      simp only [invDerivY_def, hRa, hRb]; ring
    have h2 : invDerivX x y (fun q ↦ vg q + P (x q, y q)) q₀ =
        invDerivX x y vg q₀ + invDerivX x y (fun q ↦ P (x q, y q)) q₀ := by
      simp only [invDerivX_def, hPa, hPb]; ring
    rw [h1, h2, hPx, hRy]; linear_combination -hcurlPR
  have huv_curl := hydon_vel_curl_eq_jacDelta_invJac hp hr hug hvg hΔ
  have hnra : pdA (fun s ↦ -r (ug s, vg s)) q₀ = -pdA (fun s ↦ r (ug s, vg s)) q₀ := by
    simpa only [pdA_eq_dd] using dirDeriv3D_neg (v := (1, 0, 0)) hruv
  have hnrb : pdB (fun s ↦ -r (ug s, vg s)) q₀ = -pdB (fun s ↦ r (ug s, vg s)) q₀ := by
    simpa only [pdB_eq_dd] using dirDeriv3D_neg (v := (0, 1, 0)) hruv
  have hra : pdA (fun s ↦ r (ug s, vg s)) q₀ =
      fderiv ℝ r (ug q₀, vg q₀) (1, 0) * pdA ug q₀ +
        fderiv ℝ r (ug q₀, vg q₀) (0, 1) * pdA vg q₀ := by
    simpa only [pdA_eq_dd] using dirDeriv3D_comp_pair_sg hr hug1 hvg1
  have hrb : pdB (fun s ↦ r (ug s, vg s)) q₀ =
      fderiv ℝ r (ug q₀, vg q₀) (1, 0) * pdB ug q₀ +
        fderiv ℝ r (ug q₀, vg q₀) (0, 1) * pdB vg q₀ := by
    simpa only [pdB_eq_dd] using dirDeriv3D_comp_pair_sg hr hug1 hvg1
  have hpa : pdA (fun s ↦ p (ug s, vg s)) q₀ =
      fderiv ℝ p (ug q₀, vg q₀) (1, 0) * pdA ug q₀ +
        fderiv ℝ p (ug q₀, vg q₀) (0, 1) * pdA vg q₀ := by
    simpa only [pdA_eq_dd] using dirDeriv3D_comp_pair_sg hp hug1 hvg1
  have hpb : pdB (fun s ↦ p (ug s, vg s)) q₀ =
      fderiv ℝ p (ug q₀, vg q₀) (1, 0) * pdB ug q₀ +
        fderiv ℝ p (ug q₀, vg q₀) (0, 1) * pdB vg q₀ := by
    simpa only [pdB_eq_dd] using dirDeriv3D_comp_pair_sg hp hug1 hvg1
  have huv_raw : pdB (fun q ↦ pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) q₀ -
      pdA (fun q ↦ pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) q₀ =
      -(f⁻¹ * jacDelta ug vg q₀) := by
    rw [huv_curl, invJacobian_eq_jacDelta_inv, invJacobian_eq_jacDelta_inv]
    have hsimp : jacDelta x y q₀ * (jacDelta ug (fun s ↦ -r (ug s, vg s)) q₀ / jacDelta x y q₀ +
        jacDelta vg (fun s ↦ p (ug s, vg s)) q₀ / jacDelta x y q₀) =
        jacDelta ug (fun s ↦ -r (ug s, vg s)) q₀ + jacDelta vg (fun s ↦ p (ug s, vg s)) q₀ := by
      field_simp [hΔ]
    rw [hsimp]
    have hfact : jacDelta ug (fun s ↦ -r (ug s, vg s)) q₀ +
        jacDelta vg (fun s ↦ p (ug s, vg s)) q₀ =
        -(jacDelta ug vg q₀ *
          (fderiv ℝ p (ug q₀, vg q₀) (1, 0) + fderiv ℝ r (ug q₀, vg q₀) (0, 1))) := by
      simp only [jacDelta_def, hnra, hnrb, hra, hrb, hpa, hpb]; ring
    rw [hfact, hcurlpr]; ring
  have hinv_uv := invJacobian_eq_jacDelta_inv x y ug vg q₀
  rw [hB_split, hA_split]
  have hcomb : (pdB (fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)))
      q₀ + pdB (fun q ↦ pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q)) q₀) -
      (pdA (fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q))) q₀ +
      pdA (fun q ↦ pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q)) q₀) =
      jacDelta x y q₀ * (invDerivY x y ug q₀ - invDerivX x y vg q₀ - f) -
        f⁻¹ * jacDelta ug vg q₀ := by
    linear_combination hxy_curl + jacDelta x y q₀ * hxy_eval + huv_raw
  rw [hcomb, sgPotentialVorticity_def, swDepth_def, hinv_uv]
  field_simp [hf, hΔ]; ring

private lemma contDiffAt_jacDelta_sg {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p) :
    ContDiffAt ℝ n (jacDelta x y) p := by
  rw [show jacDelta x y = fun q ↦ dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
      dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q from funext (jacDelta_eq_dd x y)]
  exact ((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
    ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))

private lemma contDiffAt_invDerivX_sg {n : ℕ} {x y F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hF : ContDiffAt ℝ (n + 1 : ℕ) F p) (hΔ : jacDelta x y p ≠ 0) :
    ContDiffAt ℝ n (invDerivX x y F) p := by
  rw [show invDerivX x y F = fun q ↦ (dirDeriv3D y (0, 1, 0) q * dirDeriv3D F (1, 0, 0) q -
      dirDeriv3D y (1, 0, 0) q * dirDeriv3D F (0, 1, 0) q) / jacDelta x y q from
    funext fun q ↦ by simp only [invDerivX_def, pdA_eq_dd, pdB_eq_dd]]
  exact (((contDiffAt_dirDeriv3D (0, 1, 0) hy).mul (contDiffAt_dirDeriv3D (1, 0, 0) hF)).sub
    ((contDiffAt_dirDeriv3D (1, 0, 0) hy).mul (contDiffAt_dirDeriv3D (0, 1, 0) hF))).div
    (contDiffAt_jacDelta_sg hx hy) hΔ

private lemma contDiffAt_invDerivY_sg {n : ℕ} {x y F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hF : ContDiffAt ℝ (n + 1 : ℕ) F p) (hΔ : jacDelta x y p ≠ 0) :
    ContDiffAt ℝ n (invDerivY x y F) p := by
  rw [show invDerivY x y F = fun q ↦ (-dirDeriv3D x (0, 1, 0) q * dirDeriv3D F (1, 0, 0) q +
      dirDeriv3D x (1, 0, 0) q * dirDeriv3D F (0, 1, 0) q) / jacDelta x y q from
    funext fun q ↦ by simp only [invDerivY_def, pdA_eq_dd, pdB_eq_dd]]
  exact (((contDiffAt_dirDeriv3D (0, 1, 0) hx).neg.mul (contDiffAt_dirDeriv3D (1, 0, 0) hF)).add
    ((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hF))).div
    (contDiffAt_jacDelta_sg hx hy) hΔ

/-- **Conservation of Semi-Geostrophic Potential Vorticity** (`\label{eq:1.9}`, L443–448):
on `C^3` potential-form semi-geostrophic solutions with constant `f ≠ 0`
and `Δ(q₀) ≠ 0`, `D_t Ω* = 0`, deduced from `potvortsmoothoneSGPOT` with
`P(x, y) = f * x`, `R(x, y) = 0`, `p(u, v) = f⁻¹ * u`, `r(u, v) = 0`. -/
theorem sgPotentialVorticity_conserved {g f : ℝ} {x y ug vg : ℝ × ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ × ℝ}
    (hf : f ≠ 0) (hx : ContDiffAt ℝ 3 x q₀) (hy : ContDiffAt ℝ 3 y q₀)
    (hug : ContDiffAt ℝ 3 ug q₀) (hvg : ContDiffAt ℝ 3 vg q₀)
    (hΔ : jacDelta x y q₀ ≠ 0)
    (hSol : ∀ᶠ q in 𝓝 q₀, sgPotentialFormSystem g f x y ug vg q) :
    pdT (sgPotentialVorticity f x y ug vg) q₀ = 0 := by
  let P : ℝ × ℝ → ℝ := fun z ↦ f * z.1
  let R : ℝ × ℝ → ℝ := fun _ ↦ 0
  let p : ℝ × ℝ → ℝ := fun z ↦ f⁻¹ * z.1
  let r : ℝ × ℝ → ℝ := fun _ ↦ 0
  let L_ext : ExtRedLagSpace → ℝ := fun s ↦
    s.2.2.2.2.2.1 * s.2.2.2.1 + (s.2.2.2.2.2.2.1 + f * s.1) * s.2.2.2.2.1 -
      (1 / 2 : ℝ) * (s.2.2.2.2.2.1 ^ 2 + s.2.2.2.2.2.2.1 ^ 2 + g * s.2.2.1⁻¹) +
      f⁻¹ * s.2.2.2.2.2.1 * s.2.2.2.2.2.2.2.2
  have hL_eq : extRedLagrangianLift L_ext = hydonLagrangian g P R p r := by
    ext q; simp only [extRedLagrangianLift_def, hydonLagrangian_def, L_ext, P, R, p, r]; ring
  have hL_smooth : ContDiffAt ℝ 3 L_ext (extRedJet x y ug vg q₀) := by
    have hΔr : (extRedJet x y ug vg q₀).2.2.1 ≠ 0 := by simpa only [extRedJet_def] using hΔ
    have hinv_r : ContDiffAt ℝ 3 (fun s : ExtRedLagSpace ↦ s.2.2.1⁻¹) (extRedJet x y ug vg q₀) :=
      (contDiffAt_id.inv hΔr).comp (extRedJet x y ug vg q₀)
        ((contDiffAt_fst (𝕜 := ℝ)).comp _
          ((contDiffAt_snd (𝕜 := ℝ)).comp _ (contDiffAt_snd (𝕜 := ℝ))))
    have hpoly : ContDiffAt ℝ 3 (fun s : ExtRedLagSpace ↦
        s.2.2.2.2.2.1 * s.2.2.2.1 + (s.2.2.2.2.2.2.1 + f * s.1) * s.2.2.2.2.1 -
        (1 / 2 : ℝ) * (s.2.2.2.2.2.1 ^ 2 + s.2.2.2.2.2.2.1 ^ 2) +
        f⁻¹ * s.2.2.2.2.2.1 * s.2.2.2.2.2.2.2.2) (extRedJet x y ug vg q₀) := by fun_prop
    exact (show (fun s : ExtRedLagSpace ↦
        (s.2.2.2.2.2.1 * s.2.2.2.1 + (s.2.2.2.2.2.2.1 + f * s.1) * s.2.2.2.2.1 -
          (1 / 2 : ℝ) * (s.2.2.2.2.2.1 ^ 2 + s.2.2.2.2.2.2.1 ^ 2) +
          f⁻¹ * s.2.2.2.2.2.1 * s.2.2.2.2.2.2.2.2) + -((1 / 2 : ℝ) * g) * s.2.2.1⁻¹) = L_ext from
      funext fun _ ↦ by dsimp [L_ext]; ring) ▸ hpoly.add (contDiffAt_const.mul hinv_r)
  have hpartials : ∀ s : ExtRedLagSpace, s.2.2.1 ≠ 0 →
      extRedPartialXt L_ext s = s.2.2.2.2.2.1 ∧
      extRedPartialYt L_ext s = s.2.2.2.2.2.2.1 + f * s.1 ∧
      extRedPartialUt L_ext s = 0 ∧
      extRedPartialVt L_ext s = f⁻¹ * s.2.2.2.2.2.1 := by
    intro s hsΔ
    have hs1 : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2)
        (ContinuousLinearMap.snd ℝ ℝ _) s := hasFDerivAt_snd
    have hs2 : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)) s :=
      hasFDerivAt_snd.comp s hs1
    have hs3 := hasFDerivAt_snd.comp s hs2
    have hs4 := hasFDerivAt_snd.comp s hs3
    have hs5 := hasFDerivAt_snd.comp s hs4
    have hs6 := hasFDerivAt_snd.comp s hs5
    have hs7 := hasFDerivAt_snd.comp s hs6
    have hx_s : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ _) s := hasFDerivAt_fst
    have hΔ_s : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2.2.1) _ s := hasFDerivAt_fst.comp s hs2
    have hxt_s : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2.2.2.1) _ s := hasFDerivAt_fst.comp s hs3
    have hyt_s : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2.2.2.2.1) _ s :=
      hasFDerivAt_fst.comp s hs4
    have hu_s : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2.2.2.2.2.1) _ s :=
      hasFDerivAt_fst.comp s hs5
    have hv_s : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2.2.2.2.2.2.1) _ s :=
      hasFDerivAt_fst.comp s hs6
    have hvt_s : HasFDerivAt (fun z : ExtRedLagSpace ↦ z.2.2.2.2.2.2.2.2) _ s :=
      hasFDerivAt_snd.comp s hs7
    have hfd_raw := ((((hu_s.mul hxt_s).add ((hv_s.add (hx_s.const_mul f)).mul hyt_s)).sub
      ((((hu_s.pow 2).add (hv_s.pow 2)).add
        (((hasDerivAt_inv hsΔ).comp_hasFDerivAt s hΔ_s).const_mul g)).const_mul
          (1 / 2 : ℝ))).add ((hu_s.const_mul f⁻¹).mul hvt_s))
    have hd : fderiv ℝ L_ext s = _ :=
      (hfd_raw.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, L_ext])).fderiv
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (first | rw [extRedPartialXt_def, hd] | rw [extRedPartialYt_def, hd] |
        rw [extRedPartialUt_def, hd] | rw [extRedPartialVt_def, hd]) <;>
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.add_apply,
        smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  have hx2 : ContDiffAt ℝ 2 x q₀ := hx.of_le (by decide)
  have hy2 : ContDiffAt ℝ 2 y q₀ := hy.of_le (by decide)
  have hug2 : ContDiffAt ℝ 2 ug q₀ := hug.of_le (by decide)
  have hvg2 : ContDiffAt ℝ 2 vg q₀ := hvg.of_le (by decide)
  have hΔ_ev : ∀ᶠ q in 𝓝 q₀, jacDelta x y q ≠ 0 :=
    (contDiffAt_jacDelta_sg hx2 hy2).continuousAt.eventually_ne hΔ
  have hcurlPR : ∀ x' y', fderiv ℝ P (x', y') (1, 0) + fderiv ℝ R (x', y') (0, 1) = f :=
    fun x' y' ↦ by
      simp [P, R, ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul f).fderiv]
  have hcurlpr : ∀ u' v', fderiv ℝ p (u', v') (1, 0) + fderiv ℝ r (u', v') (0, 1) = f⁻¹ :=
    fun u' v' ↦ by
      simp [p, r, ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul f⁻¹).fderiv]
  have hEL_ev : ∀ᶠ q in 𝓝 q₀,
      eulerLagrange3D4X (extRedLagrangianLift L_ext) x y ug vg q = 0 ∧
      eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y ug vg q = 0 ∧
      eulerLagrange3D4U (extRedLagrangianLift L_ext) x y ug vg q = 0 ∧
      eulerLagrange3D4V (extRedLagrangianLift L_ext) x y ug vg q = 0 := by
    filter_upwards [hx2.eventually (by decide), hy2.eventually (by decide),
      hug2.eventually (by decide), hvg2.eventually (by decide), hΔ_ev, hSol] with
      q hxq hyq hugq hvgq hΔq hSq
    rw [hL_eq]
    exact (hydon_el_iff_potentialForm (g := g) hf
      (by dsimp [P]; fun_prop) (by dsimp [R]; fun_prop)
      (by dsimp [p]; fun_prop) (by dsimp [r]; fun_prop)
      (hcurlPR (x q) (y q)) (hcurlpr (ug q) (vg q))
      hxq hyq (hugq.differentiableAt two_ne_zero) (hvgq.differentiableAt two_ne_zero) hΔq).mpr hSq
  have hpv := potvortsmoothoneSGPOT hL_smooth hx hy hug hvg
    (hEL_ev.mono fun _ h ↦ h.1) (hEL_ev.mono fun _ h ↦ h.2.1)
    (hEL_ev.mono fun _ h ↦ h.2.2.1) (hEL_ev.mono fun _ h ↦ h.2.2.2)
  have hpart_ev : ∀ᶠ q in 𝓝 q₀,
      extRedPartialXt L_ext (extRedJet x y ug vg q) = ug q - R (x q, y q) ∧
      extRedPartialYt L_ext (extRedJet x y ug vg q) = vg q + P (x q, y q) ∧
      extRedPartialUt L_ext (extRedJet x y ug vg q) = -r (ug q, vg q) ∧
      extRedPartialVt L_ext (extRedJet x y ug vg q) = p (ug q, vg q) :=
    hΔ_ev.mono fun q hΔq ↦ by
      obtain ⟨hxtq, hytq, hutq, hvtq⟩ :=
        hpartials (extRedJet x y ug vg q) (by simpa only [extRedJet_def] using hΔq)
      simp only [extRedJet_def] at hxtq hytq hutq hvtq ⊢
      exact ⟨by simp [R, hxtq], by simp [P, hytq], by simp [r, hutq], by simp [p, hvtq]⟩
  have hMa_ev : (fun q ↦ pdA x q * extRedPartialXt L_ext (extRedJet x y ug vg q) +
      pdA y q * extRedPartialYt L_ext (extRedJet x y ug vg q) +
      pdA ug q * extRedPartialUt L_ext (extRedJet x y ug vg q) +
      pdA vg q * extRedPartialVt L_ext (extRedJet x y ug vg q)) =ᶠ[𝓝 q₀]
      fun q ↦ pdA x q * (ug q - R (x q, y q)) + pdA y q * (vg q + P (x q, y q)) +
        pdA ug q * (-r (ug q, vg q)) + pdA vg q * p (ug q, vg q) :=
    hpart_ev.mono fun q ⟨h1, h2, h3, h4⟩ ↦ by simp only [h1, h2, h3, h4]
  have hMb_ev : (fun q ↦ pdB x q * extRedPartialXt L_ext (extRedJet x y ug vg q) +
      pdB y q * extRedPartialYt L_ext (extRedJet x y ug vg q) +
      pdB ug q * extRedPartialUt L_ext (extRedJet x y ug vg q) +
      pdB vg q * extRedPartialVt L_ext (extRedJet x y ug vg q)) =ᶠ[𝓝 q₀]
      fun q ↦ pdB x q * (ug q - R (x q, y q)) + pdB y q * (vg q + P (x q, y q)) +
        pdB ug q * (-r (ug q, vg q)) + pdB vg q * p (ug q, vg q) :=
    hpart_ev.mono fun q ⟨h1, h2, h3, h4⟩ ↦ by simp only [h1, h2, h3, h4]
  have hdens_ev : (fun q ↦
      pdB (fun s ↦ pdA x s * extRedPartialXt L_ext (extRedJet x y ug vg s) +
        pdA y s * extRedPartialYt L_ext (extRedJet x y ug vg s) +
        pdA ug s * extRedPartialUt L_ext (extRedJet x y ug vg s) +
        pdA vg s * extRedPartialVt L_ext (extRedJet x y ug vg s)) q -
      pdA (fun s ↦ pdB x s * extRedPartialXt L_ext (extRedJet x y ug vg s) +
        pdB y s * extRedPartialYt L_ext (extRedJet x y ug vg s) +
        pdB ug s * extRedPartialUt L_ext (extRedJet x y ug vg s) +
        pdB vg s * extRedPartialVt L_ext (extRedJet x y ug vg s)) q) =ᶠ[𝓝 q₀]
      fun q ↦ -sgPotentialVorticity f x y ug vg q := by
    filter_upwards [hx2.eventually (by decide), hy2.eventually (by decide),
      hug2.eventually (by decide), hvg2.eventually (by decide), hΔ_ev,
      hMa_ev.eventually_nhds, hMb_ev.eventually_nhds] with q hxq hyq hugq hvgq hΔq hMaq hMbq
    rw [show pdB (fun s ↦ pdA x s * extRedPartialXt L_ext (extRedJet x y ug vg s) +
        pdA y s * extRedPartialYt L_ext (extRedJet x y ug vg s) +
        pdA ug s * extRedPartialUt L_ext (extRedJet x y ug vg s) +
        pdA vg s * extRedPartialVt L_ext (extRedJet x y ug vg s)) q =
        pdB (fun s ↦ pdA x s * (ug s - R (x s, y s)) + pdA y s * (vg s + P (x s, y s)) +
          pdA ug s * (-r (ug s, vg s)) + pdA vg s * p (ug s, vg s)) q by
      simp only [pdB_def, Filter.EventuallyEq.fderiv_eq hMaq],
      show pdA (fun s ↦ pdB x s * extRedPartialXt L_ext (extRedJet x y ug vg s) +
        pdB y s * extRedPartialYt L_ext (extRedJet x y ug vg s) +
        pdB ug s * extRedPartialUt L_ext (extRedJet x y ug vg s) +
        pdB vg s * extRedPartialVt L_ext (extRedJet x y ug vg s)) q =
        pdA (fun s ↦ pdB x s * (ug s - R (x s, y s)) + pdB y s * (vg s + P (x s, y s)) +
          pdB ug s * (-r (ug s, vg s)) + pdB vg s * p (ug s, vg s)) q by
      simp only [pdA_def, Filter.EventuallyEq.fderiv_eq hMbq]]
    exact hydon_extended_pv_density_eq_neg_sgPV hf
      ((differentiable_fst.const_mul f) (x q, y q)) (differentiable_const (0 : ℝ) (x q, y q))
      ((differentiable_fst.const_mul f⁻¹) (ug q, vg q))
      (differentiable_const (0 : ℝ) (ug q, vg q))
      (hcurlPR (x q) (y q)) (hcurlpr (ug q) (vg q)) hxq hyq hugq hvgq hΔq
  have hneg : pdT (fun q ↦ -sgPotentialVorticity f x y ug vg q) q₀ = 0 := by
    simpa only [pdT_def, hdens_ev.fderiv_eq] using hpv
  have hdiff_pv : DifferentiableAt ℝ (sgPotentialVorticity f x y ug vg) q₀ := by
    rw [show sgPotentialVorticity f x y ug vg = fun q ↦ jacDelta x y q *
        (f + invDerivX x y vg q - invDerivY x y ug q +
          (1 / f) * (invDerivX x y ug q * invDerivY x y vg q -
            invDerivY x y ug q * invDerivX x y vg q)) from
      funext fun q ↦ by simp only [sgPotentialVorticity_def, swDepth_def, one_div, inv_inv]]
    have hΔ1 : ContDiffAt ℝ 1 (jacDelta x y) q₀ := contDiffAt_jacDelta_sg hx2 hy2
    have hux : ContDiffAt ℝ 1 (invDerivX x y ug) q₀ := contDiffAt_invDerivX_sg hx2 hy2 hug2 hΔ
    have huy : ContDiffAt ℝ 1 (invDerivY x y ug) q₀ := contDiffAt_invDerivY_sg hx2 hy2 hug2 hΔ
    have hvx : ContDiffAt ℝ 1 (invDerivX x y vg) q₀ := contDiffAt_invDerivX_sg hx2 hy2 hvg2 hΔ
    have hvy : ContDiffAt ℝ 1 (invDerivY x y vg) q₀ := contDiffAt_invDerivY_sg hx2 hy2 hvg2 hΔ
    exact (hΔ1.differentiableAt one_ne_zero).mul
      (((((contDiffAt_const (c := f).add hvx).sub huy).add
        (contDiffAt_const.mul ((hux.mul hvy).sub (huy.mul hvx))))).differentiableAt one_ne_zero)
  have hdt_neg : pdT (fun q ↦ -sgPotentialVorticity f x y ug vg q) q₀ =
      -pdT (sgPotentialVorticity f x y ug vg) q₀ := by
    simpa only [pdT_eq_dd] using dirDeriv3D_neg (v := (0, 0, 1)) hdiff_pv
  linarith

end SemiGeostrophicPVConservation

end Papers.arxiv_2304_10913
