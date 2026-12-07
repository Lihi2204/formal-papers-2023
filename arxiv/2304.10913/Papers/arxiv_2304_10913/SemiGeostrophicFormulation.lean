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

public import Papers.arxiv_2304_10913.ShallowWaterExamples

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
# Semi-Geostrophic Shallow Water Formulation and Hydon's Lagrangian (Example 2)

Formalization of the formulation, classical and potential forms, potential vorticity, and
four-variable variational structure for the semi-geostrophic shallow water equations from
Subsection 2.2 (Example 2) of Elizabeth L. Mansfield, *On discrete analogues of potential
vorticity for variational shallow water systems* (`arXiv:2304.10913v1`,
`PotVortPrePr-FEMv2.tex` lines 378–436):

1. **Geostrophic velocity & momentum balance (`\label{eq:1.7}`–`\label{eq:1.8}`, L387–396)**:
   Geostrophic velocities `u_g = -(g/f) h_y`, `v_g = (g/f) h_x` and semi-geostrophic momentum
   equations `u̇_g + g h_x - f ẏ = 0`, `v̇_g + g h_y + f ẋ = 0`.
2. **Classical & potential forms (`\label{eq:4.1}`, L407–424)**:
   Equivalence of the classical expanded equations (`\label{eq:4.1}`, exact as printed), the
   first-order potential form, and the semi-geostrophic momentum equations.
3. **Semi-geostrophic potential vorticity (`\label{eq:1.9}`, L397–404)**:
   Definition of `Ω* = (1/h)(f + ∂_x^{inv} v_g - ∂_y^{inv} u_g + (1/f) ∂(u_g,v_g)/∂(x,y))`
   and the invariant Jacobian identity `∂(u,v)/∂(x,y) = jacDelta u v / jacDelta x y`.
4. **Hydon's first-order Lagrangian (`\label{eq:7.1}`–`\label{eq:7.2}`, L426–436)**:
   Euler–Lagrange identities for Hydon's four-variable Lagrangian and exact equivalence with the
   potential-form semi-geostrophic system. All results hold under standard
   Lean axioms.

## Main declarations

* `Papers.arxiv_2304_10913.geostrophicVelX`, `Papers.arxiv_2304_10913.geostrophicVelY`.
* `Papers.arxiv_2304_10913.sgMomentumEqX`, `Papers.arxiv_2304_10913.sgMomentumEqY`.
* `Papers.arxiv_2304_10913.sgClassicalLHS1`, `Papers.arxiv_2304_10913.sgClassicalRHS1`,
  `Papers.arxiv_2304_10913.sgClassicalLHS2`, `Papers.arxiv_2304_10913.sgClassicalRHS2`,
  `Papers.arxiv_2304_10913.sgClassicalForm`,
  `Papers.arxiv_2304_10913.sgClassicalForm_iff_momentum`.
* `Papers.arxiv_2304_10913.sgPotentialFormSystem`,
  `Papers.arxiv_2304_10913.sgPotentialForm_iff_momentum`.
* `Papers.arxiv_2304_10913.sgPotentialVorticity`,
  `Papers.arxiv_2304_10913.invJacobian_eq_jacDelta_inv`.
* `Papers.arxiv_2304_10913.hydonLagrangian`,
  `Papers.arxiv_2304_10913.hydon_el_identities`,
  `Papers.arxiv_2304_10913.hydon_el_iff_potentialForm`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 387–396 (`\label{eq:1.7}`–`\label{eq:1.8}`): `geostrophicVelX`, `geostrophicVelY`,
    `sgMomentumEqX`, `sgMomentumEqY`.
  * Lines 400–403: `sgPotentialVorticity`, `invJacobian_eq_jacDelta_inv`.
  * Lines 407–424: `sgClassicalForm`,
    `sgClassicalForm_iff_momentum`, `sgPotentialFormSystem`, `sgPotentialForm_iff_momentum`.
  * Lines 426–436 (`\label{eq:7.1}`–`\label{eq:7.2}`): `hydonLagrangian`,
    `hydon_el_identities`, `hydon_el_iff_potentialForm`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter Real Topology

/-! ### 1. Private Calculus Helpers -/

section Helpers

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

private lemma contDiffAt_jacDelta {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p) :
    ContDiffAt ℝ n (jacDelta x y) p := by
  rw [show jacDelta x y = fun q ↦ dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
      dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q from funext (jacDelta_eq_dd x y)]
  exact ((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
    ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))

private lemma contDiffAt_swDepth {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hΔ : jacDelta x y p ≠ 0) :
    ContDiffAt ℝ n (swDepth x y) p := by
  rw [show swDepth x y = (fun z : ℝ ↦ z⁻¹) ∘ jacDelta x y from funext (swDepth_def x y)]
  exact (contDiffAt_id.inv hΔ).comp p (contDiffAt_jacDelta hx hy)

private lemma ev_diffAt_pair {F : ℝ × ℝ → ℝ} {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F (u p, v p)) (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F (u q, v q) :=
  Filter.Eventually.mono ((hu.prodMk hv).tendsto (hF.eventually (by decide)))
    fun _ (h : ContDiffAt ℝ 1 F _) ↦ h.differentiableAt one_ne_zero

private lemma pdT_comp_pair {F : ℝ × ℝ → ℝ} {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (u p, v p)) (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) :
    pdT (fun q ↦ F (u q, v q)) p =
      fderiv ℝ F (u p, v p) (1, 0) * pdT u p + fderiv ℝ F (u p, v p) (0, 1) * pdT v p := by
  have hc := hF.hasFDerivAt.comp p (hu.hasFDerivAt.prodMk hv.hasFDerivAt)
  rw [pdT_eq_dd, show (fun q ↦ F (u q, v q)) = F ∘ fun q ↦ (u q, v q) from rfl,
    dirDeriv3D_eq_of_hasFDerivAt hc, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ← pdT_def, ← pdT_def]
  set z : ℝ × ℝ := (pdT u p, pdT v p)
  have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  change fderiv ℝ F (u p, v p) z = _
  rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [z]; ring

private lemma depth_pressure_pair {g : ℝ} {x y z : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hz : ContDiffAt ℝ 2 z p)
    (hΔ : jacDelta x y p ≠ 0) :
    pdA (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB z q) p +
      pdB (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA z q) p =
      g * (swDepth x y p * (pdB z p * pdA (swDepth x y) p -
        pdA z p * pdB (swDepth x y) p)) := by
  have h1 : (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB z q) =
      (fun q ↦ (1 / 2 : ℝ) * g * swDepth x y q ^ 2) * pdB z :=
    funext fun q ↦ by simp only [Pi.mul_apply, swDepth_def, inv_pow]
  have h2 : (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA z q) =
      (fun q ↦ -((1 / 2 : ℝ) * g * swDepth x y q ^ 2)) * pdA z :=
    funext fun q ↦ by simp only [Pi.mul_apply, swDepth_def, inv_pow]; ring
  have hh_d : DifferentiableAt ℝ (swDepth x y) p :=
    (contDiffAt_swDepth (n := 1) hx hy hΔ).differentiableAt one_ne_zero
  have hw_fd := (hh_d.hasFDerivAt.pow 2).const_mul ((1 / 2 : ℝ) * g)
  have hw_dir : ∀ v, dirDeriv3D (fun q ↦ (1 / 2 : ℝ) * g * swDepth x y q ^ 2) v p =
      g * swDepth x y p * dirDeriv3D (swDepth x y) v p := fun v ↦
    (dirDeriv3D_eq_of_hasFDerivAt hw_fd).trans
      (by simp only [smul_apply, smul_eq_mul, dirDeriv3D_def, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]; ring)
  have hza_d : DifferentiableAt ℝ (pdA z) p := by
    simpa only [pdA_fun_eq] using diffAt_dirDeriv3D (1, 0, 0) hz
  have hzb_d : DifferentiableAt ℝ (pdB z) p := by
    simpa only [pdB_fun_eq] using diffAt_dirDeriv3D (0, 1, 0) hz
  have hdA : pdA (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB z q) p =
      (g * swDepth x y p * pdA (swDepth x y) p) * pdB z p +
        ((1 / 2 : ℝ) * g * swDepth x y p ^ 2) * pdA (pdB z) p := by
    rw [h1, pdA_eq_dd]
    refine (dirDeriv3D_mul (v := (1, 0, 0)) hw_fd.differentiableAt hzb_d).trans ?_
    rw [hw_dir (1, 0, 0), ← pdA_eq_dd, ← pdA_eq_dd]
  have hdB : pdB (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA z q) p =
      -(g * swDepth x y p * pdB (swDepth x y) p) * pdA z p -
        ((1 / 2 : ℝ) * g * swDepth x y p ^ 2) * pdB (pdA z) p := by
    have hnw : DifferentiableAt ℝ (fun q ↦ -((1 / 2 : ℝ) * g * swDepth x y q ^ 2)) p :=
      hw_fd.differentiableAt.neg
    have hnw_dir : dirDeriv3D (fun q ↦ -((1 / 2 : ℝ) * g * swDepth x y q ^ 2)) (0, 1, 0) p =
        -dirDeriv3D (fun q ↦ (1 / 2 : ℝ) * g * swDepth x y q ^ 2) (0, 1, 0) p :=
      dirDeriv3D_neg hw_fd.differentiableAt
    rw [h2, pdB_eq_dd]
    refine (dirDeriv3D_mul (v := (0, 1, 0)) hnw hza_d).trans ?_
    rw [hnw_dir, hw_dir (0, 1, 0), ← pdB_eq_dd, ← pdB_eq_dd]
    ring
  rw [hdA, hdB, pdA_comm_pdB hz]; ring

end Helpers

/-! ### 2. Semi-Geostrophic Equations & Forms (`\label{eq:1.7}`–`\label{eq:4.6}`) -/

section SemiGeostrophicSystem

/-- Geostrophic `x`-velocity `u_g = -(g / f) h_y` (`\label{eq:1.7}`, L387). -/
noncomputable def geostrophicVelX (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  -(g / f) * invDerivY x y (swDepth x y) p

/-- Geostrophic `y`-velocity `v_g = (g / f) h_x` (`\label{eq:1.7}`, L388). -/
noncomputable def geostrophicVelY (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (g / f) * invDerivX x y (swDepth x y) p

lemma geostrophicVelX_def (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    geostrophicVelX g f x y p = -(g / f) * invDerivY x y (swDepth x y) p := by rfl
lemma geostrophicVelY_def (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    geostrophicVelY g f x y p = (g / f) * invDerivX x y (swDepth x y) p := by rfl

/-- Semi-geostrophic `x`-momentum balance `u̇_g + g h_x - f ẏ` (`\label{eq:1.8}`, L394). -/
noncomputable def sgMomentumEqX (g f : ℝ) (x y ug : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  pdT ug p + g * invDerivX x y (swDepth x y) p - f * pdT y p

/-- Semi-geostrophic `y`-momentum balance `v̇_g + g h_y + f ẋ` (`\label{eq:1.8}`, L395). -/
noncomputable def sgMomentumEqY (g f : ℝ) (x y vg : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  pdT vg p + g * invDerivY x y (swDepth x y) p + f * pdT x p

lemma sgMomentumEqX_def (g f : ℝ) (x y ug : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgMomentumEqX g f x y ug p =
      pdT ug p + g * invDerivX x y (swDepth x y) p - f * pdT y p := by rfl
lemma sgMomentumEqY_def (g f : ℝ) (x y vg : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgMomentumEqY g f x y vg p =
      pdT vg p + g * invDerivY x y (swDepth x y) p + f * pdT x p := by rfl

/-- Left-hand side of the first classical semi-geostrophic equation (`\label{eq:4.1}`, L408–410):
`h h_b ẋ_a - h h_a ẋ_b + (ḣ h_b + h ḣ_b) x_a - (ḣ h_a + h ḣ_a) x_b + f h h_b y_a -`
`f h h_a y_b`. -/
noncomputable def sgClassicalLHS1 (f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  swDepth x y p * pdB (swDepth x y) p * pdT (pdA x) p -
    swDepth x y p * pdA (swDepth x y) p * pdT (pdB x) p +
    (pdT (swDepth x y) p * pdB (swDepth x y) p +
      swDepth x y p * pdT (pdB (swDepth x y)) p) * pdA x p -
    (pdT (swDepth x y) p * pdA (swDepth x y) p +
      swDepth x y p * pdT (pdA (swDepth x y)) p) * pdB x p +
    f * swDepth x y p * pdB (swDepth x y) p * pdA y p -
    f * swDepth x y p * pdA (swDepth x y) p * pdB y p

/-- Right-hand side of the first classical semi-geostrophic equation (`\label{eq:4.1}`,
L409–410): `-(f^2 / g) ẏ`. -/
noncomputable def sgClassicalRHS1 (f g : ℝ) (y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  -(f ^ 2 / g) * pdT y p

/-- Left-hand side of the second classical semi-geostrophic equation (`\label{eq:4.1}`,
L410–412):
`h h_b ẏ_a - h h_a ẏ_b + (ḣ h_b + h ḣ_b) y_a - (ḣ h_a + h ḣ_a) y_b - f h h_b x_a +`
`f h h_a x_b`. -/
noncomputable def sgClassicalLHS2 (f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  swDepth x y p * pdB (swDepth x y) p * pdT (pdA y) p -
    swDepth x y p * pdA (swDepth x y) p * pdT (pdB y) p +
    (pdT (swDepth x y) p * pdB (swDepth x y) p +
      swDepth x y p * pdT (pdB (swDepth x y)) p) * pdA y p -
    (pdT (swDepth x y) p * pdA (swDepth x y) p +
      swDepth x y p * pdT (pdA (swDepth x y)) p) * pdB y p -
    f * swDepth x y p * pdB (swDepth x y) p * pdA x p +
    f * swDepth x y p * pdA (swDepth x y) p * pdB x p

/-- Right-hand side of the second classical semi-geostrophic equation (`\label{eq:4.1}`,
L411–412): `(f^2 / g) ẋ`. -/
noncomputable def sgClassicalRHS2 (f g : ℝ) (x : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (f ^ 2 / g) * pdT x p

/-- Classical form of the semi-geostrophic equations (`\label{eq:4.1}`, L408–412). -/
def sgClassicalForm (f g : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  sgClassicalLHS1 f x y p = sgClassicalRHS1 f g y p ∧
  sgClassicalLHS2 f x y p = sgClassicalRHS2 f g x p

lemma sgClassicalLHS1_def (f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgClassicalLHS1 f x y p =
      swDepth x y p * pdB (swDepth x y) p * pdT (pdA x) p -
        swDepth x y p * pdA (swDepth x y) p * pdT (pdB x) p +
        (pdT (swDepth x y) p * pdB (swDepth x y) p +
          swDepth x y p * pdT (pdB (swDepth x y)) p) * pdA x p -
        (pdT (swDepth x y) p * pdA (swDepth x y) p +
          swDepth x y p * pdT (pdA (swDepth x y)) p) * pdB x p +
        f * swDepth x y p * pdB (swDepth x y) p * pdA y p -
        f * swDepth x y p * pdA (swDepth x y) p * pdB y p := by rfl
lemma sgClassicalRHS1_def (f g : ℝ) (y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgClassicalRHS1 f g y p = -(f ^ 2 / g) * pdT y p := by rfl
lemma sgClassicalLHS2_def (f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgClassicalLHS2 f x y p =
      swDepth x y p * pdB (swDepth x y) p * pdT (pdA y) p -
        swDepth x y p * pdA (swDepth x y) p * pdT (pdB y) p +
        (pdT (swDepth x y) p * pdB (swDepth x y) p +
          swDepth x y p * pdT (pdB (swDepth x y)) p) * pdA y p -
        (pdT (swDepth x y) p * pdA (swDepth x y) p +
          swDepth x y p * pdT (pdA (swDepth x y)) p) * pdB y p -
        f * swDepth x y p * pdB (swDepth x y) p * pdA x p +
        f * swDepth x y p * pdA (swDepth x y) p * pdB x p := by rfl
lemma sgClassicalRHS2_def (f g : ℝ) (x : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgClassicalRHS2 f g x p = (f ^ 2 / g) * pdT x p := by rfl
lemma sgClassicalForm_def (f g : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgClassicalForm f g x y p ↔
      sgClassicalLHS1 f x y p = sgClassicalRHS1 f g y p ∧
      sgClassicalLHS2 f x y p = sgClassicalRHS2 f g x p := Iff.rfl

/-- **Equivalence of Classical and Momentum Forms of Semi-Geostrophic Equations**
(`\label{eq:4.1}`, L407–414): when `f ≠ 0`, `g ≠ 0`, `x, y` are `C^3` at `p`,
and `Δ(p) ≠ 0`, the classical equations hold as printed if and only if
the momentum equations hold with geostrophic velocity. -/
theorem sgClassicalForm_iff_momentum {f g : ℝ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : ContDiffAt ℝ 3 x p) (hy : ContDiffAt ℝ 3 y p)
    (hΔ : jacDelta x y p ≠ 0) :
    sgClassicalForm f g x y p ↔
      sgMomentumEqX g f x y (geostrophicVelX g f x y) p = 0 ∧
      sgMomentumEqY g f x y (geostrophicVelY g f x y) p = 0 := by
  let h := swDepth x y
  have hh2 : ContDiffAt ℝ 2 h p := contDiffAt_swDepth (n := 2) hx hy hΔ
  have hh_d : DifferentiableAt ℝ h p := hh2.differentiableAt (by decide)
  have hha_d : DifferentiableAt ℝ (pdA h) p := by
    simpa only [pdA_fun_eq] using diffAt_dirDeriv3D (1, 0, 0) hh2
  have hhb_d : DifferentiableAt ℝ (pdB h) p := by
    simpa only [pdB_fun_eq] using diffAt_dirDeriv3D (0, 1, 0) hh2
  have hxa_d : DifferentiableAt ℝ (pdA x) p := by
    simpa only [pdA_fun_eq] using diffAt_dirDeriv3D (1, 0, 0) (hx.of_le (by decide))
  have hxb_d : DifferentiableAt ℝ (pdB x) p := by
    simpa only [pdB_fun_eq] using diffAt_dirDeriv3D (0, 1, 0) (hx.of_le (by decide))
  have hya_d : DifferentiableAt ℝ (pdA y) p := by
    simpa only [pdA_fun_eq] using diffAt_dirDeriv3D (1, 0, 0) (hy.of_le (by decide))
  have hyb_d : DifferentiableAt ℝ (pdB y) p := by
    simpa only [pdB_fun_eq] using diffAt_dirDeriv3D (0, 1, 0) (hy.of_le (by decide))
  have hdug : pdT (geostrophicVelX g f x y) p =
      -(g / f) * (pdT h p * (pdA x p * pdB h p - pdB x p * pdA h p) +
        h p * (pdT (pdA x) p * pdB h p + pdA x p * pdT (pdB h) p -
          (pdT (pdB x) p * pdA h p + pdB x p * pdT (pdA h) p))) := by
    have hfn : geostrophicVelX g f x y = fun q ↦
        (-(g / f)) * (h * (pdA x * pdB h - pdB x * pdA h)) q :=
      funext fun q ↦ by
        simp only [geostrophicVelX_def, (swDepth_invDeriv_eq x y q).2, Pi.mul_apply, Pi.sub_apply]
        rfl
    have hfd := (hh_d.hasFDerivAt.mul ((hxa_d.hasFDerivAt.mul hhb_d.hasFDerivAt).sub
      (hxb_d.hasFDerivAt.mul hha_d.hasFDerivAt))).const_mul (-(g / f))
    rw [hfn, pdT_eq_dd, dirDeriv3D_eq_of_hasFDerivAt hfd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
      ← pdT_def]
    ring
  have hdvg : pdT (geostrophicVelY g f x y) p =
      (g / f) * (pdT h p * (pdB y p * pdA h p - pdA y p * pdB h p) +
        h p * (pdT (pdB y) p * pdA h p + pdB y p * pdT (pdA h) p -
          (pdT (pdA y) p * pdB h p + pdA y p * pdT (pdB h) p))) := by
    have hfn : geostrophicVelY g f x y = fun q ↦
        (g / f) * (h * (pdB y * pdA h - pdA y * pdB h)) q :=
      funext fun q ↦ by
        simp only [geostrophicVelY_def, (swDepth_invDeriv_eq x y q).1, Pi.mul_apply, Pi.sub_apply]
        rfl
    have hfd := (hh_d.hasFDerivAt.mul ((hyb_d.hasFDerivAt.mul hha_d.hasFDerivAt).sub
      (hya_d.hasFDerivAt.mul hhb_d.hasFDerivAt))).const_mul (g / f)
    rw [hfn, pdT_eq_dd, dirDeriv3D_eq_of_hasFDerivAt hfd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
      ← pdT_def]
    ring
  obtain ⟨hhx, hhy⟩ := swDepth_invDeriv_eq x y p
  have hs1 : sgClassicalLHS1 f x y p - sgClassicalRHS1 f g y p =
      -(f / g) * sgMomentumEqX g f x y (geostrophicVelX g f x y) p := by
    simp only [sgClassicalLHS1_def, sgClassicalRHS1_def, sgMomentumEqX_def, hdug, hhx]
    dsimp only [h]
    field_simp [hf, hg]; ring
  have hs2 : sgClassicalLHS2 f x y p - sgClassicalRHS2 f g x p =
      -(f / g) * sgMomentumEqY g f x y (geostrophicVelY g f x y) p := by
    simp only [sgClassicalLHS2_def, sgClassicalRHS2_def, sgMomentumEqY_def, hdvg, hhy]
    dsimp only [h]
    field_simp [hf, hg]; ring
  have hfg : -(f / g) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hf hg)
  rw [sgClassicalForm_def, ← sub_eq_zero (b := sgClassicalRHS1 f g y p),
    ← sub_eq_zero (b := sgClassicalRHS2 f g x p), hs1, hs2,
    mul_eq_zero, mul_eq_zero, or_iff_right hfg, or_iff_right hfg]

/-- First-order potential form of the semi-geostrophic equations (`\label{eq:4.6}`, L418–423). -/
def sgPotentialFormSystem (g f : ℝ) (x y ug vg : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  ug p = -(g / f) * (swDepth x y p * (pdA x p * pdB (swDepth x y) p -
    pdB x p * pdA (swDepth x y) p)) ∧
  vg p = (g / f) * (swDepth x y p * (pdB y p * pdA (swDepth x y) p -
    pdA y p * pdB (swDepth x y) p)) ∧
  pdT ug p + g * (swDepth x y p * (pdB y p * pdA (swDepth x y) p -
    pdA y p * pdB (swDepth x y) p)) - f * pdT y p = 0 ∧
  pdT vg p + g * (swDepth x y p * (pdA x p * pdB (swDepth x y) p -
    pdB x p * pdA (swDepth x y) p)) + f * pdT x p = 0

lemma sgPotentialFormSystem_def (g f : ℝ) (x y ug vg : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgPotentialFormSystem g f x y ug vg p ↔
      ug p = -(g / f) * (swDepth x y p * (pdA x p * pdB (swDepth x y) p -
        pdB x p * pdA (swDepth x y) p)) ∧
      vg p = (g / f) * (swDepth x y p * (pdB y p * pdA (swDepth x y) p -
        pdA y p * pdB (swDepth x y) p)) ∧
      pdT ug p + g * (swDepth x y p * (pdB y p * pdA (swDepth x y) p -
        pdA y p * pdB (swDepth x y) p)) - f * pdT y p = 0 ∧
      pdT vg p + g * (swDepth x y p * (pdA x p * pdB (swDepth x y) p -
        pdB x p * pdA (swDepth x y) p)) + f * pdT x p = 0 := Iff.rfl

/-- Equivalence between the potential form and the momentum equations when `ug = geostrophicVelX
g f x y` and `vg = geostrophicVelY g f x y`. -/
theorem sgPotentialForm_iff_momentum {g f : ℝ} {x y ug vg : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hug : ug = geostrophicVelX g f x y) (hvg : vg = geostrophicVelY g f x y) :
    sgPotentialFormSystem g f x y ug vg p ↔
      sgMomentumEqX g f x y ug p = 0 ∧ sgMomentumEqY g f x y vg p = 0 := by
  obtain ⟨hhx, hhy⟩ := swDepth_invDeriv_eq x y p
  simp only [sgPotentialFormSystem_def, sgMomentumEqX_def, sgMomentumEqY_def,
    hug, hvg, geostrophicVelX_def, geostrophicVelY_def, ← hhx, ← hhy, true_and]

end SemiGeostrophicSystem

/-! ### 3. Semi-Geostrophic Potential Vorticity -/

section SemiGeostrophicPV

/-- Semi-geostrophic potential vorticity (`\label{eq:1.9}`, L400–403):
`Ω* = (1 / h) * (f + ∂_x^{inv} v_g - ∂_y^{inv} u_g + (1 / f) * ∂(u_g, v_g) / ∂(x, y))`. -/
noncomputable def sgPotentialVorticity (f : ℝ) (x y ug vg : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 / swDepth x y p) * (f + invDerivX x y vg p - invDerivY x y ug p +
    (1 / f) * (invDerivX x y ug p * invDerivY x y vg p -
      invDerivY x y ug p * invDerivX x y vg p))

lemma sgPotentialVorticity_def (f : ℝ) (x y ug vg : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sgPotentialVorticity f x y ug vg p =
      (1 / swDepth x y p) * (f + invDerivX x y vg p - invDerivY x y ug p +
        (1 / f) * (invDerivX x y ug p * invDerivY x y vg p -
          invDerivY x y ug p * invDerivX x y vg p)) := by rfl

/-- Jacobian identity for invariant spatial derivatives:
`∂_x^{inv} u * ∂_y^{inv} v - ∂_y^{inv} u * ∂_x^{inv} v = jacDelta u v / jacDelta x y`. -/
theorem invJacobian_eq_jacDelta_inv (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    invDerivX x y u p * invDerivY x y v p - invDerivY x y u p * invDerivX x y v p =
      jacDelta u v p / jacDelta x y p := by
  by_cases hΔ : jacDelta x y p = 0
  · simp [invDerivX_def, invDerivY_def, hΔ]
  · simp only [invDerivX_def, invDerivY_def, jacDelta_def] at hΔ ⊢
    rw [div_mul_div_comm, div_mul_div_comm, div_sub_div_same,
      div_eq_div_iff (mul_ne_zero hΔ hΔ) hΔ]
    ring

end SemiGeostrophicPV

/-! ### 4. Hydon's First-Order Lagrangian (`\label{eq:7.1}`–`\label{eq:7.2}`, L426–436) -/

section HydonLagrangian

/-- Hydon's first-order Lagrangian for the semi-geostrophic potential-form system
(`\label{eq:7.1}`, L430–431):
`L = (u_g - R(x,y)) x_t + (v_g + P(x,y)) y_t - (1/2) (u_g^2 + v_g^2 + g / Δ) - r u̇_g + p v̇_g`. -/
noncomputable def hydonLagrangian (g : ℝ) (P R p r : ℝ × ℝ → ℝ) (q : Jet3D4Space) : ℝ :=
  (q.2.1.2.2.1 - R (q.2.1.1, q.2.1.2.1)) * q.2.2.1.2.2 +
    (q.2.1.2.2.2 + P (q.2.1.1, q.2.1.2.1)) * q.2.2.2.1.2.2 -
    (1 / 2 : ℝ) * (q.2.1.2.2.1 ^ 2 + q.2.1.2.2.2 ^ 2 +
      g * (q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1)⁻¹) -
    r (q.2.1.2.2.1, q.2.1.2.2.2) * q.2.2.2.2.1.2.2 +
    p (q.2.1.2.2.1, q.2.1.2.2.2) * q.2.2.2.2.2.2.2

lemma hydonLagrangian_def (g : ℝ) (P R p r : ℝ × ℝ → ℝ) (q : Jet3D4Space) :
    hydonLagrangian g P R p r q =
      (q.2.1.2.2.1 - R (q.2.1.1, q.2.1.2.1)) * q.2.2.1.2.2 +
      (q.2.1.2.2.2 + P (q.2.1.1, q.2.1.2.1)) * q.2.2.2.1.2.2 -
      (1 / 2 : ℝ) * (q.2.1.2.2.1 ^ 2 + q.2.1.2.2.2 ^ 2 +
        g * (q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1)⁻¹) -
      r (q.2.1.2.2.1, q.2.1.2.2.2) * q.2.2.2.2.1.2.2 +
      p (q.2.1.2.2.1, q.2.1.2.2.2) * q.2.2.2.2.2.2.2 := by rfl

private lemma hydon_partials {g : ℝ} {P R p r : ℝ × ℝ → ℝ} {q : Jet3D4Space}
    (hP : DifferentiableAt ℝ P (q.2.1.1, q.2.1.2.1))
    (hR : DifferentiableAt ℝ R (q.2.1.1, q.2.1.2.1))
    (hp : DifferentiableAt ℝ p (q.2.1.2.2.1, q.2.1.2.2.2))
    (hr : DifferentiableAt ℝ r (q.2.1.2.2.1, q.2.1.2.2.2))
    (hΔ : q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1 ≠ 0) :
    let L := hydonLagrangian g P R p r
    let delta := q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1
    sw4PartialX L q =
      -fderiv ℝ R (q.2.1.1, q.2.1.2.1) (1, 0) * q.2.2.1.2.2 +
        fderiv ℝ P (q.2.1.1, q.2.1.2.1) (1, 0) * q.2.2.2.1.2.2 ∧
    sw4PartialY L q =
      -fderiv ℝ R (q.2.1.1, q.2.1.2.1) (0, 1) * q.2.2.1.2.2 +
        fderiv ℝ P (q.2.1.1, q.2.1.2.1) (0, 1) * q.2.2.2.1.2.2 ∧
    sw4PartialU L q = q.2.2.1.2.2 - q.2.1.2.2.1 -
      fderiv ℝ r (q.2.1.2.2.1, q.2.1.2.2.2) (1, 0) * q.2.2.2.2.1.2.2 +
      fderiv ℝ p (q.2.1.2.2.1, q.2.1.2.2.2) (1, 0) * q.2.2.2.2.2.2.2 ∧
    sw4PartialV L q = q.2.2.2.1.2.2 - q.2.1.2.2.2 -
      fderiv ℝ r (q.2.1.2.2.1, q.2.1.2.2.2) (0, 1) * q.2.2.2.2.1.2.2 +
      fderiv ℝ p (q.2.1.2.2.1, q.2.1.2.2.2) (0, 1) * q.2.2.2.2.2.2.2 ∧
    sw4PartialXa L q = (1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.2.1.2.1 ∧
    sw4PartialXb L q = -(1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.2.1.1 ∧
    sw4PartialXt L q = q.2.1.2.2.1 - R (q.2.1.1, q.2.1.2.1) ∧
    sw4PartialYa L q = -(1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.1.2.1 ∧
    sw4PartialYb L q = (1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.1.1 ∧
    sw4PartialYt L q = q.2.1.2.2.2 + P (q.2.1.1, q.2.1.2.1) ∧
    sw4PartialUa L q = 0 ∧ sw4PartialUb L q = 0 ∧
    sw4PartialUt L q = -r (q.2.1.2.2.1, q.2.1.2.2.2) ∧
    sw4PartialVa L q = 0 ∧ sw4PartialVb L q = 0 ∧
    sw4PartialVt L q = p (q.2.1.2.2.1, q.2.1.2.2.2) := by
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
  have hxy := hx.prodMk hy
  have huv := hu.prodMk hv
  have hfd_raw := (((((hu.sub (hR.hasFDerivAt.comp q hxy)).mul hxt).add
    ((hv.add (hP.hasFDerivAt.comp q hxy)).mul hyt)).sub
    ((((hu.pow 2).add (hv.pow 2)).add
      (((hasDerivAt_inv hΔ).comp_hasFDerivAt q
        ((hxa.mul hyb).sub (hxb.mul hya))).const_mul g)).const_mul (1 / 2 : ℝ))).sub
    ((hr.hasFDerivAt.comp q huv).mul hut)).add
    ((hp.hasFDerivAt.comp q huv).mul hvt)
  have hfd : fderiv ℝ (hydonLagrangian g P R p r) q = _ :=
    (hfd_raw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [hydonLagrangian_def])).fderiv
  have h0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [sw4PartialX_def, hfd] | rw [sw4PartialY_def, hfd] |
      rw [sw4PartialU_def, hfd] | rw [sw4PartialV_def, hfd] |
      rw [sw4PartialXa_def, hfd] | rw [sw4PartialXb_def, hfd] |
      rw [sw4PartialXt_def, hfd] | rw [sw4PartialYa_def, hfd] |
      rw [sw4PartialYb_def, hfd] | rw [sw4PartialYt_def, hfd] |
      rw [sw4PartialUa_def, hfd] | rw [sw4PartialUb_def, hfd] |
      rw [sw4PartialUt_def, hfd] | rw [sw4PartialVa_def, hfd] |
      rw [sw4PartialVb_def, hfd] | rw [sw4PartialVt_def, hfd]) <;>
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, mul_one, mul_neg, neg_mul,
      Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, h0, map_zero] <;>
    ring

/-- **Euler–Lagrange Identities for Hydon's Lagrangian** (`\label{eq:7.1}`–`\label{eq:7.2}`,
L430–436): when `P_x + R_y = f`, `p_u + r_v = f⁻¹`, and `Δ ≠ 0`, the four Euler–Lagrange
operators satisfy `E^u = ẋ - u_g + f⁻¹ v̇_g`, `E^v = ẏ - v_g - f⁻¹ u̇_g`,
`E^x = -(u̇_g + g h_x - f ẏ)`, and `E^y = -(v̇_g + g h_y + f ẋ)`. -/
theorem hydon_el_identities {g f : ℝ} {P R p r : ℝ × ℝ → ℝ} {x y ug vg : ℝ × ℝ × ℝ → ℝ}
    {pt : ℝ × ℝ × ℝ}
    (hP : ContDiffAt ℝ 1 P (x pt, y pt)) (hR : ContDiffAt ℝ 1 R (x pt, y pt))
    (hp : ContDiffAt ℝ 1 p (ug pt, vg pt)) (hr : ContDiffAt ℝ 1 r (ug pt, vg pt))
    (hcurlPR : fderiv ℝ P (x pt, y pt) (1, 0) + fderiv ℝ R (x pt, y pt) (0, 1) = f)
    (hcurlpr : fderiv ℝ p (ug pt, vg pt) (1, 0) + fderiv ℝ r (ug pt, vg pt) (0, 1) = f⁻¹)
    (hx : ContDiffAt ℝ 2 x pt) (hy : ContDiffAt ℝ 2 y pt)
    (hug : DifferentiableAt ℝ ug pt) (hvg : DifferentiableAt ℝ vg pt)
    (hΔ : jacDelta x y pt ≠ 0) :
    let L := hydonLagrangian g P R p r
    eulerLagrange3D4U L x y ug vg pt = pdT x pt - ug pt + f⁻¹ * pdT vg pt ∧
    eulerLagrange3D4V L x y ug vg pt = pdT y pt - vg pt - f⁻¹ * pdT ug pt ∧
    eulerLagrange3D4X L x y ug vg pt =
      -(pdT ug pt + g * invDerivX x y (swDepth x y) pt - f * pdT y pt) ∧
    eulerLagrange3D4Y L x y ug vg pt =
      -(pdT vg pt + g * invDerivY x y (swDepth x y) pt + f * pdT x pt) := by
  intro L
  have hx1 := hx.differentiableAt (by decide)
  have hy1 := hy.differentiableAt (by decide)
  have hΔ_cont : ContinuousAt (jacDelta x y) pt := by
    rw [show jacDelta x y = fun q ↦ dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
        dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q from funext (jacDelta_eq_dd x y)]
    exact (((diffAt_dirDeriv3D (1, 0, 0) hx).continuousAt.mul
      (diffAt_dirDeriv3D (0, 1, 0) hy).continuousAt).sub
      ((diffAt_dirDeriv3D (0, 1, 0) hx).continuousAt.mul
        (diffAt_dirDeriv3D (1, 0, 0) hy).continuousAt))
  have hΔ_ev : ∀ᶠ q in 𝓝 pt, jacDelta x y q ≠ 0 := hΔ_cont.eventually_ne hΔ
  have hparts_ev : ∀ᶠ q in 𝓝 pt,
      sw4PartialXa L (jet3D4 x y ug vg q) = (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB y q ∧
      sw4PartialXb L (jet3D4 x y ug vg q) = -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA y q ∧
      sw4PartialXt L (jet3D4 x y ug vg q) = ug q - R (x q, y q) ∧
      sw4PartialYa L (jet3D4 x y ug vg q) = -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q ∧
      sw4PartialYb L (jet3D4 x y ug vg q) = (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q ∧
      sw4PartialYt L (jet3D4 x y ug vg q) = vg q + P (x q, y q) ∧
      sw4PartialUa L (jet3D4 x y ug vg q) = 0 ∧ sw4PartialUb L (jet3D4 x y ug vg q) = 0 ∧
      sw4PartialUt L (jet3D4 x y ug vg q) = -r (ug q, vg q) ∧
      sw4PartialVa L (jet3D4 x y ug vg q) = 0 ∧ sw4PartialVb L (jet3D4 x y ug vg q) = 0 ∧
      sw4PartialVt L (jet3D4 x y ug vg q) = p (ug q, vg q) := by
    filter_upwards [ev_diffAt_pair hP hx1.continuousAt hy1.continuousAt,
      ev_diffAt_pair hR hx1.continuousAt hy1.continuousAt,
      ev_diffAt_pair hp hug.continuousAt hvg.continuousAt,
      ev_diffAt_pair hr hug.continuousAt hvg.continuousAt, hΔ_ev] with q hPq hRq hpq hrq hΔq
    have hsp := hydon_partials (g := g) (q := jet3D4 x y ug vg q)
      (by simpa only [jet3D4_def] using hPq) (by simpa only [jet3D4_def] using hRq)
      (by simpa only [jet3D4_def] using hpq) (by simpa only [jet3D4_def] using hrq)
      (by simpa only [jet3D4_def, jacDelta_def] using hΔq)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp.2.2.2.2.1]; simp only [jet3D4_def, ← jacDelta_def]
    · rw [hsp.2.2.2.2.2.1]; simp only [jet3D4_def, ← jacDelta_def]
    · rw [hsp.2.2.2.2.2.2.1]; simp only [jet3D4_def]
    · rw [hsp.2.2.2.2.2.2.2.1]; simp only [jet3D4_def, ← jacDelta_def]
    · rw [hsp.2.2.2.2.2.2.2.2.1]; simp only [jet3D4_def, ← jacDelta_def]
    · rw [hsp.2.2.2.2.2.2.2.2.2.1]; simp only [jet3D4_def]
    · exact hsp.2.2.2.2.2.2.2.2.2.2.1
    · exact hsp.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp only [jet3D4_def]
    · exact hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simp only [jet3D4_def]
  have hsp0 := hydon_partials (g := g) (q := jet3D4 x y ug vg pt)
    (by simpa only [jet3D4_def] using hP.differentiableAt one_ne_zero)
    (by simpa only [jet3D4_def] using hR.differentiableAt one_ne_zero)
    (by simpa only [jet3D4_def] using hp.differentiableAt one_ne_zero)
    (by simpa only [jet3D4_def] using hr.differentiableAt one_ne_zero)
    (by simpa only [jet3D4_def, jacDelta_def] using hΔ)
  have hXa : (fun q ↦ sw4PartialXa L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB y q := hparts_ev.mono fun _ h ↦ h.1
  have hXb : (fun q ↦ sw4PartialXb L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA y q :=
    hparts_ev.mono fun _ h ↦ h.2.1
  have hXt : (fun q ↦ sw4PartialXt L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ ug q - R (x q, y q) := hparts_ev.mono fun _ h ↦ h.2.2.1
  have hYa : (fun q ↦ sw4PartialYa L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.1
  have hYb : (fun q ↦ sw4PartialYb L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.1
  have hYt : (fun q ↦ sw4PartialYt L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ vg q + P (x q, y q) := hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.1
  have hUa : (fun q ↦ sw4PartialUa L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.1
  have hUb : (fun q ↦ sw4PartialUb L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.1
  have hUt : (fun q ↦ sw4PartialUt L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ -r (ug q, vg q) := hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.1
  have hVa : (fun q ↦ sw4PartialVa L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.1
  have hVb : (fun q ↦ sw4PartialVb L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2.1
  have hVt : (fun q ↦ sw4PartialVt L (jet3D4 x y ug vg q)) =ᶠ[𝓝 pt]
      fun q ↦ p (ug q, vg q) := hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2.2
  have hr_d : DifferentiableAt ℝ (fun q ↦ r (ug q, vg q)) pt :=
    (hr.differentiableAt one_ne_zero).comp pt (hug.prodMk hvg)
  obtain ⟨hhx, hhy⟩ := swDepth_invDeriv_eq x y pt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdt : pdT (fun q ↦ -r (ug q, vg q)) pt = -pdT (fun q ↦ r (ug q, vg q)) pt := by
      simpa only [← pdT_eq_dd] using dirDeriv3D_neg (v := (0, 0, 1)) hr_d
    simp only [eulerLagrange3D4U_def, pdA_def, pdB_def, pdT_def,
      hUa.fderiv_eq, hUb.fderiv_eq, hUt.fderiv_eq, fderiv_const_apply, zero_apply]
    dsimp only [L]; rw [hsp0.2.2.1]; simp only [jet3D4_def, ← pdT_def]
    rw [hdt, pdT_comp_pair (hr.differentiableAt one_ne_zero) hug hvg]
    linear_combination hcurlpr * pdT vg pt
  · have hdt : pdT (fun q ↦ p (ug q, vg q)) pt =
        fderiv ℝ p (ug pt, vg pt) (1, 0) * pdT ug pt +
          fderiv ℝ p (ug pt, vg pt) (0, 1) * pdT vg pt :=
      pdT_comp_pair (hp.differentiableAt one_ne_zero) hug hvg
    simp only [eulerLagrange3D4V_def, pdA_def, pdB_def, pdT_def,
      hVa.fderiv_eq, hVb.fderiv_eq, hVt.fderiv_eq, fderiv_const_apply, zero_apply]
    dsimp only [L]; rw [hsp0.2.2.2.1]; simp only [jet3D4_def, ← pdT_def]
    rw [hdt]
    linear_combination -hcurlpr * pdT ug pt
  · have hdt : pdT (fun q ↦ ug q - R (x q, y q)) pt =
        pdT ug pt - pdT (fun q ↦ R (x q, y q)) pt := by
      simpa only [← pdT_eq_dd, Function.comp_def] using dirDeriv3D_sub (v := (0, 0, 1))
        hug ((hR.differentiableAt one_ne_zero).comp pt (hx1.prodMk hy1))
    simp only [eulerLagrange3D4X_def, pdA_def, pdB_def, pdT_def,
      hXa.fderiv_eq, hXb.fderiv_eq, hXt.fderiv_eq]
    dsimp only [L]; rw [hsp0.1]; simp only [jet3D4_def, ← pdA_def, ← pdB_def, ← pdT_def]
    have hdp := depth_pressure_pair (g := g) hx hy hy hΔ
    rw [← hhx] at hdp
    rw [hdt, pdT_comp_pair (hR.differentiableAt one_ne_zero) hx1 hy1]
    linear_combination -hdp + pdT y pt * hcurlPR
  · have hdt : pdT (fun q ↦ vg q + P (x q, y q)) pt =
        pdT vg pt + pdT (fun q ↦ P (x q, y q)) pt := by
      simpa only [← pdT_eq_dd, Function.comp_def] using dirDeriv3D_add (v := (0, 0, 1))
        hvg ((hP.differentiableAt one_ne_zero).comp pt (hx1.prodMk hy1))
    simp only [eulerLagrange3D4Y_def, pdA_def, pdB_def, pdT_def,
      hYa.fderiv_eq, hYb.fderiv_eq, hYt.fderiv_eq]
    dsimp only [L]; rw [hsp0.2.1]; simp only [jet3D4_def, ← pdA_def, ← pdB_def, ← pdT_def]
    have hdp := depth_pressure_pair (g := g) hx hy hx hΔ
    have hnegA : pdA (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) pt =
        -pdA (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) pt := by
      have hneg : (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) =
          -(fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) :=
        funext fun _ ↦ by simp only [Pi.neg_apply]; ring
      rw [pdA_def, pdA_def, hneg, fderiv_neg, neg_apply]
    have hnegB : pdB (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) pt =
        -pdB (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) pt := by
      have hneg : (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) =
          -(fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) :=
        funext fun _ ↦ by simp only [Pi.neg_apply]; ring
      rw [pdB_def, pdB_def, hneg, fderiv_neg, neg_apply, neg_neg]
    rw [hdt, pdT_comp_pair (hP.differentiableAt one_ne_zero) hx1 hy1, hhy]
    linear_combination hdp - hnegA - hnegB - pdT x pt * hcurlPR

/-- **Equivalence between Hydon's Euler–Lagrange Equations and the Potential Form**
(`\label{eq:7.1}`–`\label{eq:7.2}`, L418–436): when `f ≠ 0`, `P_x + R_y = f`,
`p_u + r_v = f⁻¹`, and `Δ ≠ 0`, all four Euler–Lagrange operators of Hydon's Lagrangian vanish if
and only if `(x, y, ug, vg)` solves the potential-form semi-geostrophic system. -/
theorem hydon_el_iff_potentialForm {g f : ℝ} {P R p r : ℝ × ℝ → ℝ}
    {x y ug vg : ℝ × ℝ × ℝ → ℝ} {pt : ℝ × ℝ × ℝ} (hf : f ≠ 0)
    (hP : ContDiffAt ℝ 1 P (x pt, y pt)) (hR : ContDiffAt ℝ 1 R (x pt, y pt))
    (hp : ContDiffAt ℝ 1 p (ug pt, vg pt)) (hr : ContDiffAt ℝ 1 r (ug pt, vg pt))
    (hcurlPR : fderiv ℝ P (x pt, y pt) (1, 0) + fderiv ℝ R (x pt, y pt) (0, 1) = f)
    (hcurlpr : fderiv ℝ p (ug pt, vg pt) (1, 0) + fderiv ℝ r (ug pt, vg pt) (0, 1) = f⁻¹)
    (hx : ContDiffAt ℝ 2 x pt) (hy : ContDiffAt ℝ 2 y pt)
    (hug : DifferentiableAt ℝ ug pt) (hvg : DifferentiableAt ℝ vg pt)
    (hΔ : jacDelta x y pt ≠ 0) :
    let L := hydonLagrangian g P R p r
    (eulerLagrange3D4X L x y ug vg pt = 0 ∧ eulerLagrange3D4Y L x y ug vg pt = 0 ∧
     eulerLagrange3D4U L x y ug vg pt = 0 ∧ eulerLagrange3D4V L x y ug vg pt = 0) ↔
      sgPotentialFormSystem g f x y ug vg pt := by
  intro L
  obtain ⟨hEu, hEv, hEx, hEy⟩ :=
    hydon_el_identities (g := g) hP hR hp hr hcurlPR hcurlpr hx hy hug hvg hΔ
  obtain ⟨hhx, hhy⟩ := swDepth_invDeriv_eq x y pt
  dsimp only [L]
  rw [hEx, hEy, hEu, hEv, sgPotentialFormSystem_def, ← hhx, ← hhy]
  constructor
  · rintro ⟨hx0, hy0, hu0, hv0⟩
    have hx' : pdT ug pt + g * invDerivX x y (swDepth x y) pt - f * pdT y pt = 0 := by linarith
    have hy' : pdT vg pt + g * invDerivY x y (swDepth x y) pt + f * pdT x pt = 0 := by linarith
    have hu_scaled : f * (pdT x pt - ug pt + f⁻¹ * pdT vg pt) = 0 := by rw [hu0, mul_zero]
    have hv_scaled : f * (pdT y pt - vg pt - f⁻¹ * pdT ug pt) = 0 := by rw [hv0, mul_zero]
    have hu_eq : ug pt = -(g / f) * invDerivY x y (swDepth x y) pt := by
      have hm : f * pdT x pt - f * ug pt + pdT vg pt = 0 := by
        calc f * pdT x pt - f * ug pt + pdT vg pt
            = f * (pdT x pt - ug pt + f⁻¹ * pdT vg pt) := by
              rw [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
          _ = 0 := hu_scaled
      have hfg : f * ug pt = -g * invDerivY x y (swDepth x y) pt := by linarith
      field_simp [hf]; linarith
    have hv_eq : vg pt = (g / f) * invDerivX x y (swDepth x y) pt := by
      have hm : f * pdT y pt - f * vg pt - pdT ug pt = 0 := by
        calc f * pdT y pt - f * vg pt - pdT ug pt
            = f * (pdT y pt - vg pt - f⁻¹ * pdT ug pt) := by
              rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
          _ = 0 := hv_scaled
      have hfg : f * vg pt = g * invDerivX x y (swDepth x y) pt := by linarith
      field_simp [hf]; linarith
    exact ⟨hu_eq, hv_eq, hx', hy'⟩
  · rintro ⟨hu_eq, hv_eq, hx', hy'⟩
    refine ⟨by rw [hx', neg_zero], by rw [hy', neg_zero], ?_, ?_⟩
    · apply mul_left_cancel₀ hf
      calc f * (pdT x pt - ug pt + f⁻¹ * pdT vg pt)
          = f * pdT x pt - f * ug pt + pdT vg pt := by
            rw [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
        _ = pdT vg pt + g * invDerivY x y (swDepth x y) pt + f * pdT x pt := by
            have hfu : f * ug pt = -(g * invDerivY x y (swDepth x y) pt) := by
              rw [hu_eq]; field_simp [hf]
            linarith
        _ = f * 0 := by rw [hy', mul_zero]
    · apply mul_left_cancel₀ hf
      calc f * (pdT y pt - vg pt - f⁻¹ * pdT ug pt)
          = f * pdT y pt - f * vg pt - pdT ug pt := by
            rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
        _ = -(pdT ug pt + g * invDerivX x y (swDepth x y) pt - f * pdT y pt) := by
            have hfv : f * vg pt = g * invDerivX x y (swDepth x y) pt := by
              rw [hv_eq]; field_simp [hf]
            linarith
        _ = f * 0 := by rw [hx', neg_zero, mul_zero]

end HydonLagrangian

end Papers.arxiv_2304_10913
