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

public import Papers.arxiv_2304_10913.SmoothPotentialVorticity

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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Incompressibility and Rotating Shallow Water Equations (Example 1)

Formalization of Subsection 2.2 (first half: Incompressibility and Example 1) of Elizabeth L.
Mansfield, *On discrete analogues of potential vorticity
for variational shallow water systems* (`arXiv:2304.10913v2`, `PotVortPrePr-FEMv2.tex` lines
297–376):

1. **Incompressibility and Continuity (`\label{eq:1.1}`–`\label{eq:1.3}`,
   lines 300–343)**:
   Fluid depth $h(a,b,t) = \Delta^{-1} = (x_a y_b - x_b y_a)^{-1}$, reference-time normalization
   $h(a,b,0)/h(a,b,t) = \Delta(a,b,t)$ when $x(a,b,0) = a, y(a,b,0) = b$, invariant spatial
   gradient formulas $h_x = h(y_b h_a - y_a h_b)$ and $h_y = h(x_a h_b - x_b h_a)$, and the
   Lagrangian continuity equation $h_t + h(\partial_x^{\mathrm{inv}} x_t +
   \partial_y^{\mathrm{inv}} y_t) = 0$.
2. **Example 1: Rotating Shallow Water Equations (`\label{eq:1.4}`, lines 325–376)**:
   Momentum balance equations, potential-form first-order system, Salmon's Lagrangian
   $\mathcal{L} = (u - R)\dot{x} + (v + P)\dot{y} - \tfrac{1}{2}(u^2 + v^2 + gh)$ with
   $P_x + R_y = f$, Euler–Lagrange equivalence, potential vorticity
   $\Omega = h^{-1}(\partial_x^{\mathrm{inv}}\dot{y} - \partial_y^{\mathrm{inv}}\dot{x} + f)$,
   and particle conservation $\dot{\Omega} = 0$ via `potvortsmoothoneTWO`.
3. **Joint Non-Vacuity Witness**:
   Verification on an exact non-constant-depth parabolic shear flow solution of
   `\label{eq:1.4}`, and `\label{eq:1.6}`.

## Main declarations

* `Papers.arxiv_2304_10913.swDepth`, `Papers.arxiv_2304_10913.swDepth_initial_of_identity`,
  `Papers.arxiv_2304_10913.swDepth_invDeriv_eq`, `Papers.arxiv_2304_10913.swDepth_continuity`.
* `Papers.arxiv_2304_10913.swMomentumEqX`, `Papers.arxiv_2304_10913.swMomentumEqY`,
  `Papers.arxiv_2304_10913.swPotentialFormSystem`,
  `Papers.arxiv_2304_10913.swPotentialForm_iff_momentum`,
  `Papers.arxiv_2304_10913.swPotentialVorticity`,
  `Papers.arxiv_2304_10913.Jet3D4Space`, `Papers.arxiv_2304_10913.jet3D4`,
  `Papers.arxiv_2304_10913.eulerLagrange3D4X`, `Papers.arxiv_2304_10913.eulerLagrange3D4Y`,
  `Papers.arxiv_2304_10913.eulerLagrange3D4U`, `Papers.arxiv_2304_10913.eulerLagrange3D4V`,
  `Papers.arxiv_2304_10913.salmonLagrangian`,
  `Papers.arxiv_2304_10913.salmon_el_identities`,
  `Papers.arxiv_2304_10913.salmon_el_iff_potentialForm`,
  `Papers.arxiv_2304_10913.salmon_pv_density_eq_neg_swPV`,
  `Papers.arxiv_2304_10913.swPotentialVorticity_conserved`,
  `Papers.arxiv_2304_10913.sw_parabolic_shear_witness`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 300–323 (`\label{eq:1.1}`–`\label{eq:1.3}`): `swDepth`, `swDepth_initial_of_identity`,
    `swDepth_continuity`.
  * Lines 325–376 (`\label{eq:1.4}`–`\label{eq:1.6}`):
    `swDepth_invDeriv_eq`, `swMomentumEqX`, `swMomentumEqY`, `swPotentialFormSystem`,
    `swPotentialForm_iff_momentum`, `swPotentialVorticity`, `salmonLagrangian`,
    `salmon_el_identities`, `salmon_el_iff_potentialForm`, `salmon_pv_density_eq_neg_swPV`,
    `swPotentialVorticity_conserved`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter Real Topology

/-! ### 1. Incompressibility, Depth, and Continuity (`\label{eq:1.1}`–`\label{eq:1.5}`, L300–343) -/

section Incompressibility

/-- Fluid depth `h(a, b, t) = 1 / (x_a y_b - x_b y_a)` from the incompressibility hypothesis
(`\label{eq:1.3}`, L317). -/
noncomputable def swDepth (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (jacDelta x y p)⁻¹

lemma swDepth_def (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    swDepth x y p = (jacDelta x y p)⁻¹ := by rfl

private lemma pdA_eq_dirDeriv (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdA f p = dirDeriv3D f (1, 0, 0) p := by rw [pdA_def, dirDeriv3D_def]
private lemma pdB_eq_dirDeriv (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdB f p = dirDeriv3D f (0, 1, 0) p := by rw [pdB_def, dirDeriv3D_def]
private lemma pdT_eq_dirDeriv (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    pdT f p = dirDeriv3D f (0, 0, 1) p := by rw [pdT_def, dirDeriv3D_def]
private lemma pdA_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdA f = dirDeriv3D f (1, 0, 0) :=
  funext (pdA_eq_dirDeriv f)
private lemma pdB_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdB f = dirDeriv3D f (0, 1, 0) :=
  funext (pdB_eq_dirDeriv f)
private lemma pdT_fun_eq (f : ℝ × ℝ × ℝ → ℝ) : pdT f = dirDeriv3D f (0, 0, 1) :=
  funext (pdT_eq_dirDeriv f)

private lemma jacDelta_eq_dirDeriv (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    jacDelta x y p = dirDeriv3D x (1, 0, 0) p * dirDeriv3D y (0, 1, 0) p -
      dirDeriv3D x (0, 1, 0) p * dirDeriv3D y (1, 0, 0) p := by
  rw [jacDelta_def, pdA_eq_dirDeriv, pdB_eq_dirDeriv, pdA_eq_dirDeriv, pdB_eq_dirDeriv]

private lemma contDiffAt_jacDelta {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p) :
    ContDiffAt ℝ n (jacDelta x y) p := by
  rw [show jacDelta x y = fun q ↦ dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
      dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q from
    funext (jacDelta_eq_dirDeriv x y)]
  exact ((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
    ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))

private lemma diffAt_jacDelta {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) :
    DifferentiableAt ℝ (jacDelta x y) p :=
  (contDiffAt_jacDelta (n := 1) hx hy).differentiableAt one_ne_zero

private lemma contDiffAt_swDepth {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hΔ : jacDelta x y p ≠ 0) :
    ContDiffAt ℝ n (swDepth x y) p := by
  rw [show swDepth x y = (fun z : ℝ ↦ z⁻¹) ∘ jacDelta x y from funext (swDepth_def x y)]
  exact (contDiffAt_id.inv hΔ).comp p (contDiffAt_jacDelta hx hy)

private lemma contDiffAt_invDerivX {n : ℕ} {x y F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hF : ContDiffAt ℝ (n + 1 : ℕ) F p) (hΔ : jacDelta x y p ≠ 0) :
    ContDiffAt ℝ n (invDerivX x y F) p := by
  rw [show invDerivX x y F = fun q ↦ (dirDeriv3D y (0, 1, 0) q * dirDeriv3D F (1, 0, 0) q -
      dirDeriv3D y (1, 0, 0) q * dirDeriv3D F (0, 1, 0) q) / jacDelta x y q from
    funext fun q ↦ by simp only [invDerivX_def, pdA_eq_dirDeriv, pdB_eq_dirDeriv]]
  exact (((contDiffAt_dirDeriv3D (0, 1, 0) hy).mul (contDiffAt_dirDeriv3D (1, 0, 0) hF)).sub
    ((contDiffAt_dirDeriv3D (1, 0, 0) hy).mul (contDiffAt_dirDeriv3D (0, 1, 0) hF))).div
    (contDiffAt_jacDelta hx hy) hΔ

private lemma contDiffAt_invDerivY {n : ℕ} {x y F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hF : ContDiffAt ℝ (n + 1 : ℕ) F p) (hΔ : jacDelta x y p ≠ 0) :
    ContDiffAt ℝ n (invDerivY x y F) p := by
  rw [show invDerivY x y F = fun q ↦ (-dirDeriv3D x (0, 1, 0) q * dirDeriv3D F (1, 0, 0) q +
      dirDeriv3D x (1, 0, 0) q * dirDeriv3D F (0, 1, 0) q) / jacDelta x y q from
    funext fun q ↦ by simp only [invDerivY_def, pdA_eq_dirDeriv, pdB_eq_dirDeriv]]
  exact (((contDiffAt_dirDeriv3D (0, 1, 0) hx).neg.mul (contDiffAt_dirDeriv3D (1, 0, 0) hF)).add
    ((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hF))).div
    (contDiffAt_jacDelta hx hy) hΔ

private lemma dirDeriv3D_jacDelta {x y : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) :
    dirDeriv3D (jacDelta x y) v p =
      dirDeriv3D (pdA x) v p * pdB y p + pdA x p * dirDeriv3D (pdB y) v p -
        (dirDeriv3D (pdB x) v p * pdA y p + pdB x p * dirDeriv3D (pdA y) v p) := by
  rw [show jacDelta x y = dirDeriv3D x (1, 0, 0) * dirDeriv3D y (0, 1, 0) -
      dirDeriv3D x (0, 1, 0) * dirDeriv3D y (1, 0, 0) from funext (jacDelta_eq_dirDeriv x y)]
  refine (dirDeriv3D_eq_of_hasFDerivAt
    (((diffAt_dirDeriv3D (1, 0, 0) hx).hasFDerivAt.mul
        (diffAt_dirDeriv3D (0, 1, 0) hy).hasFDerivAt).sub
      ((diffAt_dirDeriv3D (0, 1, 0) hx).hasFDerivAt.mul
        (diffAt_dirDeriv3D (1, 0, 0) hy).hasFDerivAt))).trans ?_
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def,
    pdA_fun_eq, pdB_fun_eq, pdA_def, pdB_def]; ring

private lemma dirDeriv3D_swDepth {x y : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hΔ : jacDelta x y p ≠ 0) :
    dirDeriv3D (swDepth x y) v p = -(jacDelta x y p ^ 2)⁻¹ * dirDeriv3D (jacDelta x y) v p := by
  have hinv := (hasDerivAt_inv hΔ).comp_hasFDerivAt p (diffAt_jacDelta hx hy).hasFDerivAt
  rw [show swDepth x y = (fun z : ℝ ↦ z⁻¹) ∘ jacDelta x y from funext (swDepth_def x y)]
  exact (dirDeriv3D_eq_of_hasFDerivAt hinv).trans (by simp [dirDeriv3D_def])

private lemma dirDeriv3D_comp_pair {F : ℝ × ℝ → ℝ} {u v : ℝ × ℝ × ℝ → ℝ} {w p : ℝ × ℝ × ℝ}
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

private lemma ev_diffAt_pair {F : ℝ × ℝ → ℝ} {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F (u p, v p)) (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F (u q, v q) :=
  Filter.Eventually.mono ((hu.prodMk hv).tendsto (hF.eventually (by decide)))
    fun _ (h : ContDiffAt ℝ 1 F _) ↦ h.differentiableAt one_ne_zero

/-- **Reference-Time Normalization and Incompressibility Relation** (`\label{eq:1.2}`, L308–315):
when particles are labelled by their initial positions `x(a,b,0) = a` and `y(a,b,0) = b`,
we have `Δ(a,b,0) = 1`, `h(a,b,0) = 1`, and `h(a,b,0) / h(a,b,t) = Δ(a,b,t)`. -/
theorem swDepth_initial_of_identity {x y : ℝ × ℝ × ℝ → ℝ} {a b t : ℝ}
    (hx : DifferentiableAt ℝ x (a, b, 0)) (hy : DifferentiableAt ℝ y (a, b, 0))
    (hx0 : ∀ a' b', x (a', b', 0) = a') (hy0 : ∀ a' b', y (a', b', 0) = b') :
    jacDelta x y (a, b, 0) = 1 ∧
    swDepth x y (a, b, 0) = 1 ∧
    swDepth x y (a, b, 0) / swDepth x y (a, b, t) = jacDelta x y (a, b, t) := by
  have hlineA : HasDerivAt (fun s : ℝ ↦ (s, b, (0 : ℝ))) (1, 0, 0) a :=
    (hasDerivAt_id a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a 0))
  have hlineB : HasDerivAt (fun s : ℝ ↦ (a, s, (0 : ℝ))) (0, 1, 0) b :=
    (hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b 0))
  have hxa : pdA x (a, b, 0) = 1 := by
    simpa only [pdA_def] using (hx.hasFDerivAt.comp_hasDerivAt a hlineA).unique
      ((hasDerivAt_id a).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hx0 s b))
  have hxb : pdB x (a, b, 0) = 0 := by
    simpa only [pdB_def] using (hx.hasFDerivAt.comp_hasDerivAt b hlineB).unique
      ((hasDerivAt_const b a).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hx0 a s))
  have hya : pdA y (a, b, 0) = 0 := by
    simpa only [pdA_def] using (hy.hasFDerivAt.comp_hasDerivAt a hlineA).unique
      ((hasDerivAt_const a b).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hy0 s b))
  have hyb : pdB y (a, b, 0) = 1 := by
    simpa only [pdB_def] using (hy.hasFDerivAt.comp_hasDerivAt b hlineB).unique
      ((hasDerivAt_id b).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hy0 a s))
  have hΔ0 : jacDelta x y (a, b, 0) = 1 := by simp only [jacDelta_def, hxa, hxb, hya, hyb]; ring
  have hh0 : swDepth x y (a, b, 0) = 1 := by simp only [swDepth_def, hΔ0, inv_one]
  refine ⟨hΔ0, hh0, ?_⟩
  rw [hh0, swDepth_def, one_div, inv_inv]

/-- **Invariant Spatial Derivatives of Fluid Depth** (`\label{eq:1.5}`, L339–343):
since `h = Δ⁻¹`, `h_x = h (y_b h_a - y_a h_b)` and `h_y = h (x_a h_b - x_b h_a)`. -/
theorem swDepth_invDeriv_eq (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    invDerivX x y (swDepth x y) p =
      swDepth x y p * (pdB y p * pdA (swDepth x y) p - pdA y p * pdB (swDepth x y) p) ∧
    invDerivY x y (swDepth x y) p =
      swDepth x y p * (pdA x p * pdB (swDepth x y) p - pdB x p * pdA (swDepth x y) p) :=
  ⟨by simp only [invDerivX_def, swDepth_def, div_eq_inv_mul],
    by simp only [invDerivY_def, swDepth_def, div_eq_inv_mul]; ring⟩

/-- **Lagrangian Continuity Equation** (L313): differentiating `h = Δ⁻¹` along particle paths
yields `h_t + h (∂_x^{inv} x_t + ∂_y^{inv} y_t) = 0`. -/
theorem swDepth_continuity {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hΔ : jacDelta x y p ≠ 0) :
    pdT (swDepth x y) p +
      swDepth x y p * (invDerivX x y (pdT x) p + invDerivY x y (pdT y) p) = 0 := by
  have hht : pdT (swDepth x y) p = -(jacDelta x y p ^ 2)⁻¹ * pdT (jacDelta x y) p := by
    simpa only [pdT_eq_dirDeriv] using dirDeriv3D_swDepth (v := (0, 0, 1)) hx hy hΔ
  have hΔt : pdT (jacDelta x y) p =
      pdA (pdT x) p * pdB y p + pdA x p * pdB (pdT y) p -
        (pdB (pdT x) p * pdA y p + pdB x p * pdA (pdT y) p) := by
    have hd := dirDeriv3D_jacDelta (v := (0, 0, 1)) hx hy
    simp only [← pdT_eq_dirDeriv] at hd
    rw [hd, ← pdA_comm_pdT hx, ← pdB_comm_pdT hy, ← pdB_comm_pdT hx, ← pdA_comm_pdT hy]
  rw [hht, hΔt, swDepth_def, invDerivX_def, invDerivY_def]
  field_simp [hΔ]; ring

end Incompressibility

/-! ### 2. Example 1: Rotating Shallow Water Equations (`\label{eq:1.4}`–`\label{eq:6.1}`) -/

section RotatingShallowWater

/-- Horizontal `x`-momentum balance for rotating shallow water (`\label{eq:1.4}`, L331):
`x_{tt} + g h_x - f y_t`. -/
noncomputable def swMomentumEqX (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  pdT (pdT x) p + g * invDerivX x y (swDepth x y) p - f * pdT y p

/-- Horizontal `y`-momentum balance for rotating shallow water (`\label{eq:1.4}`, L332):
`y_{tt} + g h_y + f x_t`. -/
noncomputable def swMomentumEqY (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  pdT (pdT y) p + g * invDerivY x y (swDepth x y) p + f * pdT x p

lemma swMomentumEqX_def (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    swMomentumEqX g f x y p =
      pdT (pdT x) p + g * invDerivX x y (swDepth x y) p - f * pdT y p := by rfl
lemma swMomentumEqY_def (g f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    swMomentumEqY g f x y p =
      pdT (pdT y) p + g * invDerivY x y (swDepth x y) p + f * pdT x p := by rfl

/-- First-order potential form of the rotating shallow water equations
(`\label{eq:3.11}`, L356–361). -/
def swPotentialFormSystem (g f : ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  pdT x p = u p ∧ pdT y p = v p ∧
  pdT u p + g * (swDepth x y p * (pdB y p * pdA (swDepth x y) p -
    pdA y p * pdB (swDepth x y) p)) - f * v p = 0 ∧
  pdT v p + g * (swDepth x y p * (pdA x p * pdB (swDepth x y) p -
    pdB x p * pdA (swDepth x y) p)) + f * u p = 0

lemma swPotentialFormSystem_def (g f : ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    swPotentialFormSystem g f x y u v p ↔
      pdT x p = u p ∧ pdT y p = v p ∧
      pdT u p + g * (swDepth x y p * (pdB y p * pdA (swDepth x y) p -
        pdA y p * pdB (swDepth x y) p)) - f * v p = 0 ∧
      pdT v p + g * (swDepth x y p * (pdA x p * pdB (swDepth x y) p -
        pdB x p * pdA (swDepth x y) p)) + f * u p = 0 := Iff.rfl

/-- Equivalence between the potential form and the momentum equations when `u = x_t` and `v =
y_t`. -/
theorem swPotentialForm_iff_momentum {g f : ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hu : u = pdT x) (hv : v = pdT y) :
    swPotentialFormSystem g f x y u v p ↔
      swMomentumEqX g f x y p = 0 ∧ swMomentumEqY g f x y p = 0 := by
  obtain ⟨hhx, hhy⟩ := swDepth_invDeriv_eq x y p
  simp only [swPotentialFormSystem_def, swMomentumEqX_def, swMomentumEqY_def,
    hu, hv, ← hhx, ← hhy, true_and]

/-- Shallow water potential vorticity `Ω = (1 / h) (∂_x^{inv} y_t - ∂_y^{inv} x_t + f)`
(`\label{eq:1.6}`, L347–349). -/
noncomputable def swPotentialVorticity (f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 / swDepth x y p) * (invDerivX x y (pdT y) p - invDerivY x y (pdT x) p + f)

lemma swPotentialVorticity_def (f : ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    swPotentialVorticity f x y p =
      (1 / swDepth x y p) * (invDerivX x y (pdT y) p - invDerivY x y (pdT x) p + f) := by rfl

/-- First-order jet space on `(a, b, t)` for four dependent fields `(x, y, u, v)`:
`((a, b, t), (x, y, u, v), (x_a, x_b, x_t), (y_a, y_b, y_t), (u_a, u_b, u_t), (v_a, v_b, v_t))`. -/
abbrev Jet3D4Space :=
  (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

/-- First-order jet evaluation `j¹(x, y, u, v)(a, b, t)`. -/
noncomputable def jet3D4 (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Jet3D4Space :=
  (p, (x p, y p, u p, v p), (pdA x p, pdB x p, pdT x p), (pdA y p, pdB y p, pdT y p),
    (pdA u p, pdB u p, pdT u p), (pdA v p, pdB v p, pdT v p))

lemma jet3D4_def (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    jet3D4 x y u v p = (p, (x p, y p, u p, v p), (pdA x p, pdB x p, pdT x p),
      (pdA y p, pdB y p, pdT y p), (pdA u p, pdB u p, pdT u p),
      (pdA v p, pdB v p, pdT v p)) := by rfl

/-- Partial derivative `∂L/∂x` on `Jet3D4Space`. -/
noncomputable def sw4PartialX (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (1, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂y` on `Jet3D4Space`. -/
noncomputable def sw4PartialY (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂u` on `Jet3D4Space`. -/
noncomputable def sw4PartialU (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂v` on `Jet3D4Space`. -/
noncomputable def sw4PartialV (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂x_a` on `Jet3D4Space`. -/
noncomputable def sw4PartialXa (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂x_b` on `Jet3D4Space`. -/
noncomputable def sw4PartialXb (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂x_t` on `Jet3D4Space`. -/
noncomputable def sw4PartialXt (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂y_a` on `Jet3D4Space`. -/
noncomputable def sw4PartialYa (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂y_b` on `Jet3D4Space`. -/
noncomputable def sw4PartialYb (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂y_t` on `Jet3D4Space`. -/
noncomputable def sw4PartialYt (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂u_a` on `Jet3D4Space`. -/
noncomputable def sw4PartialUa (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂u_b` on `Jet3D4Space`. -/
noncomputable def sw4PartialUb (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 1, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂u_t` on `Jet3D4Space`. -/
noncomputable def sw4PartialUt (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 0))
/-- Partial derivative `∂L/∂v_a` on `Jet3D4Space`. -/
noncomputable def sw4PartialVa (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0))
/-- Partial derivative `∂L/∂v_b` on `Jet3D4Space`. -/
noncomputable def sw4PartialVb (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 1, 0))
/-- Partial derivative `∂L/∂v_t` on `Jet3D4Space`. -/
noncomputable def sw4PartialVt (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1))

lemma sw4PartialX_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialX L q =
    fderiv ℝ L q ((0, 0, 0), (1, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialY_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialY L q =
    fderiv ℝ L q ((0, 0, 0), (0, 1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialU_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialU L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialV_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialV L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialXa_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialXa L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialXb_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialXb L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialXt_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialXt L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialYa_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialYa L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialYb_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialYb L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialYt_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialYt L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialUa_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialUa L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0), (0, 0, 0)) := by rfl
lemma sw4PartialUb_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialUb L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 1, 0), (0, 0, 0)) := by rfl
lemma sw4PartialUt_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialUt L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 0)) := by rfl
lemma sw4PartialVa_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialVa L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0)) := by rfl
lemma sw4PartialVb_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialVb L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 1, 0)) := by rfl
lemma sw4PartialVt_def (L : Jet3D4Space → ℝ) (q : Jet3D4Space) : sw4PartialVt L q =
    fderiv ℝ L q ((0, 0, 0), (0, 0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1)) := by rfl

/-- Four-variable Euler–Lagrange operator `E^x(L)` on `Jet3D4Space`. -/
noncomputable def eulerLagrange3D4X (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  sw4PartialX L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialXa L (jet3D4 x y u v q)) p -
    pdB (fun q ↦ sw4PartialXb L (jet3D4 x y u v q)) p -
    pdT (fun q ↦ sw4PartialXt L (jet3D4 x y u v q)) p
/-- Four-variable Euler–Lagrange operator `E^y(L)` on `Jet3D4Space`. -/
noncomputable def eulerLagrange3D4Y (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  sw4PartialY L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialYa L (jet3D4 x y u v q)) p -
    pdB (fun q ↦ sw4PartialYb L (jet3D4 x y u v q)) p -
    pdT (fun q ↦ sw4PartialYt L (jet3D4 x y u v q)) p
/-- Four-variable Euler–Lagrange operator `E^u(L)` on `Jet3D4Space`. -/
noncomputable def eulerLagrange3D4U (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  sw4PartialU L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialUa L (jet3D4 x y u v q)) p -
    pdB (fun q ↦ sw4PartialUb L (jet3D4 x y u v q)) p -
    pdT (fun q ↦ sw4PartialUt L (jet3D4 x y u v q)) p
/-- Four-variable Euler–Lagrange operator `E^v(L)` on `Jet3D4Space`. -/
noncomputable def eulerLagrange3D4V (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  sw4PartialV L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialVa L (jet3D4 x y u v q)) p -
    pdB (fun q ↦ sw4PartialVb L (jet3D4 x y u v q)) p -
    pdT (fun q ↦ sw4PartialVt L (jet3D4 x y u v q)) p

lemma eulerLagrange3D4X_def (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    eulerLagrange3D4X L x y u v p =
      sw4PartialX L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialXa L (jet3D4 x y u v q)) p -
      pdB (fun q ↦ sw4PartialXb L (jet3D4 x y u v q)) p -
      pdT (fun q ↦ sw4PartialXt L (jet3D4 x y u v q)) p := by rfl
lemma eulerLagrange3D4Y_def (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    eulerLagrange3D4Y L x y u v p =
      sw4PartialY L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialYa L (jet3D4 x y u v q)) p -
      pdB (fun q ↦ sw4PartialYb L (jet3D4 x y u v q)) p -
      pdT (fun q ↦ sw4PartialYt L (jet3D4 x y u v q)) p := by rfl
lemma eulerLagrange3D4U_def (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    eulerLagrange3D4U L x y u v p =
      sw4PartialU L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialUa L (jet3D4 x y u v q)) p -
      pdB (fun q ↦ sw4PartialUb L (jet3D4 x y u v q)) p -
      pdT (fun q ↦ sw4PartialUt L (jet3D4 x y u v q)) p := by rfl
lemma eulerLagrange3D4V_def (L : Jet3D4Space → ℝ) (x y u v : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    eulerLagrange3D4V L x y u v p =
      sw4PartialV L (jet3D4 x y u v p) - pdA (fun q ↦ sw4PartialVa L (jet3D4 x y u v q)) p -
      pdB (fun q ↦ sw4PartialVb L (jet3D4 x y u v q)) p -
      pdT (fun q ↦ sw4PartialVt L (jet3D4 x y u v q)) p := by rfl

/-- Salmon's first-order Lagrangian for the potential form of the rotating shallow water
equations (`\label{eq:6.1}`, L367):
`L = (u - R(x,y)) x_t + (v + P(x,y)) y_t - (1/2) (u^2 + v^2 + g / Δ)`. -/
noncomputable def salmonLagrangian (g : ℝ) (P R : ℝ × ℝ → ℝ) (q : Jet3D4Space) : ℝ :=
  (q.2.1.2.2.1 - R (q.2.1.1, q.2.1.2.1)) * q.2.2.1.2.2 +
    (q.2.1.2.2.2 + P (q.2.1.1, q.2.1.2.1)) * q.2.2.2.1.2.2 -
    (1 / 2 : ℝ) * (q.2.1.2.2.1 ^ 2 + q.2.1.2.2.2 ^ 2 +
      g * (q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1)⁻¹)

lemma salmonLagrangian_def (g : ℝ) (P R : ℝ × ℝ → ℝ) (q : Jet3D4Space) :
    salmonLagrangian g P R q =
      (q.2.1.2.2.1 - R (q.2.1.1, q.2.1.2.1)) * q.2.2.1.2.2 +
      (q.2.1.2.2.2 + P (q.2.1.1, q.2.1.2.1)) * q.2.2.2.1.2.2 -
      (1 / 2 : ℝ) * (q.2.1.2.2.1 ^ 2 + q.2.1.2.2.2 ^ 2 +
        g * (q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1)⁻¹) := by rfl

private noncomputable def j4Snd1 :
    Jet3D4Space →L[ℝ] (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _
private noncomputable def j4F : Jet3D4Space →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ) _).comp j4Snd1
private noncomputable def j4D :
    Jet3D4Space →L[ℝ] (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ × ℝ) _).comp j4Snd1
private noncomputable def j4Dx : Jet3D4Space →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) _).comp j4D
private noncomputable def j4Dy : Jet3D4Space →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp j4D)
private noncomputable def j4Du : Jet3D4Space →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp j4D))
private noncomputable def j4Dv : Jet3D4Space →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) _).comp j4D))
private noncomputable def j4X : Jet3D4Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp j4F
private noncomputable def j4Y : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4F)
private noncomputable def j4U : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4F))
private noncomputable def j4V : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4F))
private noncomputable def j4Xa : Jet3D4Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp j4Dx
private noncomputable def j4Xb : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4Dx)
private noncomputable def j4Xt : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4Dx)
private noncomputable def j4Ya : Jet3D4Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp j4Dy
private noncomputable def j4Yb : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4Dy)
private noncomputable def j4Yt : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4Dy)
private noncomputable def j4Ut : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4Du)
private noncomputable def j4Vt : Jet3D4Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp j4Dv)

private lemma j4_hasFDerivAt (q : Jet3D4Space) :
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.1.1) j4X q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.1.2.1) j4Y q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.1.2.2.1) j4U q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.1.2.2.2) j4V q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.1.1) j4Xa q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.1.2.1) j4Xb q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.1.2.2) j4Xt q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.1.1) j4Ya q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.1.2.1) j4Yb q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.1.2.2) j4Yt q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.2.1.2.2) j4Ut q ∧
    HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.2.2.2.2) j4Vt q := by
  have hp2 : HasFDerivAt (fun s : Jet3D4Space ↦ s.2) j4Snd1 q := hasFDerivAt_snd
  have hf : HasFDerivAt (fun s : Jet3D4Space ↦ s.2.1) j4F q := hasFDerivAt_fst.comp q hp2
  have hd : HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2) j4D q := hasFDerivAt_snd.comp q hp2
  have hdx : HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.1) j4Dx q := hasFDerivAt_fst.comp q hd
  have hdy : HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.1) j4Dy q :=
    hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hd)
  have hdu : HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.2.1) j4Du q :=
    hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hd))
  have hdv : HasFDerivAt (fun s : Jet3D4Space ↦ s.2.2.2.2.2) j4Dv q :=
    hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hd))
  refine ⟨hasFDerivAt_fst.comp q hf, hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hf),
    hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hf)),
    hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hf)),
    hasFDerivAt_fst.comp q hdx, hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hdx),
    hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hdx),
    hasFDerivAt_fst.comp q hdy, hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hdy),
    hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hdy),
    hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hdu),
    hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hdv)⟩

private lemma salmon_fderiv_eq {g : ℝ} {P R : ℝ × ℝ → ℝ} {q : Jet3D4Space}
    (hP : DifferentiableAt ℝ P (q.2.1.1, q.2.1.2.1))
    (hR : DifferentiableAt ℝ R (q.2.1.1, q.2.1.2.1))
    (hΔ : q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1 ≠ 0) :
    let delta := q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1
    fderiv ℝ (salmonLagrangian g P R) q =
      (q.2.2.1.2.2 • (j4U - (fderiv ℝ R (q.2.1.1, q.2.1.2.1)).comp (j4X.prod j4Y)) +
        (q.2.1.2.2.1 - R (q.2.1.1, q.2.1.2.1)) • j4Xt) +
      (q.2.2.2.1.2.2 • (j4V + (fderiv ℝ P (q.2.1.1, q.2.1.2.1)).comp (j4X.prod j4Y)) +
        (q.2.1.2.2.2 + P (q.2.1.1, q.2.1.2.1)) • j4Yt) -
      (1 / 2 : ℝ) • (((2 * q.2.1.2.2.1) • j4U + (2 * q.2.1.2.2.2) • j4V) +
        g • (-(delta ^ 2)⁻¹ • ((q.2.2.2.1.2.1 • j4Xa + q.2.2.1.1 • j4Yb) -
          (q.2.2.2.1.1 • j4Xb + q.2.2.1.2.1 • j4Ya)))) := by
  obtain ⟨hx, hy, hu, hv, hxa, hxb, hxt, hya, hyb, hyt, _, _⟩ := j4_hasFDerivAt q
  have hfd := ((((hu.sub (hR.hasFDerivAt.comp q (hx.prodMk hy))).mul hxt).add
    ((hv.add (hP.hasFDerivAt.comp q (hx.prodMk hy))).mul hyt)).sub
    ((hasFDerivAt_const (1 / 2 : ℝ) q).mul (((hu.pow 2).add (hv.pow 2)).add
      ((hasFDerivAt_const g q).mul
        ((hasDerivAt_inv hΔ).comp_hasFDerivAt q ((hxa.mul hyb).sub (hxb.mul hya))))))).fderiv
  have hfn : salmonLagrangian g P R =
      ((fun s : Jet3D4Space ↦ s.2.1.2.2.1) - R ∘ fun s : Jet3D4Space ↦ (s.2.1.1, s.2.1.2.1)) *
          (fun s : Jet3D4Space ↦ s.2.2.1.2.2) +
        ((fun s : Jet3D4Space ↦ s.2.1.2.2.2) + P ∘ fun s : Jet3D4Space ↦ (s.2.1.1, s.2.1.2.1)) *
          (fun s : Jet3D4Space ↦ s.2.2.2.1.2.2) -
        (fun _ : Jet3D4Space ↦ (1 / 2 : ℝ)) *
          (((fun s : Jet3D4Space ↦ s.2.1.2.2.1 ^ 2) +
              fun s : Jet3D4Space ↦ s.2.1.2.2.2 ^ 2) +
            (fun _ : Jet3D4Space ↦ g) * (fun y : ℝ ↦ y⁻¹) ∘
              ((fun s : Jet3D4Space ↦ s.2.2.1.1) * (fun s : Jet3D4Space ↦ s.2.2.2.1.2.1) -
                (fun s : Jet3D4Space ↦ s.2.2.1.2.1) * (fun s : Jet3D4Space ↦ s.2.2.2.1.1))) :=
    funext (salmonLagrangian_def g P R)
  rw [hfn, hfd]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Function.comp_apply,
    Pi.sub_apply, Pi.add_apply, smul_zero, add_zero,
    Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma salmon_partials {g : ℝ} {P R : ℝ × ℝ → ℝ} {q : Jet3D4Space}
    (hP : DifferentiableAt ℝ P (q.2.1.1, q.2.1.2.1))
    (hR : DifferentiableAt ℝ R (q.2.1.1, q.2.1.2.1))
    (hΔ : q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1 ≠ 0) :
    let L := salmonLagrangian g P R
    let delta := q.2.2.1.1 * q.2.2.2.1.2.1 - q.2.2.1.2.1 * q.2.2.2.1.1
    sw4PartialX L q =
      -fderiv ℝ R (q.2.1.1, q.2.1.2.1) (1, 0) * q.2.2.1.2.2 +
        fderiv ℝ P (q.2.1.1, q.2.1.2.1) (1, 0) * q.2.2.2.1.2.2 ∧
    sw4PartialY L q =
      -fderiv ℝ R (q.2.1.1, q.2.1.2.1) (0, 1) * q.2.2.1.2.2 +
        fderiv ℝ P (q.2.1.1, q.2.1.2.1) (0, 1) * q.2.2.2.1.2.2 ∧
    sw4PartialU L q = q.2.2.1.2.2 - q.2.1.2.2.1 ∧
    sw4PartialV L q = q.2.2.2.1.2.2 - q.2.1.2.2.2 ∧
    sw4PartialXa L q = (1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.2.1.2.1 ∧
    sw4PartialXb L q = -(1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.2.1.1 ∧
    sw4PartialXt L q = q.2.1.2.2.1 - R (q.2.1.1, q.2.1.2.1) ∧
    sw4PartialYa L q = -(1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.1.2.1 ∧
    sw4PartialYb L q = (1 / 2 : ℝ) * g * (delta ^ 2)⁻¹ * q.2.2.1.1 ∧
    sw4PartialYt L q = q.2.1.2.2.2 + P (q.2.1.1, q.2.1.2.1) ∧
    sw4PartialUa L q = 0 ∧ sw4PartialUb L q = 0 ∧ sw4PartialUt L q = 0 ∧
    sw4PartialVa L q = 0 ∧ sw4PartialVb L q = 0 ∧ sw4PartialVt L q = 0 := by
  have hd := salmon_fderiv_eq (g := g) hP hR hΔ
  have h0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [sw4PartialX_def, hd] | rw [sw4PartialY_def, hd] | rw [sw4PartialU_def, hd] |
      rw [sw4PartialV_def, hd] | rw [sw4PartialXa_def, hd] | rw [sw4PartialXb_def, hd] |
      rw [sw4PartialXt_def, hd] | rw [sw4PartialYa_def, hd] | rw [sw4PartialYb_def, hd] |
      rw [sw4PartialYt_def, hd] | rw [sw4PartialUa_def, hd] | rw [sw4PartialUb_def, hd] |
      rw [sw4PartialUt_def, hd] | rw [sw4PartialVa_def, hd] | rw [sw4PartialVb_def, hd] |
      rw [sw4PartialVt_def, hd]) <;>
    simp only [j4X, j4Y, j4U, j4V, j4Xa, j4Xb, j4Xt, j4Ya, j4Yb, j4Yt, j4Dx, j4Dy, j4F, j4D,
      j4Snd1, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, mul_one, mul_neg, neg_mul,
      h0, map_zero] <;>
    ring

private lemma depth_pressure_identity {g : ℝ} {x y z : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hz : ContDiffAt ℝ 2 z p)
    (hΔ : jacDelta x y p ≠ 0) :
    pdA (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB z q) p +
      pdB (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA z q) p =
      g * (swDepth x y p * (pdB z p * pdA (swDepth x y) p -
        pdA z p * pdB (swDepth x y) p)) := by
  have h1_ev : (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB z q) =ᶠ[𝓝 p]
      fun q ↦ (1 / 2 : ℝ) * g * swDepth x y q ^ 2 * pdB z q :=
    Eventually.of_forall fun q ↦ by simp only [swDepth_def, inv_pow]
  have h2_ev : (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA z q) =ᶠ[𝓝 p]
      fun q ↦ -(1 / 2 : ℝ) * g * swDepth x y q ^ 2 * pdA z q :=
    Eventually.of_forall fun q ↦ by simp only [swDepth_def, inv_pow]
  have hh_d : DifferentiableAt ℝ (swDepth x y) p :=
    (contDiffAt_swDepth (n := 1) hx hy hΔ).differentiableAt one_ne_zero
  have hh2_dir : ∀ v, dirDeriv3D (fun q ↦ swDepth x y q ^ 2) v p =
      2 * swDepth x y p * dirDeriv3D (swDepth x y) v p := fun v ↦
    (dirDeriv3D_eq_of_hasFDerivAt (hh_d.hasFDerivAt.pow 2)).trans
      (by simp only [smul_apply, smul_eq_mul, dirDeriv3D_def, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one])
  have hzb_d : DifferentiableAt ℝ (pdB z) p := by
    simpa only [pdB_fun_eq] using diffAt_dirDeriv3D (0, 1, 0) hz
  have hza_d : DifferentiableAt ℝ (pdA z) p := by
    simpa only [pdA_fun_eq] using diffAt_dirDeriv3D (1, 0, 0) hz
  have hh2_d : DifferentiableAt ℝ (fun q ↦ swDepth x y q ^ 2) p :=
    (hh_d.hasFDerivAt.pow 2).differentiableAt
  have hdA : pdA (fun q ↦ (1 / 2 : ℝ) * g * swDepth x y q ^ 2 * pdB z q) p =
      ((1 / 2 : ℝ) * g * (2 * swDepth x y p * pdA (swDepth x y) p)) * pdB z p +
        ((1 / 2 : ℝ) * g * swDepth x y p ^ 2) * pdA (pdB z) p := by
    have hmul := dirDeriv3D_mul (v := (1, 0, 0)) (hh2_d.const_mul ((1 / 2 : ℝ) * g)) hzb_d
    have hc : dirDeriv3D (fun q ↦ (1 / 2 : ℝ) * g * swDepth x y q ^ 2) (1, 0, 0) p =
        (1 / 2 : ℝ) * g * (2 * swDepth x y p * pdA (swDepth x y) p) := by
      refine (dirDeriv3D_eq_of_hasFDerivAt
        (hh2_d.hasFDerivAt.const_mul ((1 / 2 : ℝ) * g))).trans ?_
      have hd1 : fderiv ℝ (fun q ↦ swDepth x y q ^ 2) p (1, 0, 0) =
          2 * swDepth x y p * fderiv ℝ (swDepth x y) p (1, 0, 0) := by
        simpa only [dirDeriv3D_def] using hh2_dir (1, 0, 0)
      simp only [smul_apply, smul_eq_mul, pdA_def]; rw [hd1]
    rw [pdA_eq_dirDeriv]; exact hmul.trans (by rw [hc, ← pdA_eq_dirDeriv])
  have hdB : pdB (fun q ↦ -(1 / 2 : ℝ) * g * swDepth x y q ^ 2 * pdA z q) p =
      (-(1 / 2 : ℝ) * g * (2 * swDepth x y p * pdB (swDepth x y) p)) * pdA z p +
        (-(1 / 2 : ℝ) * g * swDepth x y p ^ 2) * pdB (pdA z) p := by
    have hmul := dirDeriv3D_mul (v := (0, 1, 0)) (hh2_d.const_mul (-(1 / 2 : ℝ) * g)) hza_d
    have hc : dirDeriv3D (fun q ↦ -(1 / 2 : ℝ) * g * swDepth x y q ^ 2) (0, 1, 0) p =
        -(1 / 2 : ℝ) * g * (2 * swDepth x y p * pdB (swDepth x y) p) := by
      refine (dirDeriv3D_eq_of_hasFDerivAt
        (hh2_d.hasFDerivAt.const_mul (-(1 / 2 : ℝ) * g))).trans ?_
      have hd1 : fderiv ℝ (fun q ↦ swDepth x y q ^ 2) p (0, 1, 0) =
          2 * swDepth x y p * fderiv ℝ (swDepth x y) p (0, 1, 0) := by
        simpa only [dirDeriv3D_def] using hh2_dir (0, 1, 0)
      simp only [smul_apply, smul_eq_mul, pdB_def]; rw [hd1]
    rw [pdB_eq_dirDeriv]; exact hmul.trans (by rw [hc, ← pdB_eq_dirDeriv])
  rw [show pdA (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB z q) p =
      pdA (fun q ↦ (1 / 2 : ℝ) * g * swDepth x y q ^ 2 * pdB z q) p by
    simp only [pdA_def, h1_ev.fderiv_eq],
    show pdB (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA z q) p =
      pdB (fun q ↦ -(1 / 2 : ℝ) * g * swDepth x y q ^ 2 * pdA z q) p by
    simp only [pdB_def, h2_ev.fderiv_eq], hdA, hdB, pdA_comm_pdB hz]
  ring

private lemma depth_pressure_b_identity {g : ℝ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hΔ : jacDelta x y p ≠ 0) :
    pdA (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) p +
      pdB (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) p =
      g * (swDepth x y p * (pdA x p * pdB (swDepth x y) p - pdB x p * pdA (swDepth x y) p)) := by
  have h0 := depth_pressure_identity (g := g) hx hy hx hΔ
  have h1 : pdA (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) p =
      -pdA (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) p := by
    have hneg : (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) =
        -(fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q) :=
      funext fun _ ↦ by simp only [Pi.neg_apply]; ring
    rw [pdA_def, pdA_def, hneg, fderiv_neg, neg_apply]
  have h2 : pdB (fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) p =
      -pdB (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) p := by
    have hneg : (fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) =
        -(fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q) :=
      funext fun _ ↦ by simp only [Pi.neg_apply]; ring
    rw [pdB_def, pdB_def, hneg, fderiv_neg, neg_apply, neg_neg]
  linarith

private lemma pdT_comp_pair {F : ℝ × ℝ → ℝ} {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (u p, v p)) (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) :
    pdT (fun q ↦ F (u q, v q)) p =
      fderiv ℝ F (u p, v p) (1, 0) * pdT u p + fderiv ℝ F (u p, v p) (0, 1) * pdT v p := by
  simpa only [pdT_eq_dirDeriv] using dirDeriv3D_comp_pair hF hu hv

/-- **Euler–Lagrange Identities for Salmon's Lagrangian** (`\label{eq:6.1}`, L367–373):
when `P_x + R_y = f` and `Δ ≠ 0`, `E^u = x_t - u`, `E^v = y_t - v`, and on `x_t = u, y_t = v`,
`E^x` and `E^y` equal the negatives of the potential-form momentum equations. -/
theorem salmon_el_identities {g f : ℝ} {P R : ℝ × ℝ → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hP : ContDiffAt ℝ 1 P (x p, y p)) (hR : ContDiffAt ℝ 1 R (x p, y p))
    (hcurl : fderiv ℝ P (x p, y p) (1, 0) + fderiv ℝ R (x p, y p) (0, 1) = f)
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hΔ : jacDelta x y p ≠ 0) :
    let L := salmonLagrangian g P R
    eulerLagrange3D4U L x y u v p = pdT x p - u p ∧
    eulerLagrange3D4V L x y u v p = pdT y p - v p ∧
    (pdT x p = u p → pdT y p = v p →
      eulerLagrange3D4X L x y u v p =
        -(pdT u p + g * (swDepth x y p * (pdB y p * pdA (swDepth x y) p -
          pdA y p * pdB (swDepth x y) p)) - f * v p)) ∧
    (pdT x p = u p → pdT y p = v p →
      eulerLagrange3D4Y L x y u v p =
        -(pdT v p + g * (swDepth x y p * (pdA x p * pdB (swDepth x y) p -
          pdB x p * pdA (swDepth x y) p)) + f * u p)) := by
  intro L
  have hx1 := hx.differentiableAt (by decide); have hy1 := hy.differentiableAt (by decide)
  have hΔ_ev : ∀ᶠ q in 𝓝 p, jacDelta x y q ≠ 0 :=
    (diffAt_jacDelta hx hy).continuousAt.tendsto (isOpen_ne.mem_nhds hΔ)
  have hparts_ev : ∀ᶠ q in 𝓝 p,
      sw4PartialXa L (jet3D4 x y u v q) = (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB y q ∧
      sw4PartialXb L (jet3D4 x y u v q) = -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA y q ∧
      sw4PartialXt L (jet3D4 x y u v q) = u q - R (x q, y q) ∧
      sw4PartialYa L (jet3D4 x y u v q) = -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q ∧
      sw4PartialYb L (jet3D4 x y u v q) = (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q ∧
      sw4PartialYt L (jet3D4 x y u v q) = v q + P (x q, y q) ∧
      sw4PartialUa L (jet3D4 x y u v q) = 0 ∧ sw4PartialUb L (jet3D4 x y u v q) = 0 ∧
      sw4PartialUt L (jet3D4 x y u v q) = 0 ∧ sw4PartialVa L (jet3D4 x y u v q) = 0 ∧
      sw4PartialVb L (jet3D4 x y u v q) = 0 ∧ sw4PartialVt L (jet3D4 x y u v q) = 0 := by
    filter_upwards [ev_diffAt_pair hP hx1.continuousAt hy1.continuousAt,
      ev_diffAt_pair hR hx1.continuousAt hy1.continuousAt, hΔ_ev] with q hPq hRq hΔq
    have hsp := salmon_partials (g := g) (q := jet3D4 x y u v q) hPq hRq
      (by simpa only [jet3D4_def, jacDelta_def] using hΔq)
    rw [jet3D4_def, ← jacDelta_def] at hsp
    exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hsp0 := salmon_partials (g := g) (q := jet3D4 x y u v p)
    (hP.differentiableAt one_ne_zero) (hR.differentiableAt one_ne_zero)
    (by simpa only [jet3D4_def, jacDelta_def] using hΔ)
  simp only [jet3D4_def] at hsp0
  have hXa : (fun q ↦ sw4PartialXa L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB y q := hparts_ev.mono fun _ h ↦ h.1
  have hXb : (fun q ↦ sw4PartialXb L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA y q :=
    hparts_ev.mono fun _ h ↦ h.2.1
  have hXt : (fun q ↦ sw4PartialXt L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun q ↦ u q - R (x q, y q) :=
    hparts_ev.mono fun _ h ↦ h.2.2.1
  have hYa : (fun q ↦ sw4PartialYa L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.1
  have hYb : (fun q ↦ sw4PartialYb L (jet3D4 x y u v q)) =ᶠ[𝓝 p]
      fun q ↦ (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.1
  have hYt : (fun q ↦ sw4PartialYt L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun q ↦ v q + P (x q, y q) :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.1
  have hUa : (fun q ↦ sw4PartialUa L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.1
  have hUb : (fun q ↦ sw4PartialUb L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.1
  have hUt : (fun q ↦ sw4PartialUt L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.1
  have hVa : (fun q ↦ sw4PartialVa L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.1
  have hVb : (fun q ↦ sw4PartialVb L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2.1
  have hVt : (fun q ↦ sw4PartialVt L (jet3D4 x y u v q)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    hparts_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [eulerLagrange3D4U_def, pdA_def, pdB_def, pdT_def,
      hUa.fderiv_eq, hUb.fderiv_eq, hUt.fderiv_eq]
    dsimp only [L]; rw [jet3D4_def, hsp0.2.2.1]; simp [← pdT_def]
  · simp only [eulerLagrange3D4V_def, pdA_def, pdB_def, pdT_def,
      hVa.fderiv_eq, hVb.fderiv_eq, hVt.fderiv_eq]
    dsimp only [L]; rw [jet3D4_def, hsp0.2.2.2.1]; simp [← pdT_def]
  · intro hxt_eq hyt_eq
    have hdt : pdT (fun q ↦ u q - R (x q, y q)) p = pdT u p - pdT (fun q ↦ R (x q, y q)) p := by
      simpa only [← pdT_eq_dirDeriv, Function.comp_def] using dirDeriv3D_sub (v := (0, 0, 1))
        hu ((hR.differentiableAt one_ne_zero).comp p (hx1.prodMk hy1))
    simp only [eulerLagrange3D4X_def, pdA_def, pdB_def, pdT_def,
      hXa.fderiv_eq, hXb.fderiv_eq, hXt.fderiv_eq]
    dsimp only [L]; rw [jet3D4_def, hsp0.1]; simp only [← pdA_def, ← pdB_def, ← pdT_def]
    have hdp := depth_pressure_identity (g := g) hx hy hy hΔ
    rw [hdt, pdT_comp_pair (hR.differentiableAt one_ne_zero) hx1 hy1, hxt_eq, hyt_eq]
    linear_combination -hdp + v p * hcurl
  · intro hxt_eq hyt_eq
    have hdt : pdT (fun q ↦ v q + P (x q, y q)) p = pdT v p + pdT (fun q ↦ P (x q, y q)) p := by
      simpa only [← pdT_eq_dirDeriv, Function.comp_def] using dirDeriv3D_add (v := (0, 0, 1))
        hv ((hP.differentiableAt one_ne_zero).comp p (hx1.prodMk hy1))
    simp only [eulerLagrange3D4Y_def, pdA_def, pdB_def, pdT_def,
      hYa.fderiv_eq, hYb.fderiv_eq, hYt.fderiv_eq]
    dsimp only [L]; rw [jet3D4_def, hsp0.2.1]; simp only [← pdA_def, ← pdB_def, ← pdT_def]
    have hdp := depth_pressure_b_identity (g := g) hx hy hΔ
    rw [hdt, pdT_comp_pair (hP.differentiableAt one_ne_zero) hx1 hy1, hxt_eq, hyt_eq]
    linear_combination -hdp - u p * hcurl

/-- Equivalence between the vanishing of Salmon's four Euler–Lagrange operators
and the potential form of the rotating shallow water equations. -/
theorem salmon_el_iff_potentialForm {g f : ℝ} {P R : ℝ × ℝ → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hP : ContDiffAt ℝ 1 P (x p, y p)) (hR : ContDiffAt ℝ 1 R (x p, y p))
    (hcurl : fderiv ℝ P (x p, y p) (1, 0) + fderiv ℝ R (x p, y p) (0, 1) = f)
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hΔ : jacDelta x y p ≠ 0) :
    let L := salmonLagrangian g P R
    (eulerLagrange3D4X L x y u v p = 0 ∧ eulerLagrange3D4Y L x y u v p = 0 ∧
     eulerLagrange3D4U L x y u v p = 0 ∧ eulerLagrange3D4V L x y u v p = 0) ↔
      swPotentialFormSystem g f x y u v p := by
  intro L
  obtain ⟨hEu, hEv, hEx, hEy⟩ := salmon_el_identities (g := g) hP hR hcurl hx hy hu hv hΔ
  dsimp only [L]; rw [hEu, hEv, sub_eq_zero, sub_eq_zero, swPotentialFormSystem_def]
  constructor
  · rintro ⟨hx0, hy0, hxt, hyt⟩
    have h1 := hEx hxt hyt; rw [hx0] at h1
    have h2 := hEy hxt hyt; rw [hy0] at h2
    exact ⟨hxt, hyt, by linarith, by linarith⟩
  · rintro ⟨hxt, hyt, hx', hy'⟩
    exact ⟨by rw [hEx hxt hyt, hx', neg_zero], by rw [hEy hxt hyt, hy', neg_zero], hxt, hyt⟩

private lemma invCurl_gauge_eq {P R : ℝ × ℝ → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hP : DifferentiableAt ℝ P (x p, y p)) (hR : DifferentiableAt ℝ R (x p, y p))
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (hΔ : jacDelta x y p ≠ 0) :
    invDerivY x y (fun q ↦ u q - R (x q, y q)) p -
      invDerivX x y (fun q ↦ v q + P (x q, y q)) p =
      invDerivY x y u p - invDerivX x y v p -
        (fderiv ℝ P (x p, y p) (1, 0) + fderiv ℝ R (x p, y p) (0, 1)) := by
  have hPxy := hP.comp p (hx.prodMk hy); have hRxy := hR.comp p (hx.prodMk hy)
  have hRa : pdA (fun q ↦ u q - R (x q, y q)) p = pdA u p - pdA (fun q ↦ R (x q, y q)) p := by
    simpa only [pdA_eq_dirDeriv, Function.comp_def] using dirDeriv3D_sub (v := (1, 0, 0)) hu hRxy
  have hRb : pdB (fun q ↦ u q - R (x q, y q)) p = pdB u p - pdB (fun q ↦ R (x q, y q)) p := by
    simpa only [pdB_eq_dirDeriv, Function.comp_def] using dirDeriv3D_sub (v := (0, 1, 0)) hu hRxy
  have hPa : pdA (fun q ↦ v q + P (x q, y q)) p = pdA v p + pdA (fun q ↦ P (x q, y q)) p := by
    simpa only [pdA_eq_dirDeriv, Function.comp_def] using dirDeriv3D_add (v := (1, 0, 0)) hv hPxy
  have hPb : pdB (fun q ↦ v q + P (x q, y q)) p = pdB v p + pdB (fun q ↦ P (x q, y q)) p := by
    simpa only [pdB_eq_dirDeriv, Function.comp_def] using dirDeriv3D_add (v := (0, 1, 0)) hv hPxy
  obtain ⟨hPx, _⟩ := invDeriv_comp hP hx hy hΔ
  obtain ⟨_, hRy⟩ := invDeriv_comp hR hx hy hΔ
  rw [show invDerivY x y (fun q ↦ u q - R (x q, y q)) p =
      invDerivY x y u p - invDerivY x y (fun q ↦ R (x q, y q)) p by
    simp only [invDerivY_def, hRa, hRb]; ring,
    show invDerivX x y (fun q ↦ v q + P (x q, y q)) p =
      invDerivX x y v p + invDerivX x y (fun q ↦ P (x q, y q)) p by
    simp only [invDerivX_def, hPa, hPb]; ring, hPx, hRy]
  ring

/-- **Potential Vorticity Density for Salmon's Lagrangian** (L375):
for `u = x_t`, `v = y_t`, and `P_x + R_y = f`, the invariant curl density
`Δ (∂_y^{inv} (u - R(x,y)) - ∂_x^{inv} (v + P(x,y)))` equals `-Ω`. -/
theorem salmon_pv_density_eq_neg_swPV {f : ℝ} {P R : ℝ × ℝ → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hP : DifferentiableAt ℝ P (x p, y p)) (hR : DifferentiableAt ℝ R (x p, y p))
    (hcurl : fderiv ℝ P (x p, y p) (1, 0) + fderiv ℝ R (x p, y p) (0, 1) = f)
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hu_eq : u = pdT x) (hv_eq : v = pdT y) (hΔ : jacDelta x y p ≠ 0) :
    jacDelta x y p *
      (invDerivY x y (fun q ↦ u q - R (x q, y q)) p -
       invDerivX x y (fun q ↦ v q + P (x q, y q)) p) =
      -swPotentialVorticity f x y p := by
  rw [invCurl_gauge_eq hP hR hx hy hu hv hΔ, hu_eq, hv_eq, swPotentialVorticity_def,
    swDepth_def, one_div, inv_inv]
  linear_combination -jacDelta x y p * hcurl

private lemma contDiffAt_redJet_local {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 3 x p) (hy : ContDiffAt ℝ 3 y p) : ContDiffAt ℝ 2 (redJet x y) p := by
  have hfn : redJet x y = fun q ↦ (x q, y q,
      dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
        dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q,
      dirDeriv3D x (0, 0, 1) q, dirDeriv3D y (0, 0, 1) q) := by
    ext q <;> simp only [redJet_def, jacDelta_eq_dirDeriv, pdT_eq_dirDeriv]
  rw [hfn]
  exact (hx.of_le (by decide)).prodMk ((hy.of_le (by decide)).prodMk
    ((((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
      ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))).prodMk
      ((contDiffAt_dirDeriv3D (0, 0, 1) hx).prodMk (contDiffAt_dirDeriv3D (0, 0, 1) hy))))

/-- **Conservation of Shallow Water Potential Vorticity** (`\label{eq:1.6}`, L346–351):
on smooth solutions of the rotating shallow water equations with constant `f`,
`D_t Ω = 0`, deduced from `potvortsmoothoneTWO` with `P(x, y) = f * x`, `R(x, y) = 0`. -/
theorem swPotentialVorticity_conserved {g f : ℝ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 3 x p) (hy : ContDiffAt ℝ 3 y p) (hΔ : jacDelta x y p ≠ 0)
    (hMomX : ∀ᶠ q in 𝓝 p, swMomentumEqX g f x y q = 0)
    (hMomY : ∀ᶠ q in 𝓝 p, swMomentumEqY g f x y q = 0) :
    pdT (swPotentialVorticity f x y) p = 0 := by
  let L_red : RedLagSpace → ℝ := fun r ↦
    (1 / 2 : ℝ) * (r.2.2.2.1 ^ 2 + r.2.2.2.2 ^ 2 - g * r.2.2.1⁻¹) + f * r.1 * r.2.2.2.2
  have hL_smooth : ContDiffAt ℝ 3 L_red (redJet x y p) := by
    have hΔr : (redJet x y p).2.2.1 ≠ 0 := by simpa only [redJet_def] using hΔ
    have hinv_r : ContDiffAt ℝ 3 (fun s : RedLagSpace ↦ s.2.2.1⁻¹) (redJet x y p) :=
      (contDiffAt_id.inv hΔr).comp (redJet x y p)
        ((contDiffAt_fst (𝕜 := ℝ)).comp _
          ((contDiffAt_snd (𝕜 := ℝ)).comp _ (contDiffAt_snd (𝕜 := ℝ))))
    have hpoly : ContDiffAt ℝ 3 (fun r : RedLagSpace ↦
        (1 / 2 : ℝ) * (r.2.2.2.1 ^ 2 + r.2.2.2.2 ^ 2) + f * r.1 * r.2.2.2.2) (redJet x y p) := by
      fun_prop
    exact (show (fun r : RedLagSpace ↦ ((1 / 2 : ℝ) * (r.2.2.2.1 ^ 2 + r.2.2.2.2 ^ 2) +
        f * r.1 * r.2.2.2.2) + -((1 / 2 : ℝ) * g) * r.2.2.1⁻¹) = L_red from
      funext fun _ ↦ by dsimp [L_red]; ring) ▸ hpoly.add (contDiffAt_const.mul hinv_r)
  have hpartials : ∀ r : RedLagSpace, r.2.2.1 ≠ 0 →
      redPartialX L_red r = f * r.2.2.2.2 ∧ redPartialY L_red r = 0 ∧
      redPartialDelta L_red r = (1 / 2 : ℝ) * g * (r.2.2.1 ^ 2)⁻¹ ∧
      redPartialXt L_red r = r.2.2.2.1 ∧ redPartialYt L_red r = r.2.2.2.2 + f * r.1 := by
    intro r hrΔ
    have hs1 : HasFDerivAt (fun s : RedLagSpace ↦ s.2)
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)) r := hasFDerivAt_snd
    have hs2 : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))) r := hasFDerivAt_snd.comp r hs1
    have hs3 : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)))) r := hasFDerivAt_snd.comp r hs2
    have hx_r : HasFDerivAt (fun s : RedLagSpace ↦ s.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)) r := hasFDerivAt_fst
    have hΔ_r : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.1) _ r := hasFDerivAt_fst.comp r hs2
    have hxt_r : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2.1) _ r := hasFDerivAt_fst.comp r hs3
    have hyt_r : HasFDerivAt (fun s : RedLagSpace ↦ s.2.2.2.2) _ r := hasFDerivAt_snd.comp r hs3
    have hd := (((hasFDerivAt_const (1 / 2 : ℝ) r).mul (((hxt_r.pow 2).add (hyt_r.pow 2)).sub
      ((hasFDerivAt_const g r).mul ((hasDerivAt_inv hrΔ).comp_hasFDerivAt r hΔ_r)))).add
      (((hasFDerivAt_const f r).mul hx_r).mul hyt_r)).fderiv
    rw [show L_red = ((fun _ : RedLagSpace ↦ (1 / 2 : ℝ)) *
      (((fun s : RedLagSpace ↦ s.2.2.2.1 ^ 2) + fun s : RedLagSpace ↦ s.2.2.2.2 ^ 2) -
        (fun _ : RedLagSpace ↦ g) * (fun y : ℝ ↦ y⁻¹) ∘ fun s : RedLagSpace ↦ s.2.2.1) +
      ((fun _ : RedLagSpace ↦ f) * fun s : RedLagSpace ↦ s.1) *
        fun s : RedLagSpace ↦ s.2.2.2.2) from rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | rw [redPartialX_def, hd] | rw [redPartialY_def, hd] |
        rw [redPartialDelta_def, hd] | rw [redPartialXt_def, hd] | rw [redPartialYt_def, hd]) <;>
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply,
        smul_eq_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
        one_div, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, add_zero,
        zero_add, mul_one, mul_neg, sub_zero, zero_sub] <;>
      ring
  have hjet2 := contDiffAt_redJet_local hx hy
  have hx2 : ContDiffAt ℝ 2 x p := hx.of_le (by decide)
  have hy2 : ContDiffAt ℝ 2 y p := hy.of_le (by decide)
  have hΔ_ev : ∀ᶠ q in 𝓝 p, jacDelta x y q ≠ 0 :=
    (diffAt_jacDelta hx2 hy2).continuousAt.tendsto (isOpen_ne.mem_nhds hΔ)
  have hL_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ L_red (redJet x y q) :=
    Filter.Eventually.mono
      (hjet2.continuousAt.tendsto (hL_smooth.eventually (by decide)))
      fun _ (h : ContDiffAt ℝ 3 L_red _) ↦ h.differentiableAt (by decide)
  have hsw_ev : ∀ᶠ q in 𝓝 p,
      swPartialXa (reducedLagrangianLift L_red) (jet3D x y q) =
        (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB y q ∧
      swPartialXb (reducedLagrangianLift L_red) (jet3D x y q) =
        -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA y q ∧
      swPartialXt (reducedLagrangianLift L_red) (jet3D x y q) = pdT x q ∧
      swPartialYa (reducedLagrangianLift L_red) (jet3D x y q) =
        -(1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdB x q ∧
      swPartialYb (reducedLagrangianLift L_red) (jet3D x y q) =
        (1 / 2 : ℝ) * g * (jacDelta x y q ^ 2)⁻¹ * pdA x q ∧
      swPartialYt (reducedLagrangianLift L_red) (jet3D x y q) = pdT y q + f * x q := by
    filter_upwards [hΔ_ev, hL_ev] with s hΔs hLs
    obtain ⟨_, _, _, _, _, hxa, hxb, hxt, hya, hyb, hyt⟩ := reduced_lagrangian_partials hLs
    obtain ⟨_, _, hpΔ, hpxt, hpyt⟩ := hpartials (redJet x y s) (by simpa [redJet_def] using hΔs)
    rw [hxa, hxb, hxt, hya, hyb, hyt, hpΔ, hpxt, hpyt, redJet_def]
    exact ⟨by ring, by ring, rfl, by ring, by ring, rfl⟩
  have hEL_ev : ∀ᶠ q in 𝓝 p,
      eulerLagrange3DX (reducedLagrangianLift L_red) x y q = 0 ∧
      eulerLagrange3DY (reducedLagrangianLift L_red) x y q = 0 := by
    filter_upwards [hx2.eventually (by decide), hy2.eventually (by decide), hΔ_ev, hL_ev,
      hsw_ev.eventually_nhds, hMomX, hMomY] with q hxq hyq hΔq hLq hp1 hMxq hMyq
    obtain ⟨_, _, _, hpx0, hpy0, _, _, _, _, _, _⟩ := reduced_lagrangian_partials hLq
    obtain ⟨hpx, hpy, _, _, _⟩ := hpartials (redJet x y q) (by simpa [redJet_def] using hΔq)
    obtain ⟨hhx, hhy⟩ := swDepth_invDeriv_eq x y q
    have hyt_add : pdT (fun s ↦ pdT y s + f * x s) q = pdT (pdT y) q + f * pdT x q := by
      have hsum := dirDeriv3D_add (v := (0, 0, 1))
        (diffAt_dirDeriv3D (0, 0, 1) hyq) ((hxq.differentiableAt (by decide)).const_mul f)
      have hmul : dirDeriv3D (fun s ↦ f * x s) (0, 0, 1) q = f * dirDeriv3D x (0, 0, 1) q := by
        simp only [dirDeriv3D_def, fderiv_const_mul (hxq.differentiableAt (by decide)),
          smul_apply, smul_eq_mul]
      rw [pdT_eq_dirDeriv, pdT_fun_eq, hsum, hmul, ← pdT_eq_dirDeriv, ← pdT_eq_dirDeriv]
    have hXa_q : (fun s ↦ swPartialXa (reducedLagrangianLift L_red) (jet3D x y s)) =ᶠ[𝓝 q]
        fun s ↦ (1 / 2 : ℝ) * g * (jacDelta x y s ^ 2)⁻¹ * pdB y s := hp1.mono fun _ h ↦ h.1
    have hXb_q : (fun s ↦ swPartialXb (reducedLagrangianLift L_red) (jet3D x y s)) =ᶠ[𝓝 q]
        fun s ↦ -(1 / 2 : ℝ) * g * (jacDelta x y s ^ 2)⁻¹ * pdA y s := hp1.mono fun _ h ↦ h.2.1
    have hXt_q : (fun s ↦ swPartialXt (reducedLagrangianLift L_red) (jet3D x y s)) =ᶠ[𝓝 q]
        fun s ↦ pdT x s := hp1.mono fun _ h ↦ h.2.2.1
    have hYa_q : (fun s ↦ swPartialYa (reducedLagrangianLift L_red) (jet3D x y s)) =ᶠ[𝓝 q]
        fun s ↦ -(1 / 2 : ℝ) * g * (jacDelta x y s ^ 2)⁻¹ * pdB x s :=
      hp1.mono fun _ h ↦ h.2.2.2.1
    have hYb_q : (fun s ↦ swPartialYb (reducedLagrangianLift L_red) (jet3D x y s)) =ᶠ[𝓝 q]
        fun s ↦ (1 / 2 : ℝ) * g * (jacDelta x y s ^ 2)⁻¹ * pdA x s :=
      hp1.mono fun _ h ↦ h.2.2.2.2.1
    have hYt_q : (fun s ↦ swPartialYt (reducedLagrangianLift L_red) (jet3D x y s)) =ᶠ[𝓝 q]
        fun s ↦ pdT y s + f * x s := hp1.mono fun _ h ↦ h.2.2.2.2.2
    refine ⟨?_, ?_⟩
    · simp only [eulerLagrange3DX_def, pdA_def, pdB_def, pdT_def,
        hXa_q.fderiv_eq, hXb_q.fderiv_eq, hXt_q.fderiv_eq, hpx0]
      rw [hpx, redJet_def]; simp only [← pdA_def, ← pdB_def, ← pdT_def]
      have hdp := depth_pressure_identity (g := g) hxq hyq hyq hΔq
      rw [← hhx] at hdp; simp only [swMomentumEqX_def] at hMxq; linarith
    · simp only [eulerLagrange3DY_def, pdA_def, pdB_def, pdT_def,
        hYa_q.fderiv_eq, hYb_q.fderiv_eq, hYt_q.fderiv_eq, hpy0]
      rw [hpy]; simp only [← pdA_def, ← pdB_def, ← pdT_def]
      have hdp := depth_pressure_b_identity (g := g) hxq hyq hΔq
      rw [← hhy] at hdp; simp only [swMomentumEqY_def] at hMyq; linarith
  have hpv := potvortsmoothoneTWO hL_smooth hx hy hΔ
    (hEL_ev.mono fun _ h ↦ h.1) (hEL_ev.mono fun _ h ↦ h.2)
  have hxt_ev : (fun r ↦ redPartialXt L_red (redJet x y r)) =ᶠ[𝓝 p] fun r ↦ pdT x r - (0 : ℝ) :=
    hΔ_ev.mono fun r hΔr ↦ by
      obtain ⟨_, _, _, hpxt, _⟩ := hpartials (redJet x y r) (by simpa [redJet_def] using hΔr)
      dsimp only; rw [hpxt, redJet_def, sub_zero]
  have hyt_ev : (fun r ↦ redPartialYt L_red (redJet x y r)) =ᶠ[𝓝 p]
      fun r ↦ pdT y r + f * (x r, y r).1 :=
    hΔ_ev.mono fun r hΔr ↦ by
      obtain ⟨_, _, _, _, hpyt⟩ := hpartials (redJet x y r) (by simpa [redJet_def] using hΔr)
      dsimp only; rw [hpyt, redJet_def]
  have hdens_ev : (fun q ↦ jacDelta x y q *
        (invDerivY x y (fun r ↦ redPartialXt L_red (redJet x y r)) q -
         invDerivX x y (fun r ↦ redPartialYt L_red (redJet x y r)) q)) =ᶠ[𝓝 p]
      fun q ↦ -swPotentialVorticity f x y q := by
    filter_upwards [hx2.eventually (by decide), hy2.eventually (by decide), hΔ_ev,
      hxt_ev.eventually_nhds, hyt_ev.eventually_nhds] with q hxq hyq hΔq hxtq hytq
    have hxtq' : (fun r ↦ redPartialXt L_red (redJet x y r)) =ᶠ[𝓝 q] fun r ↦ pdT x r - 0 := hxtq
    have hytq' : (fun r ↦ redPartialYt L_red (redJet x y r)) =ᶠ[𝓝 q]
      fun r ↦ pdT y r + f * (x r, y r).1 := hytq
    rw [show invDerivY x y (fun r ↦ redPartialXt L_red (redJet x y r)) q =
        invDerivY x y (fun r ↦ pdT x r - 0) q by
        simp only [invDerivY_def, pdA_def, pdB_def, hxtq'.fderiv_eq],
      show invDerivX x y (fun r ↦ redPartialYt L_red (redJet x y r)) q =
        invDerivX x y (fun r ↦ pdT y r + f * (x r, y r).1) q by
        simp only [invDerivX_def, pdA_def, pdB_def, hytq'.fderiv_eq]]
    have hcurl_lin : fderiv ℝ (fun w : ℝ × ℝ ↦ f * w.1) (x q, y q) (1, 0) +
        fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (x q, y q) (0, 1) = f := by
      simp [((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul f).fderiv]
    exact salmon_pv_density_eq_neg_swPV
      ((differentiable_fst.const_mul f) (x q, y q)) (differentiable_const (0 : ℝ) (x q, y q))
      hcurl_lin (hxq.differentiableAt (by decide)) (hyq.differentiableAt (by decide))
      (by simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hxq)
      (by simpa only [pdT_fun_eq] using diffAt_dirDeriv3D (0, 0, 1) hyq) rfl rfl hΔq
  have hneg : pdT (fun q ↦ -swPotentialVorticity f x y q) p = 0 := by
    simpa only [pdT_def, hdens_ev.fderiv_eq] using hpv
  have hdiff_pv : DifferentiableAt ℝ (swPotentialVorticity f x y) p := by
    rw [show swPotentialVorticity f x y = fun q ↦ (swDepth x y q)⁻¹ *
        (invDerivX x y (dirDeriv3D y (0, 0, 1)) q -
          invDerivY x y (dirDeriv3D x (0, 0, 1)) q + f) from
      funext fun q ↦ by simp only [swPotentialVorticity_def, pdT_fun_eq, one_div]]
    have hh_pos : swDepth x y p ≠ 0 := by simp [swDepth_def, hΔ]
    exact (((contDiffAt_swDepth (n := 2) hx hy hΔ).differentiableAt (by decide)).inv hh_pos).mul
      ((((contDiffAt_invDerivX (n := 1) hx2 hy2 (contDiffAt_dirDeriv3D (0, 0, 1) hy) hΔ).sub
        (contDiffAt_invDerivY (n := 1) hx2 hy2 (contDiffAt_dirDeriv3D (0, 0, 1) hx) hΔ)).add
        (contDiffAt_const (c := f))).differentiableAt one_ne_zero)
  have hdt_neg : pdT (fun q ↦ -swPotentialVorticity f x y q) p =
      -pdT (swPotentialVorticity f x y) p := by
    simpa only [pdT_eq_dirDeriv] using dirDeriv3D_neg (v := (0, 0, 1)) hdiff_pv
  linarith

/-- **Joint Non-Vacuity Witness for Example 1**:
the steady non-constant-depth parabolic shear flow `x(a,b,t) = a / (1 + b^2) - 2 b t`,
`y(a,b,t) = b` with `f = 1`, `g = 1`, `P(x,y) = x / 2`, `R(x,y) = y / 2`, `u = x_t`, and
`v = y_t` satisfies the shallow water momentum equations, potential-form system, all four
Euler–Lagrange equations of Salmon's Lagrangian, and potential vorticity conservation
`D_t Ω = 0` with non-constant `h(a,b,t) = 1 + b^2` and `Ω = 3 / 2 ≠ 0` at `p = (1, 1, 1)`. -/
theorem sw_parabolic_shear_witness :
    let f : ℝ := 1
    let g : ℝ := 1
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 / (1 + q.2.1 ^ 2) - 2 * q.2.1 * q.2.2
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1
    let P : ℝ × ℝ → ℝ := fun z ↦ z.1 / 2
    let R : ℝ × ℝ → ℝ := fun z ↦ z.2 / 2
    let u : ℝ × ℝ × ℝ → ℝ := fun q ↦ -2 * q.2.1
    let v : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let p : ℝ × ℝ × ℝ := (1, 1, 1)
    jacDelta x y p ≠ 0 ∧
    (∀ q, swMomentumEqX g f x y q = 0 ∧ swMomentumEqY g f x y q = 0) ∧
    swPotentialFormSystem g f x y u v p ∧
    (eulerLagrange3D4X (salmonLagrangian g P R) x y u v p = 0 ∧
     eulerLagrange3D4Y (salmonLagrangian g P R) x y u v p = 0 ∧
     eulerLagrange3D4U (salmonLagrangian g P R) x y u v p = 0 ∧
     eulerLagrange3D4V (salmonLagrangian g P R) x y u v p = 0) ∧
    swPotentialVorticity f x y p = 3 / 2 ∧
    pdT (swPotentialVorticity f x y) p = 0 := by
  intro f g x y P R u v p
  have h1b : ∀ b : ℝ, (1 : ℝ) + b ^ 2 ≠ 0 := fun b ↦ by positivity
  have hx_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt x _ q := fun q ↦ by
    have hden : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ (1 + s.2.1 ^ 2)⁻¹) _ q :=
      (hasDerivAt_inv (h1b q.2.1)).comp_hasFDerivAt q
        ((hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2))
    have hfull : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ s.1 * (1 + s.2.1 ^ 2)⁻¹ - 2 * s.2.1 * s.2.2)
        _ q := ((hasFDerivAt_projA q).mul hden).sub
      (((hasFDerivAt_const (2 : ℝ) q).mul (hasFDerivAt_projB q)).mul (hasFDerivAt_projT q))
    have hx_eq : x = fun s : ℝ × ℝ × ℝ ↦ s.1 * (1 + s.2.1 ^ 2)⁻¹ - 2 * s.2.1 * s.2.2 :=
      funext fun s ↦ by dsimp [x]; rw [div_eq_mul_inv]
    exact hx_eq ▸ hfull
  have hxa : ∀ q : ℝ × ℝ × ℝ, pdA x q = (1 + q.2.1 ^ 2)⁻¹ := fun q ↦ by
    simp [pdA_def, (hx_fd q).fderiv]
  have hxb : ∀ q : ℝ × ℝ × ℝ, pdB x q = -(2 * q.1 * q.2.1) / (1 + q.2.1 ^ 2) ^ 2 - 2 * q.2.2 :=
    fun q ↦ by
      simp [pdB_def, (hx_fd q).fderiv]; field_simp [h1b q.2.1]
  have hxt : pdT x = u := funext fun q ↦ by
    simp [pdT_def, (hx_fd q).fderiv, u]
  have hya : ∀ q : ℝ × ℝ × ℝ, pdA y q = 0 := fun q ↦ by
    simp [y, pdA_def, (hasFDerivAt_projB q).fderiv]
  have hyb : ∀ q : ℝ × ℝ × ℝ, pdB y q = 1 := fun q ↦ by
    simp [y, pdB_def, (hasFDerivAt_projB q).fderiv]
  have hyt : pdT y = v := funext fun q ↦ by
    simp [y, pdT_def, v, (hasFDerivAt_projB q).fderiv]
  have hΔ : ∀ q : ℝ × ℝ × ℝ, jacDelta x y q = (1 + q.2.1 ^ 2)⁻¹ := fun q ↦ by
    simp [jacDelta_def, hxa, hxb, hya, hyb]
  have hh_eq : swDepth x y = fun q ↦ 1 + q.2.1 ^ 2 := funext fun q ↦ by
    simp [swDepth_def, hΔ]
  have hha : ∀ q : ℝ × ℝ × ℝ, pdA (swDepth x y) q = 0 := fun q ↦ by
    rw [hh_eq]
    have hfd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ 1 + s.2.1 ^ 2) _ q :=
      (hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2)
    simp [pdA_def, hfd.fderiv]
  have hhb : ∀ q : ℝ × ℝ × ℝ, pdB (swDepth x y) q = 2 * q.2.1 := fun q ↦ by
    rw [hh_eq]
    have hfd : HasFDerivAt (fun s : ℝ × ℝ × ℝ ↦ 1 + s.2.1 ^ 2) _ q :=
      (hasFDerivAt_const (1 : ℝ) q).add ((hasFDerivAt_projB q).pow 2)
    simp [pdB_def, hfd.fderiv]
  have hxtt : ∀ q : ℝ × ℝ × ℝ, pdT (pdT x) q = 0 := fun q ↦ by
    rw [hxt]
    have hfd : HasFDerivAt u _ q := (hasFDerivAt_const (-2 : ℝ) q).mul (hasFDerivAt_projB q)
    simp [pdT_def, hfd.fderiv]
  have hytt : ∀ q : ℝ × ℝ × ℝ, pdT (pdT y) q = 0 := fun q ↦ by
    rw [hyt]; simp [v, pdT_def]
  have hmom : ∀ q, swMomentumEqX g f x y q = 0 ∧ swMomentumEqY g f x y q = 0 := fun q ↦ by
    have hinv_x : invDerivX x y (swDepth x y) q = 0 := by
      simp [invDerivX_def, hha, hhb, hya, hyb]
    have hinv_y : invDerivY x y (swDepth x y) q = 2 * q.2.1 := by
      simp only [invDerivY_def, hha, hhb, hxa, hxb, hΔ]; field_simp [h1b q.2.1]; ring
    refine ⟨?_, ?_⟩
    · simp only [swMomentumEqX_def, hxtt, hinv_x, hyt, v, f, g]; ring
    · simp only [swMomentumEqY_def, hytt, hinv_y, hxt, u, f, g]; ring
  have hΔp : jacDelta x y p ≠ 0 := by rw [hΔ]; norm_num [p]
  have hpf : swPotentialFormSystem g f x y u v p :=
    (swPotentialForm_iff_momentum hxt.symm hyt.symm).mpr (hmom p)
  have hP1 : ContDiffAt ℝ 1 P (x p, y p) := by dsimp [P]; fun_prop
  have hR1 : ContDiffAt ℝ 1 R (x p, y p) := by dsimp [R]; fun_prop
  have hcurl : fderiv ℝ P (x p, y p) (1, 0) + fderiv ℝ R (x p, y p) (0, 1) = f := by
    have hPfd : HasFDerivAt P ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (x p, y p) := by
      simpa [P, div_eq_inv_mul] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
    have hRfd : HasFDerivAt R ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x p, y p) := by
      simpa [R, div_eq_inv_mul] using
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)⁻¹
    rw [hPfd.fderiv, hRfd.fderiv]; simp [f]; norm_num
  have hx3 : ContDiff ℝ 3 x := by
    dsimp [x]
    exact (contDiff_fst.div (contDiff_const.add ((contDiff_fst.comp contDiff_snd).pow 2))
      fun q ↦ h1b q.2.1).sub ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd))
  have hy3 : ContDiff ℝ 3 y := by dsimp [y]; fun_prop
  have hel := (salmon_el_iff_potentialForm (g := g) hP1 hR1 hcurl
    (hx3.contDiffAt.of_le (by decide)) (hy3.contDiffAt.of_le (by decide))
    (by dsimp [u]; fun_prop) (by dsimp [v]; fun_prop) hΔp).mpr hpf
  have huxa : ∀ q, pdA u q = 0 := fun q ↦ by
    have hfd : HasFDerivAt u _ q := (hasFDerivAt_const (-2 : ℝ) q).mul (hasFDerivAt_projB q)
    simp [pdA_def, hfd.fderiv]
  have huxb : ∀ q, pdB u q = -2 := fun q ↦ by
    have hfd : HasFDerivAt u _ q := (hasFDerivAt_const (-2 : ℝ) q).mul (hasFDerivAt_projB q)
    simp [pdB_def, hfd.fderiv]
  have hpv_eq : swPotentialVorticity f x y p = 3 / 2 := by
    have hvx : invDerivX x y (pdT y) p = 0 := by rw [hyt]; simp [invDerivX_def, v, pdA_def, pdB_def]
    have huy : invDerivY x y (pdT x) p = -2 := by
      rw [hxt]; simp only [invDerivY_def, huxa, huxb, hxa, hxb, hΔ]
      field_simp [h1b p.2.1]; ring
    simp only [swPotentialVorticity_def, hvx, huy, hh_eq, f, p]; norm_num
  have hcons := swPotentialVorticity_conserved (g := g) (f := f) hx3.contDiffAt hy3.contDiffAt hΔp
    (Eventually.of_forall fun q ↦ (hmom q).1) (Eventually.of_forall fun q ↦ (hmom q).2)
  exact ⟨hΔp, hmom, hpf, hel, hpv_eq, hcons⟩

end RotatingShallowWater

end Papers.arxiv_2304_10913
