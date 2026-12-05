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

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Papers.arxiv_2304_10913.SmoothPotentialVorticity
public import Papers.arxiv_2304_10913.FiniteElement1D

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# 2D Finite Element Potential Vorticity Definitions and Calculus Helpers

Definitions, infinitesimal relabelling criterion, and reusable calculus, continuity,
integration, and facet-jump lemmas supporting Section 3 of Elizabeth L. Mansfield, *On discrete
analogues of potential vorticity for variational shallow water systems* (`arXiv:2304.10913v2`,
`PotVortPrePr-FEMv2.tex` lines 503–546), proved unconditionally under standard Lean axioms:

1. **Streamfunction Relabelling Infinitesimals and Off-Shell Criterion (lines 504–512)**:
   Label partial derivatives `labelPartialA`, `labelPartialB`, divergence-free property
   `∂_a ξ^a + ∂_b ξ^b = 0` for `ξ^a = ∂_b φ`, `ξ^b = -∂_a φ` (repairing line 512's sign typo
   `-∂_a φ = φ_a`), and off-shell vanishing of `noetherCrit3D` for `reducedLagrangianLift L_red`.
2. **Space-Time Finite Element Integrands and Facet Jumps (lines 513–521)**:
   Canonical space-time embedding `embed2DT`, relabelling tangent field `relabellingTangent2D`,
   repaired Hamiltonian density `reducedHamDensity` (`L - Δ ∂L/∂Δ`), elementwise residual and
   momentum integrands `fePVResidualIntegrand`, `fePVMomentumIntegrand`, and oriented facet jump
   `orientedFacetJump`.
3. **Reusable Calculus, Integration, and Facet-Jump API**:
   `ContDiff` and continuity propagation for partial derivatives and reduced-Lagrangian lifts,
   compact simplex/face integrability and parametric integral continuity, derivative identities
   along `embed2DT`, and interior facet jump cancellation `sum_facet_orientedFacetJump_eq`.

## Main declarations

* `Papers.arxiv_2304_10913.labelPartialA`, `Papers.arxiv_2304_10913.labelPartialB`,
  `Papers.arxiv_2304_10913.relabelling_infinitesimals_divergence_free`,
  `Papers.arxiv_2304_10913.relabelling_noetherCrit3D_eq_zero`.
* `Papers.arxiv_2304_10913.embed2DT`, `Papers.arxiv_2304_10913.relabellingTangent2D`,
  `Papers.arxiv_2304_10913.reducedHamDensity`,
  `Papers.arxiv_2304_10913.fePVResidualIntegrand`,
  `Papers.arxiv_2304_10913.fePVMomentumIntegrand`,
  `Papers.arxiv_2304_10913.orientedFacetJump`.
* `Papers.arxiv_2304_10913.sum_facet_orientedFacetJump_eq`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 504–512: `labelPartialA`, `labelPartialB`, `relabelling_infinitesimals_divergence_free`,
    `relabelling_noetherCrit3D_eq_zero`.
  * Lines 513–521: `embed2DT`, `relabellingTangent2D`, `reducedHamDensity`,
    `fePVResidualIntegrand`, `fePVMomentumIntegrand`, `orientedFacetJump`,
    `sum_facet_orientedFacetJump_eq`.

## Formalization Notes

* Line 512 (`PotVortPrePr-FEMv2.tex`): prints `ξ^b = -∂_a φ = φ_a`; repaired to `-∂_a φ = -φ_a`
  in `relabelling_infinitesimals_divergence_free`.
* Lines 519, 541 (`PotVortPrePr-FEMv2.tex`): the spatial facet jump integrand writes
  `[[L + Δ ∂L/∂Δ]]`; repaired to `[[L - Δ ∂L/∂Δ]]` via `reducedHamDensity`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Particle Relabelling Infinitesimals & Off-Shell Criterion (L504–512) -/

section RelabellingInfinitesimals

/-- First spatial label partial derivative `∂φ/∂a` for `φ : ℝ × ℝ → ℝ`. -/
noncomputable def labelPartialA (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ z (1, 0)

/-- Second spatial label partial derivative `∂φ/∂b` for `φ : ℝ × ℝ → ℝ`. -/
noncomputable def labelPartialB (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ z (0, 1)

lemma labelPartialA_def (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    labelPartialA φ z = fderiv ℝ φ z (1, 0) := by rfl

lemma labelPartialB_def (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    labelPartialB φ z = fderiv ℝ φ z (0, 1) := by rfl

lemma hasFDerivAt_projAB (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
  (hasFDerivAt_projA p).prodMk (hasFDerivAt_projB p)

/-- **Divergence-free particle relabelling infinitesimals** (L505, L512):
for `φ : ℝ × ℝ → ℝ` twice continuously differentiable at `(a, b)`, setting
`ξ^a(a, b, t) = ∂_b φ(a, b)` and `ξ^b(a, b, t) = -∂_a φ(a, b)` (repairing L512's sign typo
`-∂_a φ = φ_a`) satisfies `∂_a ξ^a + ∂_b ξ^b = 0`. -/
theorem relabelling_infinitesimals_divergence_free {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ (p.1, p.2.1)) :
    pdA (fun q ↦ labelPartialB φ (q.1, q.2.1)) p +
      pdB (fun q ↦ -labelPartialA φ (q.1, q.2.1)) p = 0 := by
  let z₀ : ℝ × ℝ := (p.1, p.2.1)
  have hfd := (hφ.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hcomp : ∀ v : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ φ (q.1, q.2.1) v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          ((fderiv ℝ (fderiv ℝ φ) z₀).comp
            ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p := fun v ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
      (hfd.hasFDerivAt.comp p (hasFDerivAt_projAB p))
  have hcA := hcomp (0, 1)
  have hcB := (hcomp (1, 0)).neg
  have hsymm := hφ.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  rw [pdA_def, pdB_def,
    show (fun q : ℝ × ℝ × ℝ ↦ labelPartialB φ (q.1, q.2.1)) =
      fun q ↦ fderiv ℝ φ (q.1, q.2.1) (0, 1) from funext fun q ↦ labelPartialB_def φ _,
    show (fun q : ℝ × ℝ × ℝ ↦ -labelPartialA φ (q.1, q.2.1)) =
      -(fun q ↦ fderiv ℝ φ (q.1, q.2.1) (1, 0)) from
      funext fun q ↦ by simp [labelPartialA_def],
    hcA.fderiv, hcB.fderiv]
  simp [z₀, hsymm]

/-- **Off-shell infinitesimal criterion for relabelling-invariant Lagrangians** (L504–512):
for any reduced Lagrangian `L = reducedLagrangianLift L_red` and any time-independent spatial
relabelling generator `(ξ^a, ξ^b, 0, 0, 0)` satisfying `∂_a ξ^a + ∂_b ξ^b = 0` and
`∂_t ξ^a = ∂_t ξ^b = 0`, `noetherCrit3D` vanishes identically without assuming the Euler–Lagrange
equations. -/
theorem relabelling_noetherCrit3D_eq_zero {L_red : RedLagSpace → ℝ} {x y ξa ξb : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hL : DifferentiableAt ℝ L_red (redJet x y p))
    (hdiv : pdA ξa p + pdB ξb p = 0)
    (htA : pdT ξa p = 0) (htB : pdT ξb p = 0) :
    noetherCrit3D (reducedLagrangianLift L_red) ξa ξb 0 0 0 x y p = 0 := by
  obtain ⟨ha, hb, ht, _, _, hxa, hxb, _, hya, hyb, _⟩ := reduced_lagrangian_partials hL
  rw [noetherCrit3D_def, ha, hb, ht, hxa, hxb, hya, hyb, reducedLagrangianLift_jet3D,
    (by simp [pdA_def] : pdA (0 : ℝ × ℝ × ℝ → ℝ) p = 0),
    (by simp [pdB_def] : pdB (0 : ℝ × ℝ × ℝ → ℝ) p = 0),
    (by simp [pdT_def] : pdT (0 : ℝ × ℝ × ℝ → ℝ) p = 0), htA, htB]
  simp only [Pi.zero_apply]
  linear_combination (L_red (redJet x y p) -
    (pdA x p * pdB y p - pdB x p * pdA y p) * redPartialDelta L_red (redJet x y p)) * hdiv

end RelabellingInfinitesimals

/-! ### 2. 2D Space-Time Integrands & Facet Jump Definitions -/

section FiniteElementPVDefs

/-- Canonical embedding of spatial label coordinates `z = (a, b) ∈ EuclideanSpace ℝ (Fin 2)`
and time `t : ℝ` into `(a, b, t) : ℝ × ℝ × ℝ`. -/
def embed2DT (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ × ℝ × ℝ :=
  (z 0, z 1, t)

lemma embed2DT_def (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    embed2DT z t = (z 0, z 1, t) := by rfl

/-- Particle relabelling tangent vector field `(ξ^a, ξ^b) = (∂_b φ, -∂_a φ)` on
`EuclideanSpace ℝ (Fin 2)`, satisfying `⟪relabellingTangent2D φ z, n⟫ = ∂_b φ n_0 - ∂_a φ n_1`
along outward unit normal `n = (n_0, n_1)`. -/
noncomputable def relabellingTangent2D (φ : ℝ × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![labelPartialB φ (z 0, z 1), -labelPartialA φ (z 0, z 1)]

lemma relabellingTangent2D_def (φ : ℝ × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    relabellingTangent2D φ z =
      WithLp.toLp 2 ![labelPartialB φ (z 0, z 1), -labelPartialA φ (z 0, z 1)] := by rfl

@[simp]
lemma inner_relabellingTangent2D (φ : ℝ × ℝ → ℝ) (z n : EuclideanSpace ℝ (Fin 2)) :
    ⟪relabellingTangent2D φ z, n⟫ =
      labelPartialB φ (z 0, z 1) * n 0 - labelPartialA φ (z 0, z 1) * n 1 := by
  rw [relabellingTangent2D_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct]
  ring

/-- Repaired Hamiltonian density `H = L - Δ ∂L/∂Δ` (repairing L519/541's `+ Δ ∂L/∂Δ` sign). -/
noncomputable def reducedHamDensity (L_red : RedLagSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ) : ℝ :=
  L_red (redJet x y q) - jacDelta x y q * redPartialDelta L_red (redJet x y q)

lemma reducedHamDensity_def (L_red : RedLagSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ) :
    reducedHamDensity L_red x y q =
      L_red (redJet x y q) - jacDelta x y q * redPartialDelta L_red (redJet x y q) := by rfl

/-- Elementwise Euler–Lagrange residual integrand
`(φ_a x_b - φ_b x_a) E^x + (φ_a y_b - φ_b y_a) E^y` in `\label{mainFEPV}` and `\label{mainFEPV2}`.
-/
noncomputable def fePVResidualIntegrand (L_red : RedLagSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ)
    (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
      eulerLagrange3DX (reducedLagrangianLift L_red) x y q +
    (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
      eulerLagrange3DY (reducedLagrangianLift L_red) x y q

lemma fePVResidualIntegrand_def (L_red : RedLagSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ)
    (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    fePVResidualIntegrand L_red x y φ q =
      (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
          eulerLagrange3DX (reducedLagrangianLift L_red) x y q +
        (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
          eulerLagrange3DY (reducedLagrangianLift L_red) x y q := by rfl

/-- Elementwise momentum density integrand
`(φ_a x_b - φ_b x_a) ∂L/∂x_t + (φ_a y_b - φ_b y_a) ∂L/∂y_t` in `\label{mainFEPV}` and
`\label{mainFEPV2}`. -/
noncomputable def fePVMomentumIntegrand (L_red : RedLagSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ)
    (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
      redPartialXt L_red (redJet x y q) +
    (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
      redPartialYt L_red (redJet x y q)

lemma fePVMomentumIntegrand_def (L_red : RedLagSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ)
    (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    fePVMomentumIntegrand L_red x y φ q =
      (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
          redPartialXt L_red (redJet x y q) +
        (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
          redPartialYt L_red (redJet x y q) := by rfl

/-- Oriented facet jump `⟦H⟧_{T, i}(z, t)` on a conforming 2D simplicial mesh:
equals `(H_T(z, t) - H_{T'}(z, t)) / 2` on interior facets `(T, i)` shared with partner
`(T', i') = hmesh.interiorPartner (T, i)` (so summing over both sides yields the full oriented
jump `H_T - H_{T'}`), and `H_T(z, t)` on boundary facets. -/
noncomputable def orientedFacetJump
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (H : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (i : Fin 3)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  @ite _ ((T, i) ∈ FiniteElement.interiorMeshFacets Ω mesh) (Classical.dec _)
    ((H T (embed2DT z t) - H (hmesh.interiorPartner (T, i)).1 (embed2DT z t)) / 2)
    (H T (embed2DT z t))

lemma orientedFacetJump_def
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (H : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (i : Fin 3)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orientedFacetJump hmesh H T i z t =
      @ite _ ((T, i) ∈ FiniteElement.interiorMeshFacets Ω mesh) (Classical.dec _)
        ((H T (embed2DT z t) - H (hmesh.interiorPartner (T, i)).1 (embed2DT z t)) / 2)
        (H T (embed2DT z t)) := by rfl

end FiniteElementPVDefs

/-! ### 3. Calculus, Integration, and Facet-Jump Helpers -/

section CalculusHelpers

lemma contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (v : E) :
    ContDiff ℝ n (fun x ↦ fderiv ℝ f x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (m := (n : WithTop ℕ∞)) le_rfl)

lemma contDiff_pdA {n : ℕ} {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (pdA f) := (funext (pdA_def f)).symm ▸ contDiff_fderiv_apply hf (1, 0, 0)

lemma contDiff_pdB {n : ℕ} {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (pdB f) := (funext (pdB_def f)).symm ▸ contDiff_fderiv_apply hf (0, 1, 0)

lemma contDiff_pdT {n : ℕ} {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (pdT f) := (funext (pdT_def f)).symm ▸ contDiff_fderiv_apply hf (0, 0, 1)

lemma contDiff_labelPartialA {n : ℕ} {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (n + 1 : ℕ) φ) :
    ContDiff ℝ n (labelPartialA φ) :=
  (funext (labelPartialA_def φ)).symm ▸ contDiff_fderiv_apply hφ (1, 0)

lemma contDiff_labelPartialB {n : ℕ} {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (n + 1 : ℕ) φ) :
    ContDiff ℝ n (labelPartialB φ) :=
  (funext (labelPartialB_def φ)).symm ▸ contDiff_fderiv_apply hφ (0, 1)

lemma contDiff_jacDelta {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ}
    (hx : ContDiff ℝ (n + 1 : ℕ) x) (hy : ContDiff ℝ (n + 1 : ℕ) y) :
    ContDiff ℝ n (jacDelta x y) := by
  rw [funext (jacDelta_def x y)]
  exact ((contDiff_pdA hx).mul (contDiff_pdB hy)).sub ((contDiff_pdB hx).mul (contDiff_pdA hy))

lemma contDiff_redJet {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ}
    (hx : ContDiff ℝ (n + 1 : ℕ) x) (hy : ContDiff ℝ (n + 1 : ℕ) y) :
    ContDiff ℝ n (redJet x y) := by
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
  rw [funext (redJet_def x y)]
  exact (hx.of_le hle).prodMk ((hy.of_le hle).prodMk
    ((contDiff_jacDelta hx hy).prodMk ((contDiff_pdT hx).prodMk (contDiff_pdT hy))))

lemma contDiff_redPartialX {n : ℕ} {L_red : RedLagSpace → ℝ}
    (hL : ContDiff ℝ (n + 1 : ℕ) L_red) : ContDiff ℝ n (redPartialX L_red) :=
  (funext (redPartialX_def L_red)).symm ▸ contDiff_fderiv_apply hL (1, 0, 0, 0, 0)

lemma contDiff_redPartialY {n : ℕ} {L_red : RedLagSpace → ℝ}
    (hL : ContDiff ℝ (n + 1 : ℕ) L_red) : ContDiff ℝ n (redPartialY L_red) :=
  (funext (redPartialY_def L_red)).symm ▸ contDiff_fderiv_apply hL (0, 1, 0, 0, 0)

lemma contDiff_redPartialDelta {n : ℕ} {L_red : RedLagSpace → ℝ}
    (hL : ContDiff ℝ (n + 1 : ℕ) L_red) : ContDiff ℝ n (redPartialDelta L_red) :=
  (funext (redPartialDelta_def L_red)).symm ▸ contDiff_fderiv_apply hL (0, 0, 1, 0, 0)

lemma contDiff_redPartialXt {n : ℕ} {L_red : RedLagSpace → ℝ}
    (hL : ContDiff ℝ (n + 1 : ℕ) L_red) : ContDiff ℝ n (redPartialXt L_red) :=
  (funext (redPartialXt_def L_red)).symm ▸ contDiff_fderiv_apply hL (0, 0, 0, 1, 0)

lemma contDiff_redPartialYt {n : ℕ} {L_red : RedLagSpace → ℝ}
    (hL : ContDiff ℝ (n + 1 : ℕ) L_red) : ContDiff ℝ n (redPartialYt L_red) :=
  (funext (redPartialYt_def L_red)).symm ▸ contDiff_fderiv_apply hL (0, 0, 0, 0, 1)

lemma contDiff_reducedHamDensity {n : ℕ} {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ (n + 1 : ℕ) L_red)
    (hx : ContDiff ℝ (n + 1 : ℕ) x) (hy : ContDiff ℝ (n + 1 : ℕ) y) :
    ContDiff ℝ n (reducedHamDensity L_red x y) := by
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
  rw [funext (reducedHamDensity_def L_red x y)]
  exact ((hL.of_le hle).comp (contDiff_redJet hx hy)).sub
    ((contDiff_jacDelta hx hy).mul ((contDiff_redPartialDelta hL).comp (contDiff_redJet hx hy)))

lemma contDiff_fePVMomentumIntegrand {n : ℕ} {L_red : RedLagSpace → ℝ}
    {x y : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ (n + 1 : ℕ) L_red)
    (hx : ContDiff ℝ (n + 1 : ℕ) x) (hy : ContDiff ℝ (n + 1 : ℕ) y)
    (hφ : ContDiff ℝ (n + 1 : ℕ) φ) :
    ContDiff ℝ n (fePVMomentumIntegrand L_red x y φ) := by
  have hpAB : ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hφa := (contDiff_labelPartialA hφ).comp hpAB
  have hφb := (contDiff_labelPartialB hφ).comp hpAB
  rw [funext (fePVMomentumIntegrand_def L_red x y φ)]
  exact ((hφa.mul (contDiff_pdB hx)).sub (hφb.mul (contDiff_pdA hx))).mul
      ((contDiff_redPartialXt hL).comp (contDiff_redJet hx hy)) |>.add
    (((hφa.mul (contDiff_pdB hy)).sub (hφb.mul (contDiff_pdA hy))).mul
      ((contDiff_redPartialYt hL).comp (contDiff_redJet hx hy)))

lemma swPartials_reducedLagrangianLift {L_red : RedLagSpace → ℝ}
    {x y : ℝ × ℝ × ℝ → ℝ} (hL : ∀ q, DifferentiableAt ℝ L_red (redJet x y q)) :
    (fun q ↦ swPartialXa (reducedLagrangianLift L_red) (jet3D x y q)) =
      pdB y * (redPartialDelta L_red ∘ redJet x y) ∧
    (fun q ↦ swPartialXb (reducedLagrangianLift L_red) (jet3D x y q)) =
      (-pdA y) * (redPartialDelta L_red ∘ redJet x y) ∧
    (fun q ↦ swPartialXt (reducedLagrangianLift L_red) (jet3D x y q)) =
      redPartialXt L_red ∘ redJet x y ∧
    (fun q ↦ swPartialYa (reducedLagrangianLift L_red) (jet3D x y q)) =
      (-pdB x) * (redPartialDelta L_red ∘ redJet x y) ∧
    (fun q ↦ swPartialYb (reducedLagrangianLift L_red) (jet3D x y q)) =
      pdA x * (redPartialDelta L_red ∘ redJet x y) ∧
    (fun q ↦ swPartialYt (reducedLagrangianLift L_red) (jet3D x y q)) =
      redPartialYt L_red ∘ redJet x y :=
  ⟨funext fun q ↦ (reduced_lagrangian_partials (hL q)).2.2.2.2.2.1,
   funext fun q ↦ (reduced_lagrangian_partials (hL q)).2.2.2.2.2.2.1,
   funext fun q ↦ (reduced_lagrangian_partials (hL q)).2.2.2.2.2.2.2.1,
   funext fun q ↦ (reduced_lagrangian_partials (hL q)).2.2.2.2.2.2.2.2.1,
   funext fun q ↦ (reduced_lagrangian_partials (hL q)).2.2.2.2.2.2.2.2.2.1,
   funext fun q ↦ (reduced_lagrangian_partials (hL q)).2.2.2.2.2.2.2.2.2.2⟩

lemma continuous_fePVResidualIntegrand {L_red : RedLagSpace → ℝ}
    {x y : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 2 L_red) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hφ : ContDiff ℝ 2 φ) :
    Continuous (fePVResidualIntegrand L_red x y φ) := by
  have hpAB : Continuous (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hL_d : ∀ q, DifferentiableAt ℝ L_red (redJet x y q) :=
    fun q ↦ hL.differentiable (by decide) _
  obtain ⟨hxa, hxb, hxt, hya, hyb, hyt⟩ := swPartials_reducedLagrangianLift hL_d
  have hELx_eq : (fun q ↦ eulerLagrange3DX (reducedLagrangianLift L_red) x y q) =
      (redPartialX L_red ∘ redJet x y) - pdA (pdB y * (redPartialDelta L_red ∘ redJet x y)) -
        pdB ((-pdA y) * (redPartialDelta L_red ∘ redJet x y)) -
        pdT (redPartialXt L_red ∘ redJet x y) := by
    ext q
    simp only [eulerLagrange3DX_def, Pi.sub_apply, Function.comp_apply,
      (reduced_lagrangian_partials (hL_d q)).2.2.2.1, hxa, hxb, hxt]
  have hELy_eq : (fun q ↦ eulerLagrange3DY (reducedLagrangianLift L_red) x y q) =
      (redPartialY L_red ∘ redJet x y) - pdA ((-pdB x) * (redPartialDelta L_red ∘ redJet x y)) -
        pdB (pdA x * (redPartialDelta L_red ∘ redJet x y)) -
        pdT (redPartialYt L_red ∘ redJet x y) := by
    ext q
    simp only [eulerLagrange3DY_def, Pi.sub_apply, Function.comp_apply,
      (reduced_lagrangian_partials (hL_d q)).2.2.2.2.1, hya, hyb, hyt]
  have hpΔ := (contDiff_redPartialDelta hL (n := 1)).comp (contDiff_redJet hx hy (n := 1))
  have hELx_c : Continuous (fun q ↦ eulerLagrange3DX (reducedLagrangianLift L_red) x y q) := by
    rw [hELx_eq]
    exact (((((contDiff_redPartialX hL (n := 1)).comp
      (contDiff_redJet hx hy (n := 1))).continuous).sub
      (contDiff_pdA ((contDiff_pdB hy).mul hpΔ)).continuous).sub
      (contDiff_pdB ((contDiff_pdA hy).neg.mul hpΔ)).continuous).sub
      (contDiff_pdT ((contDiff_redPartialXt hL (n := 1)).comp
        (contDiff_redJet hx hy (n := 1)))).continuous
  have hELy_c : Continuous (fun q ↦ eulerLagrange3DY (reducedLagrangianLift L_red) x y q) := by
    rw [hELy_eq]
    exact (((((contDiff_redPartialY hL (n := 1)).comp
      (contDiff_redJet hx hy (n := 1))).continuous).sub
      (contDiff_pdA ((contDiff_pdB hx).neg.mul hpΔ)).continuous).sub
      (contDiff_pdB ((contDiff_pdA hx).mul hpΔ)).continuous).sub
      (contDiff_pdT ((contDiff_redPartialYt hL (n := 1)).comp
        (contDiff_redJet hx hy (n := 1)))).continuous
  rw [(funext (fePVResidualIntegrand_def L_red x y φ) : fePVResidualIntegrand L_red x y φ = _)]
  have hφa := (contDiff_labelPartialA hφ (n := 1)).continuous.comp hpAB
  have hφb := (contDiff_labelPartialB hφ (n := 1)).continuous.comp hpAB
  exact ((hφa.mul (contDiff_pdB hx (n := 1)).continuous).sub
      (hφb.mul (contDiff_pdA hx (n := 1)).continuous)).mul hELx_c |>.add
    (((hφa.mul (contDiff_pdB hy (n := 1)).continuous).sub
      (hφb.mul (contDiff_pdA hy (n := 1)).continuous)).mul hELy_c)

lemma continuous_relabellingTangent2D {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (relabellingTangent2D φ) := by
  have heq : relabellingTangent2D φ = fun z : EuclideanSpace ℝ (Fin 2) ↦
      labelPartialB φ (z 0, z 1) • EuclideanSpace.single 0 1 -
        labelPartialA φ (z 0, z 1) • EuclideanSpace.single 1 1 := by
    ext z c; fin_cases c <;> simp [relabellingTangent2D_def]
  rw [heq]
  have hp : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (((contDiff_labelPartialB hφ (n := 1)).continuous.comp hp).smul continuous_const).sub
    (((contDiff_labelPartialA hφ (n := 1)).continuous.comp hp).smul continuous_const)

lemma integrableOn_closedInterior_of_continuous
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    IntegrableOn g T.closedInterior volume :=
  hg.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior T)

lemma integrableOn_simplexFace_of_continuous
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (i : Fin 3)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    IntegrableOn g (FiniteElement.simplexFace T i) μHE[1] := by
  let μ₀ := (μHE[1]).restrict (FiniteElement.simplexFace T i)
  have : IsFiniteMeasure μ₀ :=
    ⟨by simp [μ₀, FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  have h := hg.continuousOn.integrableOn_compact (μ := μ₀)
    (FiniteElement.isCompact_simplexFace T i)
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at h

lemma continuous_setIntegral_compact
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure (μ.restrict K)]
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ g p.1 p.2)) :
    Continuous (fun t ↦ ∫ z in K, g t z ∂μ) := by
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod hK).exists_bound_of_continuousOn
      hg.continuousOn
  have hμK : μ K ≠ ⊤ := by
    have h1 := (measure_lt_top (μ.restrict K) univ).ne
    rwa [Measure.restrict_apply_univ] at h1
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ max M 0)
    (Eventually.of_forall fun t ↦
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrableOn_const hμK)
    (Eventually.of_forall fun z ↦ (hg.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
  rw [ae_restrict_iff' hK.measurableSet]
  exact Eventually.of_forall fun z hz ↦ (hM (t, z) ⟨ht, hz⟩).trans (le_max_left M 0)

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have h1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      convert IntervalIntegrable.sum s h1 using 1; ext t; simp
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum, ih h1]

lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {α : Type*} {l : Filter α}
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_finset_sum {ι : Type*} (s : Finset ι) {α : Type*} [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma hasFDerivAt_embed2DT_space (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ embed2DT w t)
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).prod
        (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).prod
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) z := by
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ embed2DT w t) =
      fun w ↦ (w 0, w 1, t) := funext fun w ↦ embed2DT_def w t
  rw [heq]
  exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.prodMk
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.prodMk
      (hasFDerivAt_const t z))

lemma fderiv_comp_embed2DT_single {g : ℝ × ℝ × ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hg : DifferentiableAt ℝ g (embed2DT z t))
    (i : Fin 2) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ g (embed2DT w t)) z
      (EuclideanSpace.single i 1) =
      if i = 0 then pdA g (embed2DT z t) else pdB g (embed2DT z t) := by
  have hc := hg.hasFDerivAt.comp z (hasFDerivAt_embed2DT_space t z)
  change (fderiv ℝ (g ∘ fun w ↦ embed2DT w t) z) (EuclideanSpace.single i 1) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  fin_cases i
  · simp [pdA_def]
  · simp [pdB_def]

lemma hasDerivAt_comp_embed2DT {g : ℝ × ℝ × ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hg : DifferentiableAt ℝ g (embed2DT z t)) :
    HasDerivAt (fun s : ℝ ↦ g (embed2DT z s)) (pdT g (embed2DT z t)) t := by
  have he : HasDerivAt (fun s : ℝ ↦ embed2DT z s) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (z 0)).prodMk ((hasDerivAt_const t (z 1)).prodMk (hasDerivAt_id t))
  refine (hg.hasFDerivAt.comp_hasDerivAt t he).congr_deriv ?_; simp [pdT_def]

lemma deriv_comp_embed2DT {g : ℝ × ℝ × ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hg : DifferentiableAt ℝ g (embed2DT z t)) :
    deriv (fun s : ℝ ↦ g (embed2DT z s)) t = pdT g (embed2DT z t) :=
  (hasDerivAt_comp_embed2DT hg).deriv

lemma contDiff_comp_embed2DT_space {n : ℕ} {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ n g) (t : ℝ) :
    ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (embed2DT z t)) :=
  hg.comp ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
      contDiff_const))

lemma contDiff_comp_embed2DT_uncurry {n : ℕ} {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ g (embed2DT p.2 p.1)) :=
  hg.comp (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd).prodMk
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd).prodMk contDiff_fst))

lemma pdA_eq_of_hasDerivAt {f : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ} {v : ℝ}
    (hf : DifferentiableAt ℝ f q) (hd : HasDerivAt (fun s : ℝ ↦ f (s, q.2.1, q.2.2)) v q.1) :
    pdA f q = v := by
  have he : HasDerivAt (fun s : ℝ ↦ ((s, q.2.1, q.2.2) : ℝ × ℝ × ℝ)) (1, 0, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2))
  exact ((hf.hasFDerivAt.comp_hasDerivAt q.1 he).congr_deriv (by simp [pdA_def])).unique hd

lemma pdB_eq_of_hasDerivAt {f : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ} {v : ℝ}
    (hf : DifferentiableAt ℝ f q) (hd : HasDerivAt (fun s : ℝ ↦ f (q.1, s, q.2.2)) v q.2.1) :
    pdB f q = v := by
  have he : HasDerivAt (fun s : ℝ ↦ ((q.1, s, q.2.2) : ℝ × ℝ × ℝ)) (0, 1, 0) q.2.1 :=
    (hasDerivAt_const q.2.1 q.1).prodMk
      ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
  exact ((hf.hasFDerivAt.comp_hasDerivAt q.2.1 he).congr_deriv (by simp [pdB_def])).unique hd

lemma pdT_eq_of_hasDerivAt {f : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ} {v : ℝ}
    (hf : DifferentiableAt ℝ f q) (hd : HasDerivAt (fun s : ℝ ↦ f (q.1, q.2.1, s)) v q.2.2) :
    pdT f q = v := by
  have he : HasDerivAt (fun s : ℝ ↦ ((q.1, q.2.1, s) : ℝ × ℝ × ℝ)) (0, 0, 1) q.2.2 :=
    (hasDerivAt_const q.2.2 q.1).prodMk
      ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
  exact ((hf.hasFDerivAt.comp_hasDerivAt q.2.2 he).congr_deriv (by simp [pdT_def])).unique hd

lemma pdT_of_indep {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (q : ℝ × ℝ × ℝ) :
    pdT (fun r : ℝ × ℝ × ℝ ↦ f (r.1, r.2.1)) q = 0 := by
  have hp : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1)) q :=
    differentiableAt_fst.prodMk (differentiableAt_fst.comp q differentiableAt_snd)
  exact pdT_eq_of_hasDerivAt ((hf (q.1, q.2.1)).comp q hp)
    (hasDerivAt_const q.2.2 (f (q.1, q.2.1)))

lemma sum_facet_orientedFacetJump_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {H : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ} (t : ℝ)
    (hH : ∀ T ∈ mesh, Continuous (fun z ↦ H T (embed2DT z t)))
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v) :
    ∑ T ∈ mesh, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          orientedFacetJump hmesh H T i z t *
            ⟪v z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1] =
      ∑ T ∈ mesh, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          H T (embed2DT z t) *
            ⟪v z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1] := by
  have hint_face : ∀ S R, R ∈ mesh → ∀ (i : Fin 3) (n : EuclideanSpace ℝ (Fin 2)),
      IntegrableOn (fun z ↦ H R (embed2DT z t) * ⟪v z, n⟫)
        (FiniteElement.simplexFace S i) μHE[1] := fun S R hR i _ ↦
    integrableOn_simplexFace_of_continuous S i ((hH R hR).mul (hv.inner continuous_const))
  rw [FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh
        (fun p ↦ ∫ z in FiniteElement.simplexFace p.1 p.2,
          orientedFacetJump hmesh H p.1 p.2 z t *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1]),
      FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh
        (fun p ↦ ∫ z in FiniteElement.simplexFace p.1 p.2,
          H p.1 (embed2DT z t) *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1])]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦
      setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun z _ ↦ by
        simp [orientedFacetJump_def, Finset.disjoint_left.mp
          (FiniteElement.disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh) hp]
  · set S := ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      ∫ z in FiniteElement.simplexFace p.1 p.2,
        H p.1 (embed2DT z t) * ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1]
    have hsplit : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
        ∫ z in FiniteElement.simplexFace p.1 p.2,
          orientedFacetJump hmesh H p.1 p.2 z t *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1] =
        (S - ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
          ∫ z in FiniteElement.simplexFace p.1 p.2,
            H (hmesh.interiorPartner p).1 (embed2DT z t) *
              ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1]) / 2 := by
      rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hq1 : (hmesh.interiorPartner p).1 ∈ mesh :=
        (FiniteElement.mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1
      rw [← integral_div, ← integral_div, ← integral_sub
        ((hint_face p.1 p.1 (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1 p.2 _).div_const 2)
        ((hint_face p.1 (hmesh.interiorPartner p).1 hq1 p.2 _).div_const 2)]
      refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun z _ ↦ ?_
      simp only [orientedFacetJump_def, hp, ↓reduceIte]; ring
    have hbij : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
        ∫ z in FiniteElement.simplexFace p.1 p.2,
          H (hmesh.interiorPartner p).1 (embed2DT z t) *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1] = -S := by
      have hinv : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
          ∫ z in FiniteElement.simplexFace (hmesh.interiorPartner p).1
              (hmesh.interiorPartner p).2,
            H (hmesh.interiorPartner p).1 (embed2DT z t) *
              ⟪v z, FiniteElement.simplexOutwardNormal (hmesh.interiorPartner p).1
                (hmesh.interiorPartner p).2⟫ ∂μHE[1] = S :=
        Finset.sum_nbij hmesh.interiorPartner (fun _ hp ↦ (hmesh.interiorPartner_spec hp).1)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have := congrArg hmesh.interiorPartner heq
            rwa [hmesh.interiorPartner_interiorPartner hp₁,
              hmesh.interiorPartner_interiorPartner hp₂] at this)
          (fun q hq ↦ ⟨hmesh.interiorPartner q, (hmesh.interiorPartner_spec hq).1,
            hmesh.interiorPartner_interiorPartner hq⟩) fun _ _ ↦ rfl
      rw [← hinv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨_, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
      rw [← hface, hnorm, ← integral_neg]
      exact setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun z _ ↦ by
        simp [inner_neg_right]
    rw [hsplit, hbij]; ring

end CalculusHelpers

end Papers.arxiv_2304_10913
