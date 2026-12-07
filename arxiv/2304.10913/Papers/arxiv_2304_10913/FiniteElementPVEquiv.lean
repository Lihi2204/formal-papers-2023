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

public import Papers.arxiv_2304_10913.FiniteElementPV

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weak-Form Equivalence with Strong Potential Vorticity Conservation & Non-Vacuity Witness

Formalization of the weak-to-strong equivalence and joint non-vacuity witness from Section 3 of
Elizabeth L. Mansfield, *On discrete analogues of potential vorticity for variational shallow
water systems* (`arXiv:2304.10913v1`, `PotVortPrePr-FEMv2.tex` lines 543–546), proved
unconditionally under standard Lean axioms:

1. **Weak-Form Equivalence with Strong Potential Vorticity Conservation (lines 543–545)**:
   On strong Euler–Lagrange solutions with zero facet jumps, `\label{mainFEPV2}` against smooth
   compactly supported test functions on `interior T.closedInterior` holds if and only if
   `potvortsmoothone` holds pointwise on `interior T.closedInterior`.
2. **Joint Non-Vacuity Witness**:
   Verification on the canonical 2D reference simplex `FiniteElement.refSimplex 2` for an exact
   rotating, stretching shallow water flow.

## Main declarations

* `Papers.arxiv_2304_10913.fderiv_comp_projAB_single`,
  `Papers.arxiv_2304_10913.compactlySupported_zero_on_simplexFace`,
  `Papers.arxiv_2304_10913.fe_relabelling_pv_weak_iff_strong`.
* `Papers.arxiv_2304_10913.fe_relabelling_pv_witness`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 543–545: `fe_relabelling_pv_weak_iff_strong`.
  * Section 3: `fe_relabelling_pv_witness`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Weak-Form Equivalence with Strong Potential Vorticity Conservation (L543–545) -/

section WeakIffStrong

lemma fderiv_comp_projAB_single {φ : ℝ × ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ (z 0, z 1)) (v : ℝ × ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (huv : (u 0, u 1) = v) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ (w 0, w 1)) z u = fderiv ℝ φ (z 0, z 1) v := by
  have hc := hφ.hasFDerivAt.comp z
    (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).hasFDerivAt)
  change (fderiv ℝ (φ ∘ ⇑((EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) z) u = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ φ (z 0, z 1)) huv

lemma compactlySupported_zero_on_simplexFace
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) {φ : ℝ × ℝ → ℝ}
    (hsupp : tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆
      interior T.closedInterior)
    (i : Fin 3) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ FiniteElement.simplexFace T i) :
    φ (z 0, z 1) = 0 := by
  have hnot_int : z ∉ interior T.closedInterior :=
    Set.disjoint_right.mp disjoint_interior_frontier
      (FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace T ▸
        Set.mem_iUnion_of_mem i hz)
  exact (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot_int (hsupp h)).eq_of_nhds

private lemma setIntegral_simplex_momentum_ibp
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} (t : ℝ)
    (hL : ContDiff ℝ 2 L_red) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hφ : ContDiff ℝ 2 φ)
    (hsupp : tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆
      interior T.closedInterior) :
    ∫ z in T.closedInterior, fePVMomentumIntegrand L_red x y φ (embed2DT z t) =
      ∫ z in T.closedInterior,
        φ (z 0, z 1) *
          (pdB (fun r ↦ pdA x r * redPartialXt L_red (redJet x y r) +
            pdA y r * redPartialYt L_red (redJet x y r)) (embed2DT z t) -
           pdA (fun r ↦ pdB x r * redPartialXt L_red (redJet x y r) +
            pdB y r * redPartialYt L_red (redJet x y r)) (embed2DT z t)) := by
  let Ma : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdA x r * redPartialXt L_red (redJet x y r) + pdA y r * redPartialYt L_red (redJet x y r)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdB x r * redPartialXt L_red (redJet x y r) + pdB y r * redPartialYt L_red (redJet x y r)
  have hMa_c1 : ContDiff ℝ 1 Ma :=
    ((contDiff_pdA hx).mul ((contDiff_redPartialXt hL).comp (contDiff_redJet hx hy))).add
      ((contDiff_pdA hy).mul ((contDiff_redPartialYt hL).comp (contDiff_redJet hx hy)))
  have hMb_c1 : ContDiff ℝ 1 Mb :=
    ((contDiff_pdB hx).mul ((contDiff_redPartialXt hL).comp (contDiff_redJet hx hy))).add
      ((contDiff_pdB hy).mul ((contDiff_redPartialYt hL).comp (contDiff_redJet hx hy)))
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ φ (z 0, z 1) * Mb (embed2DT z t)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ φ (z 0, z 1) * Ma (embed2DT z t)
  have hφ_z_c1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) :=
    (hφ.of_le (by norm_cast)).comp
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  have hg₁_c1 : ContDiff ℝ 1 g₁ := hφ_z_c1.mul (contDiff_comp_embed2DT_space hMb_c1 t)
  have hg₂_c1 : ContDiff ℝ 1 g₂ := hφ_z_c1.mul (contDiff_comp_embed2DT_space hMa_c1 t)
  have hgg₁ := FiniteElement.setIntegral_simplex_closedInterior_fderiv_apply T hg₁_c1
    (EuclideanSpace.single 0 1)
  have hgg₂ := FiniteElement.setIntegral_simplex_closedInterior_fderiv_apply T hg₂_c1
    (EuclideanSpace.single 1 1)
  have hface_zero : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2)},
      (∀ i : Fin 3, ∀ z ∈ FiniteElement.simplexFace T i, h z = 0) →
      ∑ i : Fin 3, ⟪u, FiniteElement.simplexOutwardNormal T i⟫ *
        ∫ z in FiniteElement.simplexFace T i, h z ∂μHE[1] = 0 := fun hz ↦
    Finset.sum_eq_zero fun i _ ↦ by
      rw [setIntegral_eq_zero_of_forall_eq_zero (hz i), mul_zero]
  rw [hface_zero (fun i z hz ↦ by simp [g₁, compactlySupported_zero_on_simplexFace T hsupp i hz])]
    at hgg₁
  rw [hface_zero (fun i z hz ↦ by simp [g₂, compactlySupported_zero_on_simplexFace T hsupp i hz])]
    at hgg₂
  have hprod₁ : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ g₁ z (EuclideanSpace.single 0 1) =
        labelPartialA φ (z 0, z 1) * Mb (embed2DT z t) +
          φ (z 0, z 1) * pdA Mb (embed2DT z t) := fun z ↦ by
    have hm := (hφ_z_c1.differentiable one_ne_zero z).hasFDerivAt.mul
      ((contDiff_comp_embed2DT_space hMb_c1 t).differentiable one_ne_zero z).hasFDerivAt
    have h0 : ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0,
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) = (1, 0) := by simp
    change (fderiv ℝ ((fun w ↦ φ (w 0, w 1)) * (fun w ↦ Mb (embed2DT w t))) z)
      (EuclideanSpace.single 0 1) = _
    rw [hm.fderiv, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      fderiv_comp_projAB_single (hφ.differentiable (by decide) _) (1, 0) _ h0,
      fderiv_comp_embed2DT_single (hMb_c1.differentiable one_ne_zero _) 0]
    simp [labelPartialA_def]; ring
  have hprod₂ : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ g₂ z (EuclideanSpace.single 1 1) =
        labelPartialB φ (z 0, z 1) * Ma (embed2DT z t) +
          φ (z 0, z 1) * pdB Ma (embed2DT z t) := fun z ↦ by
    have hm := (hφ_z_c1.differentiable one_ne_zero z).hasFDerivAt.mul
      ((contDiff_comp_embed2DT_space hMa_c1 t).differentiable one_ne_zero z).hasFDerivAt
    have h1 : ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0,
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) = (0, 1) := by simp
    change (fderiv ℝ ((fun w ↦ φ (w 0, w 1)) * (fun w ↦ Ma (embed2DT w t))) z)
      (EuclideanSpace.single 1 1) = _
    rw [hm.fderiv, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      fderiv_comp_projAB_single (hφ.differentiable (by decide) _) (0, 1) _ h1,
      fderiv_comp_embed2DT_single (hMa_c1.differentiable one_ne_zero _) 1]
    simp [labelPartialB_def]; ring
  have hint_g₁ := integrableOn_closedInterior_of_continuous T
    ((hg₁_c1.fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuous.clm_apply
      (continuous_const (y := EuclideanSpace.single 0 1)))
  have hint_g₂ := integrableOn_closedInterior_of_continuous T
    ((hg₂_c1.fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuous.clm_apply
      (continuous_const (y := EuclideanSpace.single 1 1)))
  have hsub0 : (∫ z in T.closedInterior,
      (fderiv ℝ g₁ z (EuclideanSpace.single 0 1) -
       fderiv ℝ g₂ z (EuclideanSpace.single 1 1))) = 0 := by
    rw [integral_sub hint_g₁ hint_g₂, hgg₁, hgg₂, sub_zero]
  have hint_mom := integrableOn_closedInterior_of_continuous T
    (contDiff_comp_embed2DT_space (contDiff_fePVMomentumIntegrand
      (hL.of_le (by norm_cast)) (hx.of_le (by norm_cast))
      (hy.of_le (by norm_cast)) (hφ.of_le (by norm_cast)) (n := 0)) t).continuous
  have hint_rhs : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
      φ (z 0, z 1) * (pdB Ma (embed2DT z t) - pdA Mb (embed2DT z t))) T.closedInterior :=
    integrableOn_closedInterior_of_continuous T
      (hφ_z_c1.continuous.mul
        ((contDiff_comp_embed2DT_space (contDiff_pdB hMa_c1) t).continuous.sub
          (contDiff_comp_embed2DT_space (contDiff_pdA hMb_c1) t).continuous))
  rw [← sub_eq_zero, ← integral_sub hint_mom hint_rhs, ← hsub0]
  refine setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet fun z _ ↦
    ?_
  rw [hprod₁ z, hprod₂ z]; simp only [fePVMomentumIntegrand_def, embed2DT_def, Ma, Mb]; ring

/-- **Weak-Form Equivalence with Strong Potential Vorticity Conservation** (L543–545):
when `(X, Y)` is a strong Euler–Lagrange solution on `interior T.closedInterior` (`E^x = 0`,
`E^y = 0`) with zero facet jumps on `T`, the semi-discrete FE potential vorticity identity holds
for all smooth `φ : ℝ × ℝ → ℝ` compactly supported in
`interior T.closedInterior` if and only if the strong potential vorticity conservation law
(`potvortsmoothone`) holds everywhere on `interior T.closedInterior`. -/
theorem fe_relabelling_pv_weak_iff_strong
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_red : RedLagSpace → ℝ}
    {X Y : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (t_n : ℝ)
    (hL : ContDiff ℝ 3 L_red)
    (hX : ContDiff ℝ 3 (X T))
    (hY : ContDiff ℝ 3 (Y T))
    (hELx : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3DX (reducedLagrangianLift L_red) (X T) (Y T) (embed2DT z t_n) = 0)
    (hELy : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3DY (reducedLagrangianLift L_red) (X T) (Y T) (embed2DT z t_n) = 0)
    (hjump : ∀ (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ FiniteElement.simplexFace T i →
      orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t_n = 0) :
    (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
      tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆ interior T.closedInterior →
      (∫ z in T.closedInterior,
          fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1]) = 0) ↔
    (∀ z ∈ interior T.closedInterior,
      pdT (fun q ↦
        pdB (fun r ↦ pdA (X T) r * redPartialXt L_red (redJet (X T) (Y T) r) +
          pdA (Y T) r * redPartialYt L_red (redJet (X T) (Y T) r)) q -
        pdA (fun r ↦ pdB (X T) r * redPartialXt L_red (redJet (X T) (Y T) r) +
          pdB (Y T) r * redPartialYt L_red (redJet (X T) (Y T) r)) q)
        (embed2DT z t_n) = 0) := by
  let Ma : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdA (X T) r * redPartialXt L_red (redJet (X T) (Y T) r) +
      pdA (Y T) r * redPartialYt L_red (redJet (X T) (Y T) r)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdB (X T) r * redPartialXt L_red (redJet (X T) (Y T) r) +
      pdB (Y T) r * redPartialYt L_red (redJet (X T) (Y T) r)
  let ω_t : ℝ × ℝ × ℝ → ℝ := pdT (fun q ↦ pdB Ma q - pdA Mb q)
  have hMa_c2 : ContDiff ℝ 2 Ma :=
    ((contDiff_pdA hX).mul ((contDiff_redPartialXt hL).comp (contDiff_redJet hX hY))).add
      ((contDiff_pdA hY).mul ((contDiff_redPartialYt hL).comp (contDiff_redJet hX hY)))
  have hMb_c2 : ContDiff ℝ 2 Mb :=
    ((contDiff_pdB hX).mul ((contDiff_redPartialXt hL).comp (contDiff_redJet hX hY))).add
      ((contDiff_pdB hY).mul ((contDiff_redPartialYt hL).comp (contDiff_redJet hX hY)))
  have hcont_z : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ ω_t (embed2DT w t_n)) :=
    (contDiff_comp_embed2DT_space
      (contDiff_pdT ((contDiff_pdB hMa_c2).sub (contDiff_pdA hMb_c2))) t_n).continuous
  have hterm_eq : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
      tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆ interior T.closedInterior →
      (∫ z in T.closedInterior,
          fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1]) =
      ∫ z in interior T.closedInterior, φ (z 0, z 1) • ω_t (embed2DT z t_n) := by
    intro φ hφ hsupp
    have hres0 : (∫ z in T.closedInterior,
        fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t_n)) = 0 := by
      rw [← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        simp [fePVResidualIntegrand_def, hELx z hz, hELy z hz]
    have hfacet0 : (∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t_n *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [hjump i z hz]
    have hmom_fun : (fun t ↦ ∫ z in T.closedInterior,
          fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)) =
        fun t ↦ ∫ z in T.closedInterior,
          (fun q ↦ φ (q.1, q.2.1) * (pdB Ma q - pdA Mb q)) (embed2DT z t) :=
      funext fun t ↦ by
        simpa [embed2DT_def] using setIntegral_simplex_momentum_ibp T t
          (hL.of_le (by norm_cast)) (hX.of_le (by norm_cast))
          (hY.of_le (by norm_cast)) (hφ.of_le (by decide)) hsupp
    have hφ_c1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ φ (q.1, q.2.1)) :=
      (hφ.of_le (by decide)).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    let g : ℝ × ℝ × ℝ → ℝ := fun q ↦ φ (q.1, q.2.1) * (pdB Ma q - pdA Mb q)
    have hderiv_g :=
      (hasDerivAt_setIntegral_compact_embed2DT (FiniteElement.isCompact_closedInterior T)
        (hφ_c1.mul ((contDiff_pdB (n := 1) hMa_c2).sub (contDiff_pdA (n := 1) hMb_c2)))
        t_n).deriv
    rw [hres0, hfacet0, zero_add, add_zero, hmom_fun, hderiv_g,
      ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun z _ ↦ ?_
    have hm := (hφ_c1.differentiable one_ne_zero (embed2DT z t_n)).hasFDerivAt.mul
      (((contDiff_pdB (n := 1) hMa_c2).sub (contDiff_pdA (n := 1) hMb_c2)).differentiable
        one_ne_zero (embed2DT z t_n)).hasFDerivAt
    have hleib : pdT g (embed2DT z t_n) =
        pdT (fun q : ℝ × ℝ × ℝ ↦ φ (q.1, q.2.1)) (embed2DT z t_n) *
          (pdB Ma (embed2DT z t_n) - pdA Mb (embed2DT z t_n)) +
        φ (z 0, z 1) * ω_t (embed2DT z t_n) := by
      rw [pdT_def]
      change (fderiv ℝ ((fun q : ℝ × ℝ × ℝ ↦ φ (q.1, q.2.1)) * (fun q ↦ pdB Ma q - pdA Mb q))
        (embed2DT z t_n)) (0, 0, 1) = _
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, pdT_def, embed2DT_def, ω_t]; ring
    rw [hleib,
      pdT_of_indep ((hφ.of_le (by decide) : ContDiff ℝ 1 φ).differentiable one_ne_zero) _,
      zero_mul, zero_add, smul_eq_mul]
  constructor
  · intro hweak
    have hae : ∀ᵐ z ∂volume.restrict (interior T.closedInterior), ω_t (embed2DT z t_n) = 0 := by
      rw [ae_restrict_iff' isOpen_interior.measurableSet]
      refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hcont_z.locallyIntegrable.locallyIntegrableOn _) fun g hg _ hgsupp ↦ ?_
      let φ : ℝ × ℝ → ℝ := fun p ↦ g (WithLp.toLp 2 ![p.1, p.2])
      have hφ_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) = g := by
        ext z; dsimp only [φ]; congr 1; ext i; fin_cases i <;> rfl
      have hφ_inf : ContDiff ℝ ∞ φ := hg.comp (by
        rw [show (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) =
          fun p ↦ p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 by
            ext p i; fin_cases i <;> simp]
        exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const))
      have h0 := hweak φ hφ_inf (hφ_eq ▸ hgsupp)
      rw [hterm_eq φ hφ_inf (hφ_eq ▸ hgsupp)] at h0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := interior T.closedInterior)
        fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hgsupp h), zero_smul]]
      simpa [congrFun hφ_eq] using h0
    intro z hz; by_contra hne
    have hpos := ((isOpen_ne.preimage hcont_z).inter isOpen_interior).measure_pos volume
      ⟨z, hne, hz⟩
    rw [ae_iff, Measure.restrict_apply' isOpen_interior.measurableSet] at hae
    exact hpos.ne' hae
  · intro hstrong φ hφ hsupp
    rw [hterm_eq φ hφ hsupp]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      have hω0 : ω_t (embed2DT z t_n) = 0 := hstrong z hz
      rw [hω0, smul_zero]

end WeakIffStrong

/-! ### 2. Joint Non-Vacuity Witness on the Canonical 2D Reference Simplex -/

section Witness

/-- **Joint Non-Vacuity Witness** on the canonical 2D reference simplex
`T = FiniteElement.refSimplex 2` (`mesh = {T}`, `Ω = interior T.closedInterior`) with exact
rotating shallow water flow `X(a, b, t) = a (1 + sin t)`, `Y(a, b, t) = a cos t + b`, reduced
Lagrangian `L_red(x, y, Δ, x_t, y_t) = (x_t^2 + y_t^2)/2 - y x_t`, and test potential
`φ(a, b) = a^2 + b^2`: at `t_n = 0`, the Euler–Lagrange residual vanishes identically, the
time-derivative momentum term is strictly positive (`= 2 ∫_T a b > 0`), the boundary facet term is
strictly negative (`= -2 ∫_T a b < 0`), and both `\label{mainFEPV}` (`[0, 1]`) and
`\label{mainFEPV2}` (`t_n = 0`) hold non-vacuously. -/
theorem fe_relabelling_pv_witness :
    let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := FiniteElement.refSimplex 2
    let mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) := {T}
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := interior T.closedInterior
    let L_red : RedLagSpace → ℝ := fun r ↦
      (r.2.2.2.1 ^ 2 + r.2.2.2.2 ^ 2) / 2 - r.2.1 * r.2.2.2.1
    let X : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ :=
      fun _ q ↦ q.1 * (1 + Real.sin q.2.2)
    let Y : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ :=
      fun _ q ↦ q.1 * Real.cos q.2.2 + q.2.1
    let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
    ∃ (σ Q : ℝ) (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q),
      (∀ q : ℝ × ℝ × ℝ, fePVResidualIntegrand L_red (X T) (Y T) φ q = 0) ∧
      0 < deriv (fun t ↦ ∫ z in T.closedInterior,
        fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)) 0 ∧
      (∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
        orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z 0 *
          ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) < 0 ∧
      (∑ S ∈ mesh,
        ((∫ z in S.closedInterior,
            fePVResidualIntegrand L_red (X S) (Y S) φ (embed2DT z 0)) +
         deriv (fun t ↦ ∫ z in S.closedInterior,
            fePVMomentumIntegrand L_red (X S) (Y S) φ (embed2DT z t)) 0 +
         (∑ i : Fin 3,
           ∫ z in FiniteElement.simplexFace S i,
             orientedFacetJump hmesh (fun R ↦ reducedHamDensity L_red (X R) (Y R)) S i z 0 *
               ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal S i⟫
               ∂μHE[1]))) = 0 ∧
      (∑ S ∈ mesh,
        ((∫ t in (0 : ℝ)..1, ∫ z in S.closedInterior,
            fePVResidualIntegrand L_red (X S) (Y S) φ (embed2DT z t)) +
         ((∫ z in S.closedInterior,
            fePVMomentumIntegrand L_red (X S) (Y S) φ (embed2DT z 1)) -
          (∫ z in S.closedInterior,
            fePVMomentumIntegrand L_red (X S) (Y S) φ (embed2DT z 0))) +
         (∫ t in (0 : ℝ)..1, ∑ i : Fin 3,
           ∫ z in FiniteElement.simplexFace S i,
             orientedFacetJump hmesh (fun R ↦ reducedHamDensity L_red (X R) (Y R)) S i z t *
               ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal S i⟫
               ∂μHE[1]))) = 0 := by
  intro T mesh Ω L_red X Y φ
  let σ : ℝ := Metric.diam T.closedInterior / FiniteElement.simplexInradius T
  have hmesh : FiniteElement.IsConformingMesh Ω mesh σ 1 :=
    FiniteElement.isConformingMesh_singleton T
  have hL : ContDiff ℝ 2 L_red := by dsimp only [L_red]; fun_prop
  have hX : ∀ S ∈ mesh, ContDiff ℝ 2 (X S) := fun _ _ ↦ by dsimp only [X]; fun_prop
  have hY : ∀ S ∈ mesh, ContDiff ℝ 2 (Y S) := fun _ _ ↦ by dsimp only [Y]; fun_prop
  have hφ : ContDiff ℝ 2 φ := by dsimp only [φ]; fun_prop
  have hXT_d := (hX T (Finset.mem_singleton_self T)).differentiable (by decide)
  have hYT_d := (hY T (Finset.mem_singleton_self T)).differentiable (by decide)
  have hpdA_X : ∀ q, pdA (X T) q = 1 + Real.sin q.2.2 := fun q ↦ pdA_eq_of_hasDerivAt (hXT_d q)
    (by simpa [X] using (hasDerivAt_id q.1).mul_const (1 + Real.sin q.2.2))
  have hpdB_X : ∀ q, pdB (X T) q = 0 := fun q ↦
    pdB_eq_of_hasDerivAt (hXT_d q) (hasDerivAt_const q.2.1 (q.1 * (1 + Real.sin q.2.2)))
  have hpdT_X : ∀ q, pdT (X T) q = q.1 * Real.cos q.2.2 := fun q ↦ pdT_eq_of_hasDerivAt (hXT_d q)
    (by simpa [X] using
      ((hasDerivAt_const q.2.2 (1 : ℝ)).add (Real.hasDerivAt_sin q.2.2)).const_mul q.1)
  have hpdA_Y : ∀ q, pdA (Y T) q = Real.cos q.2.2 := fun q ↦ pdA_eq_of_hasDerivAt (hYT_d q)
    (by simpa [Y] using ((hasDerivAt_id q.1).mul_const (Real.cos q.2.2)).add_const q.2.1)
  have hpdB_Y : ∀ q, pdB (Y T) q = 1 := fun q ↦ pdB_eq_of_hasDerivAt (hYT_d q)
    (by simpa [Y] using (hasDerivAt_id q.2.1).const_add (q.1 * Real.cos q.2.2))
  have hpdT_Y : ∀ q, pdT (Y T) q = -(q.1 * Real.sin q.2.2) := fun q ↦
    pdT_eq_of_hasDerivAt (hYT_d q)
      (by simpa [Y] using ((Real.hasDerivAt_cos q.2.2).const_mul q.1).add_const q.2.1)
  have hL_fd : ∀ r : RedLagSpace, HasFDerivAt L_red _ r := fun r ↦ by
    have hs1 : HasFDerivAt (fun s : RedLagSpace ↦ s.2)
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)) r := hasFDerivAt_snd
    have hs2 := hasFDerivAt_snd.comp r hs1
    have hs3 := hasFDerivAt_snd.comp r hs2
    exact ((((hasFDerivAt_fst.comp r hs3).pow 2).add
      ((hasFDerivAt_snd.comp r hs3).pow 2)).mul_const ((2 : ℝ)⁻¹)).sub
      ((hasFDerivAt_fst.comp r hs1).mul (hasFDerivAt_fst.comp r hs3))
  have hrx : ∀ r, redPartialX L_red r = 0 := fun r ↦ by simp [redPartialX_def, (hL_fd r).fderiv]
  have hry : ∀ r, redPartialY L_red r = -r.2.2.2.1 := fun r ↦ by
    simp [redPartialY_def, (hL_fd r).fderiv]
  have hrΔ : ∀ r, redPartialDelta L_red r = 0 := fun r ↦ by
    simp [redPartialDelta_def, (hL_fd r).fderiv]
  have hrxt : ∀ r, redPartialXt L_red r = r.2.2.2.1 - r.2.1 := fun r ↦ by
    simp [redPartialXt_def, (hL_fd r).fderiv]
  have hryt : ∀ r, redPartialYt L_red r = r.2.2.2.2 := fun r ↦ by
    simp [redPartialYt_def, (hL_fd r).fderiv]
  have hEL : ∀ q : ℝ × ℝ × ℝ,
      eulerLagrange3DX (reducedLagrangianLift L_red) (X T) (Y T) q = 0 ∧
      eulerLagrange3DY (reducedLagrangianLift L_red) (X T) (Y T) q = 0 := by
    intro q
    have hL_d : ∀ u, DifferentiableAt ℝ L_red (redJet (X T) (Y T) u) :=
      fun u ↦ hL.differentiable (by decide) _
    obtain ⟨hxa, hxb, hxt, hya, hyb, hyt⟩ := swPartials_reducedLagrangianLift hL_d
    have hdel0 : redPartialDelta L_red = 0 := funext hrΔ
    have hxt' : (fun u ↦ swPartialXt (reducedLagrangianLift L_red) (jet3D (X T) (Y T) u)) =
        fun u ↦ -u.2.1 := by
      ext u; rw [congrFun hxt u]; simp [redJet_def, Y, hrxt, hpdT_X u]
    have hyt' : (fun u ↦ swPartialYt (reducedLagrangianLift L_red) (jet3D (X T) (Y T) u)) =
        fun u ↦ -(u.1 * Real.sin u.2.2) := by
      ext u; rw [congrFun hyt u]; simp [redJet_def, hryt, hpdT_Y u]
    refine ⟨?_, ?_⟩
    · rw [eulerLagrange3DX_def, (reduced_lagrangian_partials (hL_d q)).2.2.2.1, hrx, hxa, hxb,
        hdel0, hxt', pdT_eq_of_hasDerivAt (by fun_prop) (hasDerivAt_const q.2.2 (-q.2.1))]
      simp [pdA_def, pdB_def]
    · rw [eulerLagrange3DY_def, (reduced_lagrangian_partials (hL_d q)).2.2.2.2.1, hry, hya, hyb,
        hdel0, hyt',
        pdT_eq_of_hasDerivAt (by fun_prop) (((Real.hasDerivAt_sin q.2.2).const_mul q.1).neg)]
      simp [pdA_def, pdB_def, redJet_def, hpdT_X q]
  have hres_pt : ∀ q, fePVResidualIntegrand L_red (X T) (Y T) φ q = 0 := fun q ↦ by
    simp [fePVResidualIntegrand_def, (hEL q).1, (hEL q).2]
  have hφ_partials : ∀ z : ℝ × ℝ, labelPartialA φ z = 2 * z.1 ∧ labelPartialB φ z = 2 * z.2 := by
    intro z
    have hφ_fd : HasFDerivAt φ _ z :=
      ((hasFDerivAt_fst (𝕜 := ℝ) : HasFDerivAt Prod.fst _ z).pow 2).add
        ((hasFDerivAt_snd (𝕜 := ℝ) : HasFDerivAt Prod.snd _ z).pow 2)
    exact ⟨by simp [labelPartialA_def, hφ_fd.fderiv],
      by simp [labelPartialB_def, hφ_fd.fderiv]⟩
  have hmem_iff : ∀ w : EuclideanSpace ℝ (Fin 2),
      w ∈ T.closedInterior ↔ 0 ≤ 1 - w 0 - w 1 ∧ 0 ≤ w 0 ∧ 0 ≤ w 1 := fun w ↦ by
    simp only [T, FiniteElement.refSimplex_two_eq_refTriangle2D,
      FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
    exact ⟨fun h ↦ ⟨(FiniteElement.barycentricCoord_refTriangle2D w).1 ▸ h 0,
        (FiniteElement.barycentricCoord_refTriangle2D w).2.1 ▸ h 1,
        (FiniteElement.barycentricCoord_refTriangle2D w).2.2 ▸ h 2⟩,
      fun ⟨h0, h1, h2⟩ i ↦ by
        fin_cases i <;> simp [FiniteElement.barycentricCoord_refTriangle2D, h0, h1, h2]⟩
  have hmom_val :
      deriv (fun t ↦ ∫ z in T.closedInterior,
        fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)) 0 =
      2 * ∫ z in T.closedInterior, z 0 * z 1 := by
    have hmom_eq : fePVMomentumIntegrand L_red (X T) (Y T) φ = fun q : ℝ × ℝ × ℝ ↦
        2 * q.2.1 ^ 2 * (1 + Real.sin q.2.2) - 2 * q.1 ^ 2 * Real.sin q.2.2 +
          2 * q.1 * q.2.1 * Real.sin q.2.2 * Real.cos q.2.2 := by
      ext q; simp only [fePVMomentumIntegrand_def, (hφ_partials (q.1, q.2.1)).1,
        (hφ_partials (q.1, q.2.1)).2, hpdA_X q, hpdB_X q, hpdA_Y q, hpdB_Y q, hrxt, hryt,
        redJet_def, Y, hpdT_X q, hpdT_Y q]; ring
    rw [(hasDerivAt_setIntegral_compact_embed2DT (FiniteElement.isCompact_closedInterior T)
      (contDiff_fePVMomentumIntegrand hL (hX T (Finset.mem_singleton_self T))
        (hY T (Finset.mem_singleton_self T)) hφ (n := 1)) 0).deriv]
    have hpdT_m : ∀ z : EuclideanSpace ℝ (Fin 2),
        pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z 0) =
          2 * (z 1 ^ 2 - z 0 ^ 2) + 2 * (z 0 * z 1) := fun z ↦ by
      rw [hmom_eq, embed2DT_def]; refine pdT_eq_of_hasDerivAt (by fun_prop) ?_
      have h1 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (Real.hasDerivAt_sin 0)).const_mul
        (2 * z 1 ^ 2)).sub ((Real.hasDerivAt_sin 0).const_mul (2 * z 0 ^ 2)) |>.add
        (((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul (2 * z 0 * z 1))
      have hfn : (fun s ↦ (2 * z 1 ^ 2 * ((fun _ : ℝ ↦ (1 : ℝ)) + Real.sin) s -
          2 * z 0 ^ 2 * Real.sin s) + 2 * z 0 * z 1 * (Real.sin * Real.cos) s) =
          fun s ↦ 2 * z 1 ^ 2 * (1 + Real.sin s) - 2 * z 0 ^ 2 * Real.sin s +
            2 * z 0 * z 1 * Real.sin s * Real.cos s := by ext s; simp [mul_assoc]
      exact hfn ▸ (h1.congr_deriv (by simp; ring))
    rw [setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet
      fun z _ ↦ hpdT_m z, integral_add
      (integrableOn_closedInterior_of_continuous T (by fun_prop))
      (integrableOn_closedInterior_of_continuous T (by fun_prop))]
    have hsymm_zero : (∫ z : EuclideanSpace ℝ (Fin 2) in T.closedInterior,
        2 * (z 1 ^ 2 - z 0 ^ 2)) = 0 := by
      let eSwap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun z ↦ WithLp.toLp 2 ![z 1, z 0], invFun := fun z ↦ WithLp.toLp 2 ![z 1, z 0]
          left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun z ↦ by ext i; fin_cases i <;> rfl
          map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
          norm_map' := fun z ↦ by
            simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
            congr 1; change z.ofLp 1 ^ 2 + z.ofLp 0 ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2; ring }
      have himg : eSwap '' T.closedInterior = T.closedInterior := by
        ext w; simp only [Set.mem_image, hmem_iff]
        have he : ∀ z : EuclideanSpace ℝ (Fin 2), eSwap z 0 = z 1 ∧ eSwap z 1 = z 0 :=
          fun _ ↦ ⟨rfl, rfl⟩
        exact ⟨by
            rintro ⟨z, ⟨h0, h1, h2⟩, rfl⟩
            rw [(he z).1, (he z).2]; exact ⟨by linarith, h2, h1⟩,
          fun ⟨h0, h1, h2⟩ ↦ ⟨eSwap w,
            by rw [(he w).1, (he w).2]; exact ⟨by linarith, h2, h1⟩, eSwap.apply_symm_apply w⟩⟩
      have heq1 : (∫ z : EuclideanSpace ℝ (Fin 2) in T.closedInterior, z 1 ^ 2) =
          ∫ z : EuclideanSpace ℝ (Fin 2) in T.closedInterior, z 0 ^ 2 := by
        rw [← himg, eSwap.measurePreserving.setIntegral_image_emb
          eSwap.toHomeomorph.measurableEmbedding (fun z ↦ z 1 ^ 2) T.closedInterior, himg]; rfl
      rw [integral_const_mul, integral_sub
        (integrableOn_closedInterior_of_continuous T (by fun_prop))
        (integrableOn_closedInterior_of_continuous T (by fun_prop)), heq1, sub_self, mul_zero]
    rw [hsymm_zero, zero_add, integral_const_mul]
  have hxy_pos : 0 < ∫ z in T.closedInterior, z 0 * z 1 := by
    rw [← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T),
      setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le
        (isOpen_interior.measure_pos volume (FiniteElement.nonempty_interior_closedInterior T))
        (measure_mono fun z hz ↦ ?_)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
      have hball : ∀ i : Fin 2,
          z - (r / 2) • EuclideanSpace.single i 1 ∈ interior T.closedInterior := fun i ↦ by
        have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; fin_cases i <;> simp
        refine hr_sub ?_
        rw [mem_ball, dist_self_sub_left, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
          hnorm1, mul_one]; exact half_lt_self hr_pos
      refine ⟨mul_ne_zero (fun h0 ↦ ?_) (fun h1 ↦ ?_), hz⟩
      · have hm := (hmem_iff _).mp (interior_subset (hball 0)); simp [h0] at hm; linarith
      · have hm := (hmem_iff _).mp (interior_subset (hball 1)); simp [h1] at hm; linarith
    · rw [Filter.EventuallyLE, ae_restrict_iff' isOpen_interior.measurableSet]
      exact Eventually.of_forall fun z hz ↦
        mul_nonneg ((hmem_iff z).mp (interior_subset hz)).2.1
          ((hmem_iff z).mp (interior_subset hz)).2.2
    · exact (integrableOn_closedInterior_of_continuous T (by fun_prop)).mono_set interior_subset
  have hlim_zero := fe_relabelling_pv_continuum_limit hmesh (0 : ℝ) hL hX hY hφ
  have hslab_zero := fe_relabelling_pv_identity hmesh (t_n := (0 : ℝ)) (t_np1 := 1) hL hX hY hφ
  have hres0_int : (∫ z in T.closedInterior,
      fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z 0)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ hres_pt (embed2DT z 0)
  have hlim_single : (∫ z in T.closedInterior,
        fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z 0)) +
      deriv (fun t ↦ ∫ z in T.closedInterior,
        fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)) 0 +
      (∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
        orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z 0 *
          ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) = 0 := by
    simpa [mesh] using hlim_zero
  exact ⟨σ, 1, hmesh, hres_pt, by linarith [hmom_val, hxy_pos],
    by linarith [hlim_single, hres0_int, hmom_val, hxy_pos], hlim_zero, hslab_zero⟩

end Witness

end Papers.arxiv_2304_10913
