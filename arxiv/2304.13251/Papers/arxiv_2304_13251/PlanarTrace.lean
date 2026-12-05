module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.AlgebraicDualRigidity.Basic
public import PaperLib.Analysis.PDE.Green.ClosedExact
public import PaperLib.Analysis.PDE.Green.HarmonicIdentities
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2304_13251.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Trace Principle, Airy Stress Functions, and Trace Inner-Product Theorem

Formalization of Section 2.2 (`\label{HomIso}`, Theorem 2.1 `\label{PTP}`), Theorem 3.1, and
Appendix B of `arXiv:2304.13251v1` (*Solution of planar elastic stress problems using stress basis
functions*, Tiwari & Chatterjee):

1. **Coordinate partial derivatives & plane bridges**: `partialDeriv`, Clairaut symmetry,
   `Elasticity.tensorDiv`, `gradient`, `Laplacian.laplacian`, and `euclideanPlaneEquivComplex`.
2. **Airy stress & Theorem 3.1**: `airyStress`, symmetry, `div = 0`,
   `planarTrace (airyStress ψ) = Δ ψ`, divergence identity, general-domain IBP, Appendix B
   `\ref{firstCond}`–`\ref{secondCond}`, star-convex Airy potentials, and $L^2$ trace norm.
3. **Planar trace principle (Theorem 2.1)**: `tildeTraceEnergy`, Euler–Lagrange
   `\ref{siva}` / `\ref{mali}`, harmonicity `\ref{traceComp2}`, `\ref{transf}`, plane-strain
   `\ref{weak2}`, star-convex Saint-Venant theorem, and global minimization and uniqueness.

## Main declarations

`partialDeriv`, `airyStress`, `integral_inner_airyStress_sub_planarTrace`,
`integral_inner_eq_integral_planarTrace_of_airyStress`, `integral_hessian_mixed_eq_yy_xx`,
`integral_hessian_mixed_eq_xx_yy`, `exists_airyPotential_of_starConvex`,
`planarTrace_normSq_eq_frobenius_normSq`, `tildeTraceEnergy`,
`planarTrace_eulerLagrange_pointwise`, `laplacian_planarTrace_eq_zero_of_eulerLagrange`,
`saintVenantCompatibility_planeStrain_eq_zero`,
`isCompatibleStrain_of_saintVenantCompatibility_starConvex`,
`planarTracePrinciple_min_of_boundary_pairing`, `planarTracePrinciple_unique_of_boundary_pairing`.

## Source correspondence & errata

- `ManuscriptArXiv.tex:153-217, 507-513, 1259-1309`. No errata in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set
open PaperLib.Green TauCeti.Green TauCeti.PDE
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Coordinate Partial Derivatives, Clairaut Symmetry, and Plane Bridges -/

section PartialDerivatives

variable {d : ℕ}

/-- Coordinate partial derivative `∂_i f(x) = D f(x)(e_i)` on `EuclideanSpace ℝ (Fin d)`. -/
def partialDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

theorem partialDeriv_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by rfl

@[simp, grind =] theorem partialDeriv_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by rfl

theorem partialDeriv_const (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun _ ↦ c) x = 0 := by simp

theorem partialDeriv_add {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp [fderiv_fun_add hf hg]

theorem partialDeriv_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp [fderiv_fun_sub hf hg]

theorem partialDeriv_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  simp [fderiv_fun_neg]

theorem partialDeriv_const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  have hc : (fun y ↦ c * f y) = fun y ↦ c • f y := rfl
  simp [hc, fderiv_fun_const_smul hf c]

theorem partialDeriv_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h : fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [partialDeriv_def, h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← partialDeriv_def, ← partialDeriv_def]; ring

theorem partialDeriv_div_const {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y / c) x = partialDeriv i f x / c := by
  rw [show (fun y ↦ f y / c) = fun y ↦ c⁻¹ * f y by ext y; ring,
    partialDeriv_const_mul c⁻¹ i hf]; ring

theorem partialDeriv_congr_nhds {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    partialDeriv i f x = partialDeriv i g x := by
  rw [partialDeriv_def, partialDeriv_def, h.fderiv_eq]

theorem contDiffOn_partialDeriv (m : ℕ) {n : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hf : ContDiffOn ℝ n f W) (hmn : (m : WithTop ℕ∞) + 1 ≤ n) (i : Fin d) :
    ContDiffOn ℝ m (partialDeriv i f) W :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hW hmn)

theorem differentiableAt_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {W : Set E}
    (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W) {x : E} (hx : x ∈ W) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)

/-- Clairaut symmetry of second partial derivatives at a `C²` point. -/
theorem partialDeriv_comm_of_contDiffAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x :=
  TauCeti.fderiv_fderiv_apply_comm hf (by simp) _ _

/-- Clairaut symmetry of second partial derivatives on an open `C²` domain. -/
theorem partialDeriv_comm_of_contDiffOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hf : ContDiffOn ℝ 2 f W)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ W) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x :=
  partialDeriv_comm_of_contDiffAt ((hf x hx).contDiffAt (hW.mem_nhds hx)) i j

theorem tensorDiv_apply_eq_sum_partialDeriv
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tensorDiv σ x i = ∑ j : Fin d, partialDeriv j (fun y ↦ σ y i j) x := by
  rw [tensorDiv_apply]; rfl

theorem tensorDiv_fin_two (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    tensorDiv σ x 0 = partialDeriv 0 (fun y ↦ σ y 0 0) x + partialDeriv 1 (fun y ↦ σ y 0 1) x ∧
      tensorDiv σ x 1 =
        partialDeriv 0 (fun y ↦ σ y 1 0) x + partialDeriv 1 (fun y ↦ σ y 1 1) x := by
  simp only [tensorDiv_apply, Fin.sum_univ_two, partialDeriv_apply, and_self]

theorem gradient_apply_eq_partialDeriv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : gradient f x i = partialDeriv i f x := by
  have h2 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gradient f x i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← h2, inner_gradient_left, partialDeriv_def]

private lemma contDiffOn_pi2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → EuclideanSpace ℝ (Fin 2)} {W : Set E}
    (h0 : ContDiffOn ℝ m (fun y ↦ f y 0) W) (h1 : ContDiffOn ℝ m (fun y ↦ f y 1) W) :
    ContDiffOn ℝ m f W :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1])

theorem contDiffOn_gradient (m : ℕ) {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hf : ContDiffOn ℝ n f W)
    (hmn : (m : WithTop ℕ∞) + 1 ≤ n) : ContDiffOn ℝ m (gradient f) W :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ (contDiffOn_partialDeriv m hW hf hmn i).congr fun x _ ↦
      gradient_apply_eq_partialDeriv f x i)

theorem deformationMatrix_apply_eq_partialDeriv
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) (i j : Fin d) :
    Matrix.deformationMatrix q x i j = partialDeriv j (fun y ↦ q y i) x := by
  have h1 : ((Matrix.deformationMatrix q x).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) i =
      Matrix.deformationMatrix q x i j := by
    change ((Matrix.deformationMatrix q x).mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hkj; simp [EuclideanSpace.single, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 := Matrix.deformationMatrix_mulVec q x (EuclideanSpace.single j (1 : ℝ))
  have h4 : fderiv ℝ (fun y ↦ q y i) x (EuclideanSpace.single j (1 : ℝ)) =
      (fderiv ℝ q x (EuclideanSpace.single j (1 : ℝ))) i := by
    rw [show (fun y ↦ q y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ q from rfl,
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hq.hasFDerivAt).fderiv]; rfl
  rw [← h1, h2, ← h4, partialDeriv_def]

theorem laplacian_eq_sum_partialDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
  have hgrad : DifferentiableAt ℝ (gradient f) x :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [← divVec_gradient_eq_laplacian hf, divVec_eq_sum_single hgrad]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ gradient f y i) = partialDeriv i f from
    funext fun y ↦ gradient_apply_eq_partialDeriv f y i, partialDeriv_def]

theorem laplacian_fin_two {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = partialDeriv 0 (partialDeriv 0 f) x + partialDeriv 1 (partialDeriv 1 f) x := by
  rw [laplacian_eq_sum_partialDeriv hf, Fin.sum_univ_two]

end PartialDerivatives

section PlaneComplexBridges

private lemma linearIsometryEquiv_comp_right_fderiv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃ₗᵢ[ℝ] F) (f : F → G) (x : E) :
    fderiv ℝ (f ∘ e) x = (fderiv ℝ f (e x)).comp (e : E →L[ℝ] F) :=
  e.toContinuousLinearEquiv.comp_right_fderiv

theorem fderiv_comp_euclideanPlaneEquivComplex_symm_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : ℂ) : fderiv ℝ (f ∘ euclideanPlaneEquivComplex.symm) z (1 : ℂ) =
      partialDeriv 0 f (euclideanPlaneEquivComplex.symm z) := by
  rw [linearIsometryEquiv_comp_right_fderiv euclideanPlaneEquivComplex.symm f z]
  change fderiv ℝ f _ (euclideanPlaneEquivComplex.symm (1 : ℂ)) = _
  rw [show euclideanPlaneEquivComplex.symm (1 : ℂ) = EuclideanSpace.single 0 (1 : ℝ) by
    ext i; fin_cases i <;> simp, partialDeriv_def]

theorem fderiv_comp_euclideanPlaneEquivComplex_symm_I (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : ℂ) : fderiv ℝ (f ∘ euclideanPlaneEquivComplex.symm) z Complex.I =
      partialDeriv 1 f (euclideanPlaneEquivComplex.symm z) := by
  rw [linearIsometryEquiv_comp_right_fderiv euclideanPlaneEquivComplex.symm f z]
  change fderiv ℝ f _ (euclideanPlaneEquivComplex.symm Complex.I) = _
  rw [show euclideanPlaneEquivComplex.symm Complex.I = EuclideanSpace.single 1 (1 : ℝ) by
    ext i; fin_cases i <;> simp, partialDeriv_def]

theorem partialDeriv_zero_comp_euclideanPlaneEquivComplex (g : ℂ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : partialDeriv 0 (g ∘ euclideanPlaneEquivComplex) x =
      fderiv ℝ g (euclideanPlaneEquivComplex x) (1 : ℂ) := by
  rw [partialDeriv_def, linearIsometryEquiv_comp_right_fderiv euclideanPlaneEquivComplex g x]
  change fderiv ℝ g _ (euclideanPlaneEquivComplex (EuclideanSpace.single 0 (1 : ℝ))) = _
  rw [show euclideanPlaneEquivComplex (EuclideanSpace.single 0 (1 : ℝ)) = (1 : ℂ) by
    apply Complex.ext <;> simp [euclideanPlaneEquivComplex_apply]]

theorem partialDeriv_one_comp_euclideanPlaneEquivComplex (g : ℂ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : partialDeriv 1 (g ∘ euclideanPlaneEquivComplex) x =
      fderiv ℝ g (euclideanPlaneEquivComplex x) Complex.I := by
  rw [partialDeriv_def, linearIsometryEquiv_comp_right_fderiv euclideanPlaneEquivComplex g x]
  change fderiv ℝ g _ (euclideanPlaneEquivComplex (EuclideanSpace.single 1 (1 : ℝ))) = _
  rw [show euclideanPlaneEquivComplex (EuclideanSpace.single 1 (1 : ℝ)) = Complex.I by
    apply Complex.ext <;> simp [euclideanPlaneEquivComplex_apply]]

theorem isOpen_image_euclideanPlaneEquivComplex {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsOpen W) : IsOpen (euclideanPlaneEquivComplex '' W) :=
  euclideanPlaneEquivComplex.toHomeomorph.isOpenMap W hW

theorem starConvex_image_euclideanPlaneEquivComplex {x₀ : EuclideanSpace ℝ (Fin 2)}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hs : StarConvex ℝ x₀ W) :
    StarConvex ℝ (euclideanPlaneEquivComplex x₀) (euclideanPlaneEquivComplex '' W) :=
  hs.linear_image euclideanPlaneEquivComplex.toLinearMap

theorem contDiffOn_of_hasPlanarPotentialOn {P Q f : ℂ → ℝ} {U : Set ℂ} {m : ℕ}
    (hU : IsOpen U) (hP : ContDiffOn ℝ m P U) (hQ : ContDiffOn ℝ m Q U)
    (hpot : HasPlanarPotentialOn P Q f U) : ContDiffOn ℝ (m + 1) f U := by
  have hlin : ContDiffOn ℝ m (oneForm P Q) U := by
    rw [oneForm_eq_clm]; exact (hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
  exact ⟨fun h ↦ by simp at h, oneForm P Q, hlin, fun z hz ↦
    (hasPlanarPotentialOn_iff.mp hpot z hz).hasFDerivWithinAt⟩

/-- A `C¹` pair `(P, Q)` on open `W ⊆ ℝ²` with `∂₀ Q - ∂₁ P = 0` pulls back to a closed
planar `1`-form on `e '' W`. -/
theorem isClosedOneFormOn_comp_euclideanPlaneEquivComplex_symm
    {P Q : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsOpen W) (hP : ContDiffOn ℝ 1 P W) (hQ : ContDiffOn ℝ 1 Q W)
    (hcurl : ∀ x ∈ W, partialDeriv 0 Q x - partialDeriv 1 P x = 0) :
    IsClosedOneFormOn (P ∘ euclideanPlaneEquivComplex.symm)
      (Q ∘ euclideanPlaneEquivComplex.symm) (euclideanPlaneEquivComplex '' W) := by
  let e := euclideanPlaneEquivComplex; have hU := isOpen_image_euclideanPlaneEquivComplex hW
  have hcd : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ 1 f W →
      ContDiffOn ℝ 1 (f ∘ e.symm) (e '' W) := fun f hf ↦
    hf.comp e.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      (by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply])
  refine isClosedOneFormOn_iff.mpr ⟨fun z hz ↦ ⟨differentiableAt_of_isOpen hU (hcd P hP) hz,
    differentiableAt_of_isOpen hU (hcd Q hQ) hz⟩, ?_⟩
  rintro z ⟨x, hx, rfl⟩
  rw [curl_apply, fderiv_comp_euclideanPlaneEquivComplex_symm_one,
    fderiv_comp_euclideanPlaneEquivComplex_symm_I, e.symm_apply_apply]; exact hcurl x hx

/-- Poincaré potential on a star-convex open planar set `W ⊆ ℝ²` for any `C^m` (`1 ≤ m`)
curl-free pair `(P, Q)`. -/
theorem exists_potential_of_starConvex_curl_zero
    {x₀ : EuclideanSpace ℝ (Fin 2)} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : StarConvex ℝ x₀ W) (hW : IsOpen W) {m : ℕ} (hm : 1 ≤ m)
    {P Q : EuclideanSpace ℝ (Fin 2) → ℝ} (hP : ContDiffOn ℝ m P W) (hQ : ContDiffOn ℝ m Q W)
    (hcurl : ∀ x ∈ W, partialDeriv 0 Q x - partialDeriv 1 P x = 0) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ (m + 1) φ W ∧
      ∀ x ∈ W, partialDeriv 0 φ x = P x ∧ partialDeriv 1 φ x = Q x := by
  let e := euclideanPlaneEquivComplex; let U := e '' W
  have hU := isOpen_image_euclideanPlaneEquivComplex hW
  have hcl := isClosedOneFormOn_comp_euclideanPlaneEquivComplex_symm hW
    (hP.of_le (by exact_mod_cast hm)) (hQ.of_le (by exact_mod_cast hm)) hcurl
  have hsub : MapsTo e.symm U W := by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply]
  have hPU := hP.comp e.symm.toContinuousLinearEquiv.contDiff.contDiffOn hsub
  have hQU := hQ.comp e.symm.toContinuousLinearEquiv.contDiff.contDiffOn hsub
  have hpot := PaperLib.StarConvex.hasPlanarPotentialOn_planarPoincarePotential
    (starConvex_image_euclideanPlaneEquivComplex hs) hU (hPU.of_le (by exact_mod_cast hm))
    (hQU.of_le (by exact_mod_cast hm)) hcl
  refine ⟨planarPoincarePotential (e x₀) (P ∘ e.symm) (Q ∘ e.symm) ∘ e,
    (contDiffOn_of_hasPlanarPotentialOn hU hPU hQU hpot).comp
      e.toContinuousLinearEquiv.contDiff.contDiffOn (fun x hx ↦ ⟨x, hx, rfl⟩), fun x hx ↦ ?_⟩
  have hf := (hasPlanarPotentialOn_iff_fderiv_apply.mp hpot (e x) ⟨x, hx, rfl⟩).2
  rw [partialDeriv_zero_comp_euclideanPlaneEquivComplex,
    partialDeriv_one_comp_euclideanPlaneEquivComplex]
  dsimp [Function.comp] at hf; rwa [e.symm_apply_apply] at hf

end PlaneComplexBridges

private lemma contDiffOn_toEuclideanLin_gradient
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsOpen W) (hσ : IsRegularStressOn σ W) (hψ : ContDiffOn ℝ 2 ψ W) :
    ContDiffOn ℝ 1 (fun y ↦ (σ y).toEuclideanLin (gradient ψ y)) W := by
  have hσ' := (isRegularStressOn_iff.mp hσ).2
  have hgrad := contDiffOn_gradient 1 hW hψ (by norm_num)
  have hpi : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun y ↦ (σ y).toEuclideanLin (gradient ψ y) i) W := by
    intro i
    rw [show (fun y ↦ (σ y).toEuclideanLin (gradient ψ y) i) =
        fun y ↦ ∑ j : Fin 2, σ y i j * gradient ψ y j from funext fun y ↦ by
      change ((σ y).mulVec (gradient ψ y).ofLp) i = _; simp [Matrix.mulVec, dotProduct]]
    exact ContDiffOn.sum fun j _ ↦
      (hσ' i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hgrad)
  exact contDiffOn_pi2 (hpi 0) (hpi 1)

private lemma continuousOn_planarTrace_of_isRegularStressOn
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hσ : IsRegularStressOn σ W) :
    ContinuousOn (fun x ↦ planarTrace (σ x)) W :=
  (((isRegularStressOn_iff.mp hσ).2 0 0).continuousOn.add
    ((isRegularStressOn_iff.mp hσ).2 1 1).continuousOn).congr fun _ _ ↦ planarTrace_apply _

private lemma integrableOn_of_continuousOn {d : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f W) : IntegrableOn f Ω :=
  (hf.mono hΩW).integrableOn_compact hΩ.isCompact

private lemma surfaceMeasure_congr_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ x ∈ frontier Ω, f x = g x) :
    ∫ x, f x ∂surfaceMeasure Ω = ∫ x, g x ∂surfaceMeasure Ω := by
  rw [← hΩ.surfaceMeasure_interior]
  exact integral_congr_ae <|
    (ae_surfaceMeasure_frontier (interior Ω)).mono fun x hx ↦ hfg x (hΩ.frontier_interior ▸ hx)

private lemma surfaceMeasure_inner_eq_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ x ∈ frontier Ω, ⟪u x, v x⟫_ℝ = 0) : ∫ x, ⟪u x, v x⟫_ℝ ∂surfaceMeasure Ω = 0 :=
  (surfaceMeasure_congr_frontier hΩ h0).trans (by simp)

private lemma integral_inner_eq_zero_of_left_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x ∈ Ω, f x = 0) : ∫ x in Ω, ⟪f x, g x⟫_ℝ = 0 :=
  (setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
    rw [hf x hx, inner_zero_left]).trans (by simp)

private lemma partialDeriv_congr_open {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hfg : ∀ y ∈ U, f y = g y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (k : Fin 2) :
    partialDeriv k f x = partialDeriv k g x :=
  partialDeriv_congr_nhds (by filter_upwards [hU.mem_nhds hx] with y hy; exact hfg y hy) k

private lemma partialDeriv2_congr_open {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hfg : ∀ y ∈ U, f y = g y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (a b : Fin 2) :
    partialDeriv a (partialDeriv b f) x = partialDeriv a (partialDeriv b g) x :=
  partialDeriv_congr_nhds
    (by filter_upwards [hU.mem_nhds hx] with y hy; exact partialDeriv_congr_open hU hfg hy b) a

private lemma partialDeriv2_const_mul {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (a b : Fin 2) :
    partialDeriv a (partialDeriv b (fun y ↦ c * f y)) x =
      c * partialDeriv a (partialDeriv b f) x := by
  have hev : partialDeriv b (fun y ↦ c * f y) =ᶠ[𝓝 x] fun y ↦ c * partialDeriv b f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact partialDeriv_const_mul c b (differentiableAt_of_isOpen hU (hf.of_le (by norm_num)) hy)
  rw [partialDeriv_congr_nhds hev a, partialDeriv_const_mul c a
    (differentiableAt_of_isOpen hU (contDiffOn_partialDeriv 1 hU hf (by norm_num) b) hx)]

private lemma partialDeriv2_add {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (a b : Fin 2) :
    partialDeriv a (partialDeriv b (fun y ↦ f y + g y)) x =
      partialDeriv a (partialDeriv b f) x + partialDeriv a (partialDeriv b g) x := by
  have hev : partialDeriv b (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv b f y + partialDeriv b g y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact partialDeriv_add b (differentiableAt_of_isOpen hU (hf.of_le (by norm_num)) hy)
      (differentiableAt_of_isOpen hU (hg.of_le (by norm_num)) hy)
  rw [partialDeriv_congr_nhds hev a, partialDeriv_add a
    (differentiableAt_of_isOpen hU (contDiffOn_partialDeriv 1 hU hf (by norm_num) b) hx)
    (differentiableAt_of_isOpen hU (contDiffOn_partialDeriv 1 hU hg (by norm_num) b) hx)]

private lemma integrableOn_pd2_mul {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 2 f W) (hg : ContDiffOn ℝ 2 g W)
    (a b c d : Fin 2) :
    IntegrableOn (fun x ↦ partialDeriv a (partialDeriv b f) x *
      partialDeriv c (partialDeriv d g) x) Ω :=
  integrableOn_of_continuousOn hΩ hΩW <|
    (contDiffOn_partialDeriv 0 hW (contDiffOn_partialDeriv 1 hW hf (by norm_num) b)
      (by norm_num) a).continuousOn.mul
    (contDiffOn_partialDeriv 0 hW (contDiffOn_partialDeriv 1 hW hg (by norm_num) d)
      (by norm_num) c).continuousOn

private lemma integral_partialDeriv_add_eq_zero {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {A B : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 1 A W) (hB : ContDiffOn ℝ 1 B W)
    (hbdy : ∀ x ∈ frontier Ω, A x = 0 ∧ B x = 0) :
    ∫ x in Ω, (partialDeriv 0 A x + partialDeriv 1 B x) = 0 := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ !₂[A y, B y]
  have hF_cd : ContDiffOn ℝ 1 F W := contDiffOn_pi2 hA hB
  have hgg := gaussGreen_outward (by norm_num : 2 ≤ 2) hΩ hW hΩW hF_cd
  have hbdry0 := surfaceMeasure_inner_eq_zero hΩ (u := F) (v := boundaryOutwardUnitNormal Ω)
    fun x hx ↦ by
      have hFx : F x = 0 := by ext i; fin_cases i <;> [exact (hbdy x hx).1; exact (hbdy x hx).2]
      rw [hFx, inner_zero_left]
  have hdiv_eq : (∫ x in Ω, divVec F x) = ∫ x in Ω, (partialDeriv 0 A x + partialDeriv 1 B x) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
      rw [divVec_eq_sum_single (differentiableAt_of_isOpen hW hF_cd (hΩW hx)),
        Fin.sum_univ_two]; rfl
  rw [hbdry0, hdiv_eq] at hgg; exact hgg

/-! ### 2. Airy Stress Operator, Theorem 3.1 (`ipTraces`), and Appendix B (`ip`) -/

section AiryStressAndTheorem3_1

/-- Airy stress tensor
`\sigma = \begin{pmatrix} \psi_{yy} & -\psi_{xy} \\ -\psi_{xy} & \psi_{xx} \end{pmatrix}`
associated to `\psi : ℝ² → ℝ`. Using `-∂₀∂₁ ψ` on both off-diagonals ensures symmetry
unconditionally; for `C²` `\psi`, Clairaut symmetry equates `∂₀∂₁ ψ` and `∂₁∂₀ ψ`. -/
def airyStress (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![partialDeriv 1 (partialDeriv 1 ψ) x, -partialDeriv 0 (partialDeriv 1 ψ) x],
    ![-partialDeriv 0 (partialDeriv 1 ψ) x, partialDeriv 0 (partialDeriv 0 ψ) x]]

theorem airyStress_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    airyStress ψ x =
      Matrix.of ![![partialDeriv 1 (partialDeriv 1 ψ) x, -partialDeriv 0 (partialDeriv 1 ψ) x],
        ![-partialDeriv 0 (partialDeriv 1 ψ) x, partialDeriv 0 (partialDeriv 0 ψ) x]] := by rfl

@[simp, grind =] theorem airyStress_apply_00 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    airyStress ψ x 0 0 = partialDeriv 1 (partialDeriv 1 ψ) x := by rfl
@[simp, grind =] theorem airyStress_apply_01 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    airyStress ψ x 0 1 = -partialDeriv 0 (partialDeriv 1 ψ) x := by rfl
@[simp, grind =] theorem airyStress_apply_10 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    airyStress ψ x 1 0 = -partialDeriv 0 (partialDeriv 1 ψ) x := by rfl
@[simp, grind =] theorem airyStress_apply_11 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    airyStress ψ x 1 1 = partialDeriv 0 (partialDeriv 0 ψ) x := by rfl

theorem isSymm_airyStress (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (airyStress ψ x).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem planarTrace_airyStress (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarTrace (airyStress ψ x) =
      partialDeriv 1 (partialDeriv 1 ψ) x + partialDeriv 0 (partialDeriv 0 ψ) x := by
  rw [planarTrace_apply, airyStress_apply_00, airyStress_apply_11]

theorem planarTrace_airyStress_eq_laplacian {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x) :
    planarTrace (airyStress ψ x) = Δ ψ x := by
  rw [planarTrace_airyStress, laplacian_fin_two hψ]; ring

private lemma contDiffOn_airyStress_entry (m : ℕ) {n : WithTop ℕ∞}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsOpen W) (hψ : ContDiffOn ℝ n ψ W) (hmn : (m : WithTop ℕ∞) + 2 ≤ n)
    (i j : Fin 2) : ContDiffOn ℝ m (fun x ↦ airyStress ψ x i j) W := by
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ n :=
    (by push_cast; ring : ((m + 1 : ℕ) : WithTop ℕ∞) + 1 = (m : WithTop ℕ∞) + 2).trans_le hmn
  have hm0 : (m : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by push_cast; rfl
  have h1 := contDiffOn_partialDeriv (m + 1) hW hψ hm1 1
  fin_cases i <;> fin_cases j
  · exact contDiffOn_partialDeriv m hW h1 hm0 1
  · exact (contDiffOn_partialDeriv m hW h1 hm0 0).neg
  · exact (contDiffOn_partialDeriv m hW h1 hm0 0).neg
  · exact contDiffOn_partialDeriv m hW (contDiffOn_partialDeriv (m + 1) hW hψ hm1 0) hm0 0

theorem isRegularStressOn_airyStress {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 3 ψ W) :
    IsRegularStressOn (airyStress ψ) W :=
  isRegularStressOn_iff.mpr ⟨fun x _ ↦ isSymm_airyStress ψ x,
    fun i j ↦ contDiffOn_airyStress_entry 1 hW hψ (by norm_num) i j⟩

/-- An Airy stress field `airyStress ψ` of a `C³` potential is automatically divergence-free. -/
theorem tensorDiv_airyStress_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 3 ψ W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) : tensorDiv (airyStress ψ) x = 0 := by
  have h10 : ∀ y ∈ W, airyStress ψ y 1 0 = -partialDeriv 1 (partialDeriv 0 ψ) y := fun y hy ↦ by
    rw [airyStress_apply_10, partialDeriv_comm_of_contDiffOn hW (hψ.of_le (by norm_num)) hy 0 1]
  ext i; fin_cases i
  · change tensorDiv (airyStress ψ) x 0 = 0
    rw [(tensorDiv_fin_two (airyStress ψ) x).1,
      show (fun y ↦ airyStress ψ y 0 0) = partialDeriv 1 (partialDeriv 1 ψ) from rfl,
      show (fun y ↦ airyStress ψ y 0 1) = fun y ↦ -partialDeriv 0 (partialDeriv 1 ψ) y from rfl,
      partialDeriv_neg, partialDeriv_comm_of_contDiffOn hW
        (contDiffOn_partialDeriv 2 hW hψ (by norm_num) 1) hx 0 1, add_neg_cancel]
  · change tensorDiv (airyStress ψ) x 1 = 0
    rw [(tensorDiv_fin_two (airyStress ψ) x).2, partialDeriv_congr_open hW h10 hx 0,
      partialDeriv_neg, show (fun y ↦ airyStress ψ y 1 1) = partialDeriv 0 (partialDeriv 0 ψ)
      from rfl, partialDeriv_comm_of_contDiffOn hW
        (contDiffOn_partialDeriv 2 hW hψ (by norm_num) 0) hx 0 1, neg_add_cancel]

/-- Pointwise divergence identity pairing a symmetric `C¹` stress `σ` with an Airy gradient
`∇ψ`: `div(σ ∇ψ) = ⟪div σ, ∇ψ⟫ + \bar{σ} Δψ - ⟪σ, airyStress ψ⟫`. -/
theorem divVec_toEuclideanLin_gradient_eq
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsOpen W) (hσ : IsRegularStressOn σ W) (hψ : ContDiffOn ℝ 2 ψ W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    divVec (fun y ↦ (σ y).toEuclideanLin (gradient ψ y)) x = ⟪tensorDiv σ x, gradient ψ x⟫_ℝ +
      planarTrace (σ x) * planarTrace (airyStress ψ x) - ⟪σ x, airyStress ψ x⟫_ℝ := by
  have hF_diff := differentiableAt_of_isOpen hW (contDiffOn_toEuclideanLin_gradient hW hσ hψ) hx
  have hg_diff : ∀ j : Fin 2, DifferentiableAt ℝ (partialDeriv j ψ) x := fun j ↦
    differentiableAt_of_isOpen hW (contDiffOn_partialDeriv 1 hW hψ (by norm_num) j) hx
  have hσ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ σ y i j) x :=
    fun i j ↦ hσ.differentiableAt_entry hW hx i j
  have hcoord : ∀ i : Fin 2, (fun y ↦ ((σ y).toEuclideanLin (gradient ψ y)) i) =
      fun y ↦ ∑ j : Fin 2, σ y i j * partialDeriv j ψ y := fun i ↦ by
    ext y; change ((σ y).mulVec (gradient ψ y).ofLp) i = _; rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [gradient_apply_eq_partialDeriv]
  have hsum : (∑ i : Fin 2, fderiv ℝ (fun y ↦ ((σ y).toEuclideanLin (gradient ψ y)) i) x
        (EuclideanSpace.single i (1 : ℝ))) =
      ∑ i : Fin 2, ∑ j : Fin 2, (partialDeriv i (fun y ↦ σ y i j) x * partialDeriv j ψ x +
        σ x i j * partialDeriv i (partialDeriv j ψ) x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change partialDeriv i (fun y ↦ ((σ y).toEuclideanLin (gradient ψ y)) i) x = _
    rw [hcoord i, partialDeriv_def, fderiv_fun_sum (A := fun j y ↦ σ y i j * partialDeriv j ψ y)
        fun j _ ↦ (hσ_diff i j).mul (hg_diff j), sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_mul i (hσ_diff i j) (hg_diff j)
  have hsym_ev : ∀ i j : Fin 2, ∀ y ∈ W, σ y i j = σ y j i :=
    fun i j y hy ↦ ((isRegularStressOn_iff.mp hσ).1 y hy).apply j i
  have hinner_div : ⟪tensorDiv σ x, gradient ψ x⟫_ℝ =
      ∑ j : Fin 2, tensorDiv σ x j * partialDeriv j ψ x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradient_apply_eq_partialDeriv]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [divVec_eq_sum_single hF_diff, hsum, hinner_div, frobenius_real_inner_eq_sum_mul,
    planarTrace_apply, planarTrace_airyStress]
  simp only [Fin.sum_univ_two, (tensorDiv_fin_two σ x).1, (tensorDiv_fin_two σ x).2,
    airyStress_apply_00, airyStress_apply_01, airyStress_apply_10, airyStress_apply_11,
    partialDeriv_congr_open hW (hsym_ev 1 0) hx 0,
    partialDeriv_congr_open hW (hsym_ev 0 1) hx 1,
    partialDeriv_comm_of_contDiffOn hW hψ hx 1 0]; ring

/-- Integrated stress–trace identity on any compact smooth planar domain `Ω ⊆ W`:
`∫_Ω ⟪σ₁, airyStress ψ₂⟫ - ∫_Ω \bar{σ₁} \bar{σ₂} = ∫_Ω ⟪div σ₁, ∇ψ₂⟫ - ∫_{∂Ω} ⟪∇ψ₂, σ₁ n⟫`. -/
theorem integral_inner_airyStress_sub_planarTrace
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ₁ : IsRegularStressOn σ₁ W) (hψ₂ : ContDiffOn ℝ 2 ψ₂ W) :
    (∫ x in Ω, ⟪σ₁ x, airyStress ψ₂ x⟫_ℝ) -
        (∫ x in Ω, planarTrace (σ₁ x) * planarTrace (airyStress ψ₂ x)) =
      (∫ x in Ω, ⟪tensorDiv σ₁ x, gradient ψ₂ x⟫_ℝ) -
        ∫ x, ⟪gradient ψ₂ x, stressTraction σ₁ Ω x⟫_ℝ ∂surfaceMeasure Ω := by
  have hgg := gaussGreen_outward (by norm_num : 2 ≤ 2) hΩ hW hΩW
    (contDiffOn_toEuclideanLin_gradient hW hσ₁ hψ₂)
  have hairy_cont : ContinuousOn (airyStress ψ₂) W :=
    continuousOn_iff_continuous_domRestrict.mpr <| continuous_matrix fun i j ↦
      continuousOn_iff_continuous_domRestrict.mp
        (contDiffOn_airyStress_entry 0 hW hψ₂ (by norm_num) i j).continuousOn
  have h_in_int := integrableOn_of_continuousOn hΩ hΩW (hσ₁.continuousOn.inner hairy_cont)
  have h_tr_int : IntegrableOn
      (fun x ↦ planarTrace (σ₁ x) * planarTrace (airyStress ψ₂ x)) Ω :=
    integrableOn_of_continuousOn hΩ hΩW ((continuousOn_planarTrace_of_isRegularStressOn hσ₁).mul
      (((contDiffOn_airyStress_entry 0 hW hψ₂ (by norm_num) 0 0).continuousOn.add
        (contDiffOn_airyStress_entry 0 hW hψ₂ (by norm_num) 1 1).continuousOn).congr
        fun _ _ ↦ planarTrace_apply _))
  have h_div_int := integrableOn_of_continuousOn hΩ hΩW ((hσ₁.continuousOn_tensorDiv hW).inner
    (contDiffOn_gradient 1 hW hψ₂ (by norm_num)).continuousOn)
  have h_sum_int : IntegrableOn (fun x ↦ ⟪tensorDiv σ₁ x, gradient ψ₂ x⟫_ℝ +
      planarTrace (σ₁ x) * planarTrace (airyStress ψ₂ x)) Ω := h_div_int.add h_tr_int
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet (fun x hx ↦
        divVec_toEuclideanLin_gradient_eq hW hσ₁ hψ₂ (hΩW hx)),
      integral_sub h_sum_int h_in_int, integral_add h_div_int h_tr_int,
      surfaceMeasure_congr_frontier hΩ
        (f := fun x ↦ ⟪(σ₁ x).toEuclideanLin (gradient ψ₂ x), boundaryOutwardUnitNormal Ω x⟫_ℝ)
        (g := fun x ↦ ⟪gradient ψ₂ x, stressTraction σ₁ Ω x⟫_ℝ) fun x hx ↦ by
          rw [inner_toEuclideanLin_comm ((isRegularStressOn_iff.mp hσ₁).1 x
            (hΩW (hΩ.frontier_subset hx))), stressTraction_def]] at hgg
  linarith

/-- **Theorem 3.1 on arbitrary compact smooth domains**: for any residual
stress `σ₁ ∈ \mathcal{Q}_R` and `σ₂ = airyStress ψ₂` on `Ω`,
`∫_Ω ⟪σ₁, σ₂⟫ = ∫_Ω \bar{σ₁} \bar{σ₂}`. -/
theorem integral_inner_eq_integral_planarTrace_of_airyStress
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ₁ : IsResidualStress σ₁ Ω W) (hψ₂ : ContDiffOn ℝ 2 ψ₂ W)
    (hσ₂ : ∀ x ∈ Ω, σ₂ x = airyStress ψ₂ x) :
    ∫ x in Ω, ⟪σ₁ x, σ₂ x⟫_ℝ = ∫ x in Ω, planarTrace (σ₁ x) * planarTrace (σ₂ x) := by
  rcases isResidualStress_iff.mp hσ₁ with ⟨h1r, h1f, h1d⟩
  have hid := integral_inner_airyStress_sub_planarTrace hΩ hW hΩW h1r hψ₂
  have hdiv0 := integral_inner_eq_zero_of_left_zero hΩ (g := gradient ψ₂) h1d
  have hbdry0 := surfaceMeasure_inner_eq_zero hΩ (u := gradient ψ₂) (v := stressTraction σ₁ Ω)
    fun x hx ↦ by rw [h1f x hx, inner_zero_right]
  have hl1 : (∫ x in Ω, ⟪σ₁ x, airyStress ψ₂ x⟫_ℝ) = ∫ x in Ω, ⟪σ₁ x, σ₂ x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦
      congrArg (⟪σ₁ x, ·⟫_ℝ) (hσ₂ x hx).symm
  have hl2 : (∫ x in Ω, planarTrace (σ₁ x) * planarTrace (airyStress ψ₂ x)) =
      ∫ x in Ω, planarTrace (σ₁ x) * planarTrace (σ₂ x) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by rw [hσ₂ x hx]
  rw [hdiv0, hbdry0, hl1, hl2] at hid; linarith

private lemma integral_partialDeriv_mul_comm {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ 2 u W) (hv : ContDiffOn ℝ 1 v W)
    (hbdy : ∀ x ∈ frontier Ω, v x = 0) :
    ∫ x in Ω, partialDeriv 0 u x * partialDeriv 1 v x =
      ∫ x in Ω, partialDeriv 1 u x * partialDeriv 0 v x := by
  have hu0 := contDiffOn_partialDeriv 1 hW hu (by norm_num) 0
  have hu1 := contDiffOn_partialDeriv 1 hW hu (by norm_num) 1
  have hAB := integral_partialDeriv_add_eq_zero hΩ hW hΩW (hu1.neg.mul hv) (hu0.mul hv)
    fun x hx ↦ ⟨mul_eq_zero.mpr (Or.inr (hbdy x hx)), mul_eq_zero.mpr (Or.inr (hbdy x hx))⟩
  have i1 : IntegrableOn (fun x ↦ partialDeriv 0 u x * partialDeriv 1 v x) Ω :=
    integrableOn_of_continuousOn hΩ hΩW
      (hu0.continuousOn.mul (contDiffOn_partialDeriv 0 hW hv (by norm_num) 1).continuousOn)
  have i2 : IntegrableOn (fun x ↦ partialDeriv 1 u x * partialDeriv 0 v x) Ω :=
    integrableOn_of_continuousOn hΩ hΩW
      (hu1.continuousOn.mul (contDiffOn_partialDeriv 0 hW hv (by norm_num) 0).continuousOn)
  have hcongr : (∫ x in Ω, (partialDeriv 0 (fun y ↦ -partialDeriv 1 u y * v y) x +
        partialDeriv 1 (fun y ↦ partialDeriv 0 u y * v y) x)) =
      ∫ x in Ω, (partialDeriv 0 u x * partialDeriv 1 v x -
        partialDeriv 1 u x * partialDeriv 0 v x) := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    have hxW := hΩW hx
    rw [show (fun y ↦ -partialDeriv 1 u y * v y) = fun y ↦ -(partialDeriv 1 u y * v y) from
        funext fun y ↦ by ring, partialDeriv_neg,
      partialDeriv_mul 0 (differentiableAt_of_isOpen hW hu1 hxW)
        (differentiableAt_of_isOpen hW hv hxW),
      partialDeriv_mul 1 (differentiableAt_of_isOpen hW hu0 hxW)
        (differentiableAt_of_isOpen hW hv hxW),
      partialDeriv_comm_of_contDiffOn hW hu hxW 0 1]; ring
  rw [hcongr, integral_sub i1 i2] at hAB; linarith

/-- **Appendix B (`\label{ip}`, Eq. `\ref{firstCond}`)**:
`∫_Ω ψ₁_{,xy} ψ₂_{,xy} = ∫_Ω ψ₁_{,yy} ψ₂_{,xx}` when `∇ψ₂ = 0` on `∂Ω`. -/
theorem integral_hessian_mixed_eq_yy_xx
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W)
    (hΩW : Ω ⊆ W) {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ₁ : ContDiffOn ℝ 3 ψ₁ W)
    (hψ₂ : ContDiffOn ℝ 2 ψ₂ W) (hbdy : ∀ x ∈ frontier Ω, gradient ψ₂ x = 0) :
    ∫ x in Ω, partialDeriv 0 (partialDeriv 1 ψ₁) x * partialDeriv 0 (partialDeriv 1 ψ₂) x =
      ∫ x in Ω, partialDeriv 1 (partialDeriv 1 ψ₁) x * partialDeriv 0 (partialDeriv 0 ψ₂) x := by
  have hid := integral_partialDeriv_mul_comm hΩ hW hΩW
    (contDiffOn_partialDeriv 2 hW hψ₁ (by norm_num) 1)
    (contDiffOn_partialDeriv 1 hW hψ₂ (by norm_num) 0)
    fun x hx ↦ by rw [← gradient_apply_eq_partialDeriv, hbdy x hx, PiLp.zero_apply]
  rwa [setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
    rw [partialDeriv_comm_of_contDiffOn hW hψ₂ (hΩW hx) 1 0]] at hid

/-- **Appendix B (`\label{ip}`, Eq. `\ref{secondCond}`)**:
`∫_Ω ψ₁_{,xy} ψ₂_{,xy} = ∫_Ω ψ₁_{,xx} ψ₂_{,yy}` when `∇ψ₂ = 0` on `∂Ω`. -/
theorem integral_hessian_mixed_eq_xx_yy
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W)
    (hΩW : Ω ⊆ W) {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ₁ : ContDiffOn ℝ 3 ψ₁ W)
    (hψ₂ : ContDiffOn ℝ 2 ψ₂ W) (hbdy : ∀ x ∈ frontier Ω, gradient ψ₂ x = 0) :
    ∫ x in Ω, partialDeriv 0 (partialDeriv 1 ψ₁) x * partialDeriv 0 (partialDeriv 1 ψ₂) x =
      ∫ x in Ω, partialDeriv 0 (partialDeriv 0 ψ₁) x * partialDeriv 1 (partialDeriv 1 ψ₂) x := by
  have hid := integral_partialDeriv_mul_comm hΩ hW hΩW
    (contDiffOn_partialDeriv 2 hW hψ₁ (by norm_num) 0)
    (contDiffOn_partialDeriv 1 hW hψ₂ (by norm_num) 1)
    fun x hx ↦ by rw [← gradient_apply_eq_partialDeriv, hbdy x hx, PiLp.zero_apply]
  exact (setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
    rw [partialDeriv_comm_of_contDiffOn hW (hψ₁.of_le (by norm_num)) (hΩW hx) 1 0]).trans
    hid.symm

/-- **Appendix B second proof of Theorem 3.1**: under `∇ψ₂ = 0` on `∂Ω`,
`∫_Ω ⟪airyStress ψ₁, airyStress ψ₂⟫ = ∫_Ω \bar{σ₁} \bar{σ₂}`. -/
theorem integral_inner_airyStress_eq_planarTrace_of_gradient_frontier_eq_zero
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W)
    (hΩW : Ω ⊆ W) {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ₁ : ContDiffOn ℝ 3 ψ₁ W) (hψ₂ : ContDiffOn ℝ 2 ψ₂ W)
    (hbdy : ∀ x ∈ frontier Ω, gradient ψ₂ x = 0) :
    ∫ x in Ω, ⟪airyStress ψ₁ x, airyStress ψ₂ x⟫_ℝ =
      ∫ x in Ω, planarTrace (airyStress ψ₁ x) * planarTrace (airyStress ψ₂ x) := by
  have h1 := integral_hessian_mixed_eq_yy_xx hΩ hW hΩW hψ₁ hψ₂ hbdy
  have h2 := integral_hessian_mixed_eq_xx_yy hΩ hW hΩW hψ₁ hψ₂ hbdy
  have hψ₁2 : ContDiffOn ℝ 2 ψ₁ W := hψ₁.of_le (by norm_num)
  let p (a b c d : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    partialDeriv a (partialDeriv b ψ₁) x * partialDeriv c (partialDeriv d ψ₂) x
  have hi : ∀ a b c d, IntegrableOn (p a b c d) Ω :=
    fun a b c d ↦ integrableOn_pd2_mul hΩ hW hΩW hψ₁2 hψ₂ a b c d
  have hin : IntegrableOn (fun x ↦ ⟪airyStress ψ₁ x, airyStress ψ₂ x⟫_ℝ) Ω :=
    (((hi 1 1 1 1).add (hi 0 1 0 1)).add ((hi 0 1 0 1).add (hi 0 0 0 0))).congr_fun
      (fun x _ ↦ by
        simp only [Pi.add_apply, p]; rw [frobenius_real_inner_eq_sum_mul]
        simp only [Fin.sum_univ_two, airyStress_apply_00, airyStress_apply_01,
          airyStress_apply_10, airyStress_apply_11]; ring) hΩ.isClosed.measurableSet
  have htr : IntegrableOn (fun x ↦ planarTrace (airyStress ψ₁ x) * planarTrace (airyStress ψ₂ x))
      Ω := (((hi 1 1 1 1).add (hi 1 1 0 0)).add ((hi 0 0 1 1).add (hi 0 0 0 0))).congr_fun
    (fun x _ ↦ by simp only [Pi.add_apply, p, planarTrace_airyStress]; ring)
    hΩ.isClosed.measurableSet
  have d1 : IntegrableOn (fun x ↦ p 0 1 0 1 x - p 1 1 0 0 x) Ω := (hi 0 1 0 1).sub (hi 1 1 0 0)
  have d2 : IntegrableOn (fun x ↦ p 0 1 0 1 x - p 0 0 1 1 x) Ω := (hi 0 1 0 1).sub (hi 0 0 1 1)
  have hsub : (∫ x in Ω, (⟪airyStress ψ₁ x, airyStress ψ₂ x⟫_ℝ -
      planarTrace (airyStress ψ₁ x) * planarTrace (airyStress ψ₂ x))) =
      (∫ x in Ω, p 0 1 0 1 x - p 1 1 0 0 x) + ∫ x in Ω, p 0 1 0 1 x - p 0 0 1 1 x := by
    rw [← integral_add d1 d2]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
    rw [frobenius_real_inner_eq_sum_mul, planarTrace_airyStress, planarTrace_airyStress]
    simp only [Fin.sum_univ_two, airyStress_apply_00, airyStress_apply_01,
      airyStress_apply_10, airyStress_apply_11, p]; ring
  rw [integral_sub hin htr, integral_sub (hi 0 1 0 1) (hi 1 1 0 0),
    integral_sub (hi 0 1 0 1) (hi 0 0 1 1)] at hsub; linarith

/-- **Existence of an Airy stress potential on open star-convex domains**: every `C¹` symmetric
divergence-free stress `σ` on an open star-convex set `W ⊆ ℝ²` satisfies `σ = airyStress ψ` on
`W` for an explicit `C³` scalar function `ψ`. -/
theorem exists_airyPotential_of_starConvex
    {x₀ : EuclideanSpace ℝ (Fin 2)} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : StarConvex ℝ x₀ W) (hW : IsOpen W)
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : IsRegularStressOn σ W) (hdiv : ∀ x ∈ W, tensorDiv σ x = 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ 3 ψ W ∧ ∀ x ∈ W, airyStress ψ x = σ x := by
  have hσ_symm := (isRegularStressOn_iff.mp hσ).1; have hσ_cd := (isRegularStressOn_iff.mp hσ).2
  obtain ⟨u, hu_cd, hu_pd⟩ := exists_potential_of_starConvex_curl_zero hs hW (m := 1) le_rfl
    (hσ_cd 0 1).neg (hσ_cd 0 0) fun x hx ↦ by
      rw [partialDeriv_neg]; have hd := (tensorDiv_fin_two σ x).1
      rw [hdiv x hx, PiLp.zero_apply] at hd; linarith
  obtain ⟨v, hv_cd, hv_pd⟩ := exists_potential_of_starConvex_curl_zero hs hW (m := 1) le_rfl
    (hσ_cd 1 1) (hσ_cd 1 0).neg fun x hx ↦ by
      rw [partialDeriv_neg]; have hd := (tensorDiv_fin_two σ x).2
      rw [hdiv x hx, PiLp.zero_apply] at hd; linarith
  obtain ⟨ψ, hψ_cd, hψ_pd⟩ := exists_potential_of_starConvex_curl_zero hs hW (m := 2)
    (by norm_num) hv_cd hu_cd fun x hx ↦ by
      rw [(hu_pd x hx).1, (hv_pd x hx).2, (hσ_symm x hx).apply 1 0]; ring
  refine ⟨ψ, hψ_cd, fun x hx ↦ ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · rw [airyStress_apply_00, partialDeriv_congr_open hW (fun y hy ↦ (hψ_pd y hy).2) hx 1,
      (hu_pd x hx).2]
  · rw [airyStress_apply_01, partialDeriv_congr_open hW (fun y hy ↦ (hψ_pd y hy).2) hx 0,
      (hu_pd x hx).1, neg_neg]
  · rw [airyStress_apply_10, partialDeriv_congr_open hW (fun y hy ↦ (hψ_pd y hy).2) hx 0,
      (hu_pd x hx).1, neg_neg, (hσ_symm x hx).apply 1 0]
  · rw [airyStress_apply_11, partialDeriv_congr_open hW (fun y hy ↦ (hψ_pd y hy).1) hx 0,
      (hv_pd x hx).1]

/-- **Theorem 3.1 on star-convex domains**: any residual stress
`σ₁ ∈ \mathcal{Q}_R` and regular divergence-free `σ₂` satisfy
`∫_Ω ⟪σ₁, σ₂⟫ = ∫_Ω \bar{σ₁} \bar{σ₂}`. -/
theorem integral_inner_eq_integral_planarTrace_of_starConvex
    {x₀ : EuclideanSpace ℝ (Fin 2)} {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hs : StarConvex ℝ x₀ W) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ₁ : IsResidualStress σ₁ Ω W) (hσ₂ : IsRegularStressOn σ₂ W)
    (hdiv₂ : ∀ x ∈ W, tensorDiv σ₂ x = 0) :
    ∫ x in Ω, ⟪σ₁ x, σ₂ x⟫_ℝ = ∫ x in Ω, planarTrace (σ₁ x) * planarTrace (σ₂ x) := by
  obtain ⟨ψ₂, hψ₂, hairy⟩ := exists_airyPotential_of_starConvex hs hW hσ₂ hdiv₂
  exact integral_inner_eq_integral_planarTrace_of_airyStress hΩ hW hΩW hσ₁
    (hψ₂.of_le (by norm_num)) fun x hx ↦ (hairy x (hΩW hx)).symm

/-- **$L^2$ Frobenius norm equals $L^2$ trace norm** for any residual stress represented by an
Airy potential on `Ω`. -/
theorem planarTrace_normSq_eq_frobenius_normSq {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : IsResidualStress η Ω W) (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ Ω, η x = airyStress ψ x) :
    ∫ x in Ω, ‖η x‖ ^ 2 = ∫ x in Ω, planarTrace (η x) ^ 2 := by
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet
      fun x _ ↦ (real_inner_self_eq_norm_sq _).symm,
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ sq _,
    integral_inner_eq_integral_planarTrace_of_airyStress hΩ hW hΩW hη hψ hη_airy]

/-- On an open star-convex domain `W`, any residual stress `η ∈ \mathcal{Q}_R` with `div η = 0` on
`W` satisfies `∫_Ω ‖η‖² = ∫_Ω \bar{η}²`. -/
theorem planarTrace_normSq_eq_frobenius_normSq_of_starConvex
    {x₀ : EuclideanSpace ℝ (Fin 2)} {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hs : StarConvex ℝ x₀ W) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hη : IsResidualStress η Ω W) (hdiv : ∀ x ∈ W, tensorDiv η x = 0) :
    ∫ x in Ω, ‖η x‖ ^ 2 = ∫ x in Ω, planarTrace (η x) ^ 2 := by
  obtain ⟨ψ, hψ, hairy⟩ := exists_airyPotential_of_starConvex hs hW
    (isResidualStress_iff.mp hη).1 hdiv
  exact planarTrace_normSq_eq_frobenius_normSq hΩ hW hΩW hη (hψ.of_le (by norm_num))
    fun x hx ↦ (hairy x (hΩW hx)).symm

private lemma eq_zero_on_interior_of_nonneg_integral_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g (interior Ω)) (hg_nonneg : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_int : IntegrableOn g Ω) (hΩm : MeasurableSet Ω) (hint0 : ∫ x in Ω, g x = 0) :
    ∀ x ∈ interior Ω, g x = 0 := by
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem
    isOpen_interior.measurableSet fun x hx ↦ hg_nonneg x (interior_subset hx))
    (hg_int.mono_set interior_subset)).mp (le_antisymm
      ((setIntegral_mono_set hg_int (ae_restrict_of_forall_mem hΩm hg_nonneg)
        interior_subset.eventuallySubset).trans_eq hint0)
      (setIntegral_nonneg isOpen_interior.measurableSet fun x hx ↦ hg_nonneg x
        (interior_subset hx)))
  intro x hx; by_contra hne
  have h1 := ((hg_cont x hx).eventually (isOpen_Ioi.mem_nhds
    (lt_of_le_of_ne (hg_nonneg x (interior_subset hx)) (Ne.symm hne))))
  rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hx)] at h1
  obtain ⟨s, hs_pos, hs_open, hxs⟩ := _root_.mem_nhds_iff.mp h1
  have hzero_ae : volume (interior Ω ∩ Function.support g) = 0 := by
    have h' : ∀ᵐ y ∂volume.restrict (interior Ω), y ∉ Function.support g :=
      hae.mono fun y hy ↦ by simpa only [Function.mem_support, Pi.zero_apply, not_not] using hy
    rw [ae_restrict_iff' isOpen_interior.measurableSet, ae_iff] at h'
    convert h' using 2; ext; simp
  exact ((hs_open.inter isOpen_interior).measure_pos volume ⟨x, hxs, hx⟩).ne'
    (le_antisymm ((measure_mono (show s ∩ interior Ω ⊆ interior Ω ∩ Function.support g from
      fun y hy ↦ ⟨hy.2, ne_of_gt (hs_pos hy.1)⟩)).trans hzero_ae.le) bot_le)

private lemma eq_zero_on_of_continuousOn_eq_zero_interior {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {Ω W : Set E} (hcl : closure (interior Ω) = Ω) (hW : IsOpen W)
    (hΩW : Ω ⊆ W) {f : E → F} (hf_cont : ContinuousOn f W) (hf0 : ∀ x ∈ interior Ω, f x = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  intro x hx; rw [← hcl] at hx
  have : NeBot (𝓝[interior Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique ((hf_cont x (hΩW (hcl ▸ hx))).continuousAt
      (hW.mem_nhds (hΩW (hcl ▸ hx)))).continuousWithinAt
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hf0 y hy).symm))

/-- If `η` is continuous on `W ⊇ Ω` and `∫_Ω ‖η‖² = 0`, then `η = 0` identically on `Ω`. -/
theorem eq_zero_on_of_integral_normSq_eq_zero {d : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hη_cont : ContinuousOn η W) (hint0 : ∫ x in Ω, ‖η x‖ ^ 2 = 0) : ∀ x ∈ Ω, η x = 0 := by
  have hg_cont : ContinuousOn (fun x ↦ ‖η x‖ ^ 2) W := (hη_cont.norm).pow 2
  have hint_in := eq_zero_on_interior_of_nonneg_integral_eq_zero
    (hg_cont.mono (interior_subset.trans hΩW)) (fun _ _ ↦ sq_nonneg _)
    (integrableOn_of_continuousOn hΩ hΩW hg_cont) hΩ.isClosed.measurableSet hint0
  exact eq_zero_on_of_continuousOn_eq_zero_interior hΩ.closure_interior hW hΩW hη_cont
    fun x hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hint_in x hx))

end AiryStressAndTheorem3_1

/-! ### 3. Theorem 2.1: Planar Trace Principle -/

section PlanarTracePrinciple

/-- Augmented planar trace functional
`\tilde{\mathcal{T}}(\sigma, \mu) = \int_\Omega (\bar{\sigma}^2 - \mu \cdot \mathrm{div}\,\sigma)`
(`ManuscriptArXiv.tex`, Eq. `\ref{tildT}`). -/
def tildeTraceEnergy (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in Ω, (planarTrace (σ x) ^ 2 - ⟪μ x, tensorDiv σ x⟫_ℝ)

theorem tildeTraceEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    tildeTraceEnergy Ω σ μ = ∫ x in Ω, (planarTrace (σ x) ^ 2 - ⟪μ x, tensorDiv σ x⟫_ℝ) := by rfl

private lemma tensorDiv_add_smul {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W)
    (s : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    tensorDiv (fun y ↦ σ y + s • η y) x = tensorDiv σ x + s • tensorDiv η x := by
  ext i
  have hdiff : ∀ j : Fin 2, fderiv ℝ (fun y ↦ σ y i j + s * η y i j) x =
      fderiv ℝ (fun y ↦ σ y i j) x + s • fderiv ℝ (fun y ↦ η y i j) x := fun j ↦ by
    have hs : (fun y ↦ s * η y i j) = fun y ↦ s • η y i j := rfl
    rw [fderiv_fun_add (hσ.differentiableAt_entry hW hx i j)
      ((hη.differentiableAt_entry hW hx i j).const_mul s), hs,
      fderiv_fun_const_smul (hη.differentiableAt_entry hW hx i j)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tensorDiv_apply, Matrix.add_apply,
    Matrix.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hdiff j, add_apply, smul_apply, smul_eq_mul]

private lemma continuousOn_infinitesimalStrain_deformationMatrix
    {q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hq : ContDiffOn ℝ 1 q W) :
    ContinuousOn (fun x ↦ Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)) W := by
  have hdef : ∀ i j : Fin 2, ContinuousOn (fun x ↦ Matrix.deformationMatrix q x i j) W :=
    fun i j ↦ (contDiffOn_partialDeriv 0 hW
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hq)
      (by norm_num) j).continuousOn.congr fun x hx ↦
      deformationMatrix_apply_eq_partialDeriv (differentiableAt_of_isOpen hW hq hx) i j
  exact continuousOn_iff_continuous_domRestrict.mpr <| continuous_matrix fun i j ↦
    continuousOn_iff_continuous_domRestrict.mp <|
      (continuousOn_const.mul ((hdef i j).add (hdef j i))).congr fun x _ ↦
        Matrix.infinitesimalStrain_apply (Matrix.deformationMatrix q x) i j

/-- Exact directional derivative of `tildeTraceEnergy` along a regular perturbation `η`. -/
theorem hasDerivAt_tildeTraceEnergy {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) (hμ : ContinuousOn μ W) :
    HasDerivAt (fun s : ℝ ↦ tildeTraceEnergy Ω (fun x ↦ σ x + s • η x) μ)
      (∫ x in Ω, (2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ)) 0 := by
  let c₀ := tildeTraceEnergy Ω σ μ
  let c₁ := ∫ x in Ω, (2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ)
  let c₂ := traceEnergy Ω η
  have hσ_tr := continuousOn_planarTrace_of_isRegularStressOn hσ
  have hη_tr := continuousOn_planarTrace_of_isRegularStressOn hη
  have i₀ : IntegrableOn (fun x ↦ planarTrace (σ x) ^ 2 - ⟪μ x, tensorDiv σ x⟫_ℝ) Ω :=
    (integrableOn_of_continuousOn hΩ hΩW (hσ_tr.pow 2)).sub
      (integrableOn_of_continuousOn hΩ hΩW (hμ.inner (hσ.continuousOn_tensorDiv hW)))
  have i₁ : IntegrableOn
      (fun x ↦ 2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ) Ω :=
    (integrableOn_of_continuousOn hΩ hΩW
      (((continuousOn_const (c := (2 : ℝ))).mul hσ_tr).mul hη_tr)).sub
      (integrableOn_of_continuousOn hΩ hΩW (hμ.inner (hη.continuousOn_tensorDiv hW)))
  have i₂ : IntegrableOn (fun x ↦ planarTrace (η x) ^ 2) Ω :=
    integrableOn_of_continuousOn hΩ hΩW (hη_tr.pow 2)
  have heq : (fun s : ℝ ↦ tildeTraceEnergy Ω (fun x ↦ σ x + s • η x) μ) =
      fun s : ℝ ↦ c₀ + s * c₁ + s ^ 2 * c₂ := by
    funext s
    have i₁s : IntegrableOn (fun x ↦ s *
        (2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ)) Ω := i₁.const_mul s
    have i₀₁ : IntegrableOn (fun x ↦ (planarTrace (σ x) ^ 2 - ⟪μ x, tensorDiv σ x⟫_ℝ) +
        s * (2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ)) Ω := i₀.add i₁s
    have hpt : (∫ x in Ω, (planarTrace (σ x + s • η x) ^ 2 -
          ⟪μ x, tensorDiv (fun y ↦ σ y + s • η y) x⟫_ℝ)) =
        ∫ x in Ω, ((planarTrace (σ x) ^ 2 - ⟪μ x, tensorDiv σ x⟫_ℝ) +
          s * (2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ) +
          s ^ 2 * planarTrace (η x) ^ 2) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
        rw [planarTrace_add, planarTrace_smul, tensorDiv_add_smul hW hσ hη s (hΩW hx),
          inner_add_right, inner_smul_right]; ring
    rw [tildeTraceEnergy_def, hpt, integral_add i₀₁ (i₂.const_mul (s ^ 2)), integral_add i₀ i₁s,
      integral_const_mul, integral_const_mul]
    simp only [c₀, c₁, c₂, tildeTraceEnergy_def, traceEnergy_def]
  rw [heq]
  simpa using ((hasDerivAt_const (0 : ℝ) c₀).fun_add
    ((hasDerivAt_id 0).mul_const c₁)).fun_add ((hasDerivAt_pow 2 0).mul_const c₂)

/-- First variation of `tildeTraceEnergy` along traction-free perturbations
`η ∈ \tilde{\mathcal{Q}}_0` reduces via tensor integration by parts to
`∫_Ω ⟪2 \bar{σ} I + \nabla_s μ, η⟫`. -/
theorem firstVariation_tildeTraceEnergy_eq {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hη : IsTractionAdmissible η Ω W (fun _ ↦ 0))
    (hμ : ContDiffOn ℝ 1 μ W) :
    (∫ x in Ω, (2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ)) =
      ∫ x in Ω, ⟪(2 * planarTrace (σ x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ := by
  rcases isTractionAdmissible_iff.mp hη with ⟨hηr, hηf⟩
  have hibp := gaussGreen_tensor_displacement (by norm_num : 2 ≤ 2) hΩ hW hΩW hηr hμ
  have hbdry0 := surfaceMeasure_inner_eq_zero hΩ (u := μ) (v := stressTraction η Ω)
    fun x hx ↦ by rw [hηf x hx, inner_zero_right]
  have hswap : (∫ x in Ω, ⟪η x, Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)⟫_ℝ) =
      ∫ x in Ω, ⟪Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ real_inner_comm _ _
  have hswap_div : (∫ x in Ω, ⟪tensorDiv η x, μ x⟫_ℝ) = ∫ x in Ω, ⟪μ x, tensorDiv η x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ real_inner_comm _ _
  rw [hbdry0, hswap, hswap_div] at hibp
  have htr_int : IntegrableOn (fun x ↦ 2 * planarTrace (σ x) * planarTrace (η x)) Ω :=
    integrableOn_of_continuousOn hΩ hΩW (((continuousOn_const (c := (2 : ℝ))).mul
      (continuousOn_planarTrace_of_isRegularStressOn hσ)).mul
      (continuousOn_planarTrace_of_isRegularStressOn hηr))
  have hdiv_int : IntegrableOn (fun x ↦ ⟪μ x, tensorDiv η x⟫_ℝ) Ω :=
    integrableOn_of_continuousOn hΩ hΩW (hμ.continuousOn.inner (hηr.continuousOn_tensorDiv hW))
  have hpt : ∀ x, ⟪(2 * planarTrace (σ x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ), η x⟫_ℝ =
      2 * planarTrace (σ x) * planarTrace (η x) := fun x ↦ by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_inner_one_left,
      ← planarTrace_def, mul_assoc]
  have h1_int : IntegrableOn (fun x ↦ ⟪(2 * planarTrace (σ x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      η x⟫_ℝ) Ω := htr_int.congr_fun (fun x _ ↦ (hpt x).symm) hΩ.isClosed.measurableSet
  have h2_int : IntegrableOn
      (fun x ↦ ⟪Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ) Ω :=
    integrableOn_of_continuousOn hΩ hΩW
      ((continuousOn_infinitesimalStrain_deformationMatrix hW hμ).inner hηr.continuousOn)
  have hadd : (∫ x in Ω, ⟪(2 * planarTrace (σ x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ) =
      (∫ x in Ω, ⟪(2 * planarTrace (σ x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ), η x⟫_ℝ) +
        ∫ x in Ω, ⟪Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ := by
    rw [← integral_add h1_int h2_int]
    exact setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ inner_add_left _ _ _
  have hpt_int : (∫ x in Ω, ⟪(2 * planarTrace (σ x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ), η x⟫_ℝ) =
      ∫ x in Ω, 2 * planarTrace (σ x) * planarTrace (η x) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ hpt x
  rw [integral_sub htr_int hdiv_int, hadd, hpt_int]; linarith

/-- **Euler–Lagrange equation** of the planar trace principle: if the first
variation of `tildeTraceEnergy` vanishes for all traction-free perturbations `η`, then
`\bar{\sigma} I = -\nabla_s \mu / 2` holds pointwise on `Ω`. -/
theorem planarTrace_eulerLagrange_pointwise {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W)
    (hstat : ∀ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      IsTractionAdmissible η Ω W (fun _ ↦ 0) →
      ∫ x in Ω, (2 * planarTrace (σ x) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ) = 0) :
    ∀ x ∈ Ω, planarTrace (σ x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x) := by
  let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    (2 * planarTrace (σ x)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)
  have hA_cont : ContinuousOn A W :=
    (((continuousOn_const (c := 2)).mul
        (continuousOn_planarTrace_of_isRegularStressOn hσ)).smul
      continuousOn_const).add (continuousOn_infinitesimalStrain_deformationMatrix hW hμ)
  have hA_int : ∀ x ∈ interior Ω, A x = 0 := by
    intro x hx; by_contra hne
    have hcont_inn : ContinuousOn (fun y ↦ ⟪A y, A x⟫_ℝ) W := hA_cont.inner continuousOn_const
    have hpos : 0 < ⟪A x, A x⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have h1 := ((hcont_inn.mono (interior_subset.trans hΩW)) x hx).eventually
      (isOpen_Ioi.mem_nhds hpos)
    rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hx)] at h1
    obtain ⟨f, hf_tsupp, _, hf_cd, hf_range, hfx⟩ := exists_contDiff_tsupport_subset
      (n := (1 : ℕ∞)) (Filter.inter_mem h1 (isOpen_interior.mem_nhds hx))
    let η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ f y • A x
    have hA_symm : (A x).IsSymm :=
      (Matrix.isSymm_one.smul _).add (Matrix.isSymm_infinitesimalStrain _)
    have hη_adm : IsTractionAdmissible η Ω W (fun _ ↦ 0) :=
      isTractionAdmissible_iff.mpr ⟨isRegularStressOn_iff.mpr
        ⟨fun _ _ ↦ hA_symm.smul _, fun _ _ ↦ hf_cd.contDiffOn.mul contDiffOn_const⟩,
        fun y hy ↦ by
          have hy_not : y ∉ interior Ω := by rw [hΩ.frontier_eq_diff] at hy; exact hy.2
          ext i; simp [stressTraction_apply, η,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy_not (hf_tsupp hm).2]⟩
    have h0 := hstat η hη_adm
    rw [firstVariation_tildeTraceEnergy_eq hΩ hW hΩW hσ hη_adm hμ] at h0
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f y * ⟪A y, A x⟫_ℝ
    rw [show (∫ y in Ω, ⟪A y, η y⟫_ℝ) = ∫ y in Ω, g y from setIntegral_congr_fun
      hΩ.isClosed.measurableSet fun y _ ↦ by rw [real_inner_comm, frobenius_inner_smul_left,
        RCLike.conj_to_real, real_inner_comm]] at h0
    have hg_cont : ContinuousOn g W := hf_cd.continuous.continuousOn.mul hcont_inn
    have hgx := eq_zero_on_interior_of_nonneg_integral_eq_zero
      (hg_cont.mono (interior_subset.trans hΩW)) (fun y _ ↦ by
        by_cases hy : y ∈ tsupport f
        · exact mul_nonneg (hf_range ⟨y, rfl⟩).1 (hf_tsupp hy).1.le
        · simp [g, image_eq_zero_of_notMem_tsupport hy])
      (integrableOn_of_continuousOn hΩ hΩW hg_cont) hΩ.isClosed.measurableSet h0 x hx
    have hpos : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    dsimp only [g] at hgx; rw [hfx, one_mul, real_inner_self_eq_norm_sq] at hgx; linarith
  have hA_all := eq_zero_on_of_continuousOn_eq_zero_interior hΩ.closure_interior hW hΩW hA_cont
    hA_int
  intro x hx; ext i j; have hij := congrFun (congrFun (hA_all x hx) i) j
  simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
  linarith

/-- Componentwise Euler–Lagrange equations:
`\bar{\sigma} = -\mu_{0,0}/2 = -\mu_{1,1}/2` and `\mu_{0,1} + \mu_{1,0} = 0`. -/
theorem planarTrace_eulerLagrange_components
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hμ : DifferentiableAt ℝ μ x) :
    (planarTrace (σ x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)) ↔
      (planarTrace (σ x) = -(1 / 2 : ℝ) * partialDeriv 0 (fun y ↦ μ y 0) x ∧
        planarTrace (σ x) = -(1 / 2 : ℝ) * partialDeriv 1 (fun y ↦ μ y 1) x ∧
        partialDeriv 1 (fun y ↦ μ y 0) x + partialDeriv 0 (fun y ↦ μ y 1) x = 0) := by
  have hdm := fun i j ↦ deformationMatrix_apply_eq_partialDeriv hμ i j
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 0; have e11 := congrFun (congrFun h 1) 1
    have e01 := congrFun (congrFun h 0) 1
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.infinitesimalStrain_apply, smul_eq_mul,
      hdm] at e00 e11 e01
    norm_num at e00 e11 e01; simp only [partialDeriv_def]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨c00, c11, c01⟩; simp only [partialDeriv_def] at c00 c11 c01
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.infinitesimalStrain_apply,
        smul_eq_mul, hdm, partialDeriv_def] <;> norm_num <;> linarith

/-- **Harmonicity of planar trace**: eliminating `μ ∈ C³(U)` from
`\ref{siva}` yields `Δ \bar{\sigma} = 0` on `U`. -/
theorem laplacian_planarTrace_eq_zero_of_eulerLagrange
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hμ : ContDiffOn ℝ 3 μ U)
    (hel : ∀ y ∈ U, planarTrace (σ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ y))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) : Δ (fun y ↦ planarTrace (σ y)) x = 0 := by
  have hμ0 : ContDiffOn ℝ 3 (fun y ↦ μ y 0) U :=
    show ContDiffOn ℝ 3 ((EuclideanSpace.proj (𝕜 := ℝ) 0) ∘ μ) U from
      (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp_contDiffOn hμ
  have hμ1 : ContDiffOn ℝ 3 (fun y ↦ μ y 1) U :=
    show ContDiffOn ℝ 3 ((EuclideanSpace.proj (𝕜 := ℝ) 1) ∘ μ) U from
      (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp_contDiffOn hμ
  have hcomp : ∀ y ∈ U, planarTrace (σ y) = -(1 / 2 : ℝ) * partialDeriv 0 (fun z ↦ μ z 0) y ∧
      planarTrace (σ y) = -(1 / 2 : ℝ) * partialDeriv 1 (fun z ↦ μ z 1) y ∧
      partialDeriv 1 (fun z ↦ μ z 0) y + partialDeriv 0 (fun z ↦ μ z 1) y = 0 := fun y hy ↦
    (planarTrace_eulerLagrange_components
      (differentiableAt_of_isOpen hU (hμ.of_le (by norm_num)) hy)).mp (hel y hy)
  have hp_ev0 : (fun y ↦ planarTrace (σ y)) =ᶠ[𝓝 x]
      fun y ↦ -(1 / 2 : ℝ) * partialDeriv 0 (fun z ↦ μ z 0) y := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact (hcomp y hy).1
  have hΔ_at := (((contDiffOn_const (c := -(1 / 2 : ℝ))).mul
    (contDiffOn_partialDeriv 2 hU hμ0 (by norm_num) 0) x hx).contDiffAt
    (hU.mem_nhds hx)).congr_of_eventuallyEq hp_ev0
  rw [laplacian_fin_two hΔ_at,
    partialDeriv2_congr_open hU (fun y hy ↦ (hcomp y hy).2.1) hx 0 0,
    partialDeriv2_congr_open hU (fun y hy ↦ (hcomp y hy).1) hx 1 1,
    partialDeriv2_const_mul hU _ (contDiffOn_partialDeriv 2 hU hμ1 (by norm_num) 1) hx 0 0,
    partialDeriv2_const_mul hU _ (contDiffOn_partialDeriv 2 hU hμ0 (by norm_num) 0) hx 1 1]
  have hstep0 : ∀ y ∈ U, partialDeriv 0 (partialDeriv 1 (fun z ↦ μ z 1)) y =
      -partialDeriv 1 (partialDeriv 1 (fun z ↦ μ z 0)) y := fun y hy ↦ by
    rw [partialDeriv_comm_of_contDiffOn hU (hμ1.of_le (by norm_num)) hy 0 1,
      partialDeriv_congr_open hU (g := fun z ↦ -partialDeriv 1 (fun w ↦ μ w 0) z)
        (fun w hw ↦ by linarith [(hcomp w hw).2.2]) hy 1, partialDeriv_neg]
  rw [partialDeriv_congr_open hU hstep0 hx 0, partialDeriv_neg,
    partialDeriv_comm_of_contDiffOn hU (contDiffOn_partialDeriv 2 hU hμ0 (by norm_num) 1) hx 0 1,
    partialDeriv_congr_open hU
      (fun y hy ↦ partialDeriv_comm_of_contDiffOn hU (hμ0.of_le (by norm_num)) hy 0 1) hx 1]; ring

/-- Algebraic second-derivative equivalence `\ref{transf}` for equilibrium stresses. -/
theorem equilibrium_second_deriv_transf
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (hσ_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ σ y i j) U)
    (hdiv : ∀ y ∈ U, tensorDiv σ y = 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    partialDeriv 0 (partialDeriv 0 (fun y ↦ σ y 0 0)) x +
        partialDeriv 1 (partialDeriv 1 (fun y ↦ σ y 1 1)) x =
      (1 / 2 : ℝ) * (partialDeriv 0 (partialDeriv 0 (fun y ↦ σ y 0 0)) x +
        partialDeriv 1 (partialDeriv 1 (fun y ↦ σ y 1 1)) x -
        2 * partialDeriv 0 (partialDeriv 1 (fun y ↦ σ y 0 1)) x) := by
  have hdiv0 : ∀ y ∈ U, partialDeriv 0 (fun z ↦ σ z 0 0) y =
      -partialDeriv 1 (fun z ↦ σ z 0 1) y := fun y hy ↦ by
    have h0 := (tensorDiv_fin_two σ y).1; rw [hdiv y hy, PiLp.zero_apply] at h0; linarith
  have hdiv1 : ∀ y ∈ U, partialDeriv 1 (fun z ↦ σ z 1 1) y =
      -partialDeriv 0 (fun z ↦ σ z 0 1) y := fun y hy ↦ by
    have h1 := (tensorDiv_fin_two σ y).2; rw [hdiv y hy, PiLp.zero_apply] at h1
    rw [partialDeriv_congr_open hU (fun w hw ↦ (hσ_symm w hw).apply 0 1) hy 0] at h1; linarith
  have h00 := partialDeriv_congr_open hU hdiv0 hx 0
  have h11 := partialDeriv_congr_open hU hdiv1 hx 1
  rw [partialDeriv_neg] at h00 h11
  have hcomm := partialDeriv_comm_of_contDiffOn hU (hσ_cd 0 1) hx 1 0; linarith

/-- In 2D, vanishing of `Elasticity.saintVenantCompatibility` on a `C²` symmetric strain tensor
reduces to the single scalar equation `ε_{00,11} + ε_{11,00} - 2 ε_{01,01} = 0`. -/
theorem saintVenantCompatibility_fin_two_iff
    {ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hε_symm : ∀ y ∈ U, (ε y).IsSymm)
    (hε_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ ε y i j) U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    (∀ i j k l : Fin 2, saintVenantCompatibility
        (fun a b c d ↦ partialDeriv c (partialDeriv d (fun y ↦ ε y a b)) x) i j k l = 0) ↔
      partialDeriv 1 (partialDeriv 1 (fun y ↦ ε y 0 0)) x +
        partialDeriv 0 (partialDeriv 0 (fun y ↦ ε y 1 1)) x -
        2 * partialDeriv 0 (partialDeriv 1 (fun y ↦ ε y 0 1)) x = 0 := by
  have h10 : ∀ a b, partialDeriv a (partialDeriv b (fun y ↦ ε y 1 0)) x =
      partialDeriv a (partialDeriv b (fun y ↦ ε y 0 1)) x :=
    fun a b ↦ partialDeriv2_congr_open hU (fun y hy ↦ (hε_symm y hy).apply 0 1) hx a b
  have hcl := fun i j ↦ partialDeriv_comm_of_contDiffOn hU (hε_cd i j) hx 1 0
  constructor
  · intro h; have h01 := h 0 1 0 1; rw [saintVenantCompatibility_def] at h01; linarith
  · intro h i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> dsimp <;>
      rw [saintVenantCompatibility_def] <;>
      linarith [h10 0 1, h10 1 0, h10 0 0, h10 1 1, hcl 0 1, hcl 0 0, hcl 1 1, hcl 1 0]

private lemma partialDeriv2_lin_comb {a b Y : ℝ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (k : Fin 2) :
    partialDeriv k (partialDeriv k (fun y ↦ (a * f y - b * g y) / Y)) x =
      (a * partialDeriv k (partialDeriv k f) x - b * partialDeriv k (partialDeriv k g) x) /
        Y := by
  have haf : ContDiffOn ℝ 2 (fun y ↦ a * f y) U := (contDiffOn_const (c := a)).mul hf
  have hbg : ContDiffOn ℝ 2 (fun y ↦ (-b) * g y) U := (contDiffOn_const (c := -b)).mul hg
  have hadd := partialDeriv2_add hU haf hbg hx k k
  rw [partialDeriv2_const_mul hU a hf hx k k, partialDeriv2_const_mul hU (-b) hg hx k k] at hadd
  rw [partialDeriv2_congr_open hU
      (fun y _ ↦ show (a * f y - b * g y) / Y = Y⁻¹ * (a * f y + (-b) * g y) by ring) hx k k,
    partialDeriv2_const_mul hU Y⁻¹ (haf.add hbg) hx k k, hadd]; ring

/-- **Plane-strain Saint-Venant compatibility**: if a `C²` symmetric stress `σ`
is divergence-free on `U` and `Δ \bar{σ}(x) = 0`, then its plane-strain compliance strain
`ε = C⁻¹ σ` satisfies Saint-Venant compatibility at `x`. -/
theorem saintVenantCompatibility_planeStrain_eq_zero {Y ν : ℝ}
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (hσ_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ σ y i j) U)
    (hdiv : ∀ y ∈ U, tensorDiv σ y = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hΔ : Δ (fun y ↦ planarTrace (σ y)) x = 0) (hx : x ∈ U) :
    ∀ i j k l : Fin 2, saintVenantCompatibility (fun a b c d ↦ partialDeriv c (partialDeriv d
      (fun y ↦ applyMatrix (planeStrainCompliance Y ν) (σ y) a b)) x) i j k l = 0 := by
  let ε := fun y ↦ applyMatrix (planeStrainCompliance Y ν) (σ y)
  have hε_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ ε y i j) U := fun i j ↦ by
    rw [show (fun y ↦ ε y i j) =
        fun y ↦ ∑ k : Fin 2, ∑ l : Fin 2, planeStrainCompliance Y ν i j k l * σ y k l from
      funext fun y ↦ by simp [ε, applyMatrix_apply]]
    exact ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (hσ_cd k l)
  rw [saintVenantCompatibility_fin_two_iff hU (fun y _ ↦
    applyMatrix_isSymm (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).1 (σ y))
    hε_cd hx]
  have h00_11 := (partialDeriv2_congr_open hU
    (fun y hy ↦ (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).1) hx 1 1).trans
    (partialDeriv2_lin_comb hU (hσ_cd 0 0) (hσ_cd 1 1) hx 1)
  have h11_00 := (partialDeriv2_congr_open hU
    (fun y hy ↦ (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).2.1) hx 0 0).trans
    (partialDeriv2_lin_comb hU (hσ_cd 1 1) (hσ_cd 0 0) hx 0)
  have h01_01 := (partialDeriv2_congr_open hU
    (fun y hy ↦ (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).2.2) hx 0 1).trans
    (partialDeriv2_const_mul hU ((1 + ν) / Y) (hσ_cd 0 1) hx 0 1)
  have htr_cd : ContDiffAt ℝ 2 (fun y ↦ planarTrace (σ y)) x := by
    rw [show (fun y ↦ planarTrace (σ y)) = fun y ↦ σ y 0 0 + σ y 1 1 from
      funext fun y ↦ planarTrace_apply (σ y)]
    exact (((hσ_cd 0 0).add (hσ_cd 1 1)) x hx).contDiffAt (hU.mem_nhds hx)
  have hΔ_exp : Δ (fun y ↦ planarTrace (σ y)) x =
      partialDeriv 0 (partialDeriv 0 (fun y ↦ σ y 0 0)) x +
        partialDeriv 0 (partialDeriv 0 (fun y ↦ σ y 1 1)) x +
        partialDeriv 1 (partialDeriv 1 (fun y ↦ σ y 0 0)) x +
        partialDeriv 1 (partialDeriv 1 (fun y ↦ σ y 1 1)) x := by
    rw [laplacian_fin_two htr_cd,
      partialDeriv2_congr_open hU (fun y _ ↦ planarTrace_apply (σ y)) hx 0 0,
      partialDeriv2_congr_open hU (fun y _ ↦ planarTrace_apply (σ y)) hx 1 1,
      partialDeriv2_add hU (hσ_cd 0 0) (hσ_cd 1 1) hx 0 0,
      partialDeriv2_add hU (hσ_cd 0 0) (hσ_cd 1 1) hx 1 1]; ring
  have htrf := equilibrium_second_deriv_transf hU hσ_symm hσ_cd hdiv hx
  rw [h00_11, h11_00, h01_01]
  have hxy : partialDeriv 0 (partialDeriv 1 (fun y ↦ σ y 0 1)) x =
      -(partialDeriv 0 (partialDeriv 0 (fun y ↦ σ y 0 0)) x +
        partialDeriv 1 (partialDeriv 1 (fun y ↦ σ y 1 1)) x) / 2 := by linarith
  have hyy1 : partialDeriv 1 (partialDeriv 1 (fun y ↦ σ y 1 1)) x =
      -(partialDeriv 0 (partialDeriv 0 (fun y ↦ σ y 0 0)) x +
        partialDeriv 0 (partialDeriv 0 (fun y ↦ σ y 1 1)) x +
        partialDeriv 1 (partialDeriv 1 (fun y ↦ σ y 0 0)) x) := by linarith
  rw [hxy, hyy1]; ring

/-- **Star-convex Saint-Venant compatibility theorem**: on any open star-convex planar domain `W`,
a `C²` symmetric strain tensor field `ε` satisfying `ε_{00,11} + ε_{11,00} - 2 ε_{01,01} = 0` on
`W` is compatible (`IsCompatibleStrain ε W`). -/
theorem isCompatibleStrain_of_saintVenantCompatibility_starConvex
    {x₀ : EuclideanSpace ℝ (Fin 2)} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : StarConvex ℝ x₀ W) (hW : IsOpen W)
    {ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hε_symm : ∀ y ∈ W, (ε y).IsSymm)
    (hε_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ ε y i j) W)
    (hsv : ∀ x ∈ W, saintVenantCompatibility
        (fun a b c d ↦ partialDeriv c (partialDeriv d (fun y ↦ ε y a b)) x) 0 1 0 1 = 0) :
    IsCompatibleStrain ε W := by
  have hpd_cd : ∀ i j k : Fin 2, ContDiffOn ℝ 1 (fun y ↦ partialDeriv k (fun w ↦ ε w i j) y) W :=
    fun i j k ↦ contDiffOn_partialDeriv 1 hW (hε_cd i j) (by norm_num) k
  have hε1 : ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun y ↦ ε y i j) W :=
    fun i j ↦ (hε_cd i j).of_le (by norm_num)
  obtain ⟨rot, hrot_cd, hrot_pd⟩ := exists_potential_of_starConvex_curl_zero hs hW (m := 1) le_rfl
    ((hpd_cd 0 1 0).sub (hpd_cd 0 0 1)) ((hpd_cd 1 1 0).sub (hpd_cd 1 0 1)) fun x hx ↦ by
      rw [partialDeriv_sub 0 (differentiableAt_of_isOpen hW (hpd_cd 1 1 0) hx)
          (differentiableAt_of_isOpen hW (hpd_cd 1 0 1) hx),
        partialDeriv_sub 1 (differentiableAt_of_isOpen hW (hpd_cd 0 1 0) hx)
          (differentiableAt_of_isOpen hW (hpd_cd 0 0 1) hx),
        partialDeriv2_congr_open hW (fun y hy ↦ (hε_symm y hy).apply 0 1) hx 0 1,
        partialDeriv_comm_of_contDiffOn hW (hε_cd 0 1) hx 1 0]
      have hsv_x := hsv x hx; rw [saintVenantCompatibility_def] at hsv_x; linarith
  have hrot1 : ContDiffOn ℝ 1 rot W := hrot_cd.of_le (by norm_num)
  obtain ⟨u₀, hu₀_cd, hu₀_pd⟩ := exists_potential_of_starConvex_curl_zero hs hW (m := 1) le_rfl
    (hε1 0 0) ((hε1 0 1).sub hrot1) fun x hx ↦ by
      rw [partialDeriv_sub 0 (differentiableAt_of_isOpen hW (hε1 0 1) hx)
        (differentiableAt_of_isOpen hW hrot1 hx), (hrot_pd x hx).1]; ring
  obtain ⟨u₁, hu₁_cd, hu₁_pd⟩ := exists_potential_of_starConvex_curl_zero hs hW (m := 1) le_rfl
    ((hε1 1 0).add hrot1) (hε1 1 1) fun x hx ↦ by
      rw [partialDeriv_add 1 (differentiableAt_of_isOpen hW (hε1 1 0) hx)
        (differentiableAt_of_isOpen hW hrot1 hx), (hrot_pd x hx).2]; ring
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[u₀ x, u₁ x]
  have hu_cd : ContDiffOn ℝ 1 u W :=
    contDiffOn_pi2 (hu₀_cd.of_le (by norm_num)) (hu₁_cd.of_le (by norm_num))
  refine isCompatibleStrain_iff.mpr ⟨u, hu_cd, fun x hx ↦ ?_⟩
  have hu_diff := differentiableAt_of_isOpen hW hu_cd hx
  apply Matrix.ext; intro i j
  rw [Matrix.infinitesimalStrain_apply, deformationMatrix_apply_eq_partialDeriv hu_diff i j,
    deformationMatrix_apply_eq_partialDeriv hu_diff j i]
  fin_cases i <;> fin_cases j
  · change ε x 0 0 = 1 / 2 * (partialDeriv 0 u₀ x + partialDeriv 0 u₀ x)
    rw [(hu₀_pd x hx).1]; ring
  · change ε x 0 1 = 1 / 2 * (partialDeriv 1 u₀ x + partialDeriv 0 u₁ x)
    rw [(hu₀_pd x hx).2, (hu₁_pd x hx).1, (hε_symm x hx).apply 1 0]; ring
  · change ε x 1 0 = 1 / 2 * (partialDeriv 0 u₁ x + partialDeriv 1 u₀ x)
    rw [(hu₁_pd x hx).1, (hu₀_pd x hx).2, (hε_symm x hx).apply 1 0]; ring
  · change ε x 1 1 = 1 / 2 * (partialDeriv 1 u₁ x + partialDeriv 1 u₁ x)
    rw [(hu₁_pd x hx).2]; ring

/-- **Key boundary-pairing identity for the planar trace principle**: if `σStar ∈ \mathcal{Q}`
has compatible plane-strain response `C⁻¹ σStar = ∇_s u` and `η ∈ \mathcal{Q}_R` is represented
on `Ω` by `airyStress ψ`, then `(1 - ν) ∫_Ω \bar{σStar} \bar{η} = ∫_{∂Ω} ⟪∇ψ, τ⟫ dS`. -/
theorem one_sub_nu_mul_integral_planarTrace_eq_boundary {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W) {Y ν : ℝ} (hY : 0 < Y)
    (h1 : -1 < ν) {σStar η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσStar : IsEquilibriumStress σStar Ω W τ)
    (hcomp : IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σStar x)) W)
    (hη : IsResidualStress η Ω W) (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ Ω, η x = airyStress ψ x) :
    (1 - ν) * ∫ x in Ω, planarTrace (σStar x) * planarTrace (η x) =
      ∫ x, ⟪gradient ψ x, τ x⟫_ℝ ∂surfaceMeasure Ω := by
  rcases isEquilibriumStress_iff.mp hσStar with ⟨hσt, hσdiv⟩
  rcases isTractionAdmissible_iff.mp hσt with ⟨hσr, hσf⟩
  rcases isCompatibleStrain_iff.mp hcomp with ⟨u, hu_cd, hu_eq⟩
  have hcomp_orth :=
    integral_residual_inner_infinitesimalStrain_eq_zero (by norm_num : 2 ≤ 2) hΩ hW hΩW hη hu_cd
  have hstrain_orth : (∫ x in Ω, ⟪applyMatrix (planeStrainCompliance Y ν) (σStar x), η x⟫_ℝ) =
      0 := (setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
    rw [← hu_eq x (hΩW hx), real_inner_comm]).trans hcomp_orth
  have h_in_int := integrableOn_of_continuousOn hΩ hΩW
    (hσr.continuousOn.inner (isResidualStress_iff.mp hη).1.continuousOn)
  have h_tr_int : IntegrableOn (fun x ↦ planarTrace (σStar x) * planarTrace (η x)) Ω :=
    integrableOn_of_continuousOn hΩ hΩW
      ((continuousOn_planarTrace_of_isRegularStressOn hσr).mul
        (continuousOn_planarTrace_of_isRegularStressOn (isResidualStress_iff.mp hη).1))
  have h_in_eq : ∫ x in Ω, ⟪σStar x, η x⟫_ℝ =
      ν * ∫ x in Ω, planarTrace (σStar x) * planarTrace (η x) := by
    have heq : (∫ x in Ω, ⟪applyMatrix (planeStrainCompliance Y ν) (σStar x), η x⟫_ℝ) =
        ∫ x in Ω, ((1 + ν) / Y) *
          (⟪σStar x, η x⟫_ℝ - ν * (planarTrace (σStar x) * planarTrace (η x))) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
        rw [applyMatrix_planeStrainCompliance Y ν ((isRegularStressOn_iff.mp hσr).1 x (hΩW hx)),
          frobenius_inner_smul_left, RCLike.conj_to_real, inner_sub_left,
          frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_inner_one_left,
          ← planarTrace_def]; ring
    rw [heq, integral_const_mul, integral_sub h_in_int (h_tr_int.const_mul ν),
      integral_const_mul] at hstrain_orth
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hstrain_orth).resolve_left (div_ne_zero (by linarith) hY.ne'))
  have hibp := integral_inner_airyStress_sub_planarTrace hΩ hW hΩW hσr hψ
  have hdiv0 := integral_inner_eq_zero_of_left_zero hΩ (g := gradient ψ) hσdiv
  have hbdry := surfaceMeasure_congr_frontier hΩ
    (f := fun x ↦ ⟪gradient ψ x, stressTraction σStar Ω x⟫_ℝ)
    (g := fun x ↦ ⟪gradient ψ x, τ x⟫_ℝ) fun x hx ↦ by rw [hσf x hx]
  have hl1 : (∫ x in Ω, ⟪σStar x, airyStress ψ x⟫_ℝ) = ∫ x in Ω, ⟪σStar x, η x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦
      congrArg (⟪σStar x, ·⟫_ℝ) (hη_airy x hx).symm
  have hl2 : (∫ x in Ω, planarTrace (σStar x) * planarTrace (airyStress ψ x)) =
      ∫ x in Ω, planarTrace (σStar x) * planarTrace (η x) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by rw [hη_airy x hx]
  rw [hdiv0, hbdry, hl1, hl2] at hibp; linarith

/-- For any equilibrium stress `σStar ∈ \mathcal{Q}`, pairing `τ` on `∂Ω` against a constant
vector `c` vanishes by Gauss–Green (`∫_{∂Ω} ⟪c, τ⟫ = ∫_Ω ⟪div σStar, c⟫ = 0`). -/
theorem integral_boundary_gradient_const_traction_eq_zero {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σStar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    (hσStar : IsEquilibriumStress σStar Ω W τ)
    (hgrad_const : ∀ x ∈ frontier Ω, gradient ψ x = c) :
    ∫ x, ⟪gradient ψ x, τ x⟫_ℝ ∂surfaceMeasure Ω = 0 := by
  rcases isEquilibriumStress_iff.mp hσStar with ⟨hσt, hσdiv⟩
  rcases isTractionAdmissible_iff.mp hσt with ⟨hσr, hσf⟩
  have hibp := gaussGreen_tensor_displacement (by norm_num : 2 ≤ 2) hΩ hW hΩW hσr
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) W)
  have hdef0 : ∀ x, Matrix.deformationMatrix (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x = 0 :=
    fun x ↦ by ext i j; rw [deformationMatrix_apply_eq_partialDeriv
      (differentiableAt_const (c := c)) i j, partialDeriv_const, Matrix.zero_apply]
  rw [integral_inner_eq_zero_of_left_zero hΩ (g := fun _ ↦ c) hσdiv,
    show (∫ x in Ω, ⟪σStar x, Matrix.infinitesimalStrain
      (Matrix.deformationMatrix (fun _ ↦ c) x)⟫_ℝ) = 0 from by
      simp only [hdef0, Matrix.infinitesimalStrain_zero, inner_zero_right, integral_zero],
    surfaceMeasure_congr_frontier hΩ (f := fun x ↦ ⟪c, stressTraction σStar Ω x⟫_ℝ)
      (g := fun x ↦ ⟪gradient ψ x, τ x⟫_ℝ)
      (fun x hx ↦ by rw [hgrad_const x hx, hσf x hx])] at hibp
  linarith

/-- Quadratic orthogonal decomposition of `traceEnergy`: when `∫_Ω \bar{σStar} \bar{η} = 0`,
`traceEnergy Ω σ = traceEnergy Ω σStar + traceEnergy Ω (σ - σStar)`. -/
theorem traceEnergy_eq_add_of_orthogonal {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (_hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ σStar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : IsRegularStressOn σ W) (hσStar : IsRegularStressOn σStar W)
    (horth : ∫ x in Ω, planarTrace (σStar x) * planarTrace (σ x - σStar x) = 0) :
    traceEnergy Ω σ = traceEnergy Ω σStar + traceEnergy Ω (fun x ↦ σ x - σStar x) := by
  have h1 := continuousOn_planarTrace_of_isRegularStressOn hσStar
  have h2 := continuousOn_planarTrace_of_isRegularStressOn (hσ.sub hσStar)
  have i1 : IntegrableOn (fun x ↦ planarTrace (σStar x) ^ 2) Ω :=
    integrableOn_of_continuousOn hΩ hΩW (h1.pow 2)
  have i2 : IntegrableOn (fun x ↦ planarTrace (σ x - σStar x) ^ 2) Ω :=
    integrableOn_of_continuousOn hΩ hΩW (h2.pow 2)
  have i12 : IntegrableOn (fun x ↦ 2 * (planarTrace (σStar x) * planarTrace (σ x - σStar x))) Ω :=
    integrableOn_of_continuousOn hΩ hΩW ((continuousOn_const (c := (2 : ℝ))).mul (h1.mul h2))
  have hpt : traceEnergy Ω σ = ∫ x in Ω, (planarTrace (σStar x) ^ 2 +
      2 * (planarTrace (σStar x) * planarTrace (σ x - σStar x)) +
      planarTrace (σ x - σStar x) ^ 2) := by
    rw [traceEnergy_def]
    exact setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ by
      rw [show planarTrace (σ x) = planarTrace (σStar x) + planarTrace (σ x - σStar x) from by
        rw [← planarTrace_add]; congr 1; abel]; ring
  have i1_12 : IntegrableOn (fun x ↦ planarTrace (σStar x) ^ 2 +
      2 * (planarTrace (σStar x) * planarTrace (σ x - σStar x))) Ω := i1.add i12
  rw [hpt, integral_add i1_12 i2, integral_add i1 i12, integral_const_mul, horth,
    mul_zero, add_zero]
  simp only [traceEnergy_def]

private lemma traceEnergy_decompose_of_boundary_pairing {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W) {Y ν : ℝ} (hY : 0 < Y)
    (h1 : -1 < ν) (_h2 : ν < 1 / 2)
    {σ σStar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσStar : IsEquilibriumStress σStar Ω W τ)
    (hcomp : IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σStar x)) W)
    (hσ : IsEquilibriumStress σ Ω W τ) (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ Ω, σ x - σStar x = airyStress ψ x)
    (hbdry : ∫ x, ⟪gradient ψ x, τ x⟫_ℝ ∂surfaceMeasure Ω = 0) :
    traceEnergy Ω σ = traceEnergy Ω σStar + traceEnergy Ω (fun x ↦ σ x - σStar x) ∧
      0 ≤ traceEnergy Ω (fun x ↦ σ x - σStar x) := by
  have hid := one_sub_nu_mul_integral_planarTrace_eq_boundary hΩ hW hΩW hY h1 hσStar hcomp
    (isResidualStress_sub hW hΩW hσ hσStar) hψ hη_airy
  rw [hbdry] at hid
  refine ⟨traceEnergy_eq_add_of_orthogonal hΩ hW hΩW
      (isTractionAdmissible_iff.mp (isEquilibriumStress_iff.mp hσ).1).1
      (isTractionAdmissible_iff.mp (isEquilibriumStress_iff.mp hσStar).1).1
      ((mul_eq_zero.mp hid).resolve_left (by linarith)), ?_⟩
  rw [traceEnergy_def]; exact setIntegral_nonneg hΩ.isClosed.measurableSet fun _ _ ↦ sq_nonneg _

/-- **Theorem 2.1 — Global Minimization**: for any compatible equilibrium stress
`σStar ∈ \mathcal{Q}`, any competing `σ ∈ \mathcal{Q}` whose residual admits an Airy potential
`ψ` with `∫_{∂Ω} ⟪∇ψ, τ⟫ = 0` satisfies `traceEnergy Ω σStar ≤ traceEnergy Ω σ`. -/
theorem planarTracePrinciple_min_of_boundary_pairing {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W) {Y ν : ℝ} (hY : 0 < Y)
    (h1 : -1 < ν) (h2 : ν < 1 / 2) {σ σStar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσStar : IsEquilibriumStress σStar Ω W τ)
    (hcomp : IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σStar x)) W)
    (hσ : IsEquilibriumStress σ Ω W τ) (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ Ω, σ x - σStar x = airyStress ψ x)
    (hbdry : ∫ x, ⟪gradient ψ x, τ x⟫_ℝ ∂surfaceMeasure Ω = 0) :
    traceEnergy Ω σStar ≤ traceEnergy Ω σ := by
  obtain ⟨_, _⟩ := traceEnergy_decompose_of_boundary_pairing hΩ hW hΩW hY h1 h2 hσStar
    hcomp hσ hψ hη_airy hbdry; linarith

/-- **Theorem 2.1 — Uniqueness**: if `σ ∈ \mathcal{Q}` satisfies
`traceEnergy Ω σ ≤ traceEnergy Ω σStar` (under `∫_{∂Ω} ⟪∇ψ, τ⟫ = 0`), then `σ = σStar` on `Ω`. -/
theorem planarTracePrinciple_unique_of_boundary_pairing {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W) {Y ν : ℝ} (hY : 0 < Y)
    (h1 : -1 < ν) (h2 : ν < 1 / 2) {σ σStar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσStar : IsEquilibriumStress σStar Ω W τ)
    (hcomp : IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σStar x)) W)
    (hσ : IsEquilibriumStress σ Ω W τ) (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ Ω, σ x - σStar x = airyStress ψ x)
    (hbdry : ∫ x, ⟪gradient ψ x, τ x⟫_ℝ ∂surfaceMeasure Ω = 0)
    (hle : traceEnergy Ω σ ≤ traceEnergy Ω σStar) : ∀ x ∈ Ω, σ x = σStar x := by
  have hη := isResidualStress_sub hW hΩW hσ hσStar
  obtain ⟨_, _⟩ := traceEnergy_decompose_of_boundary_pairing hΩ hW hΩW hY h1 h2 hσStar
    hcomp hσ hψ hη_airy hbdry
  have hnorm0 : ∫ x in Ω, ‖σ x - σStar x‖ ^ 2 = 0 := by
    rw [planarTrace_normSq_eq_frobenius_normSq hΩ hW hΩW hη hψ hη_airy, ← traceEnergy_def]
    linarith
  exact fun x hx ↦ sub_eq_zero.mp (eq_zero_on_of_integral_normSq_eq_zero hΩ hW hΩW
    (isResidualStress_iff.mp hη).1.continuousOn hnorm0 x hx)

/-- **Theorem 2.1 with constant Airy gradient on `∂Ω`** (covering
simply-connected domains): automatic minimization and uniqueness. -/
theorem planarTracePrinciple_of_const_gradient_frontier {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W) {Y ν : ℝ} (hY : 0 < Y)
    (h1 : -1 < ν) (h2 : ν < 1 / 2) {σ σStar : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    (hσStar : IsEquilibriumStress σStar Ω W τ)
    (hcomp : IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σStar x)) W)
    (hσ : IsEquilibriumStress σ Ω W τ) (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ Ω, σ x - σStar x = airyStress ψ x)
    (hgrad_const : ∀ x ∈ frontier Ω, gradient ψ x = c) :
    traceEnergy Ω σStar ≤ traceEnergy Ω σ ∧
      (traceEnergy Ω σ ≤ traceEnergy Ω σStar → ∀ x ∈ Ω, σ x = σStar x) := by
  have hb := integral_boundary_gradient_const_traction_eq_zero hΩ hW hΩW hσStar hgrad_const
  exact ⟨planarTracePrinciple_min_of_boundary_pairing hΩ hW hΩW hY h1 h2 hσStar hcomp hσ hψ
      hη_airy hb,
    planarTracePrinciple_unique_of_boundary_pairing hΩ hW hΩW hY h1 h2 hσStar hcomp hσ hψ
      hη_airy hb⟩

end PlanarTracePrinciple

end Papers.arxiv_2304_13251

end
