module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Patel, Patrick De Leenheer, "On the
   spectral radius properties of a key matrix in periodic impulse control", arXiv:2310.07616,
   https://arxiv.org/abs/2310.07616. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.Hessian

/-!
# Convexity Definitions, First- and Second-Order Criteria, Suprema, and Minimizer Uniqueness

Formalization of the convexity definitions, separation witnesses, first-order and second-order
characterizations, pointwise supremum preservation, and minimizer uniqueness from Section 2.2
and the Appendix of Swati Patel and Patrick De Leenheer, *"On the spectral radius properties of
a key matrix in periodic impulse control"* (`arXiv:2310.07616`).

## Main declarations

* Convexity hierarchy and elementary witnesses:
  `Papers.arxiv_2310_07616.convexOn_iff_forall_Icc`,
  `Papers.arxiv_2310_07616.strictConvexOn_iff_forall_Ioo`,
  `Papers.arxiv_2310_07616.strongConvexOn_iff_convex`,
  `Papers.arxiv_2310_07616.strongConvexOn_iff_forall_Icc`,
  `Papers.arxiv_2310_07616.strongConvexOn_strictConvexOn`,
  `Papers.arxiv_2310_07616.strictConvexOn_convexOn`,
  `Papers.arxiv_2310_07616.convexOn_id_real`,
  `Papers.arxiv_2310_07616.not_strictConvexOn_id_real`,
  `Papers.arxiv_2310_07616.strictConvexOn_pow_four_Ioo`,
  `Papers.arxiv_2310_07616.not_strongConvexOn_pow_four_Ioo`.
* First-order characterizations:
  `Papers.arxiv_2310_07616.convexOn_iff_tangent_plane`,
  `Papers.arxiv_2310_07616.strongConvexOn_tfae`,
  `Papers.arxiv_2310_07616.strongConvexOn_iff_tangent_le`,
  `Papers.arxiv_2310_07616.strongConvexOn_iff_inner_sub_le`.
* Second-order Hessian criteria:
  `Papers.arxiv_2310_07616.hessianMatrix`, `Papers.arxiv_2310_07616.hessianMatrix_def`,
  `Papers.arxiv_2310_07616.hessianMatrix_apply`,
  `Papers.arxiv_2310_07616.hessianMatrix_apply_comm`,
  `Papers.arxiv_2310_07616.hessianMatrix_transpose`,
  `Papers.arxiv_2310_07616.hessianMatrix_isHermitian`,
  `Papers.arxiv_2310_07616.dotProduct_hessianMatrix_mulVec_apply`,
  `Papers.arxiv_2310_07616.dotProduct_hessianMatrix_mulVec`,
  `Papers.arxiv_2310_07616.convexOn_iff_posSemidef_hessian`,
  `Papers.arxiv_2310_07616.strongConvexOn_iff_posSemidef_hessian_sub`,
  `Papers.arxiv_2310_07616.strongConvexOn_iff_deriv2_ge_real`.
* Suprema and minimizer uniqueness:
  `Papers.arxiv_2310_07616.convexOn_iSup`, `Papers.arxiv_2310_07616.strongConvexOn_iSup`,
  `Papers.arxiv_2310_07616.strictConvexOn_finset_sup'`,
  `Papers.arxiv_2310_07616.infinite_sup_not_strictConvexOn_witness`,
  `Papers.arxiv_2310_07616.unique_isMinOn_of_strictConvexOn`.

## Source correspondence

* `Manuscript_arXiv.tex`:
  - Section 2.2 (Definition 4) and Appendix (Definition 5):
    `convexOn_iff_forall_Icc`, `strictConvexOn_iff_forall_Ioo`, `strongConvexOn_iff_convex`,
    `strongConvexOn_iff_forall_Icc`, `strongConvexOn_strictConvexOn`, `strictConvexOn_convexOn`,
    `convexOn_id_real`, `not_strictConvexOn_id_real`, `strictConvexOn_pow_four_Ioo`,
    `not_strongConvexOn_pow_four_Ioo`.
  - Appendix Theorem `\label{tangent-plane}`: `convexOn_iff_tangent_plane`.
  - Appendix Theorem `\label{characterizations}`: `strongConvexOn_tfae`,
    `strongConvexOn_iff_tangent_le`, `strongConvexOn_iff_inner_sub_le`.
  - Appendix Theorem `\label{second-derivative}`: `hessianMatrix`,
    `dotProduct_hessianMatrix_mulVec`, `convexOn_iff_posSemidef_hessian`,
    `strongConvexOn_iff_posSemidef_hessian_sub`, `strongConvexOn_iff_deriv2_ge_real`.
  - Appendix Theorem `\label{pointwise-max}` and counterexample: `convexOn_iSup`,
    `strongConvexOn_iSup`, `strictConvexOn_finset_sup'`,
    `infinite_sup_not_strictConvexOn_witness`.
  - Appendix Theorem `\label{unique-min}`: `unique_isMinOn_of_strictConvexOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_07616

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

/-! ### Section 1: Convexity hierarchy and elementary separation witnesses -/

section HierarchyAndWitnesses

/-- Interval-parameter form of convexity on `C`: `ConvexOn ℝ C f` holds if and only if `C` is
convex and `f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂` for all `x₁, x₂ ∈ C` and
`t ∈ [0, 1]`. -/
theorem convexOn_iff_forall_Icc {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} :
    ConvexOn ℝ C f ↔
      Convex ℝ C ∧
        ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
          f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂ := by
  constructor
  · rintro ⟨hC, hconv⟩
    refine ⟨hC, fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩
    simpa only [smul_eq_mul] using hconv hx₁ hx₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  · rintro ⟨hC, hconv⟩
    refine ⟨hC, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hb' : b = 1 - a := eq_sub_of_add_eq' hab
    have ha1 : a ≤ 1 := by linarith
    simpa only [hb', smul_eq_mul] using hconv x₁ hx₁ x₂ hx₂ a ⟨ha, ha1⟩

/-- Open-interval-parameter form of strict convexity on `C`: `StrictConvexOn ℝ C f` holds if and
only if `C` is convex and `f (t • x₁ + (1 - t) • x₂) < t * f x₁ + (1 - t) * f x₂` for all
distinct `x₁, x₂ ∈ C` and `t ∈ (0, 1)`. -/
theorem strictConvexOn_iff_forall_Ioo {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} :
    StrictConvexOn ℝ C f ↔
      Convex ℝ C ∧
        ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₁ ≠ x₂ → ∀ t ∈ Ioo (0 : ℝ) 1,
          f (t • x₁ + (1 - t) • x₂) < t * f x₁ + (1 - t) * f x₂ := by
  constructor
  · rintro ⟨hC, hconv⟩
    refine ⟨hC, fun x₁ hx₁ x₂ hx₂ hne t ht ↦ ?_⟩
    simpa only [smul_eq_mul] using
      hconv hx₁ hx₂ hne ht.1 (sub_pos.mpr ht.2) (add_sub_cancel t 1)
  · rintro ⟨hC, hconv⟩
    refine ⟨hC, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
    have hb' : b = 1 - a := eq_sub_of_add_eq' hab
    have ha1 : a < 1 := by linarith
    simpa only [hb', smul_eq_mul] using hconv x₁ hx₁ x₂ hx₂ hne a ⟨ha, ha1⟩

/-- On a real inner product space, `StrongConvexOn C m f` is equivalent to convexity of
`x ↦ f x - m / 2 * ‖x‖ ^ 2` on `C`. -/
theorem strongConvexOn_iff_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {m : ℝ} {f : E → ℝ} :
    StrongConvexOn C m f ↔ ConvexOn ℝ C fun x ↦ f x - m / 2 * ‖x‖ ^ 2 :=
  _root_.strongConvexOn_iff_convex

/-- Interval-parameter form of strong convexity on `C`: `StrongConvexOn C m f` holds if and only
if `C` is convex and `f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂ -
m / 2 * t * (1 - t) * ‖x₁ - x₂‖ ^ 2` for all `x₁, x₂ ∈ C` and `t ∈ [0, 1]`. -/
theorem strongConvexOn_iff_forall_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {m : ℝ} {f : E → ℝ} :
    StrongConvexOn C m f ↔
      Convex ℝ C ∧
        ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ t ∈ Icc (0 : ℝ) 1,
          f (t • x₁ + (1 - t) • x₂) ≤
            t * f x₁ + (1 - t) * f x₂ - m / 2 * t * (1 - t) * ‖x₁ - x₂‖ ^ 2 := by
  constructor
  · rintro ⟨hC, hsc⟩
    refine ⟨hC, fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩
    have h := hsc hx₁ hx₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at h
    linarith
  · rintro ⟨hC, hsc⟩
    refine ⟨hC, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hb' : b = 1 - a := eq_sub_of_add_eq' hab
    have ha1 : a ≤ 1 := by linarith
    have h := hsc x₁ hx₁ x₂ hx₂ a ⟨ha, ha1⟩
    simp only [smul_eq_mul, hb'] at h ⊢
    linarith

/-- Every `m`-strongly convex function with `m > 0` is strictly convex. -/
theorem strongConvexOn_strictConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {m : ℝ} {f : E → ℝ} (hm : 0 < m) (hf : StrongConvexOn C m f) :
    StrictConvexOn ℝ C f :=
  hf.strictConvexOn hm

/-- Every strictly convex function is convex. -/
theorem strictConvexOn_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ C f) : ConvexOn ℝ C f :=
  hf.convexOn

/-- The identity `x ↦ x` is convex on `ℝ`. -/
theorem convexOn_id_real : ConvexOn ℝ univ (fun x : ℝ ↦ x) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩

/-- The identity `x ↦ x` is not strictly convex on `ℝ`. -/
theorem not_strictConvexOn_id_real : ¬ StrictConvexOn ℝ univ (fun x : ℝ ↦ x) := fun hsc ↦ by
  have h := hsc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  norm_num at h

/-- `x ↦ x ^ 4` is strictly convex on `(-1, 1)`. -/
theorem strictConvexOn_pow_four_Ioo : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun x : ℝ ↦ x ^ 4) := by
  refine (strictConvexOn_iff_strictMonoOn_deriv (convex_Ioo (-1 : ℝ) 1)
    (g := fun x : ℝ ↦ 4 * x ^ 3) fun x _ ↦ by simpa using hasDerivAt_pow 4 x).mpr ?_
  intro x _ y _ hxy
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 := by
    linarith [sq_nonneg (x + y), sq_pos_of_neg (sub_neg.mpr hxy)]
  have hcube : 0 < (y - x) * (x ^ 2 + x * y + y ^ 2) := mul_pos (sub_pos.mpr hxy) hpos
  linarith

end HierarchyAndWitnesses

/-! ### Section 2: First-order characterizations of convexity and strong convexity -/

section FirstOrder

/-- First-order tangent hyperplane characterization of convexity for differentiable functions on a
convex set `C ⊆ ℝ^N`. -/
theorem convexOn_iff_tangent_plane {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC : Convex ℝ C) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    ConvexOn ℝ C f ↔ ∀ x₁ ∈ C, ∀ x₂ ∈ C, f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ ≤ f x₂ :=
  convexOn_iff_tangent_le_of_hasGradientAt hC (fun x hx ↦ (hf x hx).hasGradientAt)

/-- First-order equivalence (`List.TFAE`) of `m`-strong convexity, the quadratic tangent lower
bound, and `m`-strong monotonicity of the gradient on a convex set `C ⊆ ℝ^N`. -/
theorem strongConvexOn_tfae {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC : Convex ℝ C) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) {m : ℝ} :
    List.TFAE [
      StrongConvexOn C m f,
      ∀ x₁ ∈ C, ∀ x₂ ∈ C,
        f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ + m / 2 * ‖x₂ - x₁‖ ^ 2 ≤ f x₂,
      ∀ x₁ ∈ C, ∀ x₂ ∈ C,
        m * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ] := by
  tfae_have 1 ↔ 2 :=
    strongConvexOn_iff_tangent_le_of_hasGradientAt hC (fun x hx ↦ (hf x hx).hasGradientAt)
  tfae_have 1 ↔ 3 := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hC (fun x hx ↦ (hf x hx).hasGradientAt)]
    exact ⟨fun h x₁ hx₁ x₂ hx₂ ↦ h x₂ hx₂ x₁ hx₁, fun h x₁ hx₁ x₂ hx₂ ↦ h x₂ hx₂ x₁ hx₁⟩
  tfae_finish

/-- Equivalence between `StrongConvexOn C m f` and the first-order quadratic tangent lower bound
for differentiable functions on a convex set `C ⊆ ℝ^N`. -/
theorem strongConvexOn_iff_tangent_le {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC : Convex ℝ C) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) {m : ℝ} :
    StrongConvexOn C m f ↔
      ∀ x₁ ∈ C, ∀ x₂ ∈ C,
        f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ + m / 2 * ‖x₂ - x₁‖ ^ 2 ≤ f x₂ :=
  (strongConvexOn_tfae hC hf).out 1 2

/-- Equivalence between `StrongConvexOn C m f` and `m`-strong monotonicity of the gradient for
differentiable functions on a convex set `C ⊆ ℝ^N`. -/
theorem strongConvexOn_iff_inner_sub_le {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC : Convex ℝ C) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) {m : ℝ} :
    StrongConvexOn C m f ↔
      ∀ x₁ ∈ C, ∀ x₂ ∈ C,
        m * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ :=
  (strongConvexOn_tfae hC hf).out 1 3

end FirstOrder

/-! ### Section 3: Second-order Hessian criteria -/

section SecondOrder

/-- The Hessian matrix `H_f(x)` of `f : EuclideanSpace ℝ (Fin N) → ℝ` at `x`, whose `(i, j)`
entry is the second Fréchet derivative `fderiv ℝ (fderiv ℝ f) x e_i e_j` along the standard
coordinate basis vectors. -/
@[expose] def hessianMatrix {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional formula for `hessianMatrix`. -/
theorem hessianMatrix_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    hessianMatrix f x = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Symmetry of the entries of `hessianMatrix f x` at any point where `f` is `C²`. -/
theorem hessianMatrix_apply_comm {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin N) :
    hessianMatrix f x i j = hessianMatrix f x j i :=
  (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-- At any `C²` point `x`, `hessianMatrix f x` equals its transpose. -/
theorem hessianMatrix_transpose {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x)ᵀ = hessianMatrix f x := by
  ext i j
  exact hessianMatrix_apply_comm hf j i

/-- At any `C²` point `x`, `hessianMatrix f x` is Hermitian (symmetric). -/
theorem hessianMatrix_isHermitian {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using hessianMatrix_apply_comm hf j i

/-- Bilinear evaluation of `hessianMatrix f x` against vectors `u, v : EuclideanSpace ℝ (Fin N)`. -/
theorem dotProduct_hessianMatrix_mulVec_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin N)) :
    WithLp.ofLp u ⬝ᵥ (hessianMatrix f x) *ᵥ WithLp.ofLp v = fderiv ℝ (fderiv ℝ f) x u v := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hu : ∑ i : Fin N, u i • EuclideanSpace.single i (1 : ℝ) = u := by
    simpa [b] using b.sum_repr u
  have hv : ∑ j : Fin N, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    simpa [b] using b.sum_repr v
  calc
    WithLp.ofLp u ⬝ᵥ (hessianMatrix f x) *ᵥ WithLp.ofLp v
        = ∑ i : Fin N, u i * ∑ j : Fin N, hessianMatrix f x i j * v j := rfl
    _ = ∑ i : Fin N, u i * ∑ j : Fin N,
          v j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hessianMatrix_apply, mul_comm]
    _ = ∑ i : Fin N, ∑ j : Fin N,
          u i * (v j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = fderiv ℝ (fderiv ℝ f) x
          (∑ i : Fin N, u i • EuclideanSpace.single i (1 : ℝ))
          (∑ j : Fin N, v j • EuclideanSpace.single j (1 : ℝ)) := by
        rw [map_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
    _ = fderiv ℝ (fderiv ℝ f) x u v := by rw [hu, hv]

/-- Quadratic-form identity relating `hessianMatrix f x` and the second Fréchet derivative
`fderiv ℝ (fderiv ℝ f) x`. -/
theorem dotProduct_hessianMatrix_mulVec {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) :
    WithLp.ofLp v ⬝ᵥ (hessianMatrix f x) *ᵥ WithLp.ofLp v = fderiv ℝ (fderiv ℝ f) x v v :=
  dotProduct_hessianMatrix_mulVec_apply f x v v

/-- Second-order characterization of convexity on an open convex set `C ⊆ ℝ^N`: a `C²` function
`f` is convex on `C` if and only if its Hessian matrix `hessianMatrix f x` is positive
semidefinite at every `x ∈ C`. -/
theorem convexOn_iff_posSemidef_hessian {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC : Convex ℝ C) (hCo : IsOpen C) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiffOn ℝ 2 f C) :
    ConvexOn ℝ C f ↔ ∀ x ∈ C, (hessianMatrix f x).PosSemidef := by
  constructor
  · intro hconv x hx
    have hcd : ContDiffAt ℝ 2 f x := hf.contDiffAt (hCo.mem_nhds hx)
    have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      (hcd.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
    have hpos := hconv.isPositive_of_hasFDerivAt_gradient (hCo.mem_nhds hx) hdiff_ev
      hcd.hasFDerivAt_gradient
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hessianMatrix_isHermitian hcd) fun w ↦ ?_
    let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
    have hinner : 0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by
      simpa [TauCeti.fderiv_gradient] using hpos.inner_nonneg_left v
    rw [TauCeti.inner_hessianOperator_left, ← dotProduct_hessianMatrix_mulVec] at hinner
    simpa [v] using hinner
  · intro hpsd
    have hdiff : ∀ x ∈ C, DifferentiableAt ℝ f x := fun x hx ↦
      (hf.contDiffAt (hCo.mem_nhds hx)).differentiableAt two_ne_zero
    have hH : ∀ x ∈ C, HasFDerivAt (gradient f) (TauCeti.hessianOperator f x) x := fun x hx ↦
      (hf.contDiffAt (hCo.mem_nhds hx)).hasFDerivAt_gradient
    refine TauCeti.convexOn_of_hasFDerivAt_gradient hC hCo hdiff hH fun x hx v ↦ ?_
    rw [TauCeti.inner_hessianOperator_left, ← dotProduct_hessianMatrix_mulVec]
    simpa using (hpsd x hx).dotProduct_mulVec_nonneg (WithLp.ofLp v)

private lemma contDiff_half_norm_sq {N : ℕ} (m : ℝ) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ m / 2 * ‖y‖ ^ 2) := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦ m / 2 * ‖y‖ ^ 2) =
      fun y ↦ (m / 2) * ⟪y, y⟫_ℝ := by
    funext y
    rw [real_inner_self_eq_norm_sq]
  rw [hfn]
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

private lemma hessianMatrix_sub_mul_norm_sq {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) (m : ℝ) :
    hessianMatrix (fun y ↦ f y - m / 2 * ‖y‖ ^ 2) x =
      hessianMatrix f x - m • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ m / 2 * ‖y‖ ^ 2
  have hq_grad : ∀ y : EuclideanSpace ℝ (Fin N), HasFDerivAt q (innerSL ℝ (m • y)) y := fun y ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (TauCeti.hasGradientAt_mul_norm_sq_add m 0 y |>.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [q]))
  have hq_d2 : fderiv ℝ (fderiv ℝ q) x = m • innerSL ℝ := by
    have hfeq : fderiv ℝ q = fun y ↦ m • innerSL ℝ y := funext fun y ↦ by
      rw [(hq_grad y).fderiv]
      ext w
      simp
    rw [hfeq]
    have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ m • innerSL ℝ y)
        (m • (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin N))))
        x :=
      (m • (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin N)))).hasFDerivAt
    exact hL.fderiv
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hsub_ev : fderiv ℝ (fun y ↦ f y - q y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y - fderiv ℝ q y := by
    filter_upwards [hf_ev] with y hy
    exact fderiv_sub hy (hq_grad y).differentiableAt
  have hf_d2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hq_d2_diff : DifferentiableAt ℝ (fderiv ℝ q) x :=
    ((contDiff_half_norm_sq m).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hsub_d2 :
      fderiv ℝ (fderiv ℝ (fun y ↦ f y - q y)) x =
        fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ q) x := by
    rw [hsub_ev.fderiv_eq]
    exact fderiv_sub hf_d2 hq_d2_diff
  ext i j
  rw [hessianMatrix_apply, hsub_d2, hq_d2]
  simp only [sub_apply, smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, hessianMatrix_apply]
  have hinner :
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then (1 : ℝ) else 0 := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, PiLp.single_apply, map_one,
      one_mul]
  rw [hinner]
  split_ifs <;> simp

/-- Second-order characterization of strong convexity on an open convex set `C ⊆ ℝ^N`: a `C²`
function `f` is `m`-strongly convex on `C` if and only if `H_f(x) - m I` is positive semidefinite
at every `x ∈ C`. -/
theorem strongConvexOn_iff_posSemidef_hessian_sub {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC : Convex ℝ C) (hCo : IsOpen C) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiffOn ℝ 2 f C) {m : ℝ} :
    StrongConvexOn C m f ↔
      ∀ x ∈ C, (hessianMatrix f x - m • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
  rw [strongConvexOn_iff_convex]
  have hsub_cd : ContDiffOn ℝ 2 (fun y ↦ f y - m / 2 * ‖y‖ ^ 2) C :=
    hf.sub (contDiff_half_norm_sq m).contDiffOn
  rw [convexOn_iff_posSemidef_hessian hC hCo hsub_cd]
  refine forall₂_congr fun x hx ↦ ?_
  rw [hessianMatrix_sub_mul_norm_sq (hf.contDiffAt (hCo.mem_nhds hx)) m]

/-- One-dimensional second-derivative characterization of strong convexity on an open convex set
`C ⊆ ℝ`: a `C²` function `f : ℝ → ℝ` is `m`-strongly convex on `C` if and only if
`m ≤ deriv (deriv f) x` for all `x ∈ C`. -/
theorem strongConvexOn_iff_deriv2_ge_real {C : Set ℝ} (hC : Convex ℝ C) (hCo : IsOpen C)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f C) {m : ℝ} :
    StrongConvexOn C m f ↔ ∀ x ∈ C, m ≤ deriv (deriv f) x := by
  have hf1 : ∀ x ∈ C, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf.contDiffAt (hCo.mem_nhds hx)).differentiableAt two_ne_zero).hasDerivAt
  have hf2 : ∀ x ∈ C, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx ↦ by
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      (hf.contDiffAt (hCo.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    have hdiff_d1 : DifferentiableAt ℝ (deriv f) x := by
      have heq : deriv f = fun y ↦ fderiv ℝ f y (1 : ℝ) := funext fun y ↦ by simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
        (hcd1.differentiableAt one_ne_zero)
    exact hdiff_d1.hasDerivAt
  constructor
  · intro hsc x hx
    have hmono : MonotoneOn (fun y ↦ deriv f y - m * y) C :=
      (strongConvexOn_iff_monotoneOn_deriv_sub hC hf1).mp hsc
    have hderiv : HasDerivAt (fun y ↦ deriv f y - m * y) (deriv (deriv f) x - m) x :=
      (hf2 x hx).sub (by simpa using (hasDerivAt_id' x).const_mul m)
    have htend : Tendsto (slope (fun y ↦ deriv f y - m * y) x) (𝓝[>] x)
        (𝓝 (deriv (deriv f) x - m)) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv |>.mono_left
        (nhdsWithin_mono _ fun y hy ↦ ne_of_gt (mem_Ioi.mp hy))
    have hnonneg : ∀ᶠ y in 𝓝[>] x, 0 ≤ slope (fun z ↦ deriv f z - m * z) x y := by
      have hmem : C ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (hCo.mem_nhds hx)
      filter_upwards [hmem, self_mem_nhdsWithin] with y hyC hygt
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmono hx hyC (mem_Ioi.mp hygt).le))
        (sub_pos.mpr (mem_Ioi.mp hygt)).le
    linarith [ge_of_tendsto htend hnonneg]
  · intro hm
    exact strongConvexOn_of_deriv2_ge hC hf1 hf2 hm

/-- The second derivative of `x ↦ x ^ 4` vanishes at `0`. -/
theorem deriv_deriv_pow_four_zero : deriv (deriv (fun x : ℝ ↦ x ^ 4)) 0 = 0 := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := funext fun x ↦ by
    simp
  rw [hd1]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (4 : ℝ) * x ^ 3) 0 0 := by
    convert (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4 using 1
    norm_num
  exact hd2.deriv

/-- `x ↦ x ^ 4` is not strongly convex on `(-1, 1)` for any positive parameter `m > 0`, as its
second derivative vanishes at `0`. -/
theorem not_strongConvexOn_pow_four_Ioo :
    ∀ m : ℝ, 0 < m → ¬ StrongConvexOn (Ioo (-1 : ℝ) 1) m (fun x : ℝ ↦ x ^ 4) := by
  intro m hm hsc
  have hcd : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 4) (Ioo (-1 : ℝ) 1) :=
    (contDiff_id.pow 4).contDiffOn
  have hge := (strongConvexOn_iff_deriv2_ge_real (convex_Ioo (-1 : ℝ) 1) isOpen_Ioo hcd).mp hsc
    0 (by norm_num)
  rw [deriv_deriv_pow_four_zero] at hge
  linarith

end SecondOrder

/-! ### Section 4: Pointwise suprema and uniqueness of global minimizers -/

section SupremaAndMinimizers

/-- The pointwise supremum of a nonempty pointwise-bounded family of convex functions on a convex
set `C` is convex on `C`. -/
theorem convexOn_iSup {E I : Type*} [AddCommMonoid E] [Module ℝ E] [Nonempty I]
    {C : Set E} {f : I → E → ℝ} (hf : ∀ α : I, ConvexOn ℝ C (f α))
    (hBdd : ∀ x ∈ C, BddAbove (Set.range fun α ↦ f α x)) :
    ConvexOn ℝ C (fun x ↦ ⨆ α, f α x) := by
  refine ⟨(hf (Classical.arbitrary I)).1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  refine ciSup_le fun α ↦ ?_
  have hα := (hf α).2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hα ⊢
  calc
    f α (a • x₁ + b • x₂) ≤ a * f α x₁ + b * f α x₂ := hα
    _ ≤ a * (⨆ β, f β x₁) + b * (⨆ β, f β x₂) := by
        gcongr
        · exact le_ciSup (hBdd x₁ hx₁) α
        · exact le_ciSup (hBdd x₂ hx₂) α

/-- The pointwise supremum of a nonempty pointwise-bounded family of `m`-strongly convex functions
sharing the same parameter `m` on `C` is `m`-strongly convex on `C`. -/
theorem strongConvexOn_iSup {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty I]
    {C : Set E} {f : I → E → ℝ} {m : ℝ} (hf : ∀ α : I, StrongConvexOn C m (f α))
    (hBdd : ∀ x ∈ C, BddAbove (Set.range fun α ↦ f α x)) :
    StrongConvexOn C m (fun x ↦ ⨆ α, f α x) := by
  refine ⟨(hf (Classical.arbitrary I)).1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  refine ciSup_le fun α ↦ ?_
  have hα := (hf α).2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hα ⊢
  calc
    f α (a • x₁ + b • x₂)
        ≤ a * f α x₁ + b * f α x₂ - a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2) := hα
    _ ≤ a * (⨆ β, f β x₁) + b * (⨆ β, f β x₂) - a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2) := by
        gcongr
        · exact le_ciSup (hBdd x₁ hx₁) α
        · exact le_ciSup (hBdd x₂ hx₂) α

/-- The pointwise maximum of a finite nonempty collection of strictly convex functions on `C` is
strictly convex on `C`. -/
theorem strictConvexOn_finset_sup' {E I : Type*} [AddCommMonoid E] [SMul ℝ E]
    {C : Set E} {s : Finset I} (hs : s.Nonempty) {f : I → E → ℝ}
    (hf : ∀ α ∈ s, StrictConvexOn ℝ C (f α)) :
    StrictConvexOn ℝ C (fun x ↦ s.sup' hs (fun α ↦ f α x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton α =>
    simpa using hf α (Finset.mem_singleton_self α)
  | cons α t hαt hne ih =>
    have hα := hf α (Finset.mem_cons_self α t)
    have ht := ih fun β hβ ↦ hf β (Finset.mem_cons_of_mem hβ)
    have hfun : (fun x ↦ (Finset.cons α t hαt).sup' (Finset.cons_nonempty hαt)
        (fun β ↦ f β x)) = (f α) ⊔ (fun x ↦ t.sup' hne (fun β ↦ f β x)) :=
      funext fun x ↦ Finset.sup'_cons hne (fun β ↦ f β x)
    exact hfun ▸ hα.sup ht

/-- Explicit separation witness showing that an infinite pointwise supremum of strictly convex
functions need not be strictly convex: for `f n x = (x^2 - 1) / (n + 1)` on `[-1, 1]`, each `f n`
is strictly convex, `⨆ n, f n x = 0` on `[-1, 1]`, and the supremum is convex yet not strictly
convex on `[-1, 1]`. -/
theorem infinite_sup_not_strictConvexOn_witness :
    let f : ℕ → ℝ → ℝ := fun n x ↦ (x ^ 2 - 1) / ((n : ℝ) + 1)
    (∀ n : ℕ, StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (f n)) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, (⨆ n : ℕ, f n x) = 0) ∧
      ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x ↦ ⨆ n : ℕ, f n x) ∧
      ¬ StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x ↦ ⨆ n : ℕ, f n x) ∧
      ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun _ ↦ (0 : ℝ)) ∧
      ¬ StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (fun _ ↦ (0 : ℝ)) := by
  intro f
  have hf_strict : ∀ n : ℕ, StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (f n) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine (strictConvexOn_iff_strictMonoOn_deriv (convex_Icc (-1 : ℝ) 1)
      (g := fun x ↦ 2 * x / ((n : ℝ) + 1)) fun x _ ↦ ?_).mpr ?_
    · have h1 := (hasDerivAt_pow 2 x).sub_const 1
      have h2 := h1.div_const ((n : ℝ) + 1)
      simpa [f] using h2
    · intro x _ y _ hxy
      exact div_lt_div_of_pos_right (by linarith) hn_pos
  have hsup_zero : ∀ x ∈ Icc (-1 : ℝ) 1, (⨆ n : ℕ, f n x) = 0 := fun x hx ↦ by
    have hx_sq : x ^ 2 - 1 ≤ 0 := by
      have habs : |x| ≤ 1 := abs_le.mpr hx
      have hsq : x ^ 2 ≤ 1 := by
        simpa [one_pow] using pow_le_pow_left₀ (abs_nonneg x) habs 2
      linarith
    have hnonpos : ∀ n : ℕ, f n x ≤ 0 := fun n ↦
      div_nonpos_of_nonpos_of_nonneg hx_sq (by positivity)
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ f n x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonpos n⟩
    refine le_antisymm (ciSup_le hnonpos) ?_
    have htend : Tendsto (fun n : ℕ ↦ f n x) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [f, div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    exact le_of_tendsto_of_tendsto' htend tendsto_const_nhds fun n ↦ le_ciSup hbdd n
  have hnot_zero : ¬ StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (fun _ ↦ (0 : ℝ)) := fun hsc ↦ by
    have h := hsc.2 (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    norm_num at h
  have hconv_zero : ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun _ ↦ (0 : ℝ)) :=
    convexOn_const 0 (convex_Icc (-1 : ℝ) 1)
  have hconv_sup : ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x ↦ ⨆ n : ℕ, f n x) :=
    hconv_zero.congr fun x hx ↦ (hsup_zero x hx).symm
  have hnot_sup : ¬ StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x ↦ ⨆ n : ℕ, f n x) := fun hsc ↦
    hnot_zero (hsc.congr hsup_zero)
  exact ⟨hf_strict, hsup_zero, hconv_sup, hnot_sup, hconv_zero, hnot_zero⟩

/-- A strictly convex function on a convex set `C` admits at most one global minimizer in `C`. -/
theorem unique_isMinOn_of_strictConvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ C f) {x₁ x₂ : E}
    (hx₁_min : IsMinOn f C x₁) (hx₂_min : IsMinOn f C x₂)
    (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) : x₁ = x₂ :=
  hf.eq_of_isMinOn hx₁_min hx₂_min hx₁ hx₂

end SupremaAndMinimizers

end Papers.arxiv_2310_07616
