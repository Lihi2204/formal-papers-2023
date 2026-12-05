module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Sparse Invariant Detector (SID): Method Foundations

Formalizes Section 2 (`Method`) of Liu, Sturm, Bharadwaj, Silva, and Tegmark,
*Discovering New Interpretable Conservation Laws as Sparse Invariants* (`arXiv:2305.19525`).

## Main declarations

- `IsConservedAt`, `IsConservedAlong`: pointwise and global conservation criterion
  `⟪gradient H x, f x⟫ = 0` for autonomous dynamical systems `x' = f x` on
  `EuclideanSpace ℝ (Fin d)`.
- `conserved_along_trajectory`: constancy of `H ∘ x` along any differentiable trajectory solving
  `HasDerivAt x (f (x t)) t` on a connected interval.
- `hamiltonian_isConservedAlong`: automatic conservation of a differentiable Hamiltonian along its
  canonical symplectic vector field.
- `linComb`, `gradProjMatrix`: linear basis parametrization `H_θ(x) = ∑ i, θ i * b i x` and
  sample gradient projection matrix `G_{p,i} = ⟪gradient (b i) (x_p), f (x_p)⟫`.
- `gradProjMatrix_mulVec_eq_zero_iff`, `finrank_ker_gradProjMatrix_add_rank`: exact
  equivalence between `G *ᵥ θ = 0` and conservation at all sample points, plus rank-nullity
  completeness `finrank (ker G) + rank G = K`.
- `orthTransform_transpose_mul_self`, `orthTransform_range_eq`, `exists_min_matL1Norm_orthogonal`:
  invariance of orthonormality, column span, and rank under `R ∈ O(M)`, and existence of an
  `L¹`-norm sparsifying rotation `R* ∈ O(M)`.
- `gradMatrix`, `rank_gradMatrix_comp_le`: gradient Jacobian matrix and rank drop under
  functional dependence `H₀ = g ∘ (H₁, ..., H_M)`.
- `shannonEntropy`, `shannonEntropy_nonneg`, `shannonEntropy_le_log`,
  `shannonEntropy_eq_zero_iff`: complexity score `S(θ) = -∑ i, p_i log p_i` and its bounds.

## Source correspondence

- Equations (1)–(5), (7), Footnotes 2–3 (`poincare_application.tex`, Section 2, lines 267–347).

## Formalization Notes

- Equation (6) (`poincare_application.tex`, line 331) prints `(x^2 + p^2)^2 = x^4 + 2x^2p^2 + p^2`;
  see `Papers/arxiv_2305_19525/Errata.lean`.
-/

public section

namespace Papers.arxiv_2305_19525

open scoped InnerProductSpace Matrix

section ConservationCriterion

variable {d : ℕ}

/-- Pointwise conservation condition `⟪gradient H x, f x⟫ = 0` at `x` for an autonomous ODE
`x' = f x` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsConservedAt (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  inner ℝ (gradient H x) (f x) = 0

/-- Global conservation condition `∀ x, ⟪gradient H x, f x⟫ = 0` for `x' = f x`. -/
@[expose] def IsConservedAlong (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, IsConservedAt f H x

@[simp]
theorem isConservedAt_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsConservedAt f H x ↔ inner ℝ (gradient H x) (f x) = 0 :=
  Iff.rfl

@[simp]
theorem isConservedAlong_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConservedAlong f H ↔ ∀ x, IsConservedAt f H x :=
  Iff.rfl

/-- Along any differentiable trajectory `x : ℝ → EuclideanSpace ℝ (Fin d)` solving
`x'(t) = f(x(t))`, the time derivative of a differentiable scalar function `H` equals
`⟪gradient H (x t), f (x t)⟫`. -/
theorem hasDerivAt_comp_trajectory
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hH : HasGradientAt H (gradient H (x t)) (x t))
    (hx : HasDerivAt x (f (x t)) t) :
    HasDerivAt (fun s ↦ H (x s)) (inner ℝ (gradient H (x t)) (f (x t))) t := by
  have hf : HasFDerivAt H
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient H (x t)))
      (x t) :=
    hasGradientAt_iff_hasFDerivAt.mp hH
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hf.comp_hasDerivAt t hx

/-- If `H` is differentiable and satisfies `IsConservedAlong f H`, then `H (x t)` is constant along
any solution `x` of `x' = f x` on `ℝ`. -/
theorem conserved_along_trajectory
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hH : ∀ y, HasGradientAt H (gradient H y) y)
    (hx : ∀ t, HasDerivAt x (f (x t)) t)
    (hcons : IsConservedAlong f H) (t₁ t₂ : ℝ) :
    H (x t₁) = H (x t₂) := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ H (x s)) 0 t := by
    intro t
    have h1 := hasDerivAt_comp_trajectory (hH (x t)) (hx t)
    rwa [hcons (x t)] at h1
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- Conversely, if `H` is differentiable at `x` and constant along a trajectory through `x` with
tangent `f x`, then `IsConservedAt f H x` holds. -/
theorem isConservedAt_of_trajectory_const
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hH : HasGradientAt H (gradient H (x t₀)) (x t₀))
    (hx : HasDerivAt x (f (x t₀)) t₀)
    (hconst : ∀ t, H (x t) = H (x t₀)) :
    IsConservedAt f H (x t₀) := by
  have h1 := hasDerivAt_comp_trajectory hH hx
  have h2 : HasDerivAt (fun s ↦ H (x s)) 0 t₀ := by
    simpa [hconst] using (hasDerivAt_const t₀ (H (x t₀)))
  exact h1.unique h2

/-- Constant functions are conserved along any vector field. -/
theorem isConservedAlong_const (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsConservedAlong f (fun _ ↦ c) := by
  intro x
  simp [IsConservedAt, gradient_fun_const]

/-- Scalar multiples of differentiable conserved quantities are conserved. -/
theorem IsConservedAt.smul
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hH : DifferentiableAt ℝ H x) (hcons : IsConservedAt f H x) (c : ℝ) :
    IsConservedAt f (fun y ↦ c * H y) x := by
  have hf : HasFDerivAt (fun y ↦ c * H y) (c • fderiv ℝ H x) x :=
    hH.hasFDerivAt.const_smul c
  have hg : HasGradientAt (fun y ↦ c * H y) (c • gradient H x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    exact hf
  rw [isConservedAt_def, hg.gradient, inner_smul_left, RCLike.conj_to_real, hcons, mul_zero]

/-- Sums of two differentiable conserved quantities are conserved. -/
theorem IsConservedAt.add
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H₁ H₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hH₁ : DifferentiableAt ℝ H₁ x) (hH₂ : DifferentiableAt ℝ H₂ x)
    (hc₁ : IsConservedAt f H₁ x) (hc₂ : IsConservedAt f H₂ x) :
    IsConservedAt f (fun y ↦ H₁ y + H₂ y) x := by
  have hf : HasFDerivAt (fun y ↦ H₁ y + H₂ y) (fderiv ℝ H₁ x + fderiv ℝ H₂ x) x :=
    hH₁.hasFDerivAt.add hH₂.hasFDerivAt
  have hg : HasGradientAt (fun y ↦ H₁ y + H₂ y) (gradient H₁ x + gradient H₂ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, toDual_gradient, toDual_gradient]
    exact hf
  rw [isConservedAt_def, hg.gradient, inner_add_left, hc₁, hc₂, add_zero]

/-- Any differentiable function `g (H₁(x), ..., H_k(x))` of conserved quantities `H₁, ..., H_k`
is itself conserved. -/
theorem isConservedAt_comp_tuple {k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {g : (Fin k → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hH : ∀ j, DifferentiableAt ℝ (H j) x)
    (hg : DifferentiableAt ℝ g (fun j ↦ H j x))
    (hcons : ∀ j, IsConservedAt f (H j) x) :
    IsConservedAt f (fun y ↦ g (fun j ↦ H j y)) x := by
  have hΦ : HasFDerivAt (fun y ↦ fun j ↦ H j y)
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) x :=
    hasFDerivAt_pi.mpr fun j ↦ (hH j).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ g (fun j ↦ H j y))
      ((fderiv ℝ g (fun j ↦ H j x)).comp (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x)) x :=
    hg.hasFDerivAt.comp x hΦ
  rw [isConservedAt_def, inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hzero : (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) (f x) = 0 := by
    ext j
    simp only [ContinuousLinearMap.pi_apply, Pi.zero_apply]
    rw [← inner_gradient_left]
    exact hcons j
  rw [hzero, map_zero]

/-- Canonical symplectic vector field `J ∇H` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` for a
Hamiltonian `H(q, p)`, where `Sum.inl i` indexes positions `q_i` and `Sum.inr i` indexes
momenta `p_i`. -/
@[expose] noncomputable def hamiltonianVectorField {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qp : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 fun s ↦ match s with
    | Sum.inl i => gradient H qp (Sum.inr i)
    | Sum.inr i => -(gradient H qp (Sum.inl i))

/-- Any differentiable Hamiltonian `H(q, p)` is automatically conserved along its canonical
Hamiltonian vector field `(∇_p H, -∇_q H)`. -/
theorem hamiltonian_isConservedAlong {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qp : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    inner ℝ (gradient H qp) (hamiltonianVectorField H qp) = 0 := by
  simp only [hamiltonianVectorField, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_sum_type]
  have hneg : ∑ i : Fin n, -gradient H qp (Sum.inl i) * gradient H qp (Sum.inr i) =
      -(∑ i : Fin n, gradient H qp (Sum.inr i) * gradient H qp (Sum.inl i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hneg, add_neg_cancel]

end ConservationCriterion

section LinearBasisAndCompleteness

variable {d K P : ℕ}

/-- Linear combination `H_θ(x) = ∑ i, θ i * b i x` of `K` basis functions `b : Fin K → E → ℝ`. -/
@[expose] def linComb (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin K, θ i * b i x

@[simp]
theorem linComb_apply (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linComb b θ x = ∑ i : Fin K, θ i * b i x :=
  rfl

theorem linComb_zero (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linComb b 0 x = 0 := by
  simp [linComb]

theorem linComb_add (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ θ₂ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linComb b (θ₁ + θ₂) x = linComb b θ₁ x + linComb b θ₂ x := by
  simp [linComb, add_mul, Finset.sum_add_distrib]

theorem linComb_smul (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (θ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linComb b (c • θ) x = c * linComb b θ x := by
  simp [linComb, mul_assoc, Finset.mul_sum]

/-- Gradient projection vector `g(x) ∈ ℝ^K` with components `g_i(x) = ⟪gradient (b i) x, f x⟫`. -/
@[expose] noncomputable def gradProjVec (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin K → ℝ :=
  fun i ↦ inner ℝ (gradient (b i) x) (f x)

@[simp]
theorem gradProjVec_apply (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin K) :
    gradProjVec f b x i = inner ℝ (gradient (b i) x) (f x) :=
  rfl

/-- Equation (3) of `arXiv:2305.19525`: for differentiable basis functions `b`,
`⟪gradient H_θ x, f x⟫ = ∑ i, gradProjVec f b x i * θ i`. -/
theorem inner_gradient_linComb
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hb : ∀ i, DifferentiableAt ℝ (b i) x) (θ : Fin K → ℝ) :
    inner ℝ (gradient (linComb b θ) x) (f x) = ∑ i : Fin K, gradProjVec f b x i * θ i := by
  have hf0 : HasFDerivAt (∑ i : Fin K, θ i • b i)
      (∑ i : Fin K, θ i • fderiv ℝ (b i) x) x :=
    HasFDerivAt.sum fun i _ ↦ (hb i).hasFDerivAt.const_smul (θ i)
  have hf : HasFDerivAt (fun y ↦ ∑ i : Fin K, θ i * b i y)
      (∑ i : Fin K, θ i • fderiv ℝ (b i) x) x := by
    convert hf0 using 1
    ext y
    simp [smul_eq_mul]
  have hsum : HasGradientAt (fun y ↦ ∑ i : Fin K, θ i * b i y)
      (∑ i : Fin K, θ i • gradient (b i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    simp only [map_smul, toDual_gradient]
    exact hf
  have heq : linComb b θ = fun y ↦ ∑ i : Fin K, θ i * b i y := rfl
  rw [heq, hsum.gradient, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, gradProjVec_apply, mul_comm]

/-- Sample gradient projection matrix `G ∈ ℝ^{P × K}` with entries
`G_{p,i} = ⟪gradient (b i) (xs p), f (xs p)⟫` (Equation (4) of `arXiv:2305.19525`). -/
@[expose] noncomputable def gradProjMatrix (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d)) : Matrix (Fin P) (Fin K) ℝ :=
  Matrix.of fun p i ↦ gradProjVec f b (xs p) i

@[simp]
theorem gradProjMatrix_apply (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d)) (p : Fin P) (i : Fin K) :
    gradProjMatrix f b xs p i = inner ℝ (gradient (b i) (xs p)) (f (xs p)) :=
  rfl

/-- Parameter vector `θ` satisfies `G *ᵥ θ = 0` if and only if `H_θ` is conserved at every sample
point `xs p` (`p : Fin P`). -/
theorem gradProjMatrix_mulVec_eq_zero_iff
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {xs : Fin P → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ p i, DifferentiableAt ℝ (b i) (xs p)) (θ : Fin K → ℝ) :
    (gradProjMatrix f b xs).mulVec θ = 0 ↔ ∀ p : Fin P, IsConservedAt f (linComb b θ) (xs p) := by
  constructor
  · intro h p
    have hp := congr_fun h p
    simp only [Matrix.mulVec, dotProduct, gradProjMatrix_apply, Pi.zero_apply] at hp
    rw [isConservedAt_def, inner_gradient_linComb (hb p)]
    simpa [gradProjVec_apply] using hp
  · intro h
    ext p
    simp only [Matrix.mulVec, dotProduct, gradProjMatrix_apply, Pi.zero_apply]
    have hp := h p
    rw [isConservedAt_def, inner_gradient_linComb (hb p)] at hp
    simpa [gradProjVec_apply] using hp

/-- Rank-nullity completeness of the null space of `G`: the nullity `M` of `G` satisfies
`M + G.rank = K`. -/
theorem finrank_ker_gradProjMatrix_add_rank
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (LinearMap.ker (gradProjMatrix f b xs).mulVecLin) +
      (gradProjMatrix f b xs).rank = K := by
  have h := LinearMap.finrank_range_add_finrank_ker (gradProjMatrix f b xs).mulVecLin
  rw [add_comm] at h
  simpa [Matrix.rank, Module.finrank_pi] using h

/-- If the sample points `xs` are unisolvent for the span of `{x ↦ ⟪gradient (b i) x, f x⟫}`,
then `G *ᵥ θ = 0` is equivalent to global conservation `IsConservedAlong f (linComb b θ)`. -/
theorem gradProjMatrix_mulVec_eq_zero_iff_global
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {xs : Fin P → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x i, DifferentiableAt ℝ (b i) x)
    (hunisolv : ∀ θ : Fin K → ℝ,
      (∀ p : Fin P, ∑ i : Fin K, gradProjVec f b (xs p) i * θ i = 0) →
        ∀ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin K, gradProjVec f b x i * θ i = 0)
    (θ : Fin K → ℝ) :
    (gradProjMatrix f b xs).mulVec θ = 0 ↔ IsConservedAlong f (linComb b θ) := by
  rw [gradProjMatrix_mulVec_eq_zero_iff (fun p i ↦ hb (xs p) i)]
  constructor
  · intro hp x
    rw [isConservedAt_def, inner_gradient_linComb (hb x)]
    apply hunisolv
    intro p
    have h1 := hp p
    rw [isConservedAt_def, inner_gradient_linComb (hb (xs p))] at h1
    exact h1
  · intro hall p
    exact hall (xs p)

end LinearBasisAndCompleteness

section OrthogonalSparsification

variable {K M P : ℕ}

/-- Matrix `L¹` norm `‖A‖₁ = ∑ i, ∑ j, |A i j|` used in Equation (5) of `arXiv:2305.19525`. -/
@[expose] def matL1Norm (A : Matrix (Fin K) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin M, |A i j|

@[simp]
theorem matL1Norm_def (A : Matrix (Fin K) (Fin M) ℝ) :
    matL1Norm A = ∑ i : Fin K, ∑ j : Fin M, |A i j| :=
  rfl

theorem matL1Norm_nonneg (A : Matrix (Fin K) (Fin M) ℝ) : 0 ≤ matL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem matL1Norm_eq_zero_iff (A : Matrix (Fin K) (Fin M) ℝ) :
    matL1Norm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin M, |A i j'| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp
        h i (Finset.mem_univ i)
    have hj : |A i j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hi j (Finset.mem_univ j)
    exact abs_eq_zero.mp hj
  · rintro rfl
    simp [matL1Norm]

private theorem orthogonalGroup_transpose_mul_self (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    (R : Matrix (Fin M) (Fin M) ℝ)ᵀ * (R : Matrix (Fin M) (Fin M) ℝ) = 1 := by
  have h : star (R : Matrix (Fin M) (Fin M) ℝ) * (R : Matrix (Fin M) (Fin M) ℝ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self R
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private theorem orthogonalGroup_mul_transpose_self (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    (R : Matrix (Fin M) (Fin M) ℝ) * (R : Matrix (Fin M) (Fin M) ℝ)ᵀ = 1 := by
  have h : (R : Matrix (Fin M) (Fin M) ℝ) * star (R : Matrix (Fin M) (Fin M) ℝ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp R.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Multiplying an orthonormal-column matrix `Θ₁` on the right by `R ∈ O(M)` preserves column
orthonormality `(Θ₁ * R)ᵀ * (Θ₁ * R) = 1`. -/
theorem orthTransform_transpose_mul_self (Θ₁ : Matrix (Fin K) (Fin M) ℝ)
    (horth : Θ₁ᵀ * Θ₁ = 1) (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ))ᵀ * (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ)) = 1 := by
  calc
    (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ))ᵀ * (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ))
      = (R : Matrix (Fin M) (Fin M) ℝ)ᵀ * (Θ₁ᵀ * Θ₁) * (R : Matrix (Fin M) (Fin M) ℝ) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (R : Matrix (Fin M) (Fin M) ℝ)ᵀ * (R : Matrix (Fin M) (Fin M) ℝ) := by
          rw [horth, Matrix.mul_one]
    _ = 1 := orthogonalGroup_transpose_mul_self R

/-- Multiplying `Θ₁` on the right by `R ∈ O(M)` preserves the sample-conservation kernel property
`gradProjMatrix f b xs * Θ₁ = 0 → gradProjMatrix f b xs * (Θ₁ * R) = 0`. -/
theorem orthTransform_ker_invariant {d K M P : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : Fin P → EuclideanSpace ℝ (Fin d))
    (Θ₁ : Matrix (Fin K) (Fin M) ℝ) (hG : gradProjMatrix f b xs * Θ₁ = 0)
    (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    gradProjMatrix f b xs * (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ)) = 0 := by
  rw [← Matrix.mul_assoc, hG, Matrix.zero_mul]

/-- Multiplying `Θ₁` on the right by `R ∈ O(M)` preserves the column span of `Θ₁`, hence
completeness of the solution basis. -/
theorem orthTransform_range_eq (Θ₁ : Matrix (Fin K) (Fin M) ℝ)
    (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    LinearMap.range (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ)).mulVecLin =
      LinearMap.range Θ₁.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(R : Matrix (Fin M) (Fin M) ℝ).mulVec w, ?_⟩
    rw [Matrix.mulVec_mulVec]
  · rintro ⟨w, rfl⟩
    have hRR := orthogonalGroup_mul_transpose_self R
    refine ⟨(R : Matrix (Fin M) (Fin M) ℝ)ᵀ.mulVec w, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Θ₁, hRR, Matrix.mul_one]

/-- The orthogonal group `O(M)` is compact in `Matrix (Fin M) (Fin M) ℝ`. -/
theorem isCompact_orthogonalGroup :
    IsCompact {R : Matrix (Fin M) (Fin M) ℝ | R ∈ Matrix.orthogonalGroup (Fin M) ℝ} := by
  let S : Set (Matrix (Fin M) (Fin M) ℝ) := {R | R ∈ Matrix.orthogonalGroup (Fin M) ℝ}
  let B : Set (Matrix (Fin M) (Fin M) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : S ⊆ B := by
    intro R hR i _ j _
    have hjj : (Rᵀ * R) j j = 1 := by
      have hu : star R * R = 1 := (Matrix.mem_unitaryGroup_iff').mp hR
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
      rw [hu]
      simp
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hjj
    have hsq : (R i j) ^ 2 ≤ 1 := by
      calc
        (R i j) ^ 2 = R i j * R i j := sq (R i j)
        _ ≤ ∑ k : Fin M, R k j * R k j :=
            Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (R k j)) (Finset.mem_univ i)
        _ = 1 := hjj
    have habs : |R i j| ≤ 1 := by nlinarith [sq_abs (R i j), abs_nonneg (R i j)]
    exact abs_le.mp habs
  have hclosed : IsClosed S := by
    have heq : S = ⋂ i : Fin M, ⋂ j : Fin M,
        {R : Matrix (Fin M) (Fin M) ℝ | (Rᵀ * R) i j = (1 : Matrix (Fin M) (Fin M) ℝ) i j} := by
      ext R
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Matrix.mem_unitaryGroup_iff',
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext h⟩
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    refine isClosed_eq ?_ continuous_const
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  exact hB.of_isClosed_subset hclosed hsub

/-- Existence of an optimal sparsifying orthogonal matrix `R* ∈ O(M)` minimizing
`‖Θ₁ * R‖₁` (Equation (5) of `arXiv:2305.19525`). -/
theorem exists_min_matL1Norm_orthogonal (Θ₁ : Matrix (Fin K) (Fin M) ℝ) :
    ∃ R : Matrix.orthogonalGroup (Fin M) ℝ,
      ∀ R' : Matrix.orthogonalGroup (Fin M) ℝ,
        matL1Norm (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ)) ≤
          matL1Norm (Θ₁ * (R' : Matrix (Fin M) (Fin M) ℝ)) := by
  let S : Set (Matrix (Fin M) (Fin M) ℝ) :=
    {R | R ∈ Matrix.orthogonalGroup (Fin M) ℝ}
  have hne : S.Nonempty := ⟨1, OneMemClass.one_mem (Matrix.orthogonalGroup (Fin M) ℝ)⟩
  have hcont : ContinuousOn (fun R : Matrix (Fin M) (Fin M) ℝ ↦ matL1Norm (Θ₁ * R)) S := by
    refine Continuous.continuousOn ?_
    unfold matL1Norm
    simp only [Matrix.mul_apply]
    fun_prop
  obtain ⟨R₀, hR₀S, hmin⟩ := isCompact_orthogonalGroup.exists_isMinOn hne hcont
  refine ⟨⟨R₀, hR₀S⟩, fun R' ↦ ?_⟩
  exact hmin R'.2

end OrthogonalSparsification

section FunctionalIndependenceAndEntropy

variable {d M K : ℕ}

/-- Gradient Jacobian matrix `A(x) ∈ ℝ^{d × M}` with columns `gradient (H j) x`
(Equation (7) of `arXiv:2305.19525`). -/
@[expose] noncomputable def gradMatrix (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin M) ℝ :=
  Matrix.of fun i j ↦ gradient (H j) x i

@[simp]
theorem gradMatrix_apply (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin M) :
    gradMatrix H x i j = gradient (H j) x i :=
  rfl

/-- Chain-rule formula for the gradient of a composite function `H₀(x) = g(H₁(x), ..., H_M(x))`
(Footnote 2 of `arXiv:2305.19525`): `gradient H₀ x` is a linear combination of
`gradient (H j) x`. -/
theorem gradient_comp_tuple
    {H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} {g : (Fin M → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hH : ∀ j, DifferentiableAt ℝ (H j) x)
    (hg : DifferentiableAt ℝ g (fun j ↦ H j x)) :
    gradient (fun y ↦ g (fun j ↦ H j y)) x =
      ∑ j : Fin M, fderiv ℝ g (fun k ↦ H k x) (Pi.single j 1) • gradient (H j) x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  have hΦ : HasFDerivAt (fun y ↦ fun j ↦ H j y)
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) x :=
    hasFDerivAt_pi.mpr fun j ↦ (hH j).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ g (fun j ↦ H j y))
      ((fderiv ℝ g (fun k ↦ H k x)).comp (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x)) x :=
    hg.hasFDerivAt.comp x hΦ
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, sum_inner]
  have hvec : (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) v =
      ∑ j : Fin M, (fderiv ℝ (H j) x v) • Pi.single j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, inner_smul_left, RCLike.conj_to_real, inner_gradient_left, mul_comm]

/-- Footnote 2 of `arXiv:2305.19525`: if `H₀ = g ∘ (H₁, ..., H_M)` is functionally dependent on
`H₁, ..., H_M`, then `gradient H₀ x` lies in the column space of `gradMatrix H x`, so the augmented
gradient matrix `gradMatrix (Fin.cons H₀ H) x` has rank at most `M` (strictly less than `M + 1`). -/
theorem rank_gradMatrix_cons_comp_le
    {H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} {g : (Fin M → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hH : ∀ j, DifferentiableAt ℝ (H j) x)
    (hg : DifferentiableAt ℝ g (fun j ↦ H j x)) :
    (gradMatrix (Fin.cons (fun y ↦ g (fun j ↦ H j y)) H) x).rank ≤ M := by
  let A₀ := gradMatrix (Fin.cons (fun y ↦ g (fun j ↦ H j y)) H) x
  let A := gradMatrix H x
  let c : Fin M → ℝ := fun j ↦ fderiv ℝ g (fun k ↦ H k x) (Pi.single j 1)
  have hrange : LinearMap.range A₀.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro v ⟨w, rfl⟩
    refine ⟨fun j ↦ w 0 * c j + w j.succ, ?_⟩
    ext i
    have hgrad_vec := gradient_comp_tuple hH hg
    have hgrad_i : gradient (fun y ↦ g (fun j ↦ H j y)) x i =
        ∑ j : Fin M, c j * gradient (H j) x i := by
      have h0 : (gradient (fun y ↦ g (fun j ↦ H j y)) x).ofLp i =
          (∑ j : Fin M, c j • gradient (H j) x).ofLp i :=
        congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i) hgrad_vec
      simpa [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, A₀, A,
      gradMatrix_apply, Fin.cons_zero, Fin.cons_succ]
    rw [hgrad_i, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    A₀.rank = Module.finrank ℝ (LinearMap.range A₀.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) := Submodule.finrank_mono hrange
    _ = A.rank := rfl
    _ ≤ M := by simpa using A.rank_le_width

/-- Normalized `L¹` probability weights `p_i = |θ_i| / ∑_j |θ_j|` (Footnote 3 of
`arXiv:2305.19525`). -/
@[expose] noncomputable def normProb (θ : Fin K → ℝ) (i : Fin K) : ℝ :=
  |θ i| / ∑ j : Fin K, |θ j|

/-- Shannon entropy complexity score `S(θ) = -∑ i, p_i log p_i` (Footnote 3 of
`arXiv:2305.19525`), using `0 * log 0 = 0`. -/
@[expose] noncomputable def shannonEntropy (θ : Fin K → ℝ) : ℝ :=
  -∑ i : Fin K, normProb θ i * Real.log (normProb θ i)

theorem normProb_nonneg (θ : Fin K → ℝ) (i : Fin K) : 0 ≤ normProb θ i :=
  div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem sum_normProb_eq_one {θ : Fin K → ℝ} (hθ : θ ≠ 0) :
    ∑ i : Fin K, normProb θ i = 1 := by
  have hsum_pos : 0 < ∑ j : Fin K, |θ j| := by
    refine Finset.sum_pos' (fun j _ ↦ abs_nonneg _) ?_
    obtain ⟨i, hi⟩ : ∃ i, θ i ≠ 0 := Function.ne_iff.mp hθ
    exact ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩
  simp only [normProb, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

theorem normProb_le_one {θ : Fin K → ℝ} (hθ : θ ≠ 0) (i : Fin K) :
    normProb θ i ≤ 1 := by
  rw [← sum_normProb_eq_one hθ]
  exact Finset.single_le_sum (fun j _ ↦ normProb_nonneg θ j) (Finset.mem_univ i)

/-- Non-negativity of the Shannon entropy complexity score `0 ≤ S(θ)` for `θ ≠ 0`. -/
theorem shannonEntropy_nonneg {θ : Fin K → ℝ} (hθ : θ ≠ 0) :
    0 ≤ shannonEntropy θ := by
  unfold shannonEntropy
  rw [neg_nonneg]
  exact Finset.sum_nonpos fun i _ ↦
    Real.mul_log_nonpos (normProb_nonneg θ i) (normProb_le_one hθ i)

/-- Shannon entropy complexity score vanishes `S(θ) = 0` if and only if `θ` is `1`-sparse
(has a unique non-zero coordinate). -/
theorem shannonEntropy_eq_zero_iff {θ : Fin K → ℝ} (hθ : θ ≠ 0) :
    shannonEntropy θ = 0 ↔ ∃ i₀ : Fin K, θ i₀ ≠ 0 ∧ ∀ i : Fin K, i ≠ i₀ → θ i = 0 := by
  unfold shannonEntropy
  rw [neg_eq_zero]
  have hterm_nonpos : ∀ i ∈ Finset.univ, normProb θ i * Real.log (normProb θ i) ≤ 0 :=
    fun i _ ↦ Real.mul_log_nonpos (normProb_nonneg θ i) (normProb_le_one hθ i)
  rw [Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos]
  have hsum_pos : 0 < ∑ j : Fin K, |θ j| := by
    refine Finset.sum_pos' (fun j _ ↦ abs_nonneg _) ?_
    obtain ⟨i, hi⟩ : ∃ i, θ i ≠ 0 := Function.ne_iff.mp hθ
    exact ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩
  constructor
  · intro hall
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, θ i₀ ≠ 0 := Function.ne_iff.mp hθ
    refine ⟨i₀, hi₀, fun i hne ↦ ?_⟩
    have hp₀ : normProb θ i₀ = 1 := by
      have hmul := hall i₀ (Finset.mem_univ i₀)
      rcases mul_eq_zero.mp hmul with hp | hlog
      · exfalso
        have : 0 < normProb θ i₀ := div_pos (abs_pos.mpr hi₀) hsum_pos
        linarith
      · have hp_pos : 0 < normProb θ i₀ := div_pos (abs_pos.mpr hi₀) hsum_pos
        have hp_le : normProb θ i₀ ≤ 1 := normProb_le_one hθ i₀
        rcases lt_or_eq_of_le hp_le with hlt | heq
        · exfalso
          exact (Real.log_neg hp_pos hlt).ne hlog
        · exact heq
    have hsum1 := sum_normProb_eq_one hθ
    have hrest : ∑ j ∈ Finset.univ.erase i₀, normProb θ j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ normProb θ j) (Finset.mem_univ i₀)
      linarith
    have hpi : normProb θ i = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ normProb_nonneg θ j)] at hrest
      exact hrest i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    unfold normProb at hpi
    rw [div_eq_zero_iff] at hpi
    rcases hpi with habs | hzero
    · exact abs_eq_zero.mp habs
    · linarith
  · rintro ⟨i₀, hi₀, hrest⟩ i _
    by_cases h : i = i₀
    · subst h
      have hsum_eq : ∑ j : Fin K, |θ j| = |θ i| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hzero : ∑ j ∈ Finset.univ.erase i, |θ j| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [hrest j (Finset.mem_erase.mp hj).1, abs_zero]
        linarith
      have hp1 : normProb θ i = 1 := by
        unfold normProb
        rw [hsum_eq, div_self (abs_pos.mpr hi₀).ne']
      simp [hp1]
    · have hp0 : normProb θ i = 0 := by
        unfold normProb
        rw [hrest i h, abs_zero, zero_div]
      simp [hp0]

/-- Upper bound `S(θ) ≤ log K` on the Shannon entropy complexity score for `θ ≠ 0`. -/
theorem shannonEntropy_le_log {θ : Fin K → ℝ} (hθ : θ ≠ 0) :
    shannonEntropy θ ≤ Real.log K := by
  have hK : 0 < K := by
    by_contra hK0
    push Not at hK0
    have hKeq : K = 0 := Nat.eq_zero_of_le_zero hK0
    subst hKeq
    exact hθ (Subsingleton.elim _ _)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbound : ∑ i : Fin K, normProb θ i * Real.log (1 / (K : ℝ)) ≤
      ∑ i : Fin K, (normProb θ i * Real.log (normProb θ i) + (1 / (K : ℝ) - normProb θ i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hp : normProb θ i = 0
    · simp [hp]
    · have hp_pos : 0 < normProb θ i := lt_of_le_of_ne (normProb_nonneg θ i) (Ne.symm hp)
      have hlog : Real.log (1 / (K : ℝ)) - Real.log (normProb θ i) ≤
          (1 / (K : ℝ)) / normProb θ i - 1 := by
        rw [← Real.log_div (one_div_pos.mpr hKpos).ne' hp_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hKpos) hp_pos)
      have hmul : normProb θ i * Real.log (1 / (K : ℝ)) -
          normProb θ i * Real.log (normProb θ i) ≤ 1 / (K : ℝ) - normProb θ i := by
        calc
          normProb θ i * Real.log (1 / (K : ℝ)) - normProb θ i * Real.log (normProb θ i)
            = normProb θ i * (Real.log (1 / (K : ℝ)) - Real.log (normProb θ i)) := by ring
          _ ≤ normProb θ i * ((1 / (K : ℝ)) / normProb θ i - 1) :=
              mul_le_mul_of_nonneg_left hlog hp_pos.le
          _ = 1 / (K : ℝ) - normProb θ i := by field_simp [hp_pos.ne']
      exact sub_le_iff_le_add'.mp hmul
  have hrhs_zero : ∑ i : Fin K, (1 / (K : ℝ) - normProb θ i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_normProb_eq_one hθ, mul_one_div_cancel hKpos.ne', sub_self]
  rw [Finset.sum_add_distrib, hrhs_zero, add_zero] at hbound
  have hlhs : ∑ i : Fin K, normProb θ i * Real.log (1 / (K : ℝ)) = -Real.log K := by
    rw [← Finset.sum_mul, sum_normProb_eq_one hθ, one_mul, one_div, Real.log_inv]
  unfold shannonEntropy
  linarith

end FunctionalIndependenceAndEntropy

end Papers.arxiv_2305_19525
