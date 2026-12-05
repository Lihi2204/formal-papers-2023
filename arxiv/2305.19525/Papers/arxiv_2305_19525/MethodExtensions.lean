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

public import Papers.arxiv_2305_19525.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Sparse Invariant Detector (SID): Method Extensions

Formalizes the remaining Section 2 (`Method`) theorems of Liu, Sturm, Bharadwaj, Silva, and
Tegmark, *Discovering New Interpretable Conservation Laws as Sparse Invariants*
(`arXiv:2305.19525`), using standard Lean axioms.

## Main declarations

- `higherOrderState`, `higherOrderVectorField`, `higherOrderFlatEquiv`,
  `higherOrderFlatVectorField`, `higherOrderReduction_isConservedAt`,
  `higherOrderODE_isConservedAt`, `higherOrderODE_conserved_along_trajectory`: `m`-th order ODE
  reduction via `iteratedDeriv` and isometric flattening to `Fin (m * n)`.
- `linearIndependent_cols_of_transpose_mul_self`, `rank_eq_of_transpose_mul_self`,
  `orthTransform_rank_eq`, `orthTransform_linearIndependent_cols`: rank and column independence.
- `rank_gradMatrix_eq_finrank_span_gradients`, `fderiv_eq_zero_of_eventuallyEq_comp_of_rank_eq`,
  `eventuallyEq_zero_of_eventuallyEq_comp_of_rank_eq`: functional independence criteria.
- `greedyIndepList`, `greedySortedIndepList`, `greedyBasisSelection_isConservedAt`: greedy
  complexity-sorted selection of `(gradMatrix H x).rank` independent conserved quantities.

## Source correspondence

- `poincare_application.tex`, Section 2 (`Method`), lines 268, 279, 321, 334, and 346.
-/

public section

namespace Papers.arxiv_2305_19525

open scoped InnerProductSpace Matrix

section HigherOrderODEReduction

variable {m n : ℕ} (g : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin n))

/-- Concatenated state `(y_0, ..., y_{m-1})` in `EuclideanSpace ℝ (Fin m × Fin n)`. -/
@[expose] def higherOrderState (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 fun p : Fin m × Fin n ↦ y p.1 p.2

/-- Definitional expansion of `higherOrderState`. -/
theorem higherOrderState_def (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    higherOrderState y = WithLp.toLp 2 fun p : Fin m × Fin n ↦ y p.1 p.2 := rfl

/-- Coordinate evaluation of `higherOrderState`. -/
@[simp] theorem higherOrderState_apply (y : Fin m → EuclideanSpace ℝ (Fin n))
    (k : Fin m) (i : Fin n) : higherOrderState y (k, i) = y k i := rfl

/-- First-order vector field `(y_1, ..., y_{m-1}, g(y_0, ..., y_{m-1}))`. -/
@[expose] def higherOrderVectorField (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p : Fin m × Fin n ↦
    if h : p.1.1 + 1 < m then x (⟨p.1.1 + 1, h⟩, p.2) else g x p.2

/-- Definitional expansion of `higherOrderVectorField`. -/
theorem higherOrderVectorField_def (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    higherOrderVectorField g x = WithLp.toLp 2 fun p : Fin m × Fin n ↦
      if h : p.1.1 + 1 < m then x (⟨p.1.1 + 1, h⟩, p.2) else g x p.2 := rfl

/-- Coordinate evaluation of `higherOrderVectorField`. -/
@[simp] theorem higherOrderVectorField_apply (x : EuclideanSpace ℝ (Fin m × Fin n))
    (k : Fin m) (i : Fin n) : higherOrderVectorField g x (k, i) =
      if h : k.1 + 1 < m then x (⟨k.1 + 1, h⟩, i) else g x i := rfl

/-- Isometric flattening between `Fin m × Fin n` and `Fin (m * n)` Euclidean spaces. -/
@[expose] noncomputable def higherOrderFlatEquiv (m n : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv

/-- Flattened first-order vector field on `EuclideanSpace ℝ (Fin (m * n))`. -/
@[expose] noncomputable def higherOrderFlatVectorField (z : EuclideanSpace ℝ (Fin (m * n))) :
    EuclideanSpace ℝ (Fin (m * n)) :=
  higherOrderFlatEquiv m n (higherOrderVectorField g ((higherOrderFlatEquiv m n).symm z))

private noncomputable def higherOrderStateCLM (m n : ℕ) :
    (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := higherOrderState
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp }

section HigherOrderTheorems

variable {g} {H : EuclideanSpace ℝ (Fin m × Fin n) → ℝ}

/-- Lifting `(y_0, ..., y_{m-1})` yields a trajectory of `higherOrderVectorField g`. -/
theorem hasDerivAt_higherOrderState {y : Fin m → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hy : ∀ k : Fin m, HasDerivAt (y k) (if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ t₀
       else g (higherOrderState (fun j ↦ y j t₀))) t₀) :
    HasDerivAt (fun t ↦ higherOrderState (fun k ↦ y k t))
      (higherOrderVectorField g (higherOrderState (fun k ↦ y k t₀))) t₀ := by
  refine ((higherOrderStateCLM m n).hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_pi.mpr hy)).congr_deriv ?_
  ext ⟨k, i⟩
  change (if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ t₀ else g (higherOrderState (fun j ↦ y j t₀)))
      i = higherOrderVectorField g (higherOrderState (fun j ↦ y j t₀)) (k, i)
  rw [higherOrderVectorField_apply]; split_ifs <;> simp

/-- Pointwise conservation equivalence for an `m`-th order ODE via `higherOrderVectorField g`. -/
theorem higherOrderReduction_isConservedAt {y : Fin m → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hH : DifferentiableAt ℝ H (higherOrderState (fun k ↦ y k t₀)))
    (hy : ∀ k : Fin m, HasDerivAt (y k) (if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ t₀
       else g (higherOrderState (fun j ↦ y j t₀))) t₀) :
    inner ℝ (gradient H (higherOrderState (fun k ↦ y k t₀)))
        (higherOrderVectorField g (higherOrderState (fun k ↦ y k t₀))) = 0 ↔
      HasDerivAt (fun t ↦ H (higherOrderState (fun k ↦ y k t))) 0 t₀ := by
  have hdt : HasDerivAt (fun t ↦ H (higherOrderState (fun k ↦ y k t)))
      (inner ℝ (gradient H (higherOrderState (fun k ↦ y k t₀)))
        (higherOrderVectorField g (higherOrderState (fun k ↦ y k t₀)))) t₀ := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hasGradientAt_iff_hasFDerivAt.mp hH.hasGradientAt).comp_hasDerivAt t₀
        (hasDerivAt_higherOrderState hy)
  exact ⟨fun hc ↦ by rwa [hc] at hdt, fun hz ↦ hdt.unique hz⟩

/-- Global constancy along any trajectory solving the reduced `m`-th order ODE. -/
theorem higherOrderReduction_conserved_along_trajectory
    {y : Fin m → ℝ → EuclideanSpace ℝ (Fin n)} (hH : ∀ z, DifferentiableAt ℝ H z)
    (hy : ∀ t (k : Fin m), HasDerivAt (y k) (if h : k.1 + 1 < m then y ⟨k.1 + 1, h⟩ t
       else g (higherOrderState (fun j ↦ y j t))) t)
    (hcons : ∀ z, inner ℝ (gradient H z) (higherOrderVectorField g z) = 0) (t₁ t₂ : ℝ) :
    H (higherOrderState (fun k ↦ y k t₁)) = H (higherOrderState (fun k ↦ y k t₂)) :=
  let hd t := (higherOrderReduction_isConservedAt (hH _) (hy t)).mp (hcons _)
  is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

/-- Equivalence between `IsConservedAt` on `Fin (m * n)` and the `Fin m × Fin n` criterion. -/
theorem higherOrderFlat_isConservedAt_iff {x : EuclideanSpace ℝ (Fin m × Fin n)}
    (hH : DifferentiableAt ℝ H x) :
    IsConservedAt (higherOrderFlatVectorField g)
        (fun z ↦ H ((higherOrderFlatEquiv m n).symm z)) (higherOrderFlatEquiv m n x) ↔
      inner ℝ (gradient H x) (higherOrderVectorField g x) = 0 := by
  let e := higherOrderFlatEquiv m n
  have hcomp : HasFDerivAt (fun z ↦ H (e.symm z))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m * n))) (e (gradient H x))) (e x) := by
    have hHx := hH.hasFDerivAt; rw [← e.symm_apply_apply x] at hHx
    refine (hHx.comp (e x) e.symm.hasFDerivAt).congr_fderiv ?_
    ext w; change (fderiv ℝ H (e.symm (e x))) (e.symm w) = ⟪e (gradient H x), w⟫_ℝ
    rw [e.symm_apply_apply, ← inner_gradient_left, ← e.inner_map_map, e.apply_symm_apply]
  have hgrad := (hasFDerivAt_iff_hasGradientAt.mp hcomp).gradient
  rw [isConservedAt_def, show gradient (fun z ↦ H (e.symm z)) (e x) = e (gradient H x) from by
    simpa [LinearIsometryEquiv.inner_map_map] using hgrad, higherOrderFlatVectorField]
  simp [e, LinearIsometryEquiv.inner_map_map]

/-- For `m ≥ 1`, `iteratedDeriv (m - 1) y` solves the top-order equation `y^{(m)} = g(...)`. -/
theorem higherOrderODE_last_hasDerivAt (hm : 1 ≤ m) {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : Differentiable ℝ (iteratedDeriv (m - 1) y))
    (hode : ∀ t, iteratedDeriv m y t =
      g (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t))) (t : ℝ) :
    HasDerivAt (iteratedDeriv (m - 1) y)
      (g (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t))) t := by
  have h1 := (hy.differentiableAt (x := t)).hasDerivAt
  rw [← iteratedDeriv_succ, Nat.sub_add_cancel hm] at h1; rwa [hode t] at h1

private lemma hasDerivAt_iteratedDeriv_system {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : ∀ k : Fin m, Differentiable ℝ (iteratedDeriv k.1 y))
    (hode : ∀ t, iteratedDeriv m y t =
      g (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t))) (t : ℝ) :
    ∀ k : Fin m, HasDerivAt (iteratedDeriv k.1 y)
      (if h : k.1 + 1 < m then iteratedDeriv (⟨k.1 + 1, h⟩ : Fin m).1 y t
       else g (higherOrderState (fun j : Fin m ↦ iteratedDeriv j.1 y t))) t := fun k ↦ by
  have h1 : HasDerivAt (iteratedDeriv k.1 y) (iteratedDeriv (k.1 + 1) y t) t := by
    simpa [iteratedDeriv_succ] using (hy k).differentiableAt.hasDerivAt
  split_ifs with hk <;> [exact h1; simpa [show k.1 + 1 = m by omega, hode t] using h1]

/-- Conservation criterion for `y^{(m)} = g(y, y', ..., y^{(m-1)})` via `iteratedDeriv`. -/
theorem higherOrderODE_isConservedAt {y : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hH : DifferentiableAt ℝ H (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t₀)))
    (hy : ∀ k : Fin m, Differentiable ℝ (iteratedDeriv k.1 y))
    (hode : ∀ t, iteratedDeriv m y t =
      g (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t))) :
    inner ℝ (gradient H (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t₀)))
        (higherOrderVectorField g
          (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t₀))) = 0 ↔
      HasDerivAt (fun t ↦ H (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t))) 0 t₀ :=
  higherOrderReduction_isConservedAt hH (hasDerivAt_iteratedDeriv_system hy hode t₀)

/-- Trajectory constancy for `y^{(m)} = g(y, y', ..., y^{(m-1)})` via `iteratedDeriv`. -/
theorem higherOrderODE_conserved_along_trajectory {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z, DifferentiableAt ℝ H z) (hy : ∀ k : Fin m, Differentiable ℝ (iteratedDeriv k.1 y))
    (hode : ∀ t, iteratedDeriv m y t =
      g (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t)))
    (hcons : ∀ z, inner ℝ (gradient H z) (higherOrderVectorField g z) = 0) (t₁ t₂ : ℝ) :
    H (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t₁)) =
      H (higherOrderState (fun k : Fin m ↦ iteratedDeriv k.1 y t₂)) :=
  higherOrderReduction_conserved_along_trajectory hH (hasDerivAt_iteratedDeriv_system hy hode)
    hcons t₁ t₂

end HigherOrderTheorems
end HigherOrderODEReduction

section OrthogonalLinearIndependence

variable {K M : ℕ}

/-- Any real matrix with `Aᵀ * A = 1` has linearly independent columns. -/
theorem linearIndependent_cols_of_transpose_mul_self {A : Matrix (Fin K) (Fin M) ℝ}
    (hA : Aᵀ * A = 1) : LinearIndependent ℝ (fun j : Fin M ↦ fun i : Fin K ↦ A i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : A *ᵥ c = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hc i
  exact fun j ↦ congr_fun (by simpa [Matrix.mulVec_mulVec, hA] using congrArg (Aᵀ *ᵥ ·) hmul) j

/-- Any real matrix with `Aᵀ * A = 1` has full column rank `M`. -/
theorem rank_eq_of_transpose_mul_self {A : Matrix (Fin K) (Fin M) ℝ} (hA : Aᵀ * A = 1) :
    A.rank = M := by
  have hinj : Function.Injective A.mulVecLin := fun v w hvw ↦ by
    simpa [Matrix.mulVec_mulVec, hA] using congrArg (Aᵀ *ᵥ ·) hvw
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

/-- A matrix `A : Matrix (Fin K) (Fin M) ℝ` has rank `M` iff its columns are independent. -/
theorem rank_eq_iff_linearIndependent_cols (A : Matrix (Fin K) (Fin M) ℝ) :
    A.rank = M ↔ LinearIndependent ℝ (fun j : Fin M ↦ fun i : Fin K ↦ A i j) := by
  rw [Matrix.rank, Matrix.range_mulVecLin A, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin]; exact eq_comm

/-- Right multiplication by `R ∈ O(M)` preserves matrix rank. -/
theorem orthTransform_rank_eq (Θ₁ : Matrix (Fin K) (Fin M) ℝ)
    (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ)).rank = Θ₁.rank := by
  rw [Matrix.rank, Matrix.rank, orthTransform_range_eq Θ₁ R]

/-- Right multiplication by `R ∈ O(M)` preserves column linear independence when `Θ₁ᵀ * Θ₁ = 1`. -/
theorem orthTransform_linearIndependent_cols (Θ₁ : Matrix (Fin K) (Fin M) ℝ)
    (horth : Θ₁ᵀ * Θ₁ = 1) (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    LinearIndependent ℝ
      (fun j : Fin M ↦ fun i : Fin K ↦ (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ)) i j) :=
  linearIndependent_cols_of_transpose_mul_self (orthTransform_transpose_mul_self Θ₁ horth R)

/-- Right multiplication by `R ∈ O(M)` preserves full column rank `M` when `Θ₁ᵀ * Θ₁ = 1`. -/
theorem orthTransform_rank_eq_of_transpose_mul_self (Θ₁ : Matrix (Fin K) (Fin M) ℝ)
    (horth : Θ₁ᵀ * Θ₁ = 1) (R : Matrix.orthogonalGroup (Fin M) ℝ) :
    (Θ₁ * (R : Matrix (Fin M) (Fin M) ℝ)).rank = M :=
  rank_eq_of_transpose_mul_self (orthTransform_transpose_mul_self Θ₁ horth R)

end OrthogonalLinearIndependence

section FunctionalIndependenceCriterion

variable {d M c : ℕ}

/-- The rank of `gradMatrix H x` equals `finrank` of the span of `{gradient (H j) x}`. -/
theorem rank_gradMatrix_eq_finrank_span_gradients
    (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (gradMatrix H x).rank =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin M ↦ gradient (H j) x)) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
  have himg : (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ)) ''
      Set.range (fun j : Fin M ↦ gradient (H j) x) = Set.range (gradMatrix H x).col := by
    ext v; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [Matrix.rank, ← LinearEquiv.finrank_map_eq e
    (Submodule.span ℝ (Set.range fun j : Fin M ↦ gradient (H j) x)),
    Submodule.map_span, himg, Matrix.range_mulVecLin]

/-- `gradMatrix H x` has full column rank `M` iff `{gradient (H j) x}` are independent. -/
theorem rank_gradMatrix_eq_iff_linearIndependent
    (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (gradMatrix H x).rank = M ↔ LinearIndependent ℝ (fun j : Fin M ↦ gradient (H j) x) := by
  rw [rank_gradMatrix_eq_finrank_span_gradients, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin]; exact eq_comm

private lemma range_pi_fderiv_eq_top {H : Fin c → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hrank : (gradMatrix H x).rank = c) :
    LinearMap.range ((ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin c → ℝ)) = ⊤ := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
  have hcomp : ((ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin c → ℝ)) =
      (gradMatrix H x)ᵀ.mulVecLin.comp e.toLinearMap := by
    ext v j; dsimp; rw [← inner_gradient_left, PiLp.inner_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gradMatrix_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e, mul_comm]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, ← Matrix.rank,
    Matrix.rank_transpose, hrank, Module.finrank_pi, Fintype.card_fin]

/-- Differential functional independence criterion: `(gradMatrix H x).rank = c` and `g ∘ H = 0`
near `x` imply `fderiv ℝ g (fun j ↦ H j x) = 0`. -/
theorem fderiv_eq_zero_of_eventuallyEq_comp_of_rank_eq
    {H : Fin c → EuclideanSpace ℝ (Fin d) → ℝ} {g : (Fin c → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hH : ∀ j, DifferentiableAt ℝ (H j) x)
    (hrank : (gradMatrix H x).rank = c) (hg : DifferentiableAt ℝ g (fun j ↦ H j x))
    (heq : ∀ᶠ y in nhds x, g (fun j ↦ H j y) = 0) : fderiv ℝ g (fun j ↦ H j x) = 0 := by
  have hLcomp : (fderiv ℝ g (fun j ↦ H j x)).comp
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) = 0 :=
    (hg.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun j ↦ (hH j).hasFDerivAt)).unique
      ((hasFDerivAt_const (0 : ℝ) x :
        HasFDerivAt _ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x).congr_of_eventuallyEq heq)
  ext w; obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.mp (range_pi_fderiv_eq_top hrank) w
  exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ T v) hLcomp

/-- Local functional independence criterion under `C¹` regularity. -/
theorem eventuallyEq_zero_of_eventuallyEq_comp_of_rank_eq
    {H : Fin c → EuclideanSpace ℝ (Fin d) → ℝ} {g : (Fin c → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hH : ∀ j, ContDiffAt ℝ 1 (H j) x)
    (hrank : (gradMatrix H x).rank = c) (heq : ∀ᶠ y in nhds x, g (fun j ↦ H j y) = 0) :
    ∀ᶠ z in nhds (fun j ↦ H j x), g z = 0 := by
  have hΦ : HasStrictFDerivAt (fun y j ↦ H j y)
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (H j) x) x :=
    hasStrictFDerivAt_pi.mpr fun j ↦ (hH j).hasStrictFDerivAt_fderiv (by simp)
  rw [← hΦ.map_nhds_eq_of_surj (range_pi_fderiv_eq_top hrank), Filter.eventually_map]; exact heq

end FunctionalIndependenceCriterion

section GreedyIndependenceSelection

variable {d M : ℕ}

/-- Recursive greedy pass appending `j` when `gradient (H j) x` is outside the span of `acc`. -/
@[expose] noncomputable def greedyIndepAux (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : List (Fin M) → List (Fin M) → List (Fin M)
  | [], acc => acc
  | j :: rest, acc =>
      let S := Submodule.span ℝ ((fun k ↦ gradient (H k) x) '' (acc.toFinset : Set (Fin M)))
      @ite (List (Fin M)) (gradient (H j) x ∈ S) (Classical.propDecidable _)
        (greedyIndepAux H x rest acc) (greedyIndepAux H x rest (acc ++ [j]))

/-- Greedy selection of indices with linearly independent gradients from `order`. -/
@[expose] noncomputable def greedyIndepList (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (order : List (Fin M)) : List (Fin M) :=
  greedyIndepAux H x order []

/-- Definitional expansion of `greedyIndepList`. -/
theorem greedyIndepList_def (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (order : List (Fin M)) :
    greedyIndepList H x order = greedyIndepAux H x order [] := rfl

/-- Complexity-sorted greedy selection over `Fin M` in non-decreasing order of `score`. -/
@[expose] noncomputable def greedySortedIndepList (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (score : Fin M → ℝ) : List (Fin M) :=
  greedyIndepList H x (@List.insertionSort (Fin M) (fun a b ↦ score a ≤ score b)
    (fun _ _ ↦ Classical.propDecidable _) (List.finRange M))

private lemma greedyIndepAux_sublist (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (rest acc : List (Fin M)) :
    List.Sublist (greedyIndepAux H x rest acc) (acc ++ rest) := by
  induction rest generalizing acc with
  | nil => simp [greedyIndepAux]
  | cons j rest ih =>
    dsimp only [greedyIndepAux]; split_ifs
    · exact (ih acc).trans (List.Sublist.append_left (List.sublist_cons_self j rest) acc)
    · simpa [List.append_assoc] using ih (acc ++ [j])

private lemma range_getElem_eq_image_toFinset {E : Type*} (v : Fin M → E) (l : List (Fin M)) :
    Set.range (fun i : Fin l.length ↦ v l[i]) = v '' (l.toFinset : Set (Fin M)) := by
  ext y; simp only [Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨⟨i, _⟩, h⟩ ↦ ⟨l[i], by simp, h⟩, fun ⟨_, ha, h⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
    exact ⟨⟨i, hi⟩, h⟩⟩

private lemma linearIndependent_append_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin M → E) (l : List (Fin M)) (j : Fin M)
    (hl : LinearIndependent ℝ (fun i : Fin l.length ↦ v l[i]))
    (hj : v j ∉ Submodule.span ℝ (v '' (l.toFinset : Set (Fin M)))) :
    LinearIndependent ℝ (fun i : Fin (l ++ [j]).length ↦ v (l ++ [j])[i]) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let c' : Fin (l.length + 1) → ℝ := fun i ↦ c ⟨i.1, by simp [i.2]⟩
  have hsum : ∑ i : Fin (l ++ [j]).length, c i • v (l ++ [j])[i] =
      (∑ i : Fin l.length, c' i.castSucc • v l[i]) + c' (Fin.last l.length) • v j := by
    rw [Fintype.sum_equiv (finCongr (by simp)) _ (fun i ↦ c' i • v (l ++ [j])[i.1])
      (fun i ↦ by simp [c']), Fin.sum_univ_castSucc]
    congr 1; · exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getElem_append_left i.2]
    · simp [List.getElem_append_right (le_refl l.length)]
  rw [hsum] at hc
  have hlast : c' (Fin.last l.length) = 0 := by
    by_contra hne
    have hvj : v j = (-(c' (Fin.last l.length))⁻¹) •
        ∑ i : Fin l.length, c' i.castSucc • v l[i] := by
      rw [← one_smul ℝ (v j), ← inv_mul_cancel₀ hne, mul_smul,
        eq_neg_of_add_eq_zero_right hc, smul_neg, neg_smul]
    apply hj; rw [hvj, ← range_getElem_eq_image_toFinset]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hrest := Fintype.linearIndependent_iff.mp hl (fun i ↦ c' i.castSucc)
    (by simpa [hlast] using hc)
  intro i; by_cases hi : i.1 < l.length
  · simpa [c'] using hrest ⟨i.1, hi⟩
  · have hil : i.1 = l.length := by have := i.2; simp at this; omega
    have hieq : i = ⟨l.length, by simp⟩ := Fin.ext hil
    simpa [c', hieq] using hlast

private lemma linearIndependent_congr_list {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin M → E) {l₁ l₂ : List (Fin M)} (h : l₁ = l₂)
    (hl : LinearIndependent ℝ (fun i : Fin l₁.length ↦ v l₁[i])) :
    LinearIndependent ℝ (fun i : Fin l₂.length ↦ v l₂[i]) := by subst h; exact hl

private lemma greedyIndepAux_linearIndependent (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (rest acc : List (Fin M))
    (hacc : LinearIndependent ℝ (fun i : Fin acc.length ↦ gradient (H acc[i]) x)) :
    LinearIndependent ℝ (fun i : Fin (greedyIndepAux H x rest acc).length ↦
      gradient (H (greedyIndepAux H x rest acc)[i]) x) := by
  classical
  induction rest generalizing acc with
  | nil =>
    exact linearIndependent_congr_list (fun k ↦ gradient (H k) x)
      (by simp [greedyIndepAux]) hacc
  | cons j rest ih =>
    by_cases hmem : gradient (H j) x ∈ Submodule.span ℝ
        ((fun k ↦ gradient (H k) x) '' (acc.toFinset : Set (Fin M)))
    · exact linearIndependent_congr_list (fun k ↦ gradient (H k) x)
        (ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn).symm (ih acc hacc)
    · exact linearIndependent_congr_list (fun k ↦ gradient (H k) x)
        (ite_eq_right_iff.mpr fun hp ↦ absurd hp hmem).symm
        (ih (acc ++ [j]) (linearIndependent_append_singleton
          (fun k ↦ gradient (H k) x) acc j hacc hmem))

private lemma greedyIndepAux_span_eq (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (rest acc : List (Fin M)) :
    Submodule.span ℝ ((fun k ↦ gradient (H k) x) ''
        ((greedyIndepAux H x rest acc).toFinset : Set (Fin M))) =
      Submodule.span ℝ ((fun k ↦ gradient (H k) x) '' ((acc ++ rest).toFinset : Set (Fin M))) := by
  induction rest generalizing acc with
  | nil => simp [greedyIndepAux]
  | cons j rest ih =>
    dsimp only [greedyIndepAux]; split_ifs with hmem
    · rw [ih acc]; apply le_antisymm
      · refine Submodule.span_mono (Set.image_mono fun k hk ↦ ?_)
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_cons] at hk ⊢; tauto
      · refine Submodule.span_le.mpr ?_; rintro y ⟨k, hk, rfl⟩
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_cons] at hk
        rcases hk with hk | rfl | hk
        · exact Submodule.subset_span ⟨k, by simp [hk], rfl⟩
        · refine Submodule.span_mono (Set.image_mono fun m hm ↦ ?_) hmem
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append] at hm ⊢; exact Or.inl hm
        · exact Submodule.subset_span ⟨k, by simp [hk], rfl⟩
    · simpa [List.append_assoc] using ih (acc ++ [j])

section ExplicitOrderTheorems

variable (H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- `greedyIndepList` outputs a sublist of `order`. -/
theorem greedyIndepList_sublist (order : List (Fin M)) :
    List.Sublist (greedyIndepList H x order) order := greedyIndepAux_sublist H x order []

/-- Membership in `greedyIndepList` implies membership in `order`. -/
theorem greedyIndepList_mem (order : List (Fin M)) {j : Fin M}
    (hj : j ∈ greedyIndepList H x order) : j ∈ order :=
  (greedyIndepList_sublist H x order).mem hj

/-- `greedyIndepList` preserves `List.Pairwise R`. -/
theorem greedyIndepList_pairwise (order : List (Fin M)) {R : Fin M → Fin M → Prop}
    (hR : order.Pairwise R) : (greedyIndepList H x order).Pairwise R :=
  hR.sublist (greedyIndepList_sublist H x order)

/-- `greedyIndepList` preserves `List.Nodup`. -/
theorem greedyIndepList_nodup (order : List (Fin M)) (hnd : order.Nodup) :
    (greedyIndepList H x order).Nodup := hnd.sublist (greedyIndepList_sublist H x order)

/-- Gradients selected by `greedyIndepList` are linearly independent at `x`. -/
theorem greedyIndepList_linearIndependent (order : List (Fin M)) :
    LinearIndependent ℝ (fun i : Fin (greedyIndepList H x order).length ↦
      gradient (H (greedyIndepList H x order)[i]) x) :=
  greedyIndepAux_linearIndependent H x order []
    (by rw [Fintype.linearIndependent_iff]; intro c _ ⟨i, hi⟩; simp at hi)

/-- When `order` covers `Fin M`, selected gradients span the column space of `gradMatrix H x`. -/
theorem greedyIndepList_span_eq (order : List (Fin M)) (hcov : ∀ j : Fin M, j ∈ order) :
    Submodule.span ℝ (Set.range fun i : Fin (greedyIndepList H x order).length ↦
        gradient (H (greedyIndepList H x order)[i]) x) =
      Submodule.span ℝ (Set.range fun j : Fin M ↦ gradient (H j) x) := by
  rw [range_getElem_eq_image_toFinset (fun k ↦ gradient (H k) x),
    greedyIndepList_def, greedyIndepAux_span_eq, List.nil_append]; congr 1; ext y; simp [hcov]

/-- The number of functions selected by `greedyIndepList` equals `(gradMatrix H x).rank`. -/
theorem greedyIndepList_length_eq_rank (order : List (Fin M)) (hcov : ∀ j : Fin M, j ∈ order) :
    (greedyIndepList H x order).length = (gradMatrix H x).rank := by
  rw [← Fintype.card_fin (greedyIndepList H x order).length,
    ← finrank_span_eq_card (greedyIndepList_linearIndependent H x order),
    greedyIndepList_span_eq H x order hcov, ← rank_gradMatrix_eq_finrank_span_gradients]

/-- The gradient matrix of selected functions has rank `(gradMatrix H x).rank`. -/
theorem greedyIndepList_rank_gradMatrix_eq (order : List (Fin M)) (hcov : ∀ j : Fin M, j ∈ order) :
    (gradMatrix (fun i : Fin (greedyIndepList H x order).length ↦
      H (greedyIndepList H x order)[i]) x).rank = (gradMatrix H x).rank := by
  rw [(rank_gradMatrix_eq_iff_linearIndependent _ x).mpr
    (greedyIndepList_linearIndependent H x order), greedyIndepList_length_eq_rank H x order hcov]

private lemma mem_sortedFinRange (score : Fin M → ℝ) (j : Fin M) :
    j ∈ @List.insertionSort (Fin M) (fun a b ↦ score a ≤ score b)
      (fun _ _ ↦ Classical.propDecidable _) (List.finRange M) := by
  rw [List.mem_insertionSort]; exact List.mem_finRange j

/-- `greedySortedIndepList` preserves non-decreasing `score` ordering. -/
theorem greedySortedIndepList_pairwise (score : Fin M → ℝ) :
    (greedySortedIndepList H x score).Pairwise (fun a b ↦ score a ≤ score b) :=
  greedyIndepList_pairwise H x _ (@List.pairwise_insertionSort (Fin M)
    (fun a b ↦ score a ≤ score b) _ ⟨fun a b ↦ le_total (score a) (score b)⟩
    ⟨fun _ _ _ ↦ le_trans⟩ (List.finRange M))

/-- `greedySortedIndepList` contains no duplicate indices. -/
theorem greedySortedIndepList_nodup (score : Fin M → ℝ) : (greedySortedIndepList H x score).Nodup :=
  greedyIndepList_nodup H x _ ((@List.perm_insertionSort (Fin M) (fun a b ↦ score a ≤ score b)
    (fun _ _ ↦ Classical.propDecidable _) (List.finRange M)).nodup_iff.mpr
      (List.nodup_finRange M))

/-- Gradients selected by `greedySortedIndepList` are linearly independent at `x`. -/
theorem greedySortedIndepList_linearIndependent (score : Fin M → ℝ) :
    LinearIndependent ℝ (fun i : Fin (greedySortedIndepList H x score).length ↦
      gradient (H (greedySortedIndepList H x score)[i]) x) :=
  greedyIndepList_linearIndependent H x _

/-- Gradients selected by `greedySortedIndepList` span the column space of `gradMatrix H x`. -/
theorem greedySortedIndepList_span_eq (score : Fin M → ℝ) :
    Submodule.span ℝ (Set.range fun i : Fin (greedySortedIndepList H x score).length ↦
        gradient (H (greedySortedIndepList H x score)[i]) x) =
      Submodule.span ℝ (Set.range fun j : Fin M ↦ gradient (H j) x) :=
  greedyIndepList_span_eq H x _ (mem_sortedFinRange score)

/-- The length of `greedySortedIndepList` equals `(gradMatrix H x).rank`. -/
theorem greedySortedIndepList_length_eq_rank (score : Fin M → ℝ) :
    (greedySortedIndepList H x score).length = (gradMatrix H x).rank :=
  greedyIndepList_length_eq_rank H x _ (mem_sortedFinRange score)

/-- The gradient matrix of `greedySortedIndepList` has rank equal to `(gradMatrix H x).rank`. -/
theorem greedySortedIndepList_rank_gradMatrix_eq (score : Fin M → ℝ) :
    (gradMatrix (fun i : Fin (greedySortedIndepList H x score).length ↦
      H (greedySortedIndepList H x score)[i]) x).rank = (gradMatrix H x).rank :=
  greedyIndepList_rank_gradMatrix_eq H x _ (mem_sortedFinRange score)

end ExplicitOrderTheorems

/-- Pointwise conservation is preserved by `greedyIndepList`. -/
theorem greedyIndepList_isConservedAt {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (order : List (Fin M)) (hcons : ∀ j : Fin M, IsConservedAt f (H j) x)
    (i : Fin (greedyIndepList H x order).length) :
    IsConservedAt f (H (greedyIndepList H x order)[i]) x := hcons _

/-- Global conservation is preserved by `greedyIndepList`. -/
theorem greedyIndepList_isConservedAlong {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (order : List (Fin M))
    (hcons : ∀ j : Fin M, IsConservedAlong f (H j))
    (i : Fin (greedyIndepList H x order).length) :
    IsConservedAlong f (H (greedyIndepList H x order)[i]) := hcons _

/-- Selecting `Θ^{(3)}` from `Θ^{(2)}` via `greedySortedIndepList` weighted by `shannonEntropy`
preserves sample conservation whenever `gradProjMatrix f b xs * Θ = 0`. -/
theorem greedyBasisSelection_isConservedAt {K P : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {xs : Fin P → EuclideanSpace ℝ (Fin d)}
    (Θ : Matrix (Fin K) (Fin M) ℝ) (hb : ∀ p i, DifferentiableAt ℝ (b i) (xs p))
    (hG : gradProjMatrix f b xs * Θ = 0) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (greedySortedIndepList (fun j ↦ linComb b (fun k ↦ Θ k j)) x
      (fun j ↦ shannonEntropy (fun k ↦ Θ k j))).length) (p : Fin P) :
    IsConservedAt f (linComb b (fun k ↦ Θ k
      (greedySortedIndepList (fun j ↦ linComb b (fun k ↦ Θ k j)) x
        (fun j ↦ shannonEntropy (fun k ↦ Θ k j)))[i])) (xs p) :=
  (gradProjMatrix_mulVec_eq_zero_iff hb _).mp (funext fun q ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hG q) _) p

end GreedyIndependenceSelection

end Papers.arxiv_2305_19525
