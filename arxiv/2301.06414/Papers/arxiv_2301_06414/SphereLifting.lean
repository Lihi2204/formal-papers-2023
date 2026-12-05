module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2301_06414.SphereGeometry
public import TauCeti.Geometry.Manifold.RegularValue.Polynomial
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Manifold

/-!
# Tangent-Hyperplane Lifting of Spheres into $\mathbb{R}^{2n-1}$ (Section 2)

Formalizes the lifting construction from Section 2 of Conrad Crowley and Marco Vitturi,
*A conditional bound on sphere tangencies in all dimensions* (`arXiv:2301.06414`), lifting spheres
$\sigma \subset \mathbb{R}^n$ (`1 ≤ n`) to smooth $(n-1)$-dimensional complete-intersection
submanifolds $\beta[\sigma] \subset \mathbb{R}^{2n-1}$ cut out by the sphere equation together with
the $n-1$ tangent-slope equations.

## Main declarations

* **Coordinate projections and splitting (`ℝ^{2n-1} ≃ ℝ^n × ℝ^{n-1}`)**:
  `Papers.arxiv_2301_06414.xIdx`, `Papers.arxiv_2301_06414.yIdx`,
  `Papers.arxiv_2301_06414.splitX`, `Papers.arxiv_2301_06414.splitY`,
  `Papers.arxiv_2301_06414.joinXY`.
* **Lifted polynomials and varieties**:
  `Papers.arxiv_2301_06414.liftSpherePoly`, `Papers.arxiv_2301_06414.liftTangentPoly`,
  `Papers.arxiv_2301_06414.liftPolyFamily`, `Papers.arxiv_2301_06414.beta`,
  `Papers.arxiv_2301_06414.betaLift`, `Papers.arxiv_2301_06414.betaLift_eq_beta`,
  `Papers.arxiv_2301_06414.mem_betaLift_iff`,
  `Papers.arxiv_2301_06414.tangent_hyperplane_iff_inner_eq_zero`.
* **Smoothness, manifold structure, and dimension**:
  `Papers.arxiv_2301_06414.surjective_jacobiMatrixAt_liftPolyFamily`,
  `Papers.arxiv_2301_06414.betaChartedSpace`, `Papers.arxiv_2301_06414.isManifold_beta`,
  `Papers.arxiv_2301_06414.beta_nonempty`, `Papers.arxiv_2301_06414.semialgebraicDim_beta`.

## Source correspondence

Formalizes the definition, smooth manifold structure, and dimension of $\beta[\sigma]$ from
Section 2 (`lines 114-140`) of `sphere_tangencies.tex`:
- Coordinate splitting and lifted polynomials: `xIdx`, `yIdx`, `splitX`, `splitY`, `joinXY`,
  `liftSpherePoly`, `liftTangentPoly`, `liftPolyFamily`, `beta`, `betaLift`, `mem_betaLift_iff`,
  `tangent_hyperplane_iff_inner_eq_zero`.
- Regular-value manifold structure and semialgebraic dimension:
  `surjective_jacobiMatrixAt_liftPolyFamily`, `betaChartedSpace`, `isManifold_beta`,
  `beta_nonempty`, `semialgebraicDim_beta`.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### Coordinates on `ℝ^{2n-1}` -/

section Coordinates

variable {n : ℕ}

/-- Embedding of the sphere spatial coordinates `Fin n` into `Fin (2 * n - 1)`. -/
def xIdx (hn : 1 ≤ n) (i : Fin n) : Fin (2 * n - 1) := ⟨i.1, by omega⟩

/-- Embedding of the tangent-slope coordinates `Fin (n - 1)` into `Fin (2 * n - 1)`. -/
def yIdx (hn : 1 ≤ n) (j : Fin (n - 1)) : Fin (2 * n - 1) := ⟨n + j.1, by omega⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.xIdx`. -/
theorem xIdx_def (hn : 1 ≤ n) (i : Fin n) : xIdx hn i = ⟨i.1, by omega⟩ := by unfold xIdx; rfl

/-- Definitional formula for `Papers.arxiv_2301_06414.yIdx`. -/
theorem yIdx_def (hn : 1 ≤ n) (j : Fin (n - 1)) : yIdx hn j = ⟨n + j.1, by omega⟩ := by
  unfold yIdx; rfl

@[simp, grind =]
theorem xIdx_val (hn : 1 ≤ n) (i : Fin n) : (xIdx hn i : ℕ) = i.1 := by unfold xIdx; rfl

@[simp, grind =]
theorem yIdx_val (hn : 1 ≤ n) (j : Fin (n - 1)) : (yIdx hn j : ℕ) = n + j.1 := by unfold yIdx; rfl

theorem xIdx_injective (hn : 1 ≤ n) : Function.Injective (xIdx hn) := fun _ _ h ↦
  Fin.ext (by simpa [xIdx_val] using congrArg Fin.val h)

theorem yIdx_injective (hn : 1 ≤ n) : Function.Injective (yIdx hn) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; simp only [yIdx_val] at this; omega)

@[simp]
theorem xIdx_inj (hn : 1 ≤ n) {i₁ i₂ : Fin n} : xIdx hn i₁ = xIdx hn i₂ ↔ i₁ = i₂ :=
  (xIdx_injective hn).eq_iff

@[simp]
theorem yIdx_inj (hn : 1 ≤ n) {j₁ j₂ : Fin (n - 1)} : yIdx hn j₁ = yIdx hn j₂ ↔ j₁ = j₂ :=
  (yIdx_injective hn).eq_iff

@[simp]
theorem xIdx_ne_yIdx (hn : 1 ≤ n) (i : Fin n) (j : Fin (n - 1)) : xIdx hn i ≠ yIdx hn j := by
  intro h; have hv := congrArg Fin.val h; simp only [xIdx_val, yIdx_val] at hv; omega

@[simp]
theorem yIdx_ne_xIdx (hn : 1 ≤ n) (j : Fin (n - 1)) (i : Fin n) : yIdx hn j ≠ xIdx hn i :=
  (xIdx_ne_yIdx hn i j).symm

/-- Projection onto the first `n` coordinates `(X₁, ..., Xₙ)` of `Fin (2 * n - 1) → ℝ`. -/
def splitX (hn : 1 ≤ n) (z : Fin (2 * n - 1) → ℝ) : Fin n → ℝ := fun i ↦ z (xIdx hn i)

/-- Projection onto the last `n - 1` coordinates `(Y₁, ..., Y_{n-1})` of `Fin (2 * n - 1) → ℝ`. -/
def splitY (hn : 1 ≤ n) (z : Fin (2 * n - 1) → ℝ) : Fin (n - 1) → ℝ := fun j ↦ z (yIdx hn j)

/-- Assembly of `(x, y) ∈ ℝⁿ × ℝ^{n-1}` into a point of `Fin (2 * n - 1) → ℝ`. -/
def joinXY (hn : 1 ≤ n) (x : Fin n → ℝ) (y : Fin (n - 1) → ℝ) : Fin (2 * n - 1) → ℝ :=
  fun k ↦ if h : k.1 < n then x ⟨k.1, h⟩ else y ⟨k.1 - n, by omega⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.splitX`. -/
theorem splitX_def (hn : 1 ≤ n) (z : Fin (2 * n - 1) → ℝ) :
    splitX hn z = fun i ↦ z (xIdx hn i) := by unfold splitX; rfl

/-- Definitional formula for `Papers.arxiv_2301_06414.splitY`. -/
theorem splitY_def (hn : 1 ≤ n) (z : Fin (2 * n - 1) → ℝ) :
    splitY hn z = fun j ↦ z (yIdx hn j) := by unfold splitY; rfl

/-- Definitional formula for `Papers.arxiv_2301_06414.joinXY`. -/
theorem joinXY_def (hn : 1 ≤ n) (x : Fin n → ℝ) (y : Fin (n - 1) → ℝ) :
    joinXY hn x y = fun k ↦ if h : k.1 < n then x ⟨k.1, h⟩ else y ⟨k.1 - n, by omega⟩ := by
  unfold joinXY; rfl

@[simp, grind =]
theorem splitX_apply (hn : 1 ≤ n) (z : Fin (2 * n - 1) → ℝ) (i : Fin n) :
    splitX hn z i = z (xIdx hn i) := by unfold splitX; rfl

@[simp, grind =]
theorem splitY_apply (hn : 1 ≤ n) (z : Fin (2 * n - 1) → ℝ) (j : Fin (n - 1)) :
    splitY hn z j = z (yIdx hn j) := by unfold splitY; rfl

@[simp, grind =]
theorem joinXY_xIdx (hn : 1 ≤ n) (x : Fin n → ℝ) (y : Fin (n - 1) → ℝ) (i : Fin n) :
    joinXY hn x y (xIdx hn i) = x i := by
  simp [joinXY_def, i.isLt]

@[simp, grind =]
theorem joinXY_yIdx (hn : 1 ≤ n) (x : Fin n → ℝ) (y : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    joinXY hn x y (yIdx hn j) = y j := by
  have hlt : ¬ n + j.1 < n := by omega
  simp [joinXY_def, hlt]

@[simp, grind =]
theorem splitX_joinXY (hn : 1 ≤ n) (x : Fin n → ℝ) (y : Fin (n - 1) → ℝ) :
    splitX hn (joinXY hn x y) = x := by
  ext i; simp

@[simp, grind =]
theorem splitY_joinXY (hn : 1 ≤ n) (x : Fin n → ℝ) (y : Fin (n - 1) → ℝ) :
    splitY hn (joinXY hn x y) = y := by
  ext j; simp

@[simp, grind =]
theorem joinXY_splitX_splitY (hn : 1 ≤ n) (z : Fin (2 * n - 1) → ℝ) :
    joinXY hn (splitX hn z) (splitY hn z) = z := by
  ext k; rw [joinXY_def]; dsimp only; split_ifs with h
  · exact congrArg z (Fin.ext rfl)
  · exact congrArg z (Fin.ext (by simp; omega))

@[simp]
theorem joinXY_inj (hn : 1 ≤ n) {x₁ x₂ : Fin n → ℝ} {y₁ y₂ : Fin (n - 1) → ℝ} :
    joinXY hn x₁ y₁ = joinXY hn x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; rfl⟩
  · simpa using congrArg (splitX hn) h
  · simpa using congrArg (splitY hn) h

theorem ext_splitXY (hn : 1 ≤ n) {z₁ z₂ : Fin (2 * n - 1) → ℝ}
    (hx : splitX hn z₁ = splitX hn z₂) (hy : splitY hn z₁ = splitY hn z₂) : z₁ = z₂ := by
  rw [← joinXY_splitX_splitY hn z₁, ← joinXY_splitX_splitY hn z₂, hx, hy]

@[simp]
theorem joinXY_zero (hn : 1 ≤ n) : joinXY hn 0 0 = 0 := by
  ext k; simp [joinXY_def]

@[simp]
theorem joinXY_add (hn : 1 ≤ n) (x₁ x₂ : Fin n → ℝ) (y₁ y₂ : Fin (n - 1) → ℝ) :
    joinXY hn (x₁ + x₂) (y₁ + y₂) = joinXY hn x₁ y₁ + joinXY hn x₂ y₂ := by
  ext k; simp only [joinXY_def, Pi.add_apply]; split_ifs <;> rfl

@[simp]
theorem joinXY_sub (hn : 1 ≤ n) (x₁ x₂ : Fin n → ℝ) (y₁ y₂ : Fin (n - 1) → ℝ) :
    joinXY hn (x₁ - x₂) (y₁ - y₂) = joinXY hn x₁ y₁ - joinXY hn x₂ y₂ := by
  ext k; simp only [joinXY_def, Pi.sub_apply]; split_ifs <;> rfl

@[simp]
theorem joinXY_smul (hn : 1 ≤ n) (c : ℝ) (x : Fin n → ℝ) (y : Fin (n - 1) → ℝ) :
    joinXY hn (c • x) (c • y) = c • joinXY hn x y := by
  ext k; simp only [joinXY_def, Pi.smul_apply]; split_ifs <;> rfl

private def finLastSplitEquiv (hn : 1 ≤ n) : Fin (n - 1) ⊕ Unit ≃ Fin n where
  toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun _ ↦ ⟨n - 1, by omega⟩)
  invFun i := if h : i.1 < n - 1 then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
  left_inv s := by
    rcases s with j | ⟨⟩ <;> dsimp
    · simp [j.isLt]
    · simp
  right_inv i := by
    dsimp; split_ifs with h
    · ext; simp
    · ext; simp; omega

private lemma sum_fin_split_last {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n) (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ j : Fin (n - 1), f ⟨j.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  have hunit : (∑ a : Unit, f (finLastSplitEquiv hn (Sum.inr a))) = f ⟨n - 1, by omega⟩ :=
    Fintype.sum_unique _
  rw [← Equiv.sum_comp (finLastSplitEquiv hn) f, Fintype.sum_sum_type, hunit]
  rfl

end Coordinates

/-! ### Lifting polynomials and lifted varieties -/

section LiftedVarieties

variable {n : ℕ}

/-- The lifted sphere polynomial $S_{x^\sigma, r_\sigma}(X)$ regarded in `ℝ[X₁, ..., Xₙ, Y₁, ...,
Y_{n-1}]`. -/
noncomputable def liftSpherePoly (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) : MvPolynomial (Fin (2 * n - 1)) ℝ :=
  rename (xIdx hn) (spherePoly σ)

/-- Definitional formula for `Papers.arxiv_2301_06414.liftSpherePoly`. -/
theorem liftSpherePoly_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    liftSpherePoly hn σ = rename (xIdx hn) (spherePoly σ) := by
  unfold liftSpherePoly; rfl

@[simp, grind =]
theorem eval_liftSpherePoly_eq (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (z : Fin (2 * n - 1) → ℝ) :
    eval z (liftSpherePoly hn σ) =
      σ.radius ^ 2 - dist (WithLp.toLp 2 (splitX hn z)) σ.center ^ 2 := by
  rw [liftSpherePoly_def, eval_rename]
  exact eval_spherePoly_eq σ (WithLp.toLp 2 (splitX hn z))

@[simp, grind =]
theorem totalDegree_liftSpherePoly (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    (liftSpherePoly hn σ).totalDegree = 2 := by
  rw [liftSpherePoly_def]
  refine le_antisymm ((totalDegree_rename_le (xIdx hn) (spherePoly σ)).trans
    (totalDegree_spherePoly hn σ).le) ?_
  let g : Fin (2 * n - 1) → Fin n := fun k ↦ if h : k.1 < n then ⟨k.1, h⟩ else ⟨0, hn⟩
  have hcomp : rename g (rename (xIdx hn) (spherePoly σ)) = spherePoly σ := by
    rw [rename_rename]
    have hgid : g ∘ xIdx hn = id := funext fun i ↦ by simp [g, i.isLt]
    rw [hgid, rename_id]
    simp
  have hle := totalDegree_rename_le g (rename (xIdx hn) (spherePoly σ))
  rw [hcomp, totalDegree_spherePoly hn σ] at hle
  exact hle

/-- The `j`-th lifted tangent-slope polynomial
$Q_{x^\sigma, j}(X, Y) = (X_n - x_n^\sigma) Y_j - (X_j - x_j^\sigma)$. -/
noncomputable def liftTangentPoly (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (j : Fin (n - 1)) :
    MvPolynomial (Fin (2 * n - 1)) ℝ :=
  (X (xIdx hn ⟨n - 1, by omega⟩) - C (σ.center ⟨n - 1, by omega⟩)) * X (yIdx hn j) -
    (X (xIdx hn ⟨j.1, by omega⟩) - C (σ.center ⟨j.1, by omega⟩))

/-- Definitional formula for `Papers.arxiv_2301_06414.liftTangentPoly`. -/
theorem liftTangentPoly_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (j : Fin (n - 1)) :
    liftTangentPoly hn σ j =
      (X (xIdx hn ⟨n - 1, by omega⟩) - C (σ.center ⟨n - 1, by omega⟩)) * X (yIdx hn j) -
        (X (xIdx hn ⟨j.1, by omega⟩) - C (σ.center ⟨j.1, by omega⟩)) := by
  unfold liftTangentPoly; rfl

@[simp, grind =]
theorem eval_liftTangentPoly_eq (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (j : Fin (n - 1)) (z : Fin (2 * n - 1) → ℝ) :
    eval z (liftTangentPoly hn σ j) =
      (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) * splitY hn z j -
        (z (xIdx hn ⟨j.1, by omega⟩) - σ.center ⟨j.1, by omega⟩) := by
  simp [liftTangentPoly_def]

private lemma totalDegree_X_sub_C_le {σ : Type*} (k : σ) (c : ℝ) :
    (X k - C c : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))

/-- Each tangent-slope polynomial has total degree at most `2`. -/
theorem totalDegree_liftTangentPoly_le (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (j : Fin (n - 1)) : (liftTangentPoly hn σ j).totalDegree ≤ 2 := by
  rw [liftTangentPoly_def]
  refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_X_sub_C_le _ _).trans (by omega)))
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_X_sub_C_le (xIdx hn ⟨n - 1, by omega⟩) (σ.center ⟨n - 1, by omega⟩)
  have h2 : (X (yIdx hn j) : MvPolynomial (Fin (2 * n - 1)) ℝ).totalDegree ≤ 1 := by
    rw [totalDegree_X]
  omega

/-- The defining family of `n` quadratic polynomials `(S_{x^\sigma, r_\sigma}, Q_{x^\sigma, 1},
..., Q_{x^\sigma, n-1})` cutting out the lifted sphere in `ℝ^{2n-1}`. -/
noncomputable def liftPolyFamily (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    Fin n → MvPolynomial (Fin (2 * n - 1)) ℝ := fun k ↦
  if hk : k.1 = 0 then liftSpherePoly hn σ else liftTangentPoly hn σ ⟨k.1 - 1, by omega⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.liftPolyFamily`. -/
theorem liftPolyFamily_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    liftPolyFamily hn σ = fun k ↦
      if hk : k.1 = 0 then liftSpherePoly hn σ else liftTangentPoly hn σ ⟨k.1 - 1, by omega⟩ := by
  unfold liftPolyFamily; rfl

@[simp, grind =]
theorem liftPolyFamily_zero (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    liftPolyFamily hn σ ⟨0, hn⟩ = liftSpherePoly hn σ := by
  simp [liftPolyFamily_def]

@[simp, grind =]
theorem liftPolyFamily_succ (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (j : Fin (n - 1)) :
    liftPolyFamily hn σ ⟨j.1 + 1, by omega⟩ = liftTangentPoly hn σ j := by
  simp [liftPolyFamily_def]

/-- Every polynomial in `liftPolyFamily hn σ` has total degree at most `2`. -/
theorem totalDegree_liftPolyFamily_le (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (k : Fin n) : (liftPolyFamily hn σ k).totalDegree ≤ 2 := by
  by_cases hk : k.1 = 0
  · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk
    rw [hkeq, liftPolyFamily_zero, totalDegree_liftSpherePoly]
  · let j : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
    have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
    rw [hkeq, liftPolyFamily_succ]
    exact totalDegree_liftTangentPoly_le hn σ j

/-- In dimension `1 ≤ n`, `liftSpherePoly hn σ` is nonzero. -/
theorem liftSpherePoly_ne_zero (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    liftSpherePoly hn σ ≠ 0 := by
  intro h0
  have hdeg := congrArg totalDegree h0
  rw [totalDegree_liftSpherePoly hn σ, totalDegree_zero] at hdeg
  omega

/-- Each lifted tangent-slope polynomial `liftTangentPoly hn σ j` is nonzero. -/
theorem liftTangentPoly_ne_zero (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (j : Fin (n - 1)) : liftTangentPoly hn σ j ≠ 0 := by
  intro h0
  let x : Fin n → ℝ := fun i ↦ σ.center i + 1
  let y : Fin (n - 1) → ℝ := fun _ ↦ 2
  have hev := congrArg (eval (joinXY hn x y)) h0
  rw [map_zero, eval_liftTangentPoly_eq, joinXY_xIdx, joinXY_xIdx, splitY_joinXY] at hev
  dsimp [x, y] at hev
  norm_num at hev

/-- Every polynomial in `liftPolyFamily hn σ` is nonzero (`1 ≤ n`). -/
theorem liftPolyFamily_ne_zero (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (k : Fin n) : liftPolyFamily hn σ k ≠ 0 := by
  by_cases hk : k.1 = 0
  · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk
    rw [hkeq, liftPolyFamily_zero]
    exact liftSpherePoly_ne_zero hn σ
  · let j : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
    have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkeq, liftPolyFamily_succ]
    exact liftTangentPoly_ne_zero hn σ j

/-- The algebraic variety `β[σ]` in `ℝ^{2n-1}` defined by `liftPolyFamily hn σ`. -/
@[expose] noncomputable def beta (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    Set (Fin (2 * n - 1) → ℝ) :=
  TauCeti.affineZeroLocus (liftPolyFamily hn σ)

/-- Definitional characterization of `Papers.arxiv_2301_06414.beta`. -/
theorem beta_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    beta hn σ = TauCeti.affineZeroLocus (liftPolyFamily hn σ) := rfl

@[simp, grind =]
theorem mem_beta_iff (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (z : Fin (2 * n - 1) → ℝ) :
    z ∈ beta hn σ ↔
      eval z (liftSpherePoly hn σ) = 0 ∧
        ∀ j : Fin (n - 1), eval z (liftTangentPoly hn σ j) = 0 := by
  rw [beta_def, TauCeti.mem_affineZeroLocus]
  refine ⟨fun h ↦ ⟨by simpa using h ⟨0, hn⟩, fun j ↦ by simpa using h ⟨j.1 + 1, by omega⟩⟩,
    fun ⟨h0, hj⟩ k ↦ ?_⟩
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
    rw [hk0, liftPolyFamily_zero]; exact h0
  · let j : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
    have hkj : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkj, liftPolyFamily_succ]; exact hj j

/-- The non-equatorial lifted sphere `β*[σ]` consisting of points in `beta hn σ` with
`X_n ≠ x_n^σ`. For positive-radius spheres, `betaLift hn σ = beta hn σ`. -/
noncomputable def betaLift (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    Set (Fin (2 * n - 1) → ℝ) :=
  {z ∈ beta hn σ | z (xIdx hn ⟨n - 1, by omega⟩) ≠ σ.center ⟨n - 1, by omega⟩}

/-- Definitional characterization of `Papers.arxiv_2301_06414.betaLift`. -/
theorem betaLift_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    betaLift hn σ =
      {z ∈ beta hn σ | z (xIdx hn ⟨n - 1, by omega⟩) ≠ σ.center ⟨n - 1, by omega⟩} := by
  unfold betaLift; rfl

theorem betaLift_subset_beta (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    betaLift hn σ ⊆ beta hn σ := fun _ hz ↦ hz.1

/-- For a sphere of positive radius, no point of `beta hn σ` lies over the equator `X_n = x_n^σ`,
so `betaLift hn σ = beta hn σ`. -/
theorem betaLift_eq_beta (hn : 1 ≤ n) {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hpos : 0 < σ.radius) : betaLift hn σ = beta hn σ := by
  refine Set.Subset.antisymm (betaLift_subset_beta hn σ) fun z hz ↦ ⟨hz, fun heq ↦ ?_⟩
  rw [mem_beta_iff] at hz
  have hdiff : ∀ i : Fin n, splitX hn z i = σ.center i := fun i ↦ by
    by_cases hi : i.1 < n - 1
    · have hj := hz.2 ⟨i.1, hi⟩
      rw [eval_liftTangentPoly_eq, heq, sub_self, zero_mul, zero_sub, neg_eq_zero,
        sub_eq_zero] at hj
      exact hj
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hieq]; exact heq
  have hx : WithLp.toLp 2 (splitX hn z) = σ.center := by ext i; exact hdiff i
  have h0 := hz.1
  rw [eval_liftSpherePoly_eq, hx, dist_self] at h0
  norm_num at h0
  exact hpos.ne' h0

/-- Explicit coordinate characterization of `betaLift hn σ` for spheres of positive radius. -/
theorem mem_betaLift_iff (hn : 1 ≤ n) {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hpos : 0 < σ.radius) (z : Fin (2 * n - 1) → ℝ) :
    z ∈ betaLift hn σ ↔
      WithLp.toLp 2 (splitX hn z) ∈ σ ∧
        z (xIdx hn ⟨n - 1, by omega⟩) ≠ σ.center ⟨n - 1, by omega⟩ ∧
        ∀ j : Fin (n - 1), splitY hn z j =
          (splitX hn z ⟨j.1, by omega⟩ - σ.center ⟨j.1, by omega⟩) /
            (splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩) := by
  rw [betaLift_def, Set.mem_ofPred_eq, mem_beta_iff]
  constructor
  · rintro ⟨⟨hsph, htan⟩, hne⟩
    have hxσ : WithLp.toLp 2 (splitX hn z) ∈ σ := by
      rw [mem_sphere_iff_eval_spherePoly_eq_zero hpos.le]
      rw [eval_liftSpherePoly_eq] at hsph
      rwa [eval_spherePoly_eq]
    refine ⟨hxσ, hne, fun j ↦ ?_⟩
    have hj := htan j
    rw [eval_liftTangentPoly_eq, sub_eq_zero] at hj
    have hd : splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr hne
    exact eq_div_of_mul_eq hd (by rw [mul_comm]; exact hj)
  · rintro ⟨hxσ, hne, hy⟩
    refine ⟨⟨?_, fun j ↦ ?_⟩, hne⟩
    · rw [eval_liftSpherePoly_eq]
      rw [mem_sphere_iff_eval_spherePoly_eq_zero hpos.le, eval_spherePoly_eq] at hxσ
      exact hxσ
    · have hd : z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr hne
      rw [eval_liftTangentPoly_eq, hy j, splitX_apply, splitX_apply, mul_div_cancel₀ _ hd,
        sub_self]

/-- Geometric interpretation of `betaLift hn σ`: at `(x, y) ∈ β*[σ]`, the hyperplane equation
`y ⋅ (\tilde X - \tilde x) + (X_n - x_n) = 0` defines the affine tangent hyperplane to `σ` at `x`.
-/
theorem tangent_hyperplane_iff_inner_eq_zero (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} {z : Fin (2 * n - 1) → ℝ}
    (hz : z ∈ betaLift hn σ) (X : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin (n - 1), splitY hn z j * (X ⟨j.1, by omega⟩ - z (xIdx hn ⟨j.1, by omega⟩))) +
        (X ⟨n - 1, by omega⟩ - z (xIdx hn ⟨n - 1, by omega⟩)) = 0 ↔
      ⟪X - WithLp.toLp 2 (splitX hn z), WithLp.toLp 2 (splitX hn z) - σ.center⟫ = 0 := by
  rcases hz with ⟨hzb, hne⟩
  rw [mem_beta_iff] at hzb
  have hd : z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr hne
  have hinner : ⟪X - WithLp.toLp 2 (splitX hn z), WithLp.toLp 2 (splitX hn z) - σ.center⟫ =
      (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) *
        ((∑ j : Fin (n - 1),
            splitY hn z j * (X ⟨j.1, by omega⟩ - z (xIdx hn ⟨j.1, by omega⟩))) +
          (X ⟨n - 1, by omega⟩ - z (xIdx hn ⟨n - 1, by omega⟩))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, PiLp.sub_apply, splitX_apply]
    change ∑ i : Fin n, (z (xIdx hn i) - σ.center i) * (X i - z (xIdx hn i)) = _
    rw [sum_fin_split_last hn (fun i ↦ (z (xIdx hn i) - σ.center i) * (X i - z (xIdx hn i))),
      mul_add, Finset.mul_sum]
    have hcongr : ∑ j : Fin (n - 1), (z (xIdx hn ⟨j.1, by omega⟩) - σ.center ⟨j.1, by omega⟩) *
          (X ⟨j.1, by omega⟩ - z (xIdx hn ⟨j.1, by omega⟩)) =
        ∑ j : Fin (n - 1), (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) *
          (splitY hn z j * (X ⟨j.1, by omega⟩ - z (xIdx hn ⟨j.1, by omega⟩))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hzb.2 j
      rw [eval_liftTangentPoly_eq, sub_eq_zero] at hj
      rw [← hj]; ring
    rw [hcongr]
  rw [hinner, mul_eq_zero, or_iff_right hd]

end LiftedVarieties

/-! ### Smoothness, manifold structure, and dimension -/

section ManifoldAndInjectivity

variable {n : ℕ}

private lemma aeval_dual_liftSpherePoly_snd (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (z v : Fin (2 * n - 1) → ℝ) :
    (aeval (fun l ↦ TrivSqZeroExt.inl (z l) + TrivSqZeroExt.inr (v l) :
      Fin (2 * n - 1) → TrivSqZeroExt ℝ ℝ) (liftSpherePoly hn σ)).snd =
      -2 * ∑ i : Fin n, (splitX hn z i - σ.center i) * splitX hn v i := by
  rw [liftSpherePoly_def, aeval_rename, spherePoly_def, map_sub, aeval_C, map_sum]
  simp only [Function.comp_def, TrivSqZeroExt.snd_sub, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.snd_inl, zero_sub, TrivSqZeroExt.snd_sum]
  have hsum : ∑ i : Fin n, (aeval (fun i ↦ TrivSqZeroExt.inl (z (xIdx hn i)) +
        TrivSqZeroExt.inr (v (xIdx hn i))) ((X i - C (σ.center i)) ^ 2)).snd =
      ∑ i : Fin n, 2 * (splitX hn z i - σ.center i) * splitX hn v i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [sq, splitX_apply, TrivSqZeroExt.algebraMap_eq_inl]; ring
  rw [hsum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma aeval_dual_liftTangentPoly_snd (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (j : Fin (n - 1)) (z v : Fin (2 * n - 1) → ℝ) :
    (aeval (fun l ↦ TrivSqZeroExt.inl (z l) + TrivSqZeroExt.inr (v l) :
      Fin (2 * n - 1) → TrivSqZeroExt ℝ ℝ) (liftTangentPoly hn σ j)).snd =
      splitY hn z j * splitX hn v ⟨n - 1, by omega⟩ +
        (splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩) * splitY hn v j -
        splitX hn v ⟨j.1, by omega⟩ := by
  rw [liftTangentPoly_def]
  simp only [map_sub, map_mul, aeval_X, aeval_C, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, add_zero, sub_zero, zero_add, smul_eq_mul, op_smul_eq_mul,
    splitX_apply, splitY_apply]
  ring

private lemma jacobiMatrixAt_liftPolyFamily_mulVec_zero (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (z v : Fin (2 * n - 1) → ℝ) :
    Matrix.mulVec (TauCeti.jacobiMatrixAt (liftPolyFamily hn σ) z) v ⟨0, hn⟩ =
      -2 * ∑ i : Fin n, (splitX hn z i - σ.center i) * splitX hn v i := by
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval, liftPolyFamily_zero]
  exact aeval_dual_liftSpherePoly_snd hn σ z v

private lemma jacobiMatrixAt_liftPolyFamily_mulVec_succ (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (j : Fin (n - 1)) (z v : Fin (2 * n - 1) → ℝ) :
    Matrix.mulVec (TauCeti.jacobiMatrixAt (liftPolyFamily hn σ) z) v ⟨j.1 + 1, by omega⟩ =
      splitY hn z j * splitX hn v ⟨n - 1, by omega⟩ +
        (splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩) * splitY hn v j -
        splitX hn v ⟨j.1, by omega⟩ := by
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval, liftPolyFamily_succ]
  exact aeval_dual_liftTangentPoly_snd hn σ j z v

/-- For every sphere `σ` of positive radius in `ℝⁿ` (`1 ≤ n`), the Jacobian matrix of
`liftPolyFamily hn σ` is surjective at every point of `beta hn σ`. -/
theorem surjective_jacobiMatrixAt_liftPolyFamily (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hpos : 0 < σ.radius) :
    ∀ z ∈ beta hn σ,
      Function.Surjective (TauCeti.jacobiMatrixAt (liftPolyFamily hn σ) z).mulVec := by
  intro z hz w
  have hzl : z ∈ betaLift hn σ := betaLift_eq_beta hn hpos ▸ hz
  have hne : z (xIdx hn ⟨n - 1, by omega⟩) ≠ σ.center ⟨n - 1, by omega⟩ := hzl.2
  let d : ℝ := splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let vx : Fin n → ℝ := fun i ↦ if i.1 = n - 1 then -(w ⟨0, hn⟩ / (2 * d)) else 0
  let vy : Fin (n - 1) → ℝ :=
    fun j ↦ (w ⟨j.1 + 1, by omega⟩ + splitY hn z j * (w ⟨0, hn⟩ / (2 * d))) / d
  refine ⟨joinXY hn vx vy, funext fun k ↦ ?_⟩
  by_cases hk : k.1 = 0
  · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk
    rw [hkeq, jacobiMatrixAt_liftPolyFamily_mulVec_zero, splitX_joinXY]
    rw [sum_fin_split_last hn (fun i ↦ (splitX hn z i - σ.center i) * vx i)]
    have hsum0 : ∑ j : Fin (n - 1), (splitX hn z ⟨j.1, by omega⟩ - σ.center ⟨j.1, by omega⟩) *
          vx ⟨j.1, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne_last : j.1 ≠ n - 1 := by omega
      simp [vx, hne_last]
    rw [hsum0, zero_add]
    have hvlast : vx ⟨n - 1, by omega⟩ = -(w ⟨0, hn⟩ / (2 * d)) := by simp [vx]
    rw [hvlast]; change -2 * (d * -(w ⟨0, hn⟩ / (2 * d))) = w ⟨0, hn⟩
    field_simp [hd]
  · let j : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
    have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkeq, jacobiMatrixAt_liftPolyFamily_mulVec_succ, splitX_joinXY, splitY_joinXY]
    have hvlast : vx ⟨n - 1, by omega⟩ = -(w ⟨0, hn⟩ / (2 * d)) := by simp [vx]
    have hvj : vx ⟨j.1, by omega⟩ = 0 := by
      have hne_last : j.1 ≠ n - 1 := by omega
      simp [vx, hne_last]
    rw [hvlast, hvj]
    change splitY hn z j * -(w ⟨0, hn⟩ / (2 * d)) + d * vy j - 0 = w ⟨j.1 + 1, _⟩
    dsimp [vy]; field_simp [hd]; ring

private lemma card_coord_sub_eq (hn : 1 ≤ n) :
    Fintype.card (Fin (2 * n - 1)) - Fintype.card (Fin n) = n - 1 := by
  simp only [Fintype.card_fin]; omega

/-- The canonical implicit-function manifold atlas on `beta hn σ` for `1 ≤ n` and
`0 < σ.radius`. -/
@[expose, instance_reducible]
noncomputable def betaChartedSpace (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hpos : 0 < σ.radius) :
    ChartedSpace (Fin (Fintype.card (Fin (2 * n - 1)) - Fintype.card (Fin n)) → ℝ)
      (beta hn σ) :=
  TauCeti.affineZeroLocusChartedSpace (surjective_jacobiMatrixAt_liftPolyFamily hn hpos)

/-- Definitional formula for `Papers.arxiv_2301_06414.betaChartedSpace`. -/
theorem betaChartedSpace_def (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hpos : 0 < σ.radius) :
    betaChartedSpace hn hpos =
      TauCeti.affineZeroLocusChartedSpace (surjective_jacobiMatrixAt_liftPolyFamily hn hpos) :=
  rfl

/-- For `1 ≤ n` and `0 < σ.radius`, `beta hn σ` is a smooth (`C^⊤`) manifold of dimension
`n - 1` under the implicit-function atlas `betaChartedSpace hn hpos`. -/
theorem isManifold_beta (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hpos : 0 < σ.radius) :
    let _ := betaChartedSpace hn hpos
    IsManifold 𝓘(ℝ, Fin (Fintype.card (Fin (2 * n - 1)) - Fintype.card (Fin n)) → ℝ) ⊤
      (beta hn σ) :=
  TauCeti.isManifold_affineZeroLocus (surjective_jacobiMatrixAt_liftPolyFamily hn hpos) ⊤

/-- For `1 ≤ n` and `0 < σ.radius`, the lifted variety `beta hn σ` (and `betaLift hn σ`) is
nonempty, witnessed by the north pole `σ.center + σ.radius • e_{n-1}` with `y = 0`. -/
theorem beta_nonempty (hn : 1 ≤ n) {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hpos : 0 < σ.radius) : (beta hn σ).Nonempty := by
  let x : EuclideanSpace ℝ (Fin n) :=
    σ.center + σ.radius • EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
  let z : Fin (2 * n - 1) → ℝ := joinXY hn (fun i ↦ x i) 0
  refine ⟨z, (betaLift_eq_beta hn hpos ▸ ?_)⟩
  rw [mem_betaLift_iff hn hpos]
  have hxσ : WithLp.toLp 2 (splitX hn z) ∈ σ := by
    have hsplit : WithLp.toLp 2 (splitX hn z) = x := by ext i; simp [z]
    rw [hsplit]
    have hnorm : ‖EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
    simp [x, mem_sphere, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hnorm]
  have hlast : z (xIdx hn ⟨n - 1, by omega⟩) = σ.center ⟨n - 1, by omega⟩ + σ.radius := by
    simp [z, x]
  refine ⟨hxσ, by rw [hlast]; linarith, fun j ↦ ?_⟩
  have hne_last : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hjx : x ⟨j.1, by omega⟩ = σ.center ⟨j.1, by omega⟩ := by
    simp [x, hne_last]
  have hxj : splitX hn z ⟨j.1, by omega⟩ = x ⟨j.1, by omega⟩ := by simp [z]
  rw [hxj, hjx, sub_self, zero_div]
  simp [z]

/-- For `1 ≤ n` and `0 < σ.radius`, the semialgebraic dimension of `beta hn σ` is `n - 1`. -/
theorem semialgebraicDim_beta (hn : 1 ≤ n) {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hpos : 0 < σ.radius) :
    TauCeti.semialgebraicDim (beta hn σ) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  let _ := betaChartedSpace hn hpos
  rw [TauCeti.semialgebraicDim_eq_finrank_of_chartedSpace
    (Fin (Fintype.card (Fin (2 * n - 1)) - Fintype.card (Fin n)) → ℝ) (beta_nonempty hn hpos),
    Module.finrank_fin_fun, card_coord_sub_eq hn]

end ManifoldAndInjectivity

end Papers.arxiv_2301_06414
