module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Antiparallel Vortex Filament Reconnection

This module establishes the shared three-dimensional Euclidean vector calculus, reflection symmetry,
local self-induction and regularized interaction velocity operators, and the main nonlinear
evolution equation for a symmetric pair of infinitely thin antiparallel vortices on the canonical
ambient space `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.«arxiv-2305.08613».e₁`, `e₂`, `e₃`, `vec3_decomp`: standard orthonormal basis vectors
  and coordinate decomposition on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2305.08613».vec3Mk`: constructor `(x, y, z) ↦ EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2305.08613».vec3Cross`: three-dimensional Euclidean cross product on
  `EuclideanSpace ℝ (Fin 3)` lifted from `crossProduct`.
* `Papers.«arxiv-2305.08613».reflectX1`: reflection `(x₁, x₂, x₃) ↦ (-x₁, x₂, x₃)` across the
  symmetry plane `x₁ = 0` relating the antiparallel vortex pair `(X, Y)`.
* `Papers.«arxiv-2305.08613».liaVelocity`: local self-induction binormal velocity
  `(X_s ∧ X_{ss}) / ‖X_s‖³`.
* `Papers.«arxiv-2305.08613».interactionFactor`, `interactionVelocity`: Rosenhead-regularized
  antiparallel interaction term `- (ε x₁ / (x₁² + r_c²)) (X_s ∧ e₁) / ‖X_s‖`.
* `Papers.«arxiv-2305.08613».antiparallelFilamentRHS`, `SatisfiesAntiparallelVortexPDE`: right-hand
  side and evolution predicate for the main antiparallel vortex filament equation.
* `Papers.«arxiv-2305.08613».initialStretchedModulus`: conserved stretched tangent-modulus profile
  `L₀(s) = ‖X_s(s, 0)‖ (x₁(s, 0)² + r_c²)^{ε / 2}`.

## Source correspondence

* `derivation.tex` (`arXiv:2305.08613v2`), lines 36–40
  (reflection symmetry across `x₁ = 0`), lines 150–154 (`\label{eq:main_equation}`).
* `analysis.tex` (`arXiv:2305.08613v2`), lines 131–134
  (`\label{eq:arclength}`, definition of `L₀(s)`).
-/

public section

namespace Papers.arxiv_2305_08613

section EuclideanThreeSpace

/-- Constructor building a vector in `EuclideanSpace ℝ (Fin 3)` from its three real coordinates. -/
def vec3Mk (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

lemma vec3Mk_def (x y z : ℝ) : vec3Mk x y z = WithLp.toLp 2 ![x, y, z] := by rfl

@[simp]
lemma vec3Mk_apply_zero (x y z : ℝ) : vec3Mk x y z 0 = x := by rfl

@[simp]
lemma vec3Mk_apply_one (x y z : ℝ) : vec3Mk x y z 1 = y := by rfl

@[simp]
lemma vec3Mk_apply_two (x y z : ℝ) : vec3Mk x y z 2 = z := by rfl

@[simp]
lemma vec3Mk_zero_zero_zero : vec3Mk 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise equality principle on `EuclideanSpace ℝ (Fin 3)`. -/
lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma vec3Mk_eta (v : EuclideanSpace ℝ (Fin 3)) : vec3Mk (v 0) (v 1) (v 2) = v := by
  exact vec3_ext (by rfl) (by rfl) (by rfl)

lemma vec3Mk_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3Mk (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = vec3Mk x₁ y₁ z₁ + vec3Mk x₂ y₂ z₂ := by
  apply vec3_ext <;> simp

lemma vec3Mk_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3Mk (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) = vec3Mk x₁ y₁ z₁ - vec3Mk x₂ y₂ z₂ := by
  apply vec3_ext <;> simp

lemma vec3Mk_neg (x y z : ℝ) : vec3Mk (-x) (-y) (-z) = -vec3Mk x y z := by
  apply vec3_ext <;> simp

lemma vec3Mk_smul (c x y z : ℝ) : vec3Mk (c * x) (c * y) (c * z) = c • vec3Mk x y z := by
  apply vec3_ext <;> simp

/-- First standard unit basis vector `e₁ = (1, 0, 0)` of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

/-- Second standard unit basis vector `e₂ = (0, 1, 0)` of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def e₂ : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 1 1

/-- Third standard unit basis vector `e₃ = (0, 0, 1)` of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def e₃ : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1

lemma e₁_eq_vec3Mk : e₁ = vec3Mk 1 0 0 := by
  ext i
  fin_cases i <;> simp [e₁, vec3Mk]

lemma e₂_eq_vec3Mk : e₂ = vec3Mk 0 1 0 := by
  ext i
  fin_cases i <;> simp [e₂, vec3Mk]

lemma e₃_eq_vec3Mk : e₃ = vec3Mk 0 0 1 := by
  ext i
  fin_cases i <;> simp [e₃, vec3Mk]

@[simp] lemma e₁_apply_zero : e₁ 0 = 1 := by simp [e₁_eq_vec3Mk]
@[simp] lemma e₁_apply_one : e₁ 1 = 0 := by simp [e₁_eq_vec3Mk]
@[simp] lemma e₁_apply_two : e₁ 2 = 0 := by simp [e₁_eq_vec3Mk]

@[simp] lemma e₂_apply_zero : e₂ 0 = 0 := by simp [e₂_eq_vec3Mk]
@[simp] lemma e₂_apply_one : e₂ 1 = 1 := by simp [e₂_eq_vec3Mk]
@[simp] lemma e₂_apply_two : e₂ 2 = 0 := by simp [e₂_eq_vec3Mk]

@[simp] lemma e₃_apply_zero : e₃ 0 = 0 := by simp [e₃_eq_vec3Mk]
@[simp] lemma e₃_apply_one : e₃ 1 = 0 := by simp [e₃_eq_vec3Mk]
@[simp] lemma e₃_apply_two : e₃ 2 = 1 := by simp [e₃_eq_vec3Mk]

lemma vec3_decomp (v : EuclideanSpace ℝ (Fin 3)) :
    v = v 0 • e₁ + v 1 • e₂ + v 2 • e₃ := by
  apply vec3_ext <;> simp

/-- Explicit coordinate formula for the real inner product on `EuclideanSpace ℝ (Fin 3)`. -/
lemma inner_vec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- Explicit coordinate formula for the squared Euclidean norm on `EuclideanSpace ℝ (Fin 3)`. -/
lemma norm_sq_vec3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]
  ring

@[simp] lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]
@[simp] lemma norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]
@[simp] lemma norm_e₃ : ‖e₃‖ = 1 := by simp [e₃]

@[simp] lemma inner_vec3_e₁_right (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ v e₁ = v 0 := by
  simp [inner_vec3]

@[simp] lemma inner_vec3_e₂_right (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ v e₂ = v 1 := by
  simp [inner_vec3]

@[simp] lemma inner_vec3_e₃_right (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ v e₃ = v 2 := by
  simp [inner_vec3]

@[simp] lemma inner_vec3_e₁_left (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ e₁ v = v 0 := by
  simp [inner_vec3]

@[simp] lemma inner_vec3_e₂_left (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ e₂ v = v 1 := by
  simp [inner_vec3]

@[simp] lemma inner_vec3_e₃_left (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ e₃ v = v 2 := by
  simp [inner_vec3]

/-- Three-dimensional Euclidean cross product `u ∧ v` on `EuclideanSpace ℝ (Fin 3)`, lifted from
`crossProduct` on `Fin 3 → ℝ`. -/
def vec3Cross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

lemma vec3Cross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by rfl

@[simp]
lemma vec3Cross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [vec3Cross, cross_apply]

@[simp]
lemma vec3Cross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [vec3Cross, cross_apply]

@[simp]
lemma vec3Cross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [vec3Cross, cross_apply]

lemma vec3Cross_eq_vec3Mk (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v =
      vec3Mk (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) :=
  vec3_ext (vec3Cross_apply_zero u v) (vec3Cross_apply_one u v) (vec3Cross_apply_two u v)

@[simp]
lemma vec3Cross_self (v : EuclideanSpace ℝ (Fin 3)) : vec3Cross v v = 0 := by
  apply vec3_ext <;> simp <;> ring

@[simp]
lemma vec3Cross_zero_left (v : EuclideanSpace ℝ (Fin 3)) : vec3Cross 0 v = 0 := by
  apply vec3_ext <;> simp

@[simp]
lemma vec3Cross_zero_right (u : EuclideanSpace ℝ (Fin 3)) : vec3Cross u 0 = 0 := by
  apply vec3_ext <;> simp

lemma vec3Cross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v = -vec3Cross v u := by
  apply vec3_ext <;> simp <;> ring

lemma vec3Cross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (u₁ + u₂) v = vec3Cross u₁ v + vec3Cross u₂ v := by
  apply vec3_ext <;> simp <;> ring

lemma vec3Cross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (v₁ + v₂) = vec3Cross u v₁ + vec3Cross u v₂ := by
  apply vec3_ext <;> simp <;> ring

lemma vec3Cross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (u₁ - u₂) v = vec3Cross u₁ v - vec3Cross u₂ v := by
  apply vec3_ext <;> simp <;> ring

lemma vec3Cross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (v₁ - v₂) = vec3Cross u v₁ - vec3Cross u v₂ := by
  apply vec3_ext <;> simp <;> ring

@[simp]
lemma vec3Cross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (-u) v = -vec3Cross u v := by
  apply vec3_ext <;> simp <;> ring

@[simp]
lemma vec3Cross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (-v) = -vec3Cross u v := by
  apply vec3_ext <;> simp <;> ring

@[simp]
lemma vec3Cross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (c • u) v = c • vec3Cross u v := by
  apply vec3_ext <;> simp <;> ring

@[simp]
lemma vec3Cross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (c • v) = c • vec3Cross u v := by
  apply vec3_ext <;> simp <;> ring

@[simp] lemma vec3Cross_e₁_e₂ : vec3Cross e₁ e₂ = e₃ := by apply vec3_ext <;> simp
@[simp] lemma vec3Cross_e₂_e₃ : vec3Cross e₂ e₃ = e₁ := by apply vec3_ext <;> simp
@[simp] lemma vec3Cross_e₃_e₁ : vec3Cross e₃ e₁ = e₂ := by apply vec3_ext <;> simp
@[simp] lemma vec3Cross_e₂_e₁ : vec3Cross e₂ e₁ = -e₃ := by apply vec3_ext <;> simp
@[simp] lemma vec3Cross_e₃_e₂ : vec3Cross e₃ e₂ = -e₁ := by apply vec3_ext <;> simp
@[simp] lemma vec3Cross_e₁_e₃ : vec3Cross e₁ e₃ = -e₂ := by apply vec3_ext <;> simp

@[simp]
lemma inner_vec3Cross_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (vec3Cross u v) = 0 := by
  rw [inner_vec3]
  simp
  ring

@[simp]
lemma inner_vec3Cross_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (vec3Cross u v) = 0 := by
  rw [inner_vec3]
  simp
  ring

@[simp]
lemma inner_self_vec3Cross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (vec3Cross u v) u = 0 := by
  rw [real_inner_comm, inner_vec3Cross_self_left]

@[simp]
lemma inner_self_vec3Cross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (vec3Cross u v) v = 0 := by
  rw [real_inner_comm, inner_vec3Cross_self_right]

/-- Cyclic invariance of the scalar triple product `⟨u, v ∧ w⟩ = ⟨v, w ∧ u⟩`. -/
lemma inner_vec3Cross_perm (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (vec3Cross v w) = inner ℝ v (vec3Cross w u) := by
  simp only [inner_vec3, vec3Cross_apply_zero, vec3Cross_apply_one, vec3Cross_apply_two]
  ring

/-- Vector triple product identity `u ∧ (v ∧ w) = ⟨u, w⟩ v - ⟨u, v⟩ w`. -/
lemma vec3Cross_vec3Cross_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (vec3Cross v w) = inner ℝ u w • v - inner ℝ u v • w := by
  apply vec3_ext <;> simp [inner_vec3] <;> ring

/-- Vector triple product identity `(u ∧ v) ∧ w = ⟨u, w⟩ v - ⟨v, w⟩ u`. -/
lemma vec3Cross_vec3Cross_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (vec3Cross u v) w = inner ℝ u w • v - inner ℝ v w • u := by
  apply vec3_ext <;> simp [inner_vec3] <;> ring

/-- Lagrange's identity `‖u ∧ v‖² = ‖u‖² ‖v‖² - ⟨u, v⟩²`. -/
lemma norm_sq_vec3Cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖vec3Cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  simp only [norm_sq_vec3, inner_vec3, vec3Cross_apply_zero, vec3Cross_apply_one,
    vec3Cross_apply_two]
  ring

/-- Norm submultiplicativity `‖u ∧ v‖ ≤ ‖u‖ * ‖v‖` for the 3D Euclidean cross product. -/
lemma norm_vec3Cross_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖vec3Cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖vec3Cross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_vec3Cross, mul_pow]
    nlinarith [sq_nonneg (inner ℝ u v)]
  rw [← Real.sqrt_sq (norm_nonneg (vec3Cross u v)),
    ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact Real.sqrt_le_sqrt hsq

end EuclideanThreeSpace

section VectorCalculus

/-- Componentwise equivalence for `HasDerivAt` on `EuclideanSpace ℝ (Fin 3)`. -/
lemma hasDerivAt_vec3_iff {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {γ' : EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} :
    HasDerivAt γ γ' s ↔ ∀ i : Fin 3, HasDerivAt (fun q ↦ γ q i) (γ' i) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ γ' =
      ContinuousLinearMap.toSpanSingleton ℝ (γ' i) := by
    ext
    simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-- Coordinate evaluation commutes with `HasDerivAt` on `EuclideanSpace ℝ (Fin 3)`. -/
lemma hasDerivAt_vec3_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (i : Fin 3) :
    HasDerivAt (fun q ↦ γ q i) (γ' i) s :=
  hasDerivAt_vec3_iff.mp hγ i

/-- Componentwise construction of `HasDerivAt` for `vec3Mk f g h`. -/
lemma hasDerivAt_vec3Mk {f g h : ℝ → ℝ} {f' g' h' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) (hh : HasDerivAt h h' s) :
    HasDerivAt (fun q ↦ vec3Mk (f q) (g q) (h q)) (vec3Mk f' g' h') s := by
  refine hasDerivAt_vec3_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-- Differentiating a differentiable curve in `EuclideanSpace ℝ (Fin 3)` commutes with coordinate
evaluation. -/
lemma deriv_vec3_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (i : Fin 3) :
    deriv γ s i = deriv (fun q ↦ γ q i) s :=
  (hasDerivAt_vec3_apply hγ.hasDerivAt i).deriv.symm

/-- Leibniz product rule for the 3D cross product `vec3Cross`. -/
lemma hasDerivAt_vec3Cross {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun q ↦ vec3Cross (f q) (g q)) (vec3Cross f' (g s) + vec3Cross (f s) g') s := by
  have hfi := hasDerivAt_vec3_iff.mp hf
  have hgi := hasDerivAt_vec3_iff.mp hg
  refine hasDerivAt_vec3_iff.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, vec3Cross, WithLp.ofLp_toLp,
      cross_apply, Matrix.cons_val_zero]
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv (by ring)
  · dsimp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, vec3Cross, WithLp.ofLp_toLp,
      cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv (by ring)
  · dsimp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, vec3Cross, WithLp.ofLp_toLp,
      cross_apply, Matrix.cons_val]
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv (by ring)

lemma deriv_vec3Cross {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    deriv (fun q ↦ vec3Cross (f q) (g q)) s =
      vec3Cross (deriv f s) (g s) + vec3Cross (f s) (deriv g s) :=
  (hasDerivAt_vec3Cross hf.hasDerivAt hg.hasDerivAt).deriv

/-- `ContDiffAt` regularity of `vec3Cross`. -/
lemma contDiffAt_vec3Cross {n : WithTop ℕ∞} {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hg : ContDiffAt ℝ n g s) :
    ContDiffAt ℝ n (fun q ↦ vec3Cross (f q) (g q)) s := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, vec3Cross, WithLp.ofLp_toLp, cross_apply,
      Matrix.cons_val_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · dsimp only [Fin.mk_one, Fin.isValue, vec3Cross, WithLp.ofLp_toLp, cross_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · dsimp only [Fin.reduceFinMk, Fin.isValue, vec3Cross, WithLp.ofLp_toLp, cross_apply,
      Matrix.cons_val]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

end VectorCalculus

section ReflectionAndVortexPDE

/-- Reflection `(x₁, x₂, x₃) ↦ (-x₁, x₂, x₃)` across the plane `x₁ = 0` sending a vortex curve
`X(s, t)` to its symmetric antiparallel partner `Y(s, t)`. -/
def reflectX1 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (-v 0) (v 1) (v 2)

lemma reflectX1_def (v : EuclideanSpace ℝ (Fin 3)) :
    reflectX1 v = vec3Mk (-v 0) (v 1) (v 2) := by rfl

@[simp]
lemma reflectX1_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : reflectX1 v 0 = -v 0 := by rfl

@[simp]
lemma reflectX1_apply_one (v : EuclideanSpace ℝ (Fin 3)) : reflectX1 v 1 = v 1 := by rfl

@[simp]
lemma reflectX1_apply_two (v : EuclideanSpace ℝ (Fin 3)) : reflectX1 v 2 = v 2 := by rfl

@[simp]
lemma reflectX1_reflectX1 (v : EuclideanSpace ℝ (Fin 3)) : reflectX1 (reflectX1 v) = v := by
  apply vec3_ext <;> simp

@[simp]
lemma reflectX1_zero : reflectX1 0 = 0 := by
  apply vec3_ext <;> simp

lemma reflectX1_add (u v : EuclideanSpace ℝ (Fin 3)) :
    reflectX1 (u + v) = reflectX1 u + reflectX1 v := by
  apply vec3_ext <;> simp [neg_add_rev, add_comm]

lemma reflectX1_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    reflectX1 (u - v) = reflectX1 u - reflectX1 v := by
  apply vec3_ext <;> simp [sub_eq_add_neg, add_comm]

@[simp]
lemma reflectX1_neg (v : EuclideanSpace ℝ (Fin 3)) : reflectX1 (-v) = -reflectX1 v := by
  apply vec3_ext <;> simp

@[simp]
lemma reflectX1_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reflectX1 (c • v) = c • reflectX1 v := by
  apply vec3_ext <;> simp

@[simp]
lemma norm_reflectX1 (v : EuclideanSpace ℝ (Fin 3)) : ‖reflectX1 v‖ = ‖v‖ := by
  have hsq : ‖reflectX1 v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [norm_sq_vec3, reflectX1_apply_zero, reflectX1_apply_one, reflectX1_apply_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Cross product with `e₁` is invariant under reflection across `x₁ = 0`. -/
@[simp]
lemma vec3Cross_reflectX1_e₁ (v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (reflectX1 v) e₁ = vec3Cross v e₁ := by
  apply vec3_ext <;> simp

@[simp]
lemma vec3Cross_e₁_reflectX1 (v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross e₁ (reflectX1 v) = vec3Cross e₁ v := by
  apply vec3_ext <;> simp

/-- `HasDerivAt` commutes with `reflectX1`. -/
lemma hasDerivAt_reflectX1 {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hγ : HasDerivAt γ γ' s) :
    HasDerivAt (fun q ↦ reflectX1 (γ q)) (reflectX1 γ') s :=
  hasDerivAt_vec3Mk (hasDerivAt_vec3_apply hγ 0).neg
    (hasDerivAt_vec3_apply hγ 1) (hasDerivAt_vec3_apply hγ 2)

lemma deriv_reflectX1 {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun q ↦ reflectX1 (γ q)) s = reflectX1 (deriv γ s) :=
  (hasDerivAt_reflectX1 hγ.hasDerivAt).deriv

/-- Rescaled local self-induction binormal velocity `(X_s(s) ∧ X_{ss}(s)) / ‖X_s(s)‖³` of a spatial
curve `X : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def liaVelocity (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (‖deriv X s‖ ^ 3)⁻¹ • vec3Cross (deriv X s) (deriv (deriv X) s)

lemma liaVelocity_def (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    liaVelocity X s = (‖deriv X s‖ ^ 3)⁻¹ • vec3Cross (deriv X s) (deriv (deriv X) s) := by rfl

@[simp]
lemma inner_deriv_liaVelocity (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    inner ℝ (deriv X s) (liaVelocity X s) = 0 := by
  simp [liaVelocity_def, real_inner_smul_right]

/-- Regularized antiparallel interaction scalar factor `ε x₁ / (x₁² + r_c²)`. -/
noncomputable def interactionFactor (ε r_c x₁ : ℝ) : ℝ :=
  ε * x₁ / (x₁ ^ 2 + r_c ^ 2)

lemma interactionFactor_def (ε r_c x₁ : ℝ) :
    interactionFactor ε r_c x₁ = ε * x₁ / (x₁ ^ 2 + r_c ^ 2) := by rfl

@[simp]
lemma interactionFactor_zero_eps (r_c x₁ : ℝ) : interactionFactor 0 r_c x₁ = 0 := by
  simp [interactionFactor_def]

@[simp]
lemma interactionFactor_zero_x (ε r_c : ℝ) : interactionFactor ε r_c 0 = 0 := by
  simp [interactionFactor_def]

@[simp]
lemma interactionFactor_neg_x (ε r_c x₁ : ℝ) :
    interactionFactor ε r_c (-x₁) = -interactionFactor ε r_c x₁ := by
  simp [interactionFactor_def]
  ring

/-- Regularized antiparallel interaction velocity
`- (ε x₁(s) / (x₁(s)² + r_c²)) (X_s(s) ∧ e₁) / ‖X_s(s)‖` acting on the filament `X`. -/
noncomputable def interactionVelocity (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  -(interactionFactor ε r_c (X s 0) / ‖deriv X s‖) • vec3Cross (deriv X s) e₁

lemma interactionVelocity_def (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionVelocity ε r_c X s =
      -(interactionFactor ε r_c (X s 0) / ‖deriv X s‖) • vec3Cross (deriv X s) e₁ := by rfl

@[simp]
lemma interactionVelocity_zero_eps (r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionVelocity 0 r_c X s = 0 := by
  simp [interactionVelocity_def]

@[simp]
lemma interactionVelocity_apply_zero (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionVelocity ε r_c X s 0 = 0 := by
  simp [interactionVelocity_def]

@[simp]
lemma inner_deriv_interactionVelocity (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    inner ℝ (deriv X s) (interactionVelocity ε r_c X s) = 0 := by
  simp [interactionVelocity_def, real_inner_smul_right]

/-- Right-hand side `(X_s ∧ X_{ss}) / ‖X_s‖³ - (ε x₁ / (x₁² + r_c²)) (X_s ∧ e₁) / ‖X_s‖` of the
main antiparallel vortex filament equation (`\label{eq:main_equation}`). -/
noncomputable def antiparallelFilamentRHS (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  liaVelocity X s + interactionVelocity ε r_c X s

lemma antiparallelFilamentRHS_def (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    antiparallelFilamentRHS ε r_c X s = liaVelocity X s + interactionVelocity ε r_c X s := by rfl

@[simp]
lemma antiparallelFilamentRHS_zero_eps (r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    antiparallelFilamentRHS 0 r_c X s = liaVelocity X s := by
  simp [antiparallelFilamentRHS_def]

@[simp]
lemma antiparallelFilamentRHS_apply_zero (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    antiparallelFilamentRHS ε r_c X s 0 = liaVelocity X s 0 := by
  simp [antiparallelFilamentRHS_def]

@[simp]
lemma inner_deriv_antiparallelFilamentRHS (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    inner ℝ (deriv X s) (antiparallelFilamentRHS ε r_c X s) = 0 := by
  simp [antiparallelFilamentRHS_def, inner_add_right]

/-- Pointwise satisfaction at `(s, t)` of the main antiparallel vortex filament PDE
`∂_t X(s, t) = (X_s ∧ X_{ss}) / ‖X_s‖³ - (ε x₁ / (x₁² + r_c²)) (X_s ∧ e₁) / ‖X_s‖`
(`\label{eq:main_equation}`). -/
def SatisfiesAntiparallelVortexPDE (ε r_c : ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : Prop :=
  deriv (fun τ ↦ X s τ) t = antiparallelFilamentRHS ε r_c (fun q ↦ X q t) s

@[simp]
lemma satisfiesAntiparallelVortexPDE_iff (ε r_c : ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    SatisfiesAntiparallelVortexPDE ε r_c X s t ↔
      deriv (fun τ ↦ X s τ) t = antiparallelFilamentRHS ε r_c (fun q ↦ X q t) s := by rfl

/-- Time-independent stretched tangent-modulus invariant
`L₀(s) = ‖X_s(s, 0)‖ (x₁(s, 0)² + r_c²)^{ε / 2}` associated with an initial curve `X₀`
(`\label{eq:arclength}`). -/
noncomputable def initialStretchedModulus (ε r_c : ℝ)
    (X₀ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  ‖deriv X₀ s‖ * (X₀ s 0 ^ 2 + r_c ^ 2) ^ (ε / 2)

lemma initialStretchedModulus_def (ε r_c : ℝ)
    (X₀ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    initialStretchedModulus ε r_c X₀ s =
      ‖deriv X₀ s‖ * (X₀ s 0 ^ 2 + r_c ^ 2) ^ (ε / 2) := by rfl

end ReflectionAndVortexPDE

end Papers.arxiv_2305_08613

end
