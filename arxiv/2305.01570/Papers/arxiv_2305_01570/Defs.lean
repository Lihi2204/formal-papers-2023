module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Frameworks of Triangles and Parallelograms

This file establishes the foundational definitions and basic planar geometry API for
Grasegger and Legerský's *Flexibility and rigidity of frameworks consisting of triangles and
parallelograms* (`arXiv:2305.01570v2`):

* 2D determinant `det2`, coordinate helpers (`inner_fin2`, `norm_sq_fin2`, `fin2_ext`), and planar
  rotation isometries `rot2D` on `EuclideanSpace ℝ (Fin 2)`.
* Framework placements, parallelogram placements, continuous flexes, and infinitesimal flexes
  built on `SimpleGraph`, `EuclideanGeometry.AreFrameworkEquivalent`,
  `EuclideanGeometry.AreFrameworkCongruent`, `EuclideanGeometry.infinitesimalFlexSubmodule`,
  `EuclideanGeometry.trivialFlexSubmodule`, and `EuclideanGeometry.IsInfinitesimallyRigid`.
* Triangle relation `TriRel`, opposite-in-4-cycle relation `ParRel`, and angle-preserving
  classes `APClass` (Definition 1.1).
* Walk sums `walkClassSum` over an angle-preserving class and walk-independence
  `IsWalkIndependent` (Definition 1.4).
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

/-! ### Planar Geometry Helpers on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarGeometry

/-- The 2D signed area / determinant $\det(u, v) = u_0 v_1 - u_1 v_0$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

theorem det2_def (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp] theorem det2_self (u : EuclideanSpace ℝ (Fin 2)) : det2 u u = 0 := by
  simp only [det2_def]; ring

theorem det2_swap (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = -det2 v u := by
  simp only [det2_def]; ring

@[simp] theorem det2_zero_left (v : EuclideanSpace ℝ (Fin 2)) : det2 0 v = 0 := by
  simp [det2_def]

@[simp] theorem det2_zero_right (u : EuclideanSpace ℝ (Fin 2)) : det2 u 0 = 0 := by
  simp [det2_def]

@[simp] theorem det2_neg_left (u v : EuclideanSpace ℝ (Fin 2)) : det2 (-u) v = -det2 u v := by
  simp only [det2_def, PiLp.neg_apply]; ring

@[simp] theorem det2_neg_right (u v : EuclideanSpace ℝ (Fin 2)) : det2 u (-v) = -det2 u v := by
  simp only [det2_def, PiLp.neg_apply]; ring

theorem det2_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2_def, PiLp.add_apply]; ring

theorem det2_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp only [det2_def, PiLp.add_apply]; ring

theorem det2_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2_def, PiLp.sub_apply]; ring

theorem det2_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp only [det2_def, PiLp.sub_apply]; ring

@[simp] theorem det2_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 (c • u) v = c * det2 u v := by
  simp only [det2_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp] theorem det2_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u (c • v) = c * det2 u v := by
  simp only [det2_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Coordinate expansion of the real inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Coordinate expansion of the squared norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

/-- Extensionality for vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Relation between `det2` and the 90-degree rotation `EuclideanGeometry.planarRotationMotion`. -/
theorem inner_planarRotationMotion_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanGeometry.planarRotationMotion u, v⟫_ℝ = det2 u v := by
  rw [inner_fin2, EuclideanGeometry.planarRotationMotion_apply_zero,
    EuclideanGeometry.planarRotationMotion_apply_one, det2_def]
  ring

theorem inner_planarRotationMotion_right (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, EuclideanGeometry.planarRotationMotion v⟫_ℝ = -det2 u v := by
  rw [real_inner_comm, inner_planarRotationMotion_left, det2_swap]

@[simp] theorem planarRotationMotion_zero :
    EuclideanGeometry.planarRotationMotion 0 = 0 := by
  apply fin2_ext <;> simp [EuclideanGeometry.planarRotationMotion_apply_zero,
    EuclideanGeometry.planarRotationMotion_apply_one]

theorem planarRotationMotion_add (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRotationMotion (u + v) =
      EuclideanGeometry.planarRotationMotion u + EuclideanGeometry.planarRotationMotion v := by
  apply fin2_ext
  · simp [EuclideanGeometry.planarRotationMotion_apply_zero]; ring
  · simp [EuclideanGeometry.planarRotationMotion_apply_one]

theorem planarRotationMotion_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRotationMotion (u - v) =
      EuclideanGeometry.planarRotationMotion u - EuclideanGeometry.planarRotationMotion v := by
  apply fin2_ext
  · simp [EuclideanGeometry.planarRotationMotion_apply_zero]; ring
  · simp [EuclideanGeometry.planarRotationMotion_apply_one]

theorem planarRotationMotion_neg (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRotationMotion (-u) = -EuclideanGeometry.planarRotationMotion u := by
  apply fin2_ext <;> simp [EuclideanGeometry.planarRotationMotion_apply_zero,
    EuclideanGeometry.planarRotationMotion_apply_one]

theorem planarRotationMotion_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRotationMotion (c • u) =
      c • EuclideanGeometry.planarRotationMotion u := by
  apply fin2_ext <;> simp [EuclideanGeometry.planarRotationMotion_apply_zero,
    EuclideanGeometry.planarRotationMotion_apply_one]

@[simp] theorem norm_planarRotationMotion (u : EuclideanSpace ℝ (Fin 2)) :
    ‖EuclideanGeometry.planarRotationMotion u‖ = ‖u‖ := by
  have hsq : ‖EuclideanGeometry.planarRotationMotion u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2, EuclideanGeometry.planarRotationMotion_apply_zero,
      EuclideanGeometry.planarRotationMotion_apply_one]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem planarRotationMotion_eq_zero_iff (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRotationMotion u = 0 ↔ u = 0 := by
  rw [← norm_eq_zero, norm_planarRotationMotion, norm_eq_zero]

/-- Two vectors in $\mathbb{R}^2$ have zero determinant iff they are linearly dependent. -/
theorem det2_eq_zero_iff_exists_smul {u v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    det2 u v = 0 ↔ ∃ c : ℝ, u = c • v := by
  constructor
  · intro h
    rw [det2_def] at h
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        exact hv (fin2_ext hv0 hv1)
      refine ⟨u 1 / v 1, fin2_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, hv0, mul_zero]
        have h0 : u 0 * v 1 = 0 := by rw [hv0, mul_zero, sub_zero] at h; exact h
        exact (mul_eq_zero.mp h0).resolve_right hv1
      · simp only [PiLp.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (u 1) hv1).symm
    · refine ⟨u 0 / v 0, fin2_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (u 0) hv0).symm
      · simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [hv0]
        linarith
  · rintro ⟨c, rfl⟩
    simp

/-- A vector $w \in \mathbb{R}^2$ is orthogonal to a nonzero vector $v$ iff $w = \alpha R v$. -/
theorem inner_eq_zero_iff_exists_smul_rot {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ⟪v, w⟫_ℝ = 0 ↔ ∃ α : ℝ, w = α • EuclideanGeometry.planarRotationMotion v := by
  have hRne : EuclideanGeometry.planarRotationMotion v ≠ 0 := by
    intro h0
    exact hv ((planarRotationMotion_eq_zero_iff v).mp h0)
  have hdet : det2 w (EuclideanGeometry.planarRotationMotion v) = ⟪v, w⟫_ℝ := by
    rw [det2_def, EuclideanGeometry.planarRotationMotion_apply_zero,
      EuclideanGeometry.planarRotationMotion_apply_one, inner_fin2]
    ring
  rw [← hdet, det2_eq_zero_iff_exists_smul hRne]

/-- Nonzero determinant characterizes linear independence of two vectors in $\mathbb{R}^2$. -/
theorem det2_ne_zero_iff_linearIndependent (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hdet g hg i
    have h0 : g 0 * u 0 + g 1 * v 0 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
      simpa [Fin.sum_univ_two] using this
    have h1 : g 0 * u 1 + g 1 * v 1 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hg
      simpa [Fin.sum_univ_two] using this
    rw [det2_def] at hdet
    fin_cases i
    · have : g 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
      exact (mul_eq_zero.mp this).resolve_right hdet
    · have : g 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
      exact (mul_eq_zero.mp this).resolve_right hdet
  · intro hli hdet
    by_cases hv : v = 0
    · have h1 := hli ![0, 1] (by simp [Fin.sum_univ_two, hv]) 1
      simp at h1
    · rcases (det2_eq_zero_iff_exists_smul hv).mp hdet with ⟨c, rfl⟩
      have h0 := hli ![1, -c] (by ext i; simp [Fin.sum_univ_two]) 0
      simp at h0

/-- Counterclockwise rotation by angle $\theta$ on $\mathbb{R}^2$ as a linear isometry
equivalence. -/
@[nolint defsWithUnderscore]
noncomputable def rot2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[Real.cos θ * x 0 - Real.sin θ * x 1,
                Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by apply fin2_ext <;> simp <;> ring
  map_smul' c x := by apply fin2_ext <;> simp <;> ring
  invFun x := !₂[Real.cos θ * x 0 + Real.sin θ * x 1,
                 -Real.sin θ * x 0 + Real.cos θ * x 1]
  left_inv x := by
    have hcs := Real.cos_sq_add_sin_sq θ
    apply fin2_ext
    · simp; linear_combination x 0 * hcs
    · simp; linear_combination x 1 * hcs
  right_inv x := by
    have hcs := Real.cos_sq_add_sin_sq θ
    apply fin2_ext
    · simp; linear_combination x 0 * hcs
    · simp; linear_combination x 1 * hcs
  norm_map' x := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hsq : ‖(!₂[Real.cos θ * x 0 - Real.sin θ * x 1,
                    Real.sin θ * x 0 + Real.cos θ * x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem rot2D_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by rfl

@[simp] theorem rot2D_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

theorem rot2D_eq_cos_smul_add_sin_smul (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x = Real.cos θ • x + Real.sin θ • EuclideanGeometry.planarRotationMotion x := by
  apply fin2_ext
  · simp [EuclideanGeometry.planarRotationMotion_apply_zero]; ring
  · simp [EuclideanGeometry.planarRotationMotion_apply_one]; ring

@[simp] theorem rot2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D 0 x = x := by
  apply fin2_ext <;> simp

theorem rot2D_add (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D (θ₁ + θ₂) x = rot2D θ₁ (rot2D θ₂ x) := by
  apply fin2_ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem rot2D_comm (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ₁ (rot2D θ₂ x) = rot2D θ₂ (rot2D θ₁ x) := by
  rw [← rot2D_add, add_comm, rot2D_add]

@[simp] theorem rot2D_symm_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rot2D θ).symm x = rot2D (-θ) x := by
  apply (rot2D θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← rot2D_add, add_neg_cancel, rot2D_zero]

theorem rot2D_pow_iterate (θ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rot2D θ)^[k] x = rot2D (k * θ) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← rot2D_add]
    have harg : θ + (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [harg]

theorem continuous_rot2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : ℝ ↦ rot2D θ x) := by
  simp_rw [rot2D_eq_cos_smul_add_sin_smul]
  exact (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

theorem hasDerivAt_rot2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ rot2D t x) (EuclideanGeometry.planarRotationMotion x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t • x) ((-Real.sin 0) • x) 0 :=
    (Real.hasDerivAt_cos 0).smul_const x
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • EuclideanGeometry.planarRotationMotion x)
      ((Real.cos 0) • EuclideanGeometry.planarRotationMotion x) 0 :=
    (Real.hasDerivAt_sin 0).smul_const (EuclideanGeometry.planarRotationMotion x)
  have h3 : HasDerivAt
      (fun t : ℝ ↦ Real.cos t • x + Real.sin t • EuclideanGeometry.planarRotationMotion x)
      ((-Real.sin 0) • x + (Real.cos 0) • EuclideanGeometry.planarRotationMotion x) 0 :=
    h1.add h2
  simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] at h3
  have heq : (fun t : ℝ ↦ rot2D t x) =
      (fun t : ℝ ↦ Real.cos t • x + Real.sin t • EuclideanGeometry.planarRotationMotion x) :=
    funext (fun t ↦ rot2D_eq_cos_smul_add_sin_smul t x)
  rw [heq]
  exact h3

theorem det2_rot2D (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 (rot2D θ u) (rot2D θ v) = det2 u v := by
  simp only [det2_def, rot2D_apply_zero, rot2D_apply_one]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (u 0 * v 1 - u 1 * v 0) * hcs

theorem inner_rot2D_left_sub (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rot2D θ x - x‖ ^ 2 = 2 * (1 - Real.cos θ) * ‖x‖ ^ 2 := by
  rw [norm_sq_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply, rot2D_apply_zero, rot2D_apply_one]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs

/-- If $\cos \theta \neq 1$, then $\Theta(\theta) - I$ is invertible on $\mathbb{R}^2$. -/
theorem rot2D_sub_id_injective {θ : ℝ} (hcos : Real.cos θ ≠ 1) :
    Function.Injective (fun x ↦ rot2D θ x - x) := by
  intro x y hxy
  have hsub : rot2D θ (x - y) - (x - y) = 0 := by
    rw [map_sub]
    have h0 : (rot2D θ x - x) - (rot2D θ y - y) = 0 := sub_eq_zero.mpr hxy
    rw [← h0]
    abel
  have hsq := inner_rot2D_left_sub θ (x - y)
  rw [hsub, norm_zero, zero_pow two_ne_zero] at hsq
  have hne : 2 * (1 - Real.cos θ) ≠ 0 := by
    intro h
    apply hcos
    linarith
  have hnorm : ‖x - y‖ ^ 2 = 0 := (mul_eq_zero.mp hsq.symm).resolve_left hne
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- For any $n \ge 2$ and $x \in \mathbb{R}^2$, the barycenter of the $\mathcal{C}_n$-orbit of
$x$ is zero: $\sum_{j=0}^{n-1} \Theta(2\pi j / n) x = 0$. -/
theorem sum_rot2D_two_pi_div_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin n, rot2D (2 * Real.pi * (j : ℝ) / (n : ℝ)) x = 0 := by
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  set S : EuclideanSpace ℝ (Fin 2) :=
    ∑ j : Fin n, rot2D (2 * Real.pi * (j : ℝ) / (n : ℝ)) x
  have hrotS : rot2D θ S = S := by
    rw [map_sum]
    have h1 : ∀ j : Fin n,
        rot2D θ (rot2D (2 * Real.pi * (j : ℝ) / (n : ℝ)) x) =
          rot2D (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (n : ℝ)) x := by
      intro j
      rw [← rot2D_add]
      have harg : θ + 2 * Real.pi * (j : ℝ) / (n : ℝ) =
          2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (n : ℝ) := by
        simp only [θ]
        ring
      rw [harg]
    simp_rw [h1]
    have hsplit : ∑ j : Fin n, rot2D (2 * Real.pi * ((j : ℕ) + 1 : ℝ) / (n : ℝ)) x =
        ∑ k ∈ Finset.range n, rot2D (2 * Real.pi * ((k : ℝ) + 1) / (n : ℝ)) x :=
      Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ rot2D (2 * Real.pi * ((k : ℝ) + 1) / (n : ℝ)) x) n
    have hS' : S = ∑ k ∈ Finset.range n, rot2D (2 * Real.pi * (k : ℝ) / (n : ℝ)) x :=
      Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ rot2D (2 * Real.pi * (k : ℝ) / (n : ℝ)) x) n
    rw [hsplit, hS']
    have hn0 : n ≠ 0 := by omega
    have hlast : rot2D (2 * Real.pi * (n : ℝ) / (n : ℝ)) x =
        rot2D (2 * Real.pi * (0 : ℝ) / (n : ℝ)) x := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have harg : 2 * Real.pi * (n : ℝ) / (n : ℝ) = 2 * Real.pi := by field_simp [hnR]
      rw [harg]
      simp only [mul_zero, zero_div, rot2D_zero]
      apply fin2_ext <;> simp [Real.cos_two_pi, Real.sin_two_pi]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    have hm : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hm, hlast]
  have hcos : Real.cos θ ≠ 1 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    have hθ_pos : 0 < θ := div_pos (by positivity) hnR
    have hθ_lt : θ < 2 * Real.pi := by
      rw [div_lt_iff₀ hnR]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    intro h
    have hcos_lt : Real.cos θ < 1 := by
      by_cases hpi : θ ≤ Real.pi
      · have h0 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨hθ_pos.le, hpi⟩ hθ_pos
        simpa using h0
      · push Not at hpi
        have harg_pos : 0 < 2 * Real.pi - θ := by linarith
        have harg_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
        have h0 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨harg_pos.le, harg_le⟩ harg_pos
        rw [Real.cos_two_pi_sub, Real.cos_zero] at h0
        exact h0
    linarith
  have hsub : rot2D θ S - S = rot2D θ 0 - 0 := by simp [hrotS]
  exact rot2D_sub_id_injective hcos hsub

end PlanarGeometry

/-! ### Frameworks, Placements, Flexes, and Infinitesimal Flexes -/

section Frameworks

variable {V : Type*}

/-- A map $\rho : V_G \to \mathbb{R}^2$ is a placement (realization) of $G$ if adjacent
vertices are mapped to distinct points. -/
@[nolint defsWithUnderscore]
def IsPlacement (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ρ u ≠ ρ v

theorem isPlacement_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsPlacement G ρ = (∀ ⦃u v : V⦄, G.Adj u v → ρ u ≠ ρ v) := by rfl

theorem isPlacement_of_injective (G : SimpleGraph V) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective ρ) : IsPlacement G ρ :=
  fun _ _ hadj h ↦ G.ne_of_adj hadj (hinj h)

/-- A 3-cycle $(u, v, w, u)$ in $G$. -/
@[nolint defsWithUnderscore]
def IsThreeCycle (G : SimpleGraph V) (u v w : V) : Prop :=
  G.Adj u v ∧ G.Adj v w ∧ G.Adj w u

theorem isThreeCycle_def (G : SimpleGraph V) (u v w : V) :
    IsThreeCycle G u v w = (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) := by rfl

/-- Three vertices form a non-degenerate triangle under $\rho$ if they are not collinear. -/
@[nolint defsWithUnderscore]
def IsNonDegenerateTriangle (ρ : V → EuclideanSpace ℝ (Fin 2)) (u v w : V) : Prop :=
  det2 (ρ v - ρ u) (ρ w - ρ u) ≠ 0

theorem isNonDegenerateTriangle_def (ρ : V → EuclideanSpace ℝ (Fin 2)) (u v w : V) :
    IsNonDegenerateTriangle ρ u v w = (det2 (ρ v - ρ u) (ρ w - ρ u) ≠ 0) := by rfl

theorem IsNonDegenerateTriangle.rot {ρ : V → EuclideanSpace ℝ (Fin 2)} {u v w : V}
    (h : IsNonDegenerateTriangle ρ u v w) : IsNonDegenerateTriangle ρ v w u := by
  rw [isNonDegenerateTriangle_def] at h ⊢
  have heq : det2 (ρ w - ρ v) (ρ u - ρ v) = det2 (ρ v - ρ u) (ρ w - ρ u) := by
    simp only [det2_def, PiLp.sub_apply]; ring
  rwa [heq]

theorem IsNonDegenerateTriangle.swap {ρ : V → EuclideanSpace ℝ (Fin 2)} {u v w : V}
    (h : IsNonDegenerateTriangle ρ u v w) : IsNonDegenerateTriangle ρ u w v := by
  rw [isNonDegenerateTriangle_def] at h ⊢
  rw [det2_swap]
  exact neg_ne_zero.mpr h

/-- A 4-cycle $(u, v, w, z, u)$ subgraph in $G$ (four distinct vertices with cyclic edges). -/
@[nolint defsWithUnderscore]
def IsFourCycle (G : SimpleGraph V) (u v w z : V) : Prop :=
  u ≠ w ∧ v ≠ z ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z u

theorem isFourCycle_def (G : SimpleGraph V) (u v w z : V) :
    IsFourCycle G u v w z =
      (u ≠ w ∧ v ≠ z ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z u) := by rfl

theorem IsFourCycle.rot {G : SimpleGraph V} {u v w z : V} (h : IsFourCycle G u v w z) :
    IsFourCycle G v w z u :=
  ⟨h.2.1, h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1⟩

theorem IsFourCycle.rev {G : SimpleGraph V} {u v w z : V} (h : IsFourCycle G u v w z) :
    IsFourCycle G u z w v :=
  ⟨h.1, h.2.1.symm, h.2.2.2.2.2.symm, h.2.2.2.2.1.symm, h.2.2.2.1.symm, h.2.2.1.symm⟩

/-- An induced 4-cycle $(u, v, w, z, u)$ in $G$: a 4-cycle with neither diagonal present. -/
@[nolint defsWithUnderscore]
def IsInducedFourCycle (G : SimpleGraph V) (u v w z : V) : Prop :=
  IsFourCycle G u v w z ∧ ¬G.Adj u w ∧ ¬G.Adj v z

theorem isInducedFourCycle_def (G : SimpleGraph V) (u v w z : V) :
    IsInducedFourCycle G u v w z = (IsFourCycle G u v w z ∧ ¬G.Adj u w ∧ ¬G.Adj v z) := by rfl

theorem IsInducedFourCycle.rot {G : SimpleGraph V} {u v w z : V}
    (h : IsInducedFourCycle G u v w z) : IsInducedFourCycle G v w z u :=
  ⟨h.1.rot, h.2.2, fun hadj ↦ h.2.1 hadj.symm⟩

theorem IsInducedFourCycle.rev {G : SimpleGraph V} {u v w z : V}
    (h : IsInducedFourCycle G u v w z) : IsInducedFourCycle G u z w v :=
  ⟨h.1.rev, h.2.1, fun hadj ↦ h.2.2 hadj.symm⟩

/-- A 4-cycle $(u, v, w, z, u)$ forms a non-degenerate parallelogram under $\rho$ if
$\rho(v) - \rho(u) = \rho(w) - \rho(z)$ and its vertices are not collinear. -/
@[nolint defsWithUnderscore]
def IsNonDegenerateParallelogram (ρ : V → EuclideanSpace ℝ (Fin 2)) (u v w z : V) : Prop :=
  ρ v - ρ u = ρ w - ρ z ∧ det2 (ρ v - ρ u) (ρ z - ρ u) ≠ 0

theorem isNonDegenerateParallelogram_def (ρ : V → EuclideanSpace ℝ (Fin 2)) (u v w z : V) :
    IsNonDegenerateParallelogram ρ u v w z =
      (ρ v - ρ u = ρ w - ρ z ∧ det2 (ρ v - ρ u) (ρ z - ρ u) ≠ 0) := by rfl

theorem IsNonDegenerateParallelogram.other_sides {ρ : V → EuclideanSpace ℝ (Fin 2)}
    {u v w z : V} (h : IsNonDegenerateParallelogram ρ u v w z) :
    ρ w - ρ v = ρ z - ρ u := by
  have h2 : (ρ v - ρ u) - (ρ w - ρ z) = 0 := sub_eq_zero.mpr h.1
  have h3 : (ρ w - ρ v) - (ρ z - ρ u) = -((ρ v - ρ u) - (ρ w - ρ z)) := by abel
  rw [h2, neg_zero] at h3
  exact sub_eq_zero.mp h3

theorem IsNonDegenerateParallelogram.rot {ρ : V → EuclideanSpace ℝ (Fin 2)}
    {u v w z : V} (h : IsNonDegenerateParallelogram ρ u v w z) :
    IsNonDegenerateParallelogram ρ v w z u := by
  refine ⟨h.other_sides, ?_⟩
  rw [h.other_sides]
  have hdet : det2 (ρ z - ρ u) (ρ u - ρ v) = det2 (ρ v - ρ u) (ρ z - ρ u) := by
    simp only [det2_def, PiLp.sub_apply]; ring
  rw [hdet]
  exact h.2

/-- A parallelogram placement of $G$ is an injective placement such that every induced 4-cycle
forms a non-degenerate parallelogram. -/
@[nolint defsWithUnderscore]
def IsParallelogramPlacement (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Injective ρ ∧
    ∀ u v w z : V, IsInducedFourCycle G u v w z → IsNonDegenerateParallelogram ρ u v w z

theorem isParallelogramPlacement_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsParallelogramPlacement G ρ =
      (Function.Injective ρ ∧
        ∀ u v w z : V, IsInducedFourCycle G u v w z → IsNonDegenerateParallelogram ρ u v w z) := by
  rfl

theorem IsParallelogramPlacement.isPlacement {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (h : IsParallelogramPlacement G ρ) :
    IsPlacement G ρ :=
  isPlacement_of_injective G h.1

/-- A continuous flex of a framework $(G, \rho)$ on $[0, \varepsilon)$ in the product topology on
$V \to \mathbb{R}^2$. -/
structure ContinuousFlex (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) where
  /-- Right endpoint $\varepsilon > 0$ of the parameter interval $[0, \varepsilon)$. -/
  ε : ℝ
  /-- Positivity of $\varepsilon$. -/
  ε_pos : 0 < ε
  /-- The continuous family of placements $t \mapsto \rho_t$. -/
  path : ℝ → V → EuclideanSpace ℝ (Fin 2)
  /-- Continuity of $t \mapsto \rho_t$ on $[0, \varepsilon)$. -/
  continuousOn_path : ContinuousOn path (Set.Ico 0 ε)
  /-- Initial condition $\rho_0 = \rho$. -/
  path_zero : path 0 = ρ
  /-- Each $\rho_t$ is a placement of $G$. -/
  isPlacement : ∀ t ∈ Set.Ico 0 ε, IsPlacement G (path t)
  /-- Each $(G, \rho_t)$ is equivalent to $(G, \rho)$. -/
  equivalent : ∀ t ∈ Set.Ico 0 ε, EuclideanGeometry.AreFrameworkEquivalent G ρ (path t)

attribute [nolint defsWithUnderscore] ContinuousFlex.ε ContinuousFlex.path

/-- A continuous flex is non-trivial if $\rho_t$ is not congruent to $\rho$ for all
$t \in (0, \varepsilon)$. -/
@[nolint defsWithUnderscore]
def ContinuousFlex.IsNontrivial {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (f : ContinuousFlex G ρ) : Prop :=
  ∀ t ∈ Set.Ioo 0 f.ε, ¬EuclideanGeometry.AreFrameworkCongruent ρ (f.path t)

theorem ContinuousFlex.isNontrivial_def {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (f : ContinuousFlex G ρ) :
    f.IsNontrivial =
      (∀ t ∈ Set.Ioo 0 f.ε, ¬EuclideanGeometry.AreFrameworkCongruent ρ (f.path t)) := by rfl

/-- A framework $(G, \rho)$ is (continuously) flexible if it admits a non-trivial continuous
flex. -/
@[nolint defsWithUnderscore]
def IsFlexible (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ f : ContinuousFlex G ρ, f.IsNontrivial

theorem isFlexible_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsFlexible G ρ = (∃ f : ContinuousFlex G ρ, f.IsNontrivial) := by rfl

/-- A framework $(G, \rho)$ is rigid if it is not continuously flexible. -/
@[nolint defsWithUnderscore]
def IsRigid (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬IsFlexible G ρ

theorem isRigid_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsRigid G ρ = ¬IsFlexible G ρ := by rfl

/-- A framework $(G, \rho)$ is infinitesimally flexible if it is not infinitesimally rigid
in the canonical sense of `EuclideanGeometry.IsInfinitesimallyRigid`. -/
@[nolint defsWithUnderscore]
def IsInfinitesimallyFlexible (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬EuclideanGeometry.IsInfinitesimallyRigid G ρ

theorem isInfinitesimallyFlexible_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsInfinitesimallyFlexible G ρ = ¬EuclideanGeometry.IsInfinitesimallyRigid G ρ := by rfl

/-- A framework is infinitesimally flexible iff it admits an infinitesimal flex not in the
trivial flex submodule. -/
theorem isInfinitesimallyFlexible_iff_exists (G : SimpleGraph V)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsInfinitesimallyFlexible G ρ ↔
      ∃ φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ,
        φ ∉ EuclideanGeometry.trivialFlexSubmodule ρ := by
  rw [isInfinitesimallyFlexible_def, EuclideanGeometry.isInfinitesimallyRigid_iff,
    ← EuclideanGeometry.infinitesimalFlexSubmodule_def]
  have hle : EuclideanGeometry.trivialFlexSubmodule ρ ≤
      EuclideanGeometry.infinitesimalFlexSubmodule G ρ :=
    EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G ρ
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hall hle)
  · rintro ⟨φ, hφ_mem, hφ_nontriv⟩ heq
    rw [heq] at hφ_mem
    exact hφ_nontriv hφ_mem

/-- In $\mathbb{R}^2$, trivial infinitesimal flexes are precisely maps of the form
$v \mapsto \alpha R \rho(v) + b$. -/
theorem mem_trivialFlexSubmodule_plane_iff {ρ φ : V → EuclideanSpace ℝ (Fin 2)} :
    φ ∈ EuclideanGeometry.trivialFlexSubmodule ρ ↔
      ∃ (α : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
        ∀ v : V, φ v = α • EuclideanGeometry.planarRotationMotion (ρ v) + b := by
  rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff]
  constructor
  · rintro ⟨f, hf, hcomp⟩
    rw [EuclideanGeometry.isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const] at hf
    rcases hf with ⟨A, hA, b, hAb⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have h00 : A e0 0 = 0 := by
      have h := hA.inner_self_eq_zero e0
      rw [inner_fin2] at h
      simpa [e0] using h
    have h11 : A e1 1 = 0 := by
      have h := hA.inner_self_eq_zero e1
      rw [inner_fin2] at h
      simpa [e1] using h
    have h01 : A e0 1 + A e1 0 = 0 := by
      have h := hA e0 e1
      rw [inner_fin2, inner_fin2] at h
      simpa [e0, e1] using h
    refine ⟨A e0 1, b, fun v ↦ ?_⟩
    have hv : ρ v = (ρ v 0) • e0 + (ρ v 1) • e1 := by
      apply fin2_ext <;> simp [e0, e1]
    have hAv : A (ρ v) = (A e0 1) • EuclideanGeometry.planarRotationMotion (ρ v) := by
      have hA_eq : A (ρ v) = (ρ v 0) • A e0 + (ρ v 1) • A e1 := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
      rw [hA_eq]
      apply fin2_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h00, mul_zero, zero_add,
          EuclideanGeometry.planarRotationMotion_apply_zero]
        linear_combination (ρ v 1) * h01
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h11, mul_zero, add_zero,
          EuclideanGeometry.planarRotationMotion_apply_one]
        ring
    have hfv : f (ρ v) = φ v := congrFun hcomp v
    rw [← hfv, hAb (ρ v), hAv]
  · rintro ⟨α, b, hφ⟩
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ α • EuclideanGeometry.planarRotationMotion x + b
    refine ⟨f, ?_, funext (fun v ↦ (hφ v).symm)⟩
    rw [EuclideanGeometry.isInfinitesimalRigidMotion_iff]
    intro x y
    have hsub : f x - f y = α • EuclideanGeometry.planarRotationMotion (x - y) := by
      simp only [f]
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← planarRotationMotion_sub]
    rw [hsub, real_inner_smul_left, inner_planarRotationMotion_left, det2_self, mul_zero]

end Frameworks

/-! ### Angle-Preserving Classes (Definition 1.1) -/

section APClasses

variable {V : Type*}

/-- Two edges of $G$ are in relation $\triangle$ (`TriRel`) if they belong to a common 3-cycle
subgraph of $G$. -/
@[nolint defsWithUnderscore]
def TriRel (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) : Prop :=
  ∃ u v w : V, IsThreeCycle G u v w ∧
    (e₁.1 = s(u, v) ∨ e₁.1 = s(v, w) ∨ e₁.1 = s(w, u)) ∧
    (e₂.1 = s(u, v) ∨ e₂.1 = s(v, w) ∨ e₂.1 = s(w, u))

theorem triRel_def (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    TriRel G e₁ e₂ =
      (∃ u v w : V, IsThreeCycle G u v w ∧
        (e₁.1 = s(u, v) ∨ e₁.1 = s(v, w) ∨ e₁.1 = s(w, u)) ∧
        (e₂.1 = s(u, v) ∨ e₂.1 = s(v, w) ∨ e₂.1 = s(w, u))) := by rfl

theorem TriRel.symm {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : TriRel G e₁ e₂) :
    TriRel G e₂ e₁ := by
  rcases h with ⟨u, v, w, htri, h1, h2⟩
  exact ⟨u, v, w, htri, h2, h1⟩

/-- Two edges of $G$ are in relation $\square$ (`ParRel`) if they are opposite edges of a
4-cycle subgraph of $G$. -/
@[nolint defsWithUnderscore]
def ParRel (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) : Prop :=
  ∃ u v w z : V, IsFourCycle G u v w z ∧ e₁.1 = s(u, v) ∧ e₂.1 = s(w, z)

theorem parRel_def (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    ParRel G e₁ e₂ =
      (∃ u v w z : V, IsFourCycle G u v w z ∧ e₁.1 = s(u, v) ∧ e₂.1 = s(w, z)) := by rfl

theorem ParRel.symm {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : ParRel G e₁ e₂) :
    ParRel G e₂ e₁ := by
  rcases h with ⟨u, v, w, z, h4, h1, h2⟩
  exact ⟨w, z, u, v, h4.rot.rot, h2, h1⟩

/-- The reflexive-transitive closure $\sim$ of $\triangle \cup \square$ on $E_G$. -/
@[nolint defsWithUnderscore]
def APRel (G : SimpleGraph V) : G.edgeSet → G.edgeSet → Prop :=
  Relation.ReflTransGen (fun e₁ e₂ ↦ TriRel G e₁ e₂ ∨ ParRel G e₁ e₂)

theorem apRel_def (G : SimpleGraph V) :
    APRel G = Relation.ReflTransGen (fun e₁ e₂ ↦ TriRel G e₁ e₂ ∨ ParRel G e₁ e₂) := by rfl

theorem APRel.refl (G : SimpleGraph V) (e : G.edgeSet) : APRel G e e :=
  Relation.ReflTransGen.refl

theorem APRel.trans {G : SimpleGraph V} {e₁ e₂ e₃ : G.edgeSet}
    (h1 : APRel G e₁ e₂) (h2 : APRel G e₂ e₃) : APRel G e₁ e₃ :=
  Relation.ReflTransGen.trans h1 h2

theorem APRel.symm {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : APRel G e₁ e₂) :
    APRel G e₂ e₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (hstep.imp TriRel.symm ParRel.symm)) ih

theorem APRel.of_tri {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : TriRel G e₁ e₂) :
    APRel G e₁ e₂ :=
  Relation.ReflTransGen.single (Or.inl h)

theorem APRel.of_par {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : ParRel G e₁ e₂) :
    APRel G e₁ e₂ :=
  Relation.ReflTransGen.single (Or.inr h)

/-- The setoid on $E_G$ induced by `APRel G`. -/
@[nolint defsWithUnderscore]
def apSetoid (G : SimpleGraph V) : Setoid G.edgeSet where
  r := APRel G
  iseqv := ⟨APRel.refl G, APRel.symm, APRel.trans⟩

/-- The type of angle-preserving classes of $G$ (equivalence classes of `APRel G` on $E_G$). -/
@[nolint defsWithUnderscore]
def APClass (G : SimpleGraph V) : Type _ :=
  Quotient (apSetoid G)

/-- The angle-preserving class containing edge $e \in E_G$. -/
@[nolint defsWithUnderscore]
def apClassOf (G : SimpleGraph V) (e : G.edgeSet) : APClass G :=
  Quotient.mk (apSetoid G) e

theorem apClassOf_eq_iff {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    apClassOf G e₁ = apClassOf G e₂ ↔ APRel G e₁ e₂ :=
  Quotient.eq

theorem apClassOf_surjective (G : SimpleGraph V) : Function.Surjective (apClassOf G) :=
  Quotient.mk_surjective

/-- Any equivalence relation containing `TriRel` and `ParRel` is coarser than `APRel`. -/
theorem APRel.le_of_equiv {G : SimpleGraph V} {R : G.edgeSet → G.edgeSet → Prop}
    (hR : Equivalence R)
    (hTri : ∀ e₁ e₂, TriRel G e₁ e₂ → R e₁ e₂)
    (hPar : ∀ e₁ e₂, ParRel G e₁ e₂ → R e₁ e₂)
    {e₁ e₂ : G.edgeSet} (h : APRel G e₁ e₂) : R e₁ e₂ := by
  induction h with
  | refl => exact hR.refl _
  | tail _ hstep ih =>
    rcases hstep with ht | hp
    · exact hR.trans ih (hTri _ _ ht)
    · exact hR.trans ih (hPar _ _ hp)

/-- Convenience helper: angle-preserving class of an adjacent pair `(u, v)`. -/
@[nolint defsWithUnderscore]
def apClassOfAdj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : APClass G :=
  apClassOf G ⟨s(u, v), G.mem_edgeSet.mpr h⟩

theorem apClassOfAdj_def (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    apClassOfAdj G h = apClassOf G ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by rfl

theorem apClassOfAdj_eq_iff (G : SimpleGraph V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    apClassOfAdj G h₁ = apClassOfAdj G h₂ ↔
      APRel G ⟨s(u₁, v₁), G.mem_edgeSet.mpr h₁⟩ ⟨s(u₂, v₂), G.mem_edgeSet.mpr h₂⟩ :=
  apClassOf_eq_iff

theorem apClassOfAdj_symm (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    apClassOfAdj G h.symm = apClassOfAdj G h := by
  simp only [apClassOfAdj]
  congr 1
  exact Subtype.ext Sym2.eq_swap

end APClasses

/-! ### Walk Sums and Walk-Independence (Definition 1.4) -/

section WalkIndependence

variable {V : Type*}

/-- The sum $\sum_{(a, b) \in r \cap W} (\rho(b) - \rho(a))$ over all directed edges of a walk
$W$ in $G$ belonging to angle-preserving class $r$. -/
@[nolint defsWithUnderscore]
noncomputable def walkClassSum (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) : ∀ {u v : V}, G.Walk u v → EuclideanSpace ℝ (Fin 2)
  | _, _, .nil => 0
  | u, _, .cons (v := v) h W =>
    @ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ v - ρ u) 0 +
      walkClassSum G ρ r W

@[simp] theorem walkClassSum_nil (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) (u : V) :
    walkClassSum G ρ r (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by rfl

theorem walkClassSum_cons (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) {u v w : V} (h : G.Adj u v) (W : G.Walk v w) :
    walkClassSum G ρ r (SimpleGraph.Walk.cons h W) =
      @ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ v - ρ u) 0 +
        walkClassSum G ρ r W := by rfl

theorem walkClassSum_cons_of_eq (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {r : APClass G} {u v w : V} (h : G.Adj u v) (hr : apClassOfAdj G h = r) (W : G.Walk v w) :
    walkClassSum G ρ r (SimpleGraph.Walk.cons h W) = (ρ v - ρ u) + walkClassSum G ρ r W := by
  rw [walkClassSum_cons]
  simp [hr]

theorem walkClassSum_cons_of_ne (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {r : APClass G} {u v w : V} (h : G.Adj u v) (hr : apClassOfAdj G h ≠ r) (W : G.Walk v w) :
    walkClassSum G ρ r (SimpleGraph.Walk.cons h W) = walkClassSum G ρ r W := by
  rw [walkClassSum_cons]
  simp [hr]

@[simp] theorem walkClassSum_append (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) {u v w : V} (W₁ : G.Walk u v) (W₂ : G.Walk v w) :
    walkClassSum G ρ r (W₁.append W₂) = walkClassSum G ρ r W₁ + walkClassSum G ρ r W₂ := by
  induction W₁ with
  | nil => simp
  | cons h W ih =>
    simp only [SimpleGraph.Walk.cons_append, walkClassSum_cons, ih, add_assoc]

@[simp] theorem walkClassSum_reverse (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) {u v : V} (W : G.Walk u v) :
    walkClassSum G ρ r W.reverse = -walkClassSum G ρ r W := by
  induction W with
  | nil => simp
  | cons h W ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkClassSum_append, ih, walkClassSum_cons,
      walkClassSum_nil, add_zero, walkClassSum_cons]
    by_cases hr : apClassOfAdj G h = r
    · have hr' : apClassOfAdj G h.symm = r := by rw [apClassOfAdj_symm G h]; exact hr
      simp only [hr, hr', ↓reduceIte]
      abel
    · have hr' : apClassOfAdj G h.symm ≠ r := by rw [apClassOfAdj_symm G h]; exact hr
      simp only [hr, hr', ↓reduceIte]
      abel

/-- The finite set of angle-preserving classes traversed by a walk $W$. -/
@[nolint defsWithUnderscore]
noncomputable def walkAPClasses (G : SimpleGraph V) :
    ∀ {u v : V}, G.Walk u v → Finset (APClass G)
  | _, _, .nil => ∅
  | _, _, .cons h W =>
    let _ := Classical.decEq (APClass G)
    insert (apClassOfAdj G h) (walkAPClasses G W)

theorem walkClassSum_eq_zero_of_notMem (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {u v : V} (W : G.Walk u v) {r : APClass G} (hr : r ∉ walkAPClasses G W) :
    walkClassSum G ρ r W = 0 := by
  induction W with
  | nil => rfl
  | cons h W ih =>
    let _ := Classical.decEq (APClass G)
    have hmem : r ∉ insert (apClassOfAdj G h) (walkAPClasses G W) := hr
    simp only [Finset.mem_insert, not_or] at hmem
    rw [walkClassSum_cons_of_ne G ρ h (Ne.symm hmem.1), ih hmem.2]

/-- Summing `walkClassSum G ρ r W` over any finite set `s` containing `walkAPClasses G W`
telescopes to $\rho(v) - \rho(u)$. -/
theorem sum_walkClassSum_eq_sub (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {u v : V} (W : G.Walk u v) {s : Finset (APClass G)} (hs : walkAPClasses G W ⊆ s) :
    ∑ r ∈ s, walkClassSum G ρ r W = ρ v - ρ u := by
  classical
  induction W with
  | nil => simp
  | cons h W ih =>
    rename_i a b c
    have hmem : apClassOfAdj G h ∈ s := by
      apply hs
      change apClassOfAdj G h ∈
        @insert _ _ (@Finset.instInsert _ (Classical.decEq _))
          (apClassOfAdj G h) (walkAPClasses G W)
      simp
    have hsub : walkAPClasses G W ⊆ s := by
      intro x hx
      apply hs
      change x ∈
        @insert _ _ (@Finset.instInsert _ (Classical.decEq _))
          (apClassOfAdj G h) (walkAPClasses G W)
      simp [hx]
    simp_rw [walkClassSum_cons, Finset.sum_add_distrib, ih hsub]
    have hsingle :
        ∑ r ∈ s, @ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ b - ρ a) 0 =
          ρ b - ρ a := by
      rw [Finset.sum_eq_single (apClassOfAdj G h)]
      · simp
      · intro r _ hne
        exact ite_eq_right_iff.mpr (fun heq ↦ (hne heq.symm).elim)
      · intro hnot
        exact (hnot hmem).elim
    rw [hsingle]
    abel

/-- A framework satisfies the zero-sum condition (1) if for every angle-preserving class $r$
and every closed walk $C$, $\sum_{(u,v) \in r \cap C} (\rho(v) - \rho(u)) = 0$. -/
@[nolint defsWithUnderscore]
def HasZeroAPWalkSum (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (r : APClass G) (u : V) (C : G.Walk u u), walkClassSum G ρ r C = 0

theorem hasZeroAPWalkSum_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    HasZeroAPWalkSum G ρ =
      (∀ (r : APClass G) (u : V) (C : G.Walk u u), walkClassSum G ρ r C = 0) := by rfl

/-- The zero-sum condition on closed walks is equivalent to walk-sum independence of endpoints. -/
theorem hasZeroAPWalkSum_iff_walk_indep (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    HasZeroAPWalkSum G ρ ↔
      ∀ (r : APClass G) (u v : V) (W W' : G.Walk u v),
        walkClassSum G ρ r W = walkClassSum G ρ r W' := by
  constructor
  · intro h r u v W W'
    have h0 := h r u (W.append W'.reverse)
    rw [walkClassSum_append, walkClassSum_reverse] at h0
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
  · intro h r u C
    simpa using h r u u C SimpleGraph.Walk.nil

/-- A framework $(G, \rho)$ is walk-independent if $\rho$ is a parallelogram placement of $G$
and the walk sum over every angle-preserving class vanishes on closed walks. -/
@[nolint defsWithUnderscore]
def IsWalkIndependent (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsParallelogramPlacement G ρ ∧ HasZeroAPWalkSum G ρ

theorem isWalkIndependent_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsWalkIndependent G ρ = (IsParallelogramPlacement G ρ ∧ HasZeroAPWalkSum G ρ) := by rfl

end WalkIndependence

end Papers.arxiv_2305_01570
