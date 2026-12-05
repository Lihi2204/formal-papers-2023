module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergei Drozdov, "Egan conjecture holds",
arXiv:2310.10816 (arXiv:2310.10816v1, 2023-10-16), https://arxiv.org/abs/2310.10816v1.
Original paper copyright © 2023 Sergei Drozdov, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see Section 5
of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author or licensor is implied.
See README.md. -/

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Papers.arxiv_2310_10816.SphericalInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Egan Conjecture ($n$-Dimensional Grace–Danielsson Inequality)

This module formalizes Section 3 of Sergei Drozdov's paper
`arXiv:2310.10816v1`, proving the Egan conjecture (the $n$-dimensional Euclidean Grace–Danielsson
inequality) as the asymptotic large-radius spherical limit of
`spherical_grace_danielsson_inequality`, together with its $n = 3$ specialization and a concrete
regular-simplex sharpness witness:

1. **Hyperplane embedding and spherical lift (`liftedSimplex`)**: translating a Euclidean
   $n$-simplex `U` (`2 ≤ n`) to have circumcenter `0`, embedding `ℝ^n ↪ ℝ^{n+1}`, and projecting
   onto the unit sphere around `(0, H)` (`H > 0`) produces a nondegenerate `(n + 1)`-vertex
   spherical simplex `U'_H` on `S^n` with circumsphere `(-e_{n+1}, arccos (H / √(H² + R²)))`.
2. **Polar simplex and insphere of `U'_H`**: constructing the polar spherical simplex `V'_H` from
   the facet outward normals and signed circumcenter-to-facet distances yields an explicit
   inscribed sphere `(I_H, Γ_H)` for `U'_H` whose barycentric preimage `L_H` converges to
   `U.incenter` as `H → ∞`, while `√(H² + R²) * tan Γ_H → U.inradius` and
   `√(H² + R²) • (O_H - I_H) → -embed (U.incenter - U.circumcenter)`.
3. **Egan conjecture (`egan_conjecture`, `egan_conjecture_of_finrank`)**:
   passing to the limit `H → ∞` in `spherical_grace_danielsson_inequality` proves
   `dist U.circumcenter U.incenter ^ 2 ≤ (R - n * r) * (R + (n - 2) * r)` for all `2 ≤ n`, with
   exact equality `0 = 0` on a regular $n$-simplex (`egan_conjecture_regular_simplex_eq_zero`).

## Main declarations (in namespace `Papers.arxiv_2310_10816`)

* `egan_conjecture`: Theorem `\label{th:ecproof}` in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`).
* `egan_conjecture_of_finrank`: coordinate-free Theorem `\label{th:ecproof}` in any
  `n`-dimensional Euclidean affine space (`2 ≤ n`).
* `grace_danielsson_tetrahedron`: classical $n = 3$ Grace–Danielsson inequality for tetrahedra.
* `egan_conjecture_regular_simplex_eq_zero`: concrete regular-simplex sharpness witness in
  `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) attaining `R = n * r`, `O = I`, and `0 = 0`.

## Source correspondence

* Section 3, Theorem `\label{th:ecproof}`, Step 1 (`u'_i`, `S_H`): `liftedVertex`,
  `liftedSimplex`.
* Section 3, Theorem `\label{th:ecproof}`, Step 2 (`O_H`, `\eqref{ineq:conv1}`):
  `liftedSimplex_isCircumsphere`, `liftRadius_mul_tan_arccos`.
* Section 3, Theorem `\label{th:ecproof}`, Step 3 (`L_H`, `I_H`, `Γ_H`, `\eqref{eq:lhtoi}`,
  `\eqref{eq:lhtoih}`, `\eqref{ineq:conv2}`): `liftedPolarVertex`, `liftedSimplex_isInsphere`,
  `tendsto_scale_mul_tan_inradius`, `tendsto_scale_smul_circumcenter_sub_incenter`.
* Section 3, Theorem `\label{th:ecproof}`, Step 4: `egan_conjecture`,
  `egan_conjecture_of_finrank`, `grace_danielsson_tetrahedron`,
  `egan_conjecture_regular_simplex_eq_zero`.

## Formalization Notes

None in the statement of Theorem `\label{th:ecproof}` (which states the non-strict inequality
`(R - n * r) * (R + (n - 2) * r) ≥ d²`); the proof uses the repaired non-strict spherical
inequality `spherical_grace_danielsson_inequality`
(`d_H² ≤ (R_H - n * r_H) * (R_H + (n - 2) * r_H)`).
-/

@[expose] public section

namespace Papers.arxiv_2310_10816

open Affine InnerProductGeometry Filter
open scoped InnerProductSpace Topology

/-! ### 1. Hyperplane Embedding `ℝ^n ↪ ℝ^{n+1}` and `Fin` Sum Limit -/

private noncomputable def embedHyperplane {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) 0)

private noncomputable def lastAxisUnit (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) (1 : ℝ)

private lemma embedHyperplane_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    embedHyperplane x i.castSucc = x i := by
  simp [embedHyperplane]

private lemma embedHyperplane_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    embedHyperplane x (Fin.last n) = 0 := by
  simp [embedHyperplane]

private lemma embedHyperplane_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    embedHyperplane (x + y) = embedHyperplane x + embedHyperplane y := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [embedHyperplane]

private lemma embedHyperplane_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    embedHyperplane (c • x) = c • embedHyperplane x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [embedHyperplane]

private lemma embedHyperplane_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    embedHyperplane (x - y) = embedHyperplane x - embedHyperplane y := by
  rw [sub_eq_add_neg, embedHyperplane_add, ← neg_one_smul ℝ y, embedHyperplane_smul,
    neg_one_smul, ← sub_eq_add_neg]

private lemma inner_embedHyperplane {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪embedHyperplane x, embedHyperplane y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, embedHyperplane_castSucc,
    embedHyperplane_last, inner_zero_right, add_zero]

private lemma norm_embedHyperplane {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖embedHyperplane x‖ = ‖x‖ := by
  have hsq : ‖embedHyperplane x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_embedHyperplane]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma embedHyperplane_injective {n : ℕ} :
    Function.Injective (embedHyperplane (n := n)) := by
  intro x y h
  ext i
  have hi := congr_fun (congr_arg WithLp.ofLp h) i.castSucc
  simpa [embedHyperplane] using hi

private lemma norm_lastAxisUnit (n : ℕ) : ‖lastAxisUnit n‖ = 1 := by
  simp [lastAxisUnit]

private lemma inner_embedHyperplane_lastAxisUnit {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ⟪embedHyperplane x, lastAxisUnit n⟫_ℝ = 0 := by
  simp [lastAxisUnit, EuclideanSpace.inner_single_right, embedHyperplane_last]

private lemma norm_embedHyperplane_sub_smul_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ‖embedHyperplane x - c • lastAxisUnit n‖ = Real.sqrt (‖x‖ ^ 2 + c ^ 2) := by
  have horth : ⟪embedHyperplane x, c • lastAxisUnit n⟫_ℝ = 0 := by
    rw [real_inner_smul_right, inner_embedHyperplane_lastAxisUnit, mul_zero]
  have hsq : ‖embedHyperplane x - c • lastAxisUnit n‖ ^ 2 = ‖x‖ ^ 2 + c ^ 2 := by
    rw [norm_sub_sq_real, norm_embedHyperplane, norm_smul, norm_lastAxisUnit, mul_one,
      Real.norm_eq_abs, sq_abs, horth]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma tendsto_fin_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {k : ℕ} {f : Fin k → ℝ → E} {a : Fin k → E}
    (hf : ∀ i : Fin k, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun H : ℝ ↦ ∑ i : Fin k, f i H) atTop (𝓝 (∑ i : Fin k, a i)) := by
  induction k with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last k))

/-! ### 2. Spherical Lift, Polar Simplex, and Asymptotics as `H → ∞` -/

private noncomputable def liftRadius {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ) : ℝ :=
  Real.sqrt (H ^ 2 + U₀.circumradius ^ 2)

private lemma liftRadius_pos {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ) :
    0 < liftRadius U₀ H := by
  unfold liftRadius
  positivity [U₀.circumradius_pos]

private lemma liftRadius_sq {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ) :
    liftRadius U₀ H ^ 2 = H ^ 2 + U₀.circumradius ^ 2 :=
  Real.sq_sqrt (by positivity)

private noncomputable def liftedVertex {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ)
    (i : Fin (m + 1 + 1)) : EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
  (liftRadius U₀ H)⁻¹ • (embedHyperplane (U₀.points i) - H • lastAxisUnit (m + 1))

private noncomputable def liftedSimplex {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hO : U₀.circumcenter = 0) (H : ℝ) :
    SphericalSimplex (EuclideanSpace ℝ (Fin (m + 1 + 1))) (m + 1 + 1) where
  vertices := liftedVertex U₀ H
  norm_vertices i := by
    have hnorm_i : ‖U₀.points i‖ = U₀.circumradius := by
      have h := U₀.dist_circumcenter_eq_circumradius i
      rwa [hO, dist_zero_right] at h
    rw [liftedVertex, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (liftRadius_pos U₀ H).le),
      norm_embedHyperplane_sub_smul_last, hnorm_i, add_comm, ← liftRadius,
      inv_mul_cancel₀ (liftRadius_pos U₀ H).ne']
  injective_vertices i j hij := by
    have hS : liftRadius U₀ H ≠ 0 := (liftRadius_pos U₀ H).ne'
    have h1 := congr_arg (fun v ↦ liftRadius U₀ H • v + H • lastAxisUnit (m + 1)) hij
    dsimp only [liftedVertex] at h1
    rw [smul_smul, mul_inv_cancel₀ hS, one_smul, sub_add_cancel,
      smul_smul, mul_inv_cancel₀ hS, one_smul, sub_add_cancel] at h1
    exact U₀.independent.injective (embedHyperplane_injective h1)

private lemma liftedSimplex_isCircumsphere {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hO : U₀.circumcenter = 0) {H : ℝ} (hH : 0 < H) :
    (liftedSimplex U₀ hO H).IsCircumsphere (-lastAxisUnit (m + 1))
      (Real.arccos (H / liftRadius U₀ H)) := by
  have hS : 0 < liftRadius U₀ H := liftRadius_pos U₀ H
  have hR : 0 < U₀.circumradius := U₀.circumradius_pos
  have hH_lt_S : H < liftRadius U₀ H := by
    have hsq : H ^ 2 < liftRadius U₀ H ^ 2 := by
      rw [liftRadius_sq]; nlinarith [sq_pos_of_pos hR]
    exact (sq_lt_sq₀ hH.le hS.le).mp hsq
  have hdiv_pos : 0 < H / liftRadius U₀ H := div_pos hH hS
  have hdiv_lt : H / liftRadius U₀ H < 1 := (div_lt_one hS).mpr hH_lt_S
  refine ⟨by rw [norm_neg, norm_lastAxisUnit],
    Real.arccos_pos.mpr hdiv_lt, Real.arccos_lt_pi_div_two.mpr hdiv_pos, fun i ↦ ?_⟩
  rw [Real.cos_arccos (by linarith) (by linarith)]
  simp only [liftedSimplex, liftedVertex, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, inner_neg_right, inner_embedHyperplane_lastAxisUnit,
    real_inner_self_eq_norm_sq, norm_lastAxisUnit, one_pow]
  field_simp [hS.ne']
  ring

private lemma liftRadius_mul_tan_arccos {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) {H : ℝ} (hH : 0 < H) :
    liftRadius U₀ H * Real.tan (Real.arccos (H / liftRadius U₀ H)) =
      U₀.circumradius * (liftRadius U₀ H / H) := by
  have hS : 0 < liftRadius U₀ H := liftRadius_pos U₀ H
  have hR : 0 < U₀.circumradius := U₀.circumradius_pos
  have hsub : 1 - (H / liftRadius U₀ H) ^ 2 = (U₀.circumradius / liftRadius U₀ H) ^ 2 := by
    have hsq := liftRadius_sq U₀ H
    field_simp [hS.ne']
    linarith
  rw [Real.tan_arccos, hsub, Real.sqrt_sq (div_nonneg hR.le hS.le)]
  field_simp [hS.ne', hH.ne']

private noncomputable def facetUnitNormal {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (i : Fin (m + 1 + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  NormedSpace.normalize (U₀.points i - U₀.altitudeFoot i)

private noncomputable def facetNormalOffset {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (i : Fin (m + 1 + 1)) : ℝ :=
  ⟪facetUnitNormal U₀ i, U₀.altitudeFoot i⟫_ℝ

private lemma norm_facetUnitNormal {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (i : Fin (m + 1 + 1)) :
    ‖facetUnitNormal U₀ i‖ = 1 :=
  NormedSpace.norm_normalize (sub_ne_zero.mpr (U₀.ne_altitudeFoot i))

private lemma inner_facetUnitNormal_points {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (i j : Fin (m + 1 + 1)) :
    ⟪facetUnitNormal U₀ i, U₀.points j⟫_ℝ =
      (if j = i then U₀.height i else 0) + facetNormalOffset U₀ i := by
  have hdecomp : ⟪facetUnitNormal U₀ i, U₀.points j⟫_ℝ =
      ⟪facetUnitNormal U₀ i, U₀.points j - U₀.altitudeFoot i⟫_ℝ + facetNormalOffset U₀ i := by
    simp only [facetNormalOffset, ← inner_add_right, sub_add_cancel]
  rw [hdecomp]; congr 1
  by_cases hji : j = i
  · subst hji
    have hh : ‖U₀.points j - U₀.altitudeFoot j‖ = U₀.height j := by
      rw [Affine.Simplex.height, dist_eq_norm_vsub]; rfl
    simp only [↓reduceIte, facetUnitNormal, NormedSpace.normalize, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hh]
    field_simp [(U₀.height_pos j).ne']
  · simp only [hji, ↓reduceIte, facetUnitNormal, NormedSpace.normalize, real_inner_smul_left]
    have horth : ⟪U₀.points j - U₀.altitudeFoot i, U₀.points i - U₀.altitudeFoot i⟫_ℝ = 0 :=
      U₀.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (Ne.symm hji)
    rw [real_inner_comm] at horth
    rw [horth, mul_zero]

private noncomputable def liftedPolarVertex {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ)
    (i : Fin (m + 1 + 1)) : EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
  let a := facetNormalOffset U₀ i
  (Real.sqrt (H ^ 2 + a ^ 2))⁻¹ •
    (H • embedHyperplane (facetUnitNormal U₀ i) + a • lastAxisUnit (m + 1))

private lemma liftedPolarVertex_norm {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) {H : ℝ} (hH : 0 < H)
    (i : Fin (m + 1 + 1)) :
    ‖liftedPolarVertex U₀ H i‖ = 1 := by
  dsimp only [liftedPolarVertex]
  set a := facetNormalOffset U₀ i
  have hrad : 0 < Real.sqrt (H ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have horth : ⟪H • embedHyperplane (facetUnitNormal U₀ i), a • lastAxisUnit (m + 1)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_embedHyperplane_lastAxisUnit, mul_zero,
      mul_zero]
  have hsq : ‖H • embedHyperplane (facetUnitNormal U₀ i) + a • lastAxisUnit (m + 1)‖ ^ 2 =
      H ^ 2 + a ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_embedHyperplane, norm_facetUnitNormal,
      norm_lastAxisUnit, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      horth]
    ring
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad.le),
    ← Real.sqrt_sq (norm_nonneg _), hsq, inv_mul_cancel₀ hrad.ne']

private lemma inner_liftedVertex_liftedPolarVertex {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ)
    (i j : Fin (m + 1 + 1)) :
    ⟪liftedVertex U₀ H i, liftedPolarVertex U₀ H j⟫_ℝ =
      if i = j then
        H * U₀.height j /
          (liftRadius U₀ H * Real.sqrt (H ^ 2 + facetNormalOffset U₀ j ^ 2))
      else 0 := by
  dsimp only [liftedVertex, liftedPolarVertex]
  set a := facetNormalOffset U₀ j
  have h1 : ⟪embedHyperplane (U₀.points i), embedHyperplane (facetUnitNormal U₀ j)⟫_ℝ =
      (if i = j then U₀.height j else 0) + a := by
    rw [inner_embedHyperplane, real_inner_comm, inner_facetUnitNormal_points]
  have h2 : ⟪lastAxisUnit (m + 1), embedHyperplane (facetUnitNormal U₀ j)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_embedHyperplane_lastAxisUnit _
  have hdot :
      ⟪embedHyperplane (U₀.points i) - H • lastAxisUnit (m + 1),
        H • embedHyperplane (facetUnitNormal U₀ j) + a • lastAxisUnit (m + 1)⟫_ℝ =
      H * (if i = j then U₀.height j else 0) := by
    rw [inner_sub_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      h1, inner_embedHyperplane_lastAxisUnit, h2,
      real_inner_self_eq_norm_sq, norm_lastAxisUnit]
    ring
  rw [real_inner_smul_left, real_inner_smul_right, hdot]
  split_ifs with hij <;> ring

private noncomputable def liftedIncenterWeightsUnnorm {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ)
    (i : Fin (m + 1 + 1)) : ℝ :=
  (U₀.height i)⁻¹ * Real.sqrt (H ^ 2 + facetNormalOffset U₀ i ^ 2)

private noncomputable def liftedIncenterWeights {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ)
    (i : Fin (m + 1 + 1)) : ℝ :=
  liftedIncenterWeightsUnnorm U₀ H i / ∑ j, liftedIncenterWeightsUnnorm U₀ H j

private noncomputable def liftedBasePoint {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  ∑ i, liftedIncenterWeights U₀ H i • U₀.points i

private noncomputable def liftedIncenter {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
  let Z := embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)
  ‖Z‖⁻¹ • Z

private noncomputable def liftedInradiusSin {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) (H : ℝ) : ℝ :=
  H / (‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ *
    ∑ j, liftedIncenterWeightsUnnorm U₀ H j)

private lemma liftedIncenterWeightsUnnorm_pos {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) {H : ℝ} (hH : 0 < H)
    (i : Fin (m + 1 + 1)) :
    0 < liftedIncenterWeightsUnnorm U₀ H i := by
  unfold liftedIncenterWeightsUnnorm
  positivity [U₀.height_pos i]

private lemma sum_liftedIncenterWeights_eq_one {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) {H : ℝ} (hH : 0 < H) :
    ∑ i, liftedIncenterWeights U₀ H i = 1 := by
  have hsum_pos : 0 < ∑ j, liftedIncenterWeightsUnnorm U₀ H j :=
    Finset.sum_pos (fun j _ ↦ liftedIncenterWeightsUnnorm_pos U₀ hH j) Finset.univ_nonempty
  simp only [liftedIncenterWeights, ← Finset.sum_div, div_self hsum_pos.ne']

private lemma liftedSimplex_isInsphere {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hO : U₀.circumcenter = 0) {H : ℝ} (hH : 0 < H) :
    (liftedSimplex U₀ hO H).IsInsphere (liftedIncenter U₀ H)
      (Real.arcsin (liftedInradiusSin U₀ H)) := by
  have hS : 0 < liftRadius U₀ H := liftRadius_pos U₀ H
  have hW_pos : 0 < ∑ j, liftedIncenterWeightsUnnorm U₀ H j :=
    Finset.sum_pos (fun j _ ↦ liftedIncenterWeightsUnnorm_pos U₀ hH j) Finset.univ_nonempty
  set Z := embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)
  have hZ_norm : ‖Z‖ = Real.sqrt (‖liftedBasePoint U₀ H‖ ^ 2 + H ^ 2) :=
    norm_embedHyperplane_sub_smul_last _ H
  have hZ_pos : 0 < ‖Z‖ := by rw [hZ_norm]; positivity
  have hIH_norm : ‖liftedIncenter U₀ H‖ = 1 := by
    dsimp only [liftedIncenter]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne']
  have hV_inj : Function.Injective (liftedPolarVertex U₀ H) := by
    intro i j hij
    have h0 := inner_liftedVertex_liftedPolarVertex U₀ H i i
    rw [hij, inner_liftedVertex_liftedPolarVertex U₀ H i j] at h0
    simp only [↓reduceIte] at h0
    split_ifs at h0 with h
    · exact h
    · have hnum : 0 < H * U₀.height i := mul_pos hH (U₀.height_pos i)
      have hden : 0 < liftRadius U₀ H * Real.sqrt (H ^ 2 + facetNormalOffset U₀ i ^ 2) := by
        positivity [hS]
      linarith [div_pos hnum hden]
  let V' : SphericalSimplex (EuclideanSpace ℝ (Fin (m + 1 + 1))) (m + 1 + 1) :=
    ⟨liftedPolarVertex U₀ H, liftedPolarVertex_norm U₀ hH, hV_inj⟩
  have hpol : (liftedSimplex U₀ hO H).MutuallyPolar V' := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [liftedSimplex, V']
      simp [inner_liftedVertex_liftedPolarVertex, hij]
    · dsimp only [liftedSimplex, V']
      simp only [inner_liftedVertex_liftedPolarVertex, ↓reduceIte]
      have hnum : 0 < H * U₀.height i := mul_pos hH (U₀.height_pos i)
      have hden : 0 < liftRadius U₀ H * Real.sqrt (H ^ 2 + facetNormalOffset U₀ i ^ 2) := by
        positivity [hS]
      exact div_pos hnum hden
  have hinner_eq : ∀ j : Fin (m + 1 + 1),
      ⟪liftedIncenter U₀ H, V'.vertices j⟫_ℝ = liftedInradiusSin U₀ H := by
    intro j
    set a := facetNormalOffset U₀ j
    have hrad_pos : 0 < Real.sqrt (H ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hL_inner : ⟪liftedBasePoint U₀ H, facetUnitNormal U₀ j⟫_ℝ - a =
        liftedIncenterWeights U₀ H j * U₀.height j := by
      have hsum1 : ⟪liftedBasePoint U₀ H, facetUnitNormal U₀ j⟫_ℝ =
          ∑ k, liftedIncenterWeights U₀ H k * ((if k = j then U₀.height j else 0) + a) := by
        simp only [liftedBasePoint, sum_inner, real_inner_smul_left]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_comm, inner_facetUnitNormal_points]
      rw [hsum1]
      have hsplit :
          (∑ k, liftedIncenterWeights U₀ H k * ((if k = j then U₀.height j else 0) + a)) =
            liftedIncenterWeights U₀ H j * U₀.height j +
              (∑ k, liftedIncenterWeights U₀ H k) * a := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsplit, sum_liftedIncenterWeights_eq_one U₀ hH, one_mul, add_sub_cancel_right]
    have h2 : ⟪lastAxisUnit (m + 1), embedHyperplane (facetUnitNormal U₀ j)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact inner_embedHyperplane_lastAxisUnit _
    have hZ_dot :
        ⟪Z, H • embedHyperplane (facetUnitNormal U₀ j) + a • lastAxisUnit (m + 1)⟫_ℝ =
          H * (liftedIncenterWeights U₀ H j * U₀.height j) := by
      dsimp only [Z]
      rw [inner_sub_left, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        inner_embedHyperplane, inner_embedHyperplane_lastAxisUnit, h2,
        real_inner_self_eq_norm_sq, norm_lastAxisUnit, ← hL_inner]
      ring
    dsimp only [liftedIncenter, V', liftedPolarVertex, liftedInradiusSin, liftedIncenterWeights,
      liftedIncenterWeightsUnnorm]
    rw [real_inner_smul_left, real_inner_smul_right]
    have hZ_dot' :
        ⟪embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1),
          H • embedHyperplane (facetUnitNormal U₀ j) + a • lastAxisUnit (m + 1)⟫_ℝ =
        H * (liftedIncenterWeights U₀ H j * U₀.height j) := hZ_dot
    rw [hZ_dot']
    dsimp only [liftedIncenterWeights, liftedIncenterWeightsUnnorm]
    field_simp [hZ_pos.ne', hrad_pos.ne', (U₀.height_pos j).ne', hW_pos.ne']
  have hsin_pos : 0 < liftedInradiusSin U₀ H := by
    dsimp only [liftedInradiusSin]; positivity
  have hsin_lt_one : liftedInradiusSin U₀ H < 1 := by
    have hle : liftedInradiusSin U₀ H ≤ 1 := by
      rw [← hinner_eq 0]
      exact (abs_le.mp (by
        simpa [hIH_norm, V'.norm_vertices_apply 0] using
          abs_real_inner_le_norm (liftedIncenter U₀ H) (V'.vertices 0))).2
    refine lt_of_le_of_ne hle fun h1 ↦ ?_
    have hdiff0 : ‖liftedIncenter U₀ H - V'.vertices 0‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hIH_norm, V'.norm_vertices_apply 0, hinner_eq 0, h1]; ring
    have hdiff1 : ‖liftedIncenter U₀ H - V'.vertices 1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hIH_norm, V'.norm_vertices_apply 1, hinner_eq 1, h1]; ring
    have heq01 : V'.vertices 0 = V'.vertices 1 :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))).symm.trans
        (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff1)))
    exact Nat.zero_ne_one (congr_arg Fin.val (V'.injective_vertices heq01))
  rw [hpol.symm.isInsphere_iff_isCircumsphere]
  refine V'.isCircumsphere_of_inner_eq_cos (by omega : 2 ≤ m + 1 + 1) hIH_norm
    (sub_pos.mpr (Real.arcsin_lt_pi_div_two.mpr hsin_lt_one)).le
    (sub_lt_self _ (Real.arcsin_pos.mpr hsin_pos)) fun j ↦ ?_
  rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith) (by linarith),
    real_inner_comm, hinner_eq j]

private lemma tendsto_sqrt_add_sq_div (a : ℝ) :
    Tendsto (fun H : ℝ ↦ Real.sqrt (H ^ 2 + a ^ 2) / H) atTop (𝓝 1) := by
  have hsub : ∀ᶠ H : ℝ in atTop,
      Real.sqrt (H ^ 2 + a ^ 2) / H = Real.sqrt (1 + (a / H) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have h1 : H ^ 2 + a ^ 2 = H ^ 2 * (1 + (a / H) ^ 2) := by field_simp [hH.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH.le, mul_div_cancel_left₀ _ hH.ne']
  rw [tendsto_congr' hsub]
  have h0 : Tendsto (fun H : ℝ ↦ a / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun H : ℝ ↦ 1 + (a / H) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add (h0.pow 2)
  simpa using h1.sqrt

private lemma tendsto_liftedBasePoint {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    Tendsto (liftedBasePoint U₀) atTop (𝓝 U₀.incenter) := by
  have hterm : ∀ i : Fin (m + 1 + 1),
      Tendsto (fun H : ℝ ↦ liftedIncenterWeightsUnnorm U₀ H i / H) atTop
        (𝓝 (U₀.excenterWeightsUnnorm ∅ i)) := fun i ↦ by
    have h := (tendsto_sqrt_add_sq_div (facetNormalOffset U₀ i)).const_mul (U₀.height i)⁻¹
    simpa [liftedIncenterWeightsUnnorm, mul_div_assoc] using h
  have hsum :
      Tendsto (fun H : ℝ ↦ (∑ j, liftedIncenterWeightsUnnorm U₀ H j) / H) atTop
        (𝓝 (∑ j, U₀.excenterWeightsUnnorm ∅ j)) := by
    simp_rw [Finset.sum_div]
    exact tendsto_fin_sum hterm
  have hw : ∀ i : Fin (m + 1 + 1),
      Tendsto (fun H : ℝ ↦ liftedIncenterWeights U₀ H i) atTop
        (𝓝 (U₀.excenterWeights ∅ i)) := fun i ↦ by
    have hsub : ∀ᶠ H : ℝ in atTop,
        liftedIncenterWeights U₀ H i =
          (liftedIncenterWeightsUnnorm U₀ H i / H) /
            ((∑ j, liftedIncenterWeightsUnnorm U₀ H j) / H) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      simp [liftedIncenterWeights, div_div_div_cancel_right₀ hH.ne']
    rw [tendsto_congr' hsub]
    have hlim : Tendsto
        (fun H : ℝ ↦
          (liftedIncenterWeightsUnnorm U₀ H i / H) /
            ((∑ j, liftedIncenterWeightsUnnorm U₀ H j) / H))
        atTop (𝓝 (U₀.excenterWeightsUnnorm ∅ i / ∑ j, U₀.excenterWeightsUnnorm ∅ j)) :=
      (hterm i).div hsum U₀.sum_excenterWeightsUnnorm_empty_pos.ne'
    simpa [Affine.Simplex.excenterWeights, div_eq_inv_mul, mul_comm] using hlim
  rw [U₀.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      _ _ _ U₀.excenterExists_empty.sum_excenterWeights_eq_one
      (0 : EuclideanSpace ℝ (Fin (m + 1)))]
  simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
  exact tendsto_fin_sum fun i ↦ (hw i).smul_const (U₀.points i)

private lemma tendsto_liftedIncenter_norm_div {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    Tendsto
      (fun H : ℝ ↦ ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ / H)
      atTop (𝓝 1) := by
  have hdiv0 : Tendsto (fun H : ℝ ↦ ‖liftedBasePoint U₀ H‖ / H) atTop (𝓝 0) :=
    (tendsto_liftedBasePoint U₀).norm.div_atTop tendsto_id
  have hsub : ∀ᶠ H : ℝ in atTop,
      ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ / H =
        Real.sqrt ((‖liftedBasePoint U₀ H‖ / H) ^ 2 + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    rw [norm_embedHyperplane_sub_smul_last]
    have h1 : ‖liftedBasePoint U₀ H‖ ^ 2 + H ^ 2 =
        H ^ 2 * ((‖liftedBasePoint U₀ H‖ / H) ^ 2 + 1) := by field_simp [hH.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH.le, mul_div_cancel_left₀ _ hH.ne']
  rw [tendsto_congr' hsub]
  simpa using ((hdiv0.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))).sqrt

private lemma tendsto_scale_mul_tan_inradius {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    Tendsto
      (fun H : ℝ ↦ liftRadius U₀ H * Real.tan (Real.arcsin (liftedInradiusSin U₀ H)))
      atTop (𝓝 U₀.inradius) := by
  have hS_div : Tendsto (fun H : ℝ ↦ liftRadius U₀ H / H) atTop (𝓝 1) :=
    tendsto_sqrt_add_sq_div U₀.circumradius
  have hM_div := tendsto_liftedIncenter_norm_div U₀
  have hW_div :
      Tendsto (fun H : ℝ ↦ (∑ j, liftedIncenterWeightsUnnorm U₀ H j) / H) atTop
        (𝓝 (∑ j, U₀.excenterWeightsUnnorm ∅ j)) := by
    simp_rw [Finset.sum_div]
    refine tendsto_fin_sum fun j ↦ ?_
    have h := (tendsto_sqrt_add_sq_div (facetNormalOffset U₀ j)).const_mul (U₀.height j)⁻¹
    simpa [liftedIncenterWeightsUnnorm, mul_div_assoc] using h
  have hHc : Tendsto (fun H : ℝ ↦ H * liftedInradiusSin U₀ H) atTop (𝓝 U₀.inradius) := by
    have hsub : ∀ᶠ H : ℝ in atTop,
        H * liftedInradiusSin U₀ H =
          ((‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ / H) *
            ((∑ j, liftedIncenterWeightsUnnorm U₀ H j) / H))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      dsimp only [liftedInradiusSin]; field_simp [hH.ne']
    rw [tendsto_congr' hsub, U₀.inradius_eq_abs_inv_sum,
      abs_of_pos (inv_pos.mpr U₀.sum_excenterWeightsUnnorm_empty_pos)]
    simpa only [Pi.inv_apply, Pi.mul_apply, one_mul] using
      (hM_div.mul hW_div).inv₀ (mul_ne_zero one_ne_zero U₀.sum_excenterWeightsUnnorm_empty_pos.ne')
  have hc0 : Tendsto (liftedInradiusSin U₀) atTop (𝓝 0) := by
    have hsub : ∀ᶠ H : ℝ in atTop,
        liftedInradiusSin U₀ H = (H * liftedInradiusSin U₀ H) / H := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      field_simp [hH.ne']
    rw [tendsto_congr' hsub]
    exact hHc.div_atTop tendsto_id
  have hcos1 : Tendsto (fun H : ℝ ↦ Real.sqrt (1 - liftedInradiusSin U₀ H ^ 2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hc0.pow 2)).sqrt
  have hsub_all : ∀ᶠ H : ℝ in atTop,
      liftRadius U₀ H * Real.tan (Real.arcsin (liftedInradiusSin U₀ H)) =
        (liftRadius U₀ H / H) * (H * liftedInradiusSin U₀ H) /
          Real.sqrt (1 - liftedInradiusSin U₀ H ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    rw [Real.tan_arcsin]; field_simp [hH.ne']
  rw [tendsto_congr' hsub_all]
  have hlim : Tendsto
      ((fun H : ℝ ↦ (liftRadius U₀ H / H) * (H * liftedInradiusSin U₀ H)) /
        (fun H : ℝ ↦ Real.sqrt (1 - liftedInradiusSin U₀ H ^ 2)))
      atTop (𝓝 ((1 * U₀.inradius) / 1)) :=
    (hS_div.mul hHc).div hcos1 one_ne_zero
  rw [one_mul, div_one] at hlim
  exact hlim

private lemma tendsto_scale_smul_circumcenter_sub_incenter {m : ℕ}
    (U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    Tendsto
      (fun H : ℝ ↦ liftRadius U₀ H • (-lastAxisUnit (m + 1) - liftedIncenter U₀ H))
      atTop (𝓝 (-embedHyperplane U₀.incenter)) := by
  have hS_div : Tendsto (fun H : ℝ ↦ liftRadius U₀ H / H) atTop (𝓝 1) :=
    tendsto_sqrt_add_sq_div U₀.circumradius
  have hM_div := tendsto_liftedIncenter_norm_div U₀
  have hSM : Tendsto
      (fun H : ℝ ↦ liftRadius U₀ H /
        ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖)
      atTop (𝓝 1) := by
    have hsub : ∀ᶠ H : ℝ in atTop,
        liftRadius U₀ H /
            ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ =
          (liftRadius U₀ H / H) /
            (‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ / H) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      rw [div_div_div_cancel_right₀ hH.ne']
    rw [tendsto_congr' hsub]
    have hlim := hS_div.div hM_div one_ne_zero
    rw [div_one] at hlim
    exact hlim
  have hL_emb : Tendsto (fun H : ℝ ↦ embedHyperplane (liftedBasePoint U₀ H))
      atTop (𝓝 (embedHyperplane U₀.incenter)) := by
    have hdiff : Tendsto (fun H : ℝ ↦ ‖embedHyperplane (liftedBasePoint U₀ H) -
        embedHyperplane U₀.incenter‖) atTop (𝓝 0) := by
      simp_rw [← embedHyperplane_sub, norm_embedHyperplane]
      exact tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_liftedBasePoint U₀)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff
  have hHM : Tendsto
      (fun H : ℝ ↦ H - ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖)
      atTop (𝓝 0) := by
    have hnorm_sq : Tendsto (fun H : ℝ ↦ -‖liftedBasePoint U₀ H‖ ^ 2) atTop
        (𝓝 (-‖U₀.incenter‖ ^ 2)) :=
      ((tendsto_liftedBasePoint U₀).norm.pow 2).neg
    have hM_ge : ∀ H : ℝ,
        H ≤ ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ := fun H ↦ by
      rw [norm_embedHyperplane_sub_smul_last]
      by_cases hH : 0 ≤ H
      · calc
          H = Real.sqrt (H ^ 2) := (Real.sqrt_sq hH).symm
          _ ≤ Real.sqrt (‖liftedBasePoint U₀ H‖ ^ 2 + H ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      · exact (le_of_lt (not_le.mp hH)).trans (Real.sqrt_nonneg _)
    have hden : Tendsto
        (fun H : ℝ ↦ H + ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖)
        atTop atTop :=
      tendsto_atTop_mono (f := fun H : ℝ ↦ 2 * H)
        (fun H ↦ by linarith [hM_ge H])
        (tendsto_id.const_mul_atTop zero_lt_two)
    have hsub : ∀ᶠ H : ℝ in atTop,
        H - ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ =
          -‖liftedBasePoint U₀ H‖ ^ 2 /
            (H + ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      have hM_pos :
          0 < ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ := by
        rw [norm_embedHyperplane_sub_smul_last]; positivity
      have hM_sq :
          ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ ^ 2 =
            ‖liftedBasePoint U₀ H‖ ^ 2 + H ^ 2 := by
        rw [norm_embedHyperplane_sub_smul_last, Real.sq_sqrt (by positivity)]
      have hHM_ne :
          H + ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ ≠ 0 := by
        linarith
      field_simp [hHM_ne]
      linarith
    rw [tendsto_congr' hsub]
    exact hnorm_sq.div_atTop hden
  have hdecomp : ∀ᶠ H : ℝ in atTop,
      liftRadius U₀ H • (-lastAxisUnit (m + 1) - liftedIncenter U₀ H) =
        -(liftRadius U₀ H /
            ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖) •
          embedHyperplane (liftedBasePoint U₀ H) +
        ((liftRadius U₀ H /
            ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖) *
          (H - ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖)) •
          lastAxisUnit (m + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hM_pos :
        0 < ‖embedHyperplane (liftedBasePoint U₀ H) - H • lastAxisUnit (m + 1)‖ := by
      rw [norm_embedHyperplane_sub_smul_last]; positivity
    dsimp only [liftedIncenter]
    ext k
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hM_pos.ne']
    ring
  rw [tendsto_congr' hdecomp]
  simpa using (hSM.neg.smul hL_emb).add ((hSM.mul hHM).smul_const (lastAxisUnit (m + 1)))

/-! ### 3. Egan Conjecture and Regular-Simplex Sharpness -/

/-- **Theorem `\label{th:ecproof}` (Egan conjecture / $n$-dimensional Grace–Danielsson
inequality)**: for any Euclidean $n$-simplex `U` in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) with
circumcenter `O`, circumradius `R`, incenter `I`, and inradius `r`,
`dist O I ^ 2 ≤ (R - n * r) * (R + (n - 2) * r)`. -/
theorem egan_conjecture {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (U : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    dist U.circumcenter U.incenter ^ 2 ≤
      (U.circumradius - (n : ℝ) * U.inradius) *
        (U.circumradius + ((n : ℝ) - 2) * U.inradius) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let τ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    AffineIsometryEquiv.vaddConst ℝ (-U.circumcenter)
  let U₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    U.map τ.toAffineIsometry.toAffineMap τ.injective
  have hO : U₀.circumcenter = 0 := by
    rw [U.circumcenter_map τ.toAffineIsometry]
    change U.circumcenter +ᵥ (-U.circumcenter) = 0
    simp
  have hR_eq : U₀.circumradius = U.circumradius := U.circumradius_map τ.toAffineIsometry
  have hr_eq : U₀.inradius = U.inradius := U.inradius_map τ.toAffineIsometry
  have hI_eq : U₀.incenter = U.incenter - U.circumcenter := by
    rw [U.incenter_map τ.toAffineIsometry]
    change U.incenter +ᵥ (-U.circumcenter) = U.incenter - U.circumcenter
    rw [vadd_eq_add, sub_eq_add_neg]
  have hdist_eq : dist U₀.circumcenter U₀.incenter = dist U.circumcenter U.incenter := by
    rw [hO, hI_eq, dist_zero_left, dist_comm, dist_eq_norm]
  rw [← hdist_eq, ← hR_eq, ← hr_eq]
  have hlim_lhs :
      Tendsto (fun H : ℝ ↦ ‖liftRadius U₀ H • (-lastAxisUnit (m + 1) - liftedIncenter U₀ H)‖ ^ 2)
        atTop (𝓝 (dist U₀.circumcenter U₀.incenter ^ 2)) := by
    have h1 := ((tendsto_scale_smul_circumcenter_sub_incenter U₀).norm).pow 2
    have hnorm : ‖-embedHyperplane U₀.incenter‖ ^ 2 = dist U₀.circumcenter U₀.incenter ^ 2 := by
      rw [norm_neg, norm_embedHyperplane, hO, dist_zero_left]
    rwa [hnorm] at h1
  have hlim_rhs :
      Tendsto
        (fun H : ℝ ↦
          (liftRadius U₀ H * Real.tan (Real.arccos (H / liftRadius U₀ H)) -
            ((m + 1 : ℕ) : ℝ) *
              (liftRadius U₀ H * Real.tan (Real.arcsin (liftedInradiusSin U₀ H)))) *
          (liftRadius U₀ H * Real.tan (Real.arccos (H / liftRadius U₀ H)) +
            (((m + 1 : ℕ) : ℝ) - 2) *
              (liftRadius U₀ H * Real.tan (Real.arcsin (liftedInradiusSin U₀ H)))))
        atTop
        (𝓝 ((U₀.circumradius - ((m + 1 : ℕ) : ℝ) * U₀.inradius) *
          (U₀.circumradius + (((m + 1 : ℕ) : ℝ) - 2) * U₀.inradius))) := by
    have hR_lim :
        Tendsto
          (fun H : ℝ ↦ liftRadius U₀ H * Real.tan (Real.arccos (H / liftRadius U₀ H)))
          atTop (𝓝 U₀.circumradius) := by
      have hsub : ∀ᶠ H : ℝ in atTop,
          liftRadius U₀ H * Real.tan (Real.arccos (H / liftRadius U₀ H)) =
            U₀.circumradius * (liftRadius U₀ H / H) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
        exact liftRadius_mul_tan_arccos U₀ hH
      rw [tendsto_congr' hsub]
      have hlim := (tendsto_sqrt_add_sq_div U₀.circumradius).const_mul U₀.circumradius
      simpa [liftRadius] using hlim
    have hr_lim := tendsto_scale_mul_tan_inradius U₀
    exact (hR_lim.sub (hr_lim.const_mul ((m + 1 : ℕ) : ℝ))).mul
      (hR_lim.add (hr_lim.const_mul (((m + 1 : ℕ) : ℝ) - 2)))
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  have hcirc := liftedSimplex_isCircumsphere U₀ hO hH
  have hins := liftedSimplex_isInsphere U₀ hO hH
  have hsgd := spherical_grace_danielsson_inequality hn hcirc hins
  set O_H := -lastAxisUnit (m + 1)
  set I_H := liftedIncenter U₀ H
  set α_H := InnerProductGeometry.angle O_H I_H
  have hpol : (liftedSimplex U₀ hO H).MutuallyPolar
      (hins.isNondegenerate.polar (by omega : 2 ≤ m + 1 + 1)) :=
    hins.isNondegenerate.mutuallyPolar_polar (by omega : 2 ≤ m + 1 + 1)
  have hV : (hins.isNondegenerate.polar (by omega : 2 ≤ m + 1 + 1)).IsCircumsphere
      I_H (Real.pi / 2 - Real.arcsin (liftedInradiusSin U₀ H)) :=
    (hpol.symm.isInsphere_iff_isCircumsphere I_H _).mp hins
  have hα_lt : α_H < Real.pi / 2 :=
    angle_circumcenters_lt_pi_div_two (by omega : 3 ≤ m + 1 + 1) hpol hcirc hV
  have hcos_pos : 0 < Real.cos α_H :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [InnerProductGeometry.angle_nonneg O_H I_H, Real.pi_pos], hα_lt⟩
  have hcos_le_one : Real.cos α_H ≤ 1 := Real.cos_le_one α_H
  have hcos_eq : ⟪O_H, I_H⟫_ℝ = Real.cos α_H := by
    have h := InnerProductGeometry.cos_angle O_H I_H
    change Real.cos α_H = ⟪O_H, I_H⟫_ℝ / (‖O_H‖ * ‖I_H‖) at h
    rw [hcirc.norm_eq_one, hins.norm_eq_one, mul_one, div_one] at h
    exact h.symm
  have hchord_le_tan : ‖O_H - I_H‖ ^ 2 ≤ Real.tan α_H ^ 2 := by
    have hchord_sq : ‖O_H - I_H‖ ^ 2 = 2 * (1 - Real.cos α_H) := by
      rw [norm_sub_sq_real, hcirc.norm_eq_one, hins.norm_eq_one, hcos_eq]; ring
    rw [hchord_sq, Real.tan_eq_sin_div_cos, div_pow, le_div_iff₀ (sq_pos_of_pos hcos_pos)]
    have h1 := Real.sin_sq_add_cos_sq α_H
    nlinarith [sq_nonneg (1 - Real.cos α_H)]
  have hS_sq_nn : 0 ≤ liftRadius U₀ H ^ 2 := sq_nonneg _
  rw [norm_smul, Real.norm_of_nonneg (liftRadius_pos U₀ H).le, mul_pow]
  calc
    liftRadius U₀ H ^ 2 * ‖O_H - I_H‖ ^ 2
        ≤ liftRadius U₀ H ^ 2 * Real.tan α_H ^ 2 :=
          mul_le_mul_of_nonneg_left hchord_le_tan hS_sq_nn
    _ ≤ liftRadius U₀ H ^ 2 *
          ((Real.tan (Real.arccos (H / liftRadius U₀ H)) -
              ((m + 1 : ℕ) : ℝ) * Real.tan (Real.arcsin (liftedInradiusSin U₀ H))) *
            (Real.tan (Real.arccos (H / liftRadius U₀ H)) +
              (((m + 1 : ℕ) : ℝ) - 2) * Real.tan (Real.arcsin (liftedInradiusSin U₀ H)))) :=
          mul_le_mul_of_nonneg_left hsgd hS_sq_nn
    _ = (liftRadius U₀ H * Real.tan (Real.arccos (H / liftRadius U₀ H)) -
          ((m + 1 : ℕ) : ℝ) *
            (liftRadius U₀ H * Real.tan (Real.arcsin (liftedInradiusSin U₀ H)))) *
        (liftRadius U₀ H * Real.tan (Real.arccos (H / liftRadius U₀ H)) +
          (((m + 1 : ℕ) : ℝ) - 2) *
            (liftRadius U₀ H * Real.tan (Real.arcsin (liftedInradiusSin U₀ H)))) := by
          ring

/-- Coordinate-free form of **Theorem `\label{th:ecproof}` (Egan conjecture)** in any
`n`-dimensional Euclidean affine space `(V, P)` (`2 ≤ n`). -/
theorem egan_conjecture_of_finrank
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hdim : Module.finrank ℝ V = n)
    (U : Affine.Simplex ℝ P n) :
    dist U.circumcenter U.incenter ^ 2 ≤
      (U.circumradius - (n : ℝ) * U.inradius) *
        (U.circumradius + ((n : ℝ) - 2) * U.inradius) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hdim
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr
  let f : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (AffineIsometryEquiv.vaddConst ℝ (U.points 0)).symm.trans e.toAffineIsometryEquiv
  let U' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    U.map f.toAffineIsometry.toAffineMap f.injective
  have h := egan_conjecture hn U'
  simpa only [U', U.circumcenter_map f.toAffineIsometry, U.circumradius_map f.toAffineIsometry,
    U.incenter_map f.toAffineIsometry, U.inradius_map f.toAffineIsometry,
    f.toAffineIsometry.dist_map] using h

/-- **Classical three-dimensional Grace–Danielsson inequality (`n = 3`)**: for any Euclidean
tetrahedron `U` in `EuclideanSpace ℝ (Fin 3)` with circumradius `R`, inradius `r`, and
circumcenter–incenter distance `d`, `(R - 3 * r) * (R + r) ≥ d ^ 2`. -/
theorem grace_danielsson_tetrahedron (U : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    dist U.circumcenter U.incenter ^ 2 ≤
      (U.circumradius - 3 * U.inradius) * (U.circumradius + U.inradius) := by
  have h := egan_conjecture (by decide : 2 ≤ 3) U
  norm_num at h
  exact h

private lemma single_apply {k : ℕ} (i j : Fin k) :
    (EuclideanSpace.single i (1 : ℝ)) j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    change Pi.single (M := fun _ : Fin k ↦ ℝ) i (1 : ℝ) i = if i = i then 1 else 0
    simp
  · change Pi.single (M := fun _ : Fin k ↦ ℝ) i (1 : ℝ) j = if i = j then 1 else 0
    simp [hij]

/-- **Sharpness witness for Theorem `\label{th:ecproof}`**: for every `2 ≤ n`, there exists a
nondegenerate regular $n$-simplex `U` in `EuclideanSpace ℝ (Fin n)` whose circumcenter and incenter
coincide (`dist U.circumcenter U.incenter = 0`), whose circumradius and inradius satisfy
`U.circumradius = n * U.inradius`, and which attains exact equality
`(U.circumradius - n * U.inradius) * (U.circumradius + (n - 2) * U.inradius) = 0 =
dist U.circumcenter U.incenter ^ 2`. -/
theorem egan_conjecture_regular_simplex_eq_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∃ U : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      U.circumcenter = U.incenter ∧
      U.circumradius = (n : ℝ) * U.inradius ∧
      (U.circumradius - (n : ℝ) * U.inradius) *
        (U.circumradius + ((n : ℝ) - 2) * U.inradius) = 0 ∧
      dist U.circumcenter U.incenter ^ 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
  have hn1_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1 + 1)
  let pts : Fin (m + 1 + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
    fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hind : AffineIndependent ℝ pts := by
    have hli : LinearIndependent ℝ pts := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi := congr_fun (congr_arg WithLp.ofLp hg) i
      change (∑ x, g x • pts x) i = 0 at hi
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i] at hi
      · simpa [pts, single_apply] using hi
      · intro j _ hji; simp [pts, hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    exact hli.affineIndependent
  let sStd : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) (m + 1) := ⟨pts, hind⟩
  let c : EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
    (((m + 1 + 1 : ℕ) : ℝ))⁻¹ • ∑ i : Fin (m + 1 + 1), pts i
  have hw_c : ∑ _i : Fin (m + 1 + 1), (((m + 1 + 1 : ℕ) : ℝ))⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn1_pos.ne']
  have heq_c : c = Finset.univ.affineCombination ℝ sStd.points
      (fun _ ↦ (((m + 1 + 1 : ℕ) : ℝ))⁻¹) := by
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ hw_c 0]
    simp [c, sStd, Finset.smul_sum]
  have hc_mem : c ∈ affineSpan ℝ (Set.range sStd.points) := by
    rw [heq_c]; exact affineCombination_mem_affineSpan hw_c _
  have hdist_c : ∀ i : Fin (m + 1 + 1),
      dist (sStd.points i) c =
        Real.sqrt (((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) := by
    intro i
    have hsq : ‖sStd.points i - c‖ ^ 2 =
        ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi_term : ‖(sStd.points i - c) i‖ ^ 2 =
          (((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) ^ 2 := by
        have hval : (sStd.points i - c) i =
            ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) := by
          simp only [sStd, pts, c, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum,
            Finset.sum_apply, single_apply, ↓reduceIte, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, mul_one]; push_cast; field_simp [hn1_pos.ne']; ring
          · intro j _ hji; simp [hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hval, Real.norm_eq_abs, sq_abs]
      have hrest : ∑ j ∈ Finset.univ.erase i, ‖(sStd.points i - c) j‖ ^ 2 =
          ((m + 1 : ℕ) : ℝ) * ((((m + 1 + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ‖(sStd.points i - c) j‖ ^ 2 = ((((m + 1 + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
          intro j hj
          have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hval : (sStd.points i - c) j = -(((m + 1 + 1 : ℕ) : ℝ))⁻¹ := by
            simp only [sStd, pts, c, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum,
              Finset.sum_apply, single_apply, hji, ↓reduceIte, smul_eq_mul]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro hj'; exact absurd (Finset.mem_univ j) hj'
          rw [hval, Real.norm_eq_abs, abs_neg, sq_abs]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          add_tsub_cancel_right, nsmul_eq_mul]
      rw [hi_term, hrest]; push_cast; field_simp [hn1_pos.ne']
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq]
  have hs_circ : sStd.circumcenter = c :=
    (sStd.eq_circumcenter_of_dist_eq hc_mem hdist_c).symm
  have hs_rad : sStd.circumradius =
      Real.sqrt (((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) :=
    (sStd.eq_circumradius_of_dist_eq hc_mem hdist_c).symm
  have hfoot : ∀ i : Fin (m + 1 + 1),
      sStd.altitudeFoot i = (((m + 1 : ℕ) : ℝ))⁻¹ • ∑ j ∈ Finset.univ.erase i, pts j := by
    intro i
    let f_i : EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
      (((m + 1 : ℕ) : ℝ))⁻¹ • ∑ j ∈ Finset.univ.erase i, pts j
    have hf_mem : f_i ∈ affineSpan ℝ (Set.range (sStd.faceOpposite i).points) := by
      rw [sStd.range_faceOpposite_points]
      let pSub : ↥(Finset.univ.erase i) → EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
        fun x ↦ sStd.points x.1
      have hw : ∑ _x ∈ (Finset.univ.erase i).attach, (((m + 1 : ℕ) : ℝ))⁻¹ = 1 := by
        simp only [Finset.sum_const, Finset.card_attach,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          add_tsub_cancel_right, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
      have heq : f_i = (Finset.univ.erase i).attach.affineCombination ℝ pSub
          (fun _ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) := by
        rw [(Finset.univ.erase i).attach.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
          (w := fun _ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) (p := pSub) hw 0]
        simp only [f_i, pSub, sStd, Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero,
          vadd_eq_add, add_zero, Finset.smul_sum]
        exact (Finset.sum_attach (Finset.univ.erase i)
          (fun j ↦ (((m + 1 : ℕ) : ℝ))⁻¹ • pts j)).symm
      rw [heq]
      refine affineSpan_mono ℝ ?_ (affineCombination_mem_affineSpan hw pSub)
      rintro _ ⟨x, rfl⟩
      exact ⟨x.1, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp x.2).1, rfl⟩
    have horth : sStd.points i -ᵥ f_i ∈
        (affineSpan ℝ (Set.range (sStd.faceOpposite i).points)).directionᗮ := by
      rw [sStd.range_faceOpposite_points, direction_affineSpan, Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_left _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hv
      rcases hy with ⟨p, ⟨j, hj, rfl⟩, q, ⟨k, hk, rfl⟩, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hj hk
      have hdot : ∀ r : Fin (m + 1 + 1), r ≠ i →
          ⟪pts r, sStd.points i -ᵥ f_i⟫_ℝ = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
        intro r hr
        have hr_mem : r ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
        simp only [vsub_eq_sub, inner_sub_right, f_i, real_inner_smul_right, inner_sum]
        have hi_r : ⟪pts r, sStd.points i⟫_ℝ = 0 := by
          simp [sStd, pts, EuclideanSpace.inner_single_right, hr.symm]
        have hsum_r : ∑ q ∈ Finset.univ.erase i, ⟪pts r, pts q⟫_ℝ = 1 := by
          rw [Finset.sum_eq_single r]
          · simp [pts]
          · intro q _ hqr; simp [pts, EuclideanSpace.inner_single_right, hqr]
          · intro hr'; exact absurd hr_mem hr'
        rw [hi_r, hsum_r]; ring
      change ⟪sStd.points j - sStd.points k, sStd.points i -ᵥ f_i⟫_ℝ = 0
      rw [inner_sub_left, hdot j hj, hdot k hk, sub_self]
    have hmem :
        f_i ∈ (affineSpan ℝ (Set.range (sStd.faceOpposite i).points) : Set _) ∩
          AffineSubspace.mk' (sStd.points i)
            (affineSpan ℝ (Set.range (sStd.faceOpposite i).points)).directionᗮ :=
      ⟨hf_mem, AffineSubspace.mem_mk'.mpr (by
        rw [← neg_vsub_eq_vsub_rev]; exact Submodule.neg_mem _ horth)⟩
    rw [EuclideanGeometry.inter_eq_singleton_orthogonalProjection, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have hheight : ∀ i : Fin (m + 1 + 1),
      sStd.height i = Real.sqrt (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    intro i
    rw [Affine.Simplex.height, hfoot i, dist_eq_norm]
    have hsq : ‖sStd.points i - (((m + 1 : ℕ) : ℝ))⁻¹ •
        ∑ j ∈ Finset.univ.erase i, pts j‖ ^ 2 =
        ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi_term :
          ‖(sStd.points i - (((m + 1 : ℕ) : ℝ))⁻¹ •
              ∑ j ∈ Finset.univ.erase i, pts j) i‖ ^ 2 = 1 := by
        have hval :
            (sStd.points i - (((m + 1 : ℕ) : ℝ))⁻¹ •
              ∑ j ∈ Finset.univ.erase i, pts j) i = 1 := by
          simp only [sStd, pts, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum,
            Finset.sum_apply, single_apply, ↓reduceIte, smul_eq_mul]
          rw [Finset.sum_eq_zero]
          · ring
          · intro j hj; simp [(Finset.mem_erase.mp hj).1]
        rw [hval, Real.norm_eq_abs, abs_one, one_pow]
      have hrest :
          ∑ j ∈ Finset.univ.erase i,
              ‖(sStd.points i - (((m + 1 : ℕ) : ℝ))⁻¹ •
                  ∑ k ∈ Finset.univ.erase i, pts k) j‖ ^ 2 =
            ((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ‖(sStd.points i - (((m + 1 : ℕ) : ℝ))⁻¹ •
                ∑ k ∈ Finset.univ.erase i, pts k) j‖ ^ 2 =
              ((((m + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
          intro j hj
          have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hval :
              (sStd.points i - (((m + 1 : ℕ) : ℝ))⁻¹ •
                ∑ k ∈ Finset.univ.erase i, pts k) j = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
            simp only [sStd, pts, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum,
              Finset.sum_apply, single_apply, hji, ↓reduceIte, smul_eq_mul]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro hj'; exact absurd hj hj'
          rw [hval, Real.norm_eq_abs, abs_neg, sq_abs]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          add_tsub_cancel_right, nsmul_eq_mul]
      rw [hi_term, hrest]; push_cast; field_simp [hn_pos.ne']
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hs_inc : sStd.incenter = c := by
    have hH_ne : Real.sqrt (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hn1_pos hn_pos)).ne'
    have hw_eq : sStd.excenterWeights ∅ = fun _ ↦ (((m + 1 + 1 : ℕ) : ℝ))⁻¹ := by
      ext k
      simp only [Affine.Simplex.excenterWeights, Affine.Simplex.excenterWeightsUnnorm_empty_apply,
        hheight, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn1_pos.ne', hH_ne]
    rw [sStd.incenter_eq_affineCombination, hw_eq, ← heq_c]
  have hs_inrad : sStd.inradius =
      (((m + 1 : ℕ) : ℝ))⁻¹ * Real.sqrt (((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) := by
    rw [sStd.inradius_eq_abs_inv_sum]
    simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply, hheight, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_of_pos (by positivity), mul_inv, inv_inv, mul_comm,
      Real.sqrt_div hn1_pos.le, Real.sqrt_div hn_pos.le, inv_eq_one_div, inv_eq_one_div]
    have hsq_n : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq_n1 : Real.sqrt ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
    field_simp [hn_pos.ne', hn1_pos.ne', hsq_n, hsq_n1]
    rw [Real.sq_sqrt hn1_pos.le, Real.sq_sqrt hn_pos.le]
    ring
  let S := affineSpan ℝ (Set.range sStd.points)
  have hS_dim : Module.finrank ℝ S.direction = m + 1 := by
    rw [direction_affineSpan]
    exact sStd.independent.finrank_vectorSpan (Fintype.card_fin _)
  let e : S.direction ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ S.direction).reindex (finCongr hS_dim)).repr
  have h0_mem : sStd.points 0 ∈ S := mem_affineSpan ℝ (Set.mem_range_self 0)
  let f : S ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (AffineIsometryEquiv.vaddConst ℝ (⟨sStd.points 0, h0_mem⟩ : S)).symm.trans
      e.toAffineIsometryEquiv
  let U : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    (sStd.restrict S le_rfl).map f.toAffineIsometry.toAffineMap f.injective
  have hU_circ : U.circumcenter = f (sStd.restrict S le_rfl).circumcenter := by simp [U]
  have hU_inc : U.incenter = f (sStd.restrict S le_rfl).incenter := by simp [U]
  have hU_rad : U.circumradius = sStd.circumradius := by simp [U]
  have hU_inrad : U.inradius = sStd.inradius := by simp [U]
  have hOI : U.circumcenter = U.incenter := by
    rw [hU_circ, hU_inc]
    congr 1
    apply Subtype.ext
    rw [sStd.circumcenter_restrict S le_rfl, sStd.incenter_restrict S le_rfl, hs_circ, hs_inc]
  have hR_nr : U.circumradius = ((m + 1 : ℕ) : ℝ) * U.inradius := by
    rw [hU_rad, hU_inrad, hs_rad, hs_inrad, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  refine ⟨U, hOI, hR_nr, ?_, ?_⟩
  · rw [hR_nr, sub_self, zero_mul]
  · rw [hOI, dist_self]; ring

end Papers.arxiv_2310_10816
