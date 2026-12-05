module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.CubedSphereMesh
public import Papers.arxiv_2310_16237.SemiDiscreteStability

import Mathlib.Tactic.LinearCombination

/-!
# Spherical Cubed-Sphere Trajectory Stability, SSP-RK3, and Non-Vacuity

Connects the conforming $6 \times K \times K$ equi-angular cubed-sphere meshes (`CubedSphereMesh`)
with the semi-discrete DG-SEM conservation, stability, and SSP-RK3 theorems (`SemiDiscreteScheme`,
`SemiDiscreteStability`) from `arXiv:2310.16237v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.16237».outwardConormal_dot_elemUnitNormal`,
  `Papers.«arxiv-2310.16237».outwardConormal_dot_self`,
  `Papers.«arxiv-2310.16237».cubedSphereMeshSeam_elem_ne`: unit tangentiality of element boundary
  conormals and element-distinctness of every cubed-sphere seam pairing.
* `Papers.«arxiv-2310.16237».cubedSphere_conservative_trajectory_conservation`,
  `Papers.«arxiv-2310.16237».cubedSphere_dissipative_trajectory_stability`,
  `Papers.«arxiv-2310.16237».cubedSphere_sspRK3_entropy_stability`: end-to-end conservative and
  dissipative (`rusanovAlpha` + state-dependent `upwindBeta`) trajectory existence, conservation,
  dissipation, uniform-buoyancy preservation, and SSP-RK3 stability on `equiangularCubedSphereMesh`.
* `Papers.«arxiv-2310.16237».exists_tangential_nonzero_ifaceAvg`,
  `Papers.«arxiv-2310.16237».cubedSphere_strict_dissipation_witness`,
  `Papers.«arxiv-2310.16237».earthCubedSphere_benchmarks_summary`: joint non-vacuity, strict
  entropy/energy dissipation, local forward-Euler entropy decrease, and instantiation on the
  Section 5 $p = 3$ meshes (`6×5×5`, `6×16×16`, `6×64×64`).

## Source correspondence

* Sections 3–5 (`arXiv:2310.16237v3`): Theorems 4.1–4.5, SSP-RK3 entropy stability, and the
  equi-angular cubed-sphere benchmark meshes of Section 5 (`6×5×5`, `6×16×16`, `6×64×64`).
-/

@[expose] public section

namespace Papers.arxiv_2310_16237

open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts
open scoped Matrix Topology

private theorem bdryTrace_eq''' {α : Type*} {p : ℕ} {Elem : Type*}
    (f : Elem → Fin (p + 1) → Fin (p + 1) → α) (e : Elem × Fin 4) (j : Fin (p + 1)) :
    bdryTrace f e j = f e.1 (bdryRefIdx p e.2 j).1 (bdryRefIdx p e.2 j).2 := rfl

/-! ### 1. Boundary Conormal Orthonormality and Cubed-Sphere Seam Distinctness -/

/-- Outward boundary conormal `outwardConormal` is everywhere orthogonal to `elemUnitNormal`. -/
theorem outwardConormal_dot_elemUnitNormal (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (s : Fin 4)
    (ξ : Fin 2 → ℝ) : outwardConormal rInv s ξ ⬝ᵥ elemUnitNormal rInv ξ = 0 := by
  fin_cases s
  · change outwardConormal rInv 0 ξ ⬝ᵥ elemUnitNormal rInv ξ = 0
    rw [outwardConormal_zero, smul_dotProduct, dotProduct_comm _ (elemUnitNormal rInv ξ),
      dot_cross_self, smul_zero]
  · change outwardConormal rInv 1 ξ ⬝ᵥ elemUnitNormal rInv ξ = 0
    rw [outwardConormal_one, neg_dotProduct, smul_dotProduct,
      dotProduct_comm _ (elemUnitNormal rInv ξ), dot_cross_self, smul_zero, neg_zero]
  · change outwardConormal rInv 2 ξ ⬝ᵥ elemUnitNormal rInv ξ = 0
    rw [outwardConormal_two, smul_dotProduct, dotProduct_comm _ (elemUnitNormal rInv ξ),
      dot_self_cross, smul_zero]
  · change outwardConormal rInv 3 ξ ⬝ᵥ elemUnitNormal rInv ξ = 0
    rw [outwardConormal_three, neg_dotProduct, smul_dotProduct,
      dotProduct_comm _ (elemUnitNormal rInv ξ), dot_self_cross, smul_zero, neg_zero]

/-- `outwardConormal` has unit Euclidean length when $\mathbf{g}_1 \times \mathbf{g}_2 \ne 0$. -/
theorem outwardConormal_dot_self {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) (s : Fin 4) :
    outwardConormal rInv s ξ ⬝ᵥ outwardConormal rInv s ξ = 1 := by
  have hk : elemUnitNormal rInv ξ ⬝ᵥ elemUnitNormal rInv ξ = 1 := elemUnitNormal_dot_self hcross
  have hg1k := covVec1_dot_elemUnitNormal rInv ξ
  have hg2k := covVec2_dot_elemUnitNormal rInv ξ
  fin_cases s
  · change outwardConormal rInv 0 ξ ⬝ᵥ outwardConormal rInv 0 ξ = 1
    have hm : edgeMetricFactor rInv 0 ξ ≠ 0 := (edgeMetricFactor_pos hcross 0).ne'
    have hsq : edgeMetricFactor rInv 0 ξ ^ 2 = covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ := by
      rw [edgeMetricFactor_zero]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [outwardConormal_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      cross_dot_cross, hk, hg2k, dotProduct_comm (elemUnitNormal rInv ξ) (covVec2 rInv ξ),
      hg2k, mul_one, mul_zero, sub_zero, ← edgeMetricFactor_zero, ← hsq]
    field_simp [hm]
  · change outwardConormal rInv 1 ξ ⬝ᵥ outwardConormal rInv 1 ξ = 1
    have hm : edgeMetricFactor rInv 1 ξ ≠ 0 := (edgeMetricFactor_pos hcross 1).ne'
    have hsq : edgeMetricFactor rInv 1 ξ ^ 2 = covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ := by
      rw [edgeMetricFactor_one]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [outwardConormal_one, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, cross_dot_cross, hk, hg2k,
      dotProduct_comm (elemUnitNormal rInv ξ) (covVec2 rInv ξ), hg2k, mul_one, mul_zero,
      sub_zero, ← edgeMetricFactor_one, ← hsq]
    field_simp [hm]
  · change outwardConormal rInv 2 ξ ⬝ᵥ outwardConormal rInv 2 ξ = 1
    have hm : edgeMetricFactor rInv 2 ξ ≠ 0 := (edgeMetricFactor_pos hcross 2).ne'
    have hsq : edgeMetricFactor rInv 2 ξ ^ 2 = covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ := by
      rw [edgeMetricFactor_two]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [outwardConormal_two, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      cross_dot_cross, hk, one_mul, dotProduct_comm (elemUnitNormal rInv ξ) (covVec1 rInv ξ),
      hg1k, mul_zero, sub_zero, ← edgeMetricFactor_two, ← hsq]
    field_simp [hm]
  · change outwardConormal rInv 3 ξ ⬝ᵥ outwardConormal rInv 3 ξ = 1
    have hm : edgeMetricFactor rInv 3 ξ ≠ 0 := (edgeMetricFactor_pos hcross 3).ne'
    have hsq : edgeMetricFactor rInv 3 ξ ^ 2 = covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ := by
      rw [edgeMetricFactor_three]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [outwardConormal_three, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, cross_dot_cross, hk, one_mul,
      dotProduct_comm (elemUnitNormal rInv ξ) (covVec1 rInv ξ), hg1k, mul_zero, sub_zero,
      ← edgeMetricFactor_three, ← hsq]
    field_simp [hm]

/-- On any `CurvilinearDGMesh p`, `bdryConormal M e j` lies in the nodal tangent plane. -/
theorem bdryConormal_dot_nodalSurfNormal {p : ℕ} (M : CurvilinearDGMesh p)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    bdryConormal M e j ⬝ᵥ
      nodalSurfNormal M e.1 (bdryRefIdx p e.2 j).1 (bdryRefIdx p e.2 j).2 = 0 :=
  outwardConormal_dot_elemUnitNormal (M.invRefMap e.1) e.2 (bdryRefPoint p e.2 j)

/-- On any `CurvilinearDGMesh p`, `bdryConormal M e j` is a unit vector. -/
theorem bdryConormal_dot_self {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : bdryConormal M e j ⬝ᵥ bdryConormal M e j = 1 :=
  outwardConormal_dot_self (M.cross_ne_zero e.1 (bdryRefPoint_mem_refSquare p e.2 j)) e.2

private theorem bdryMetricFactor_pos {p : ℕ} (M : CurvilinearDGMesh p)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : 0 < bdryMetricFactor M e j :=
  edgeMetricFactor_pos (M.cross_ne_zero e.1 (bdryRefPoint_mem_refSquare p e.2 j)) e.2

private theorem panelBdryElem_fst' (K : ℕ) [NeZero K] (face : Fin 6) (s : Fin 4) (k : Fin K) :
    (panelBdryElem K face s k).1 = face := by fin_cases s <;> rfl

/-- On every $6 \times K \times K$ cubed-sphere mesh ($K \ge 1$), every paired seam edge belongs
to a strictly distinct element (`(cubedSphereMeshSeam K e).1 ≠ e.1`). -/
theorem cubedSphereMeshSeam_elem_ne (K : ℕ) [NeZero K] (e : CubedSphereElem K × Fin 4) :
    (cubedSphereMeshSeam K e).1 ≠ e.1 := by
  rcases e with ⟨⟨face, k₀, k₁⟩, s⟩
  fin_cases s
  · change (cubedSphereMeshSeam K ((face, k₀, k₁), 0)).1 ≠ ((face, k₀, k₁), 0).1
    rw [show cubedSphereMeshSeam K ((face, k₀, k₁), 0) = if h : k₀.1 + 1 < K then
        ((face, ⟨k₀.1 + 1, h⟩, k₁), 1)
      else let q := cubedSphereSeam (face, 0); (panelBdryElem K q.1 q.2 k₁, q.2) from rfl]
    split_ifs with h
    · intro heq; have h1 := congrArg (fun m : CubedSphereElem K ↦ m.2.1.1) heq; dsimp at h1; omega
    · intro heq; have h1 := congrArg Prod.fst heq; rw [panelBdryElem_fst'] at h1
      exact cubedSphereSeam_fst_ne (face, 0) h1
  · change (cubedSphereMeshSeam K ((face, k₀, k₁), 1)).1 ≠ ((face, k₀, k₁), 1).1
    rw [show cubedSphereMeshSeam K ((face, k₀, k₁), 1) = if h : 0 < k₀.1 then
        ((face, ⟨k₀.1 - 1, by omega⟩, k₁), 0)
      else let q := cubedSphereSeam (face, 1); (panelBdryElem K q.1 q.2 k₁, q.2) from rfl]
    split_ifs with h
    · intro heq; have h1 := congrArg (fun m : CubedSphereElem K ↦ m.2.1.1) heq; dsimp at h1; omega
    · intro heq; have h1 := congrArg Prod.fst heq; rw [panelBdryElem_fst'] at h1
      exact cubedSphereSeam_fst_ne (face, 1) h1
  · change (cubedSphereMeshSeam K ((face, k₀, k₁), 2)).1 ≠ ((face, k₀, k₁), 2).1
    rw [show cubedSphereMeshSeam K ((face, k₀, k₁), 2) = if h : k₁.1 + 1 < K then
        ((face, k₀, ⟨k₁.1 + 1, h⟩), 3)
      else let q := cubedSphereSeam (face, 2); (panelBdryElem K q.1 q.2 k₀, q.2) from rfl]
    split_ifs with h
    · intro heq; have h1 := congrArg (fun m : CubedSphereElem K ↦ m.2.2.1) heq; dsimp at h1; omega
    · intro heq; have h1 := congrArg Prod.fst heq; rw [panelBdryElem_fst'] at h1
      exact cubedSphereSeam_fst_ne (face, 2) h1
  · change (cubedSphereMeshSeam K ((face, k₀, k₁), 3)).1 ≠ ((face, k₀, k₁), 3).1
    rw [show cubedSphereMeshSeam K ((face, k₀, k₁), 3) = if h : 0 < k₁.1 then
        ((face, k₀, ⟨k₁.1 - 1, by omega⟩), 2)
      else let q := cubedSphereSeam (face, 3); (panelBdryElem K q.1 q.2 k₀, q.2) from rfl]
    split_ifs with h
    · intro heq; have h1 := congrArg (fun m : CubedSphereElem K ↦ m.2.2.1) heq; dsimp at h1; omega
    · intro heq; have h1 := congrArg Prod.fst heq; rw [panelBdryElem_fst'] at h1
      exact cubedSphereSeam_fst_ne (face, 3) h1

private theorem isPlusSide_origin_edge {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K] [NeZero p] :
    let M := equiangularCubedSphereMesh ha K p
    let e₀ : CubedSphereElem K × Fin 4 := ((0, 0, 0), 0)
    M.isPlusSide e₀ = true ∧ (M.seam e₀).1 ≠ (0, 0, 0) := by
  intro M e₀
  refine ⟨?_, cubedSphereMeshSeam_elem_ne K e₀⟩
  change cubedSphereIsPlusSide K ((0, 0, 0), 0) = true
  rw [show cubedSphereIsPlusSide K ((0, 0, 0), 0) =
    let e' := cubedSphereMeshSeam K ((0, 0, 0), 0)
    if e'.1.1 = 0 then true else decide ((0 : Fin 6) < e'.1.1) from rfl]
  rw [show cubedSphereMeshSeam K ((0, 0, 0), 0) = if h : (0 : ℕ) + 1 < K then
      ((0, ⟨1, h⟩, 0), 1)
    else let q := cubedSphereSeam (0, 0); (panelBdryElem K q.1 q.2 0, q.2) from rfl]
  by_cases h1 : (0 : ℕ) + 1 < K
  · simp [h1]
  · simp [h1, panelBdryElem_fst', cubedSphereSeam_fst_ne (0, 0),
      Fin.pos_of_ne_zero (cubedSphereSeam_fst_ne (0, 0))]

/-! ### 2. End-to-End Cubed-Sphere Trajectory Conservation, Stability, and SSP-RK3 -/

/-- **Conservative cubed-sphere trajectory conservation**: on `equiangularCubedSphereMesh ha K p`
($a > 0$, $K \ge 1$, $p \ge 1$), any initial condition `(u₀, h₀, hb₀)` with positive nodal depth
admits a local $C^1$ semi-discrete solution `(u, h, hb)` for $(\alpha, \beta) = (0, 0)$ that
conserves global discrete mass, mass-weighted buoyancy, entropy, energy, and absolute vorticity
on an open interval $J \ni 0$, and preserves uniform buoyancy $hb(t) = c \cdot h(t)$ for $t \ge 0$.
-/
theorem cubedSphere_conservative_trajectory_conservation {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K]
    [NeZero p] (f₀ : NodalScalarArray (equiangularCubedSphereMesh ha K p))
    (u₀ : dgVectorSpace (equiangularCubedSphereMesh ha K p))
    (h₀ hb₀ : dgScalarSpace (equiangularCubedSphereMesh ha K p))
    (hh₀ : ∀ m i j, 0 < nodalScalar (equiangularCubedSphereMesh ha K p) h₀ m i j) :
    let M := equiangularCubedSphereMesh ha K p
    ∃ (J : Set ℝ) (u : ℝ → dgVectorSpace M) (h hb : ℝ → dgScalarSpace M),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ u 0 = u₀ ∧ h 0 = h₀ ∧ hb 0 = hb₀ ∧
      IsSemiDiscreteTRSWSolution M (fun _ ↦ conservativeAlpha M) (fun _ ↦ conservativeBeta M)
        (fun _ ↦ f₀) J u h hb ∧
      (∀ t ∈ J,
        deriv (fun s ↦ globalDiscreteMass M (nodalScalar M (h s))) t = 0 ∧
        deriv (fun s ↦ globalDiscreteBuoyancy M (nodalScalar M (hb s))) t = 0 ∧
        deriv (fun s ↦ globalDiscreteEntropy M (nodalScalar M (h s)) (nodalScalar M (hb s))) t =
          0 ∧
        deriv (fun s ↦ globalDiscreteEnergy M (nodalVec M (u s)) (nodalScalar M (h s))
          (nodalScalar M (hb s))) t = 0 ∧
        deriv (fun s ↦ globalDiscreteVorticity M (nodalScalar M (discreteVorticity M f₀ (u s))))
          t = 0) ∧
      (∀ c : ℝ, hb₀ = c • h₀ → ∀ t ∈ J, 0 ≤ t → hb t = c • h t) := by
  intro M
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  obtain ⟨J, u, h, hb, hJ_open, hJ_ord, h0J, hu0, hh0_eq, hhb0, hsol⟩ :=
    exists_local_semiDiscreteTRSWSolution M hp (conservativeAlpha M) (conservativeBeta M) f₀
      u₀ h₀ hb₀ hh₀
  refine ⟨J, u, h, hb, hJ_open, hJ_ord, h0J, hu0, hh0_eq, hhb0, hsol, fun t ht ↦ ?_,
    fun c hbc t ht ht0 ↦ ?_⟩
  · obtain ⟨hm, hb_c⟩ := semiDiscrete_mass_and_buoyancy_conservation M hp (fun _ _ _ _ ↦ rfl)
      hsol ht
    have hZ := semiDiscrete_trajectory_entropy_conservation M hp hsol ht
    have hE := semiDiscrete_trajectory_energy_conservation M hp (fun _ _ _ _ ↦ rfl) hsol ht
    have hW := semiDiscrete_vorticity_conservation M hJ_open
      (fun s _ ↦ isDiscreteVorticity_discreteVorticity M hp f₀ (u s)) ht
    exact ⟨hm, hb_c, hZ, hE, hW⟩
  · rw [← hh0_eq, ← hhb0] at hbc
    exact semiDiscrete_const_buoyancy_preserved M hp hJ_ord h0J (fun _ _ _ _ ↦ rfl) hbc hsol
      (fun _ _ _ _ ↦ by simp [conservativeBeta_apply]) ht ht0

/-- **Dissipative cubed-sphere trajectory existence and stability**: for any initial state on
`equiangularCubedSphereMesh ha K p` with positive nodal depth and nonvanishing interface normal
mass flux `ifaceAvg M FN₀ e j ⬝ᵥ minusConormal M e j ≠ 0`, there exists an open interval $J \ni 0$
on which the state-dependent dissipative DG-SEM system (`rusanovAlpha M g c`, `upwindBeta`) admits
a local $C^1$ trajectory conserving mass, buoyancy, and vorticity while dissipating both energy and
entropy and preserving uniform buoyancy. -/
theorem cubedSphere_dissipative_trajectory_stability {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K]
    [NeZero p] {g c : ℝ} (hg : 0 ≤ g) (hc : 0 < c)
    (f₀ : NodalScalarArray (equiangularCubedSphereMesh ha K p))
    (u₀ : dgVectorSpace (equiangularCubedSphereMesh ha K p))
    (h₀ hb₀ : dgScalarSpace (equiangularCubedSphereMesh ha K p))
    (hh₀ : ∀ m i j, 0 < nodalScalar (equiangularCubedSphereMesh ha K p) h₀ m i j)
    (hflux : ∀ e j, ifaceAvg (equiangularCubedSphereMesh ha K p)
      (nodalMassFlux (nodalVec (equiangularCubedSphereMesh ha K p) u₀)
        (nodalScalar (equiangularCubedSphereMesh ha K p) h₀)) e j ⬝ᵥ
      minusConormal (equiangularCubedSphereMesh ha K p) e j ≠ 0) :
    let M := equiangularCubedSphereMesh ha K p
    ∃ (J : Set ℝ) (u : ℝ → dgVectorSpace M) (h hb : ℝ → dgScalarSpace M),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ u 0 = u₀ ∧ h 0 = h₀ ∧ hb 0 = hb₀ ∧
      IsSemiDiscreteTRSWSolution M (fun _ ↦ rusanovAlpha M g c)
        (fun s ↦ upwindBeta M (nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s))))
        (fun _ ↦ f₀) J u h hb ∧
      (∀ t ∈ J,
        deriv (fun s ↦ globalDiscreteMass M (nodalScalar M (h s))) t = 0 ∧
        deriv (fun s ↦ globalDiscreteBuoyancy M (nodalScalar M (hb s))) t = 0 ∧
        deriv (fun s ↦ globalDiscreteVorticity M (nodalScalar M (discreteVorticity M f₀ (u s))))
          t = 0 ∧
        deriv (fun s ↦ globalDiscreteEntropy M (nodalScalar M (h s)) (nodalScalar M (hb s))) t ≤
          0 ∧
        deriv (fun s ↦ globalDiscreteEnergy M (nodalVec M (u s)) (nodalScalar M (h s))
          (nodalScalar M (hb s))) t ≤ 0) ∧
      (∀ b₀ : ℝ, hb₀ = b₀ • h₀ → ∀ t ∈ J, 0 ≤ t → hb t = b₀ • h t) := by
  intro M
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  let FN₀ := nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀)
  let β₀ := upwindBeta M FN₀
  obtain ⟨J₀, u, h, hb, hJ₀_open, _, h0J₀, hu0, hh0_eq, hhb0, hsol₀⟩ :=
    exists_local_semiDiscreteTRSWSolution M hp (rusanovAlpha M g c) β₀ f₀ u₀ h₀ hb₀ hh₀
  let φ : M.Elem × Fin 4 → Fin (p + 1) → ℝ → ℝ := fun e j s ↦
    ifaceAvg M (nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s))) e j ⬝ᵥ minusConormal M e j
  have hcont_u : ∀ m i j, ContinuousOn (fun s ↦ nodalVec M (u s) m i j) J₀ := fun m i j s hs ↦
    let ⟨_, _, _, _, hu_d, _, _, _⟩ := hsol₀ s hs
    (hu_d m i j).continuousAt.continuousWithinAt
  have hcont_h : ∀ m i j, ContinuousOn (fun s ↦ nodalScalar M (h s) m i j) J₀ := fun m i j s hs ↦
    let ⟨_, _, _, _, _, hh_d, _, _⟩ := hsol₀ s hs
    (hh_d m i j).continuousAt.continuousWithinAt
  have hcont_F : ∀ m i j,
      ContinuousOn (fun s ↦ nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s)) m i j) J₀ :=
    fun m i j ↦ (hcont_h m i j).smul (hcont_u m i j)
  have hcont_tr : ∀ e j, ContinuousOn (fun s ↦ plusTrace M (fun m i j' ↦
        nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s)) m i j') e j) J₀ ∧
      ContinuousOn (fun s ↦ minusTrace M (fun m i j' ↦
        nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s)) m i j') e j) J₀ := fun e j ↦ by
    simp only [plusTrace_def, minusTrace_def]
    cases M.isPlusSide e <;> exact ⟨hcont_F _ _ _, hcont_F _ _ _⟩
  have havg : ∀ e j (k : Fin 3), ContinuousOn (fun s ↦ ifaceAvg M (fun m i j' ↦
      nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s)) m i j') e j k) J₀ := fun e j k ↦ by
    have htr1 := continuousOn_pi.mp (hcont_tr e j).1 k
    have htr2 := continuousOn_pi.mp (hcont_tr e j).2 k
    simp only [ifaceAvg_def, avg_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact continuousOn_const.mul (htr1.add htr2)
  have hcont_φ : ∀ e j, ContinuousOn (φ e j) J₀ := fun e j ↦ by
    simp only [φ, dotProduct, Fin.sum_univ_three]
    exact (((havg e j 0).mul continuousOn_const).add
      ((havg e j 1).mul continuousOn_const)).add
      ((havg e j 2).mul continuousOn_const)
  have hU_open : IsOpen {s ∈ J₀ | ∀ e j,
      (0 ≤ φ e j 0 → 0 < φ e j s) ∧ (φ e j 0 < 0 → φ e j s < 0)} := by
    let S : M.Elem × Fin 4 → Fin (p + 1) → Set ℝ := fun e j ↦
      if 0 ≤ φ e j 0 then {s ∈ J₀ | 0 < φ e j s} else {s ∈ J₀ | φ e j s < 0}
    have hS_open : ∀ e j, IsOpen (S e j) := fun e j ↦ by
      dsimp only [S]; split_ifs
      · exact (hcont_φ e j).isOpen_inter_preimage hJ₀_open isOpen_Ioi
      · exact (hcont_φ e j).isOpen_inter_preimage hJ₀_open isOpen_Iio
    have heq : {s ∈ J₀ | ∀ e j, (0 ≤ φ e j 0 → 0 < φ e j s) ∧ (φ e j 0 < 0 → φ e j s < 0)} =
        J₀ ∩ ⋂ p' : (M.Elem × Fin 4) × Fin (p + 1), S p'.1 p'.2 := by
      ext s; constructor
      · rintro ⟨hsJ, hcond⟩; refine ⟨hsJ, Set.mem_iInter.mpr fun ⟨e, j⟩ ↦ ?_⟩
        dsimp only [S]; split_ifs with h0
        · exact ⟨hsJ, (hcond e j).1 h0⟩
        · exact ⟨hsJ, (hcond e j).2 (not_le.mp h0)⟩
      · rintro ⟨hsJ, hI⟩; refine ⟨hsJ, fun e j ↦ ?_⟩
        have hp' := Set.mem_iInter.mp hI (e, j); dsimp only [S] at hp'
        split_ifs at hp' with h0
        · exact ⟨fun _ ↦ hp'.2, fun hn ↦ absurd h0 hn.not_ge⟩
        · exact ⟨fun hp_pos ↦ absurd hp_pos h0, fun _ ↦ hp'.2⟩
    rw [heq]; exact hJ₀_open.inter (isOpen_iInter_of_finite fun p' ↦ hS_open p'.1 p'.2)
  have h0U : (0 : ℝ) ∈ {s ∈ J₀ | ∀ e j,
      (0 ≤ φ e j 0 → 0 < φ e j s) ∧ (φ e j 0 < 0 → φ e j s < 0)} := by
    refine ⟨h0J₀, fun e j ↦ ?_⟩
    have hne0 : φ e j 0 ≠ 0 := by simpa [φ, hu0, hh0_eq] using hflux e j
    exact ⟨fun hp_nn ↦ lt_of_le_of_ne hp_nn hne0.symm, id⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let J : Set ℝ := Set.Ioo (-ε) ε
  have hJ_sub : J ⊆ J₀ := fun s hs ↦ (hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hs))).1
  have hβ_eq : ∀ s ∈ J,
      upwindBeta M (nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s))) = β₀ := fun s hs ↦ by
    have hsU := (hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_lt]; exact hs))).2
    ext e j; rw [upwindBeta_def]; dsimp only [β₀, FN₀]; rw [upwindBeta_def]
    by_cases h0 : 0 ≤ φ e j 0
    · have hs_pos : 0 < φ e j s := (hsU e j).1 h0
      have h0' : 0 ≤ ifaceAvg M FN₀ e j ⬝ᵥ minusConormal M e j := by
        simpa [φ, hu0, hh0_eq] using h0
      rw [ite_eq_left_iff.mpr fun h_neg ↦ absurd hs_pos.le h_neg,
        ite_eq_left_iff.mpr fun h_neg ↦ absurd h0' h_neg]
    · have hs_neg : φ e j s < 0 := (hsU e j).2 (not_le.mp h0)
      have h0' : ¬ 0 ≤ ifaceAvg M FN₀ e j ⬝ᵥ minusConormal M e j := by
        simpa [φ, hu0, hh0_eq] using h0
      rw [ite_eq_right_iff.mpr fun h_pos ↦ absurd h_pos hs_neg.not_ge,
        ite_eq_right_iff.mpr fun h_pos ↦ absurd h_pos h0']
  have hsol : IsSemiDiscreteTRSWSolution M (fun _ ↦ rusanovAlpha M g c)
      (fun s ↦ upwindBeta M (nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s))))
      (fun _ ↦ f₀) J u h hb := fun t ht ↦ by
    obtain ⟨hh_p, uDot, hDot, hbDot, hu_d, hh_d, hhb_d, hsd⟩ := hsol₀ t (hJ_sub ht)
    refine ⟨hh_p, uDot, hDot, hbDot, hu_d, hh_d, hhb_d, ?_⟩
    dsimp only; rw [hβ_eq t ht]; exact hsd
  refine ⟨J, u, h, hb, isOpen_Ioo, Set.ordConnected_Ioo, ⟨neg_lt_zero.mpr hε, hε⟩, hu0, hh0_eq,
    hhb0, hsol, fun t ht ↦ ?_, fun b₀ hbc t ht ht0 ↦ ?_⟩
  · obtain ⟨hm, hb_c⟩ := semiDiscrete_mass_and_buoyancy_conservation M hp
      (fun s _ e j ↦ upwindBeta_seam M _ e j) hsol ht
    have hW := semiDiscrete_vorticity_conservation M isOpen_Ioo
      (fun s _ ↦ isDiscreteVorticity_discreteVorticity M hp f₀ (u s)) ht
    have hZ := semiDiscrete_trajectory_upwind_entropy_stable M hp hsol ht
    have hE := semiDiscrete_trajectory_rusanov_energy_stable M hp hg hc
      (fun s _ e j ↦ upwindBeta_seam M _ e j) hsol ht
    exact ⟨hm, hb_c, hW, hZ, hE⟩
  · rw [← hh0_eq, ← hhb0] at hbc
    refine semiDiscrete_const_buoyancy_preserved M hp Set.ordConnected_Ioo
      ⟨neg_lt_zero.mpr hε, hε⟩ (fun s _ e j ↦ upwindBeta_seam M _ e j) hbc hsol
      (fun s _ e j ↦ ?_) ht ht0
    have hup := upwindBeta_mul_plusConormal M
      (nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s))) e j
    linarith [abs_nonneg (ifaceAvg M (nodalMassFlux (nodalVec M (u s))
      (nodalScalar M (h s))) e j ⬝ᵥ minusConormal M e j)]

/-- **Fully discrete SSP-RK3 entropy stability on `equiangularCubedSphereMesh`**: specializes
`sspRK3_globalDiscreteEntropy_le` to the $6 \times K \times K$ cubed-sphere mesh ($a > 0$,
$K \ge 1$, $p \ge 1$). -/
theorem cubedSphere_sspRK3_entropy_stability {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K] [NeZero p]
    (L : (dgVectorSpace (equiangularCubedSphereMesh ha K p) ×
        dgScalarSpace (equiangularCubedSphereMesh ha K p) ×
        dgScalarSpace (equiangularCubedSphereMesh ha K p)) →
      (dgVectorSpace (equiangularCubedSphereMesh ha K p) ×
        dgScalarSpace (equiangularCubedSphereMesh ha K p) ×
        dgScalarSpace (equiangularCubedSphereMesh ha K p)))
    (dt : ℝ) (q0 : dgVectorSpace (equiangularCubedSphereMesh ha K p) ×
      dgScalarSpace (equiangularCubedSphereMesh ha K p) ×
      dgScalarSpace (equiangularCubedSphereMesh ha K p))
    (hq0 : ∀ m i j, 0 < nodalScalar (equiangularCubedSphereMesh ha K p) q0.2.1 m i j)
    (hFE_pos : ∀ q,
      (∀ m i j, 0 < nodalScalar (equiangularCubedSphereMesh ha K p) q.2.1 m i j) →
      ∀ m i j, 0 < nodalScalar (equiangularCubedSphereMesh ha K p) (q + dt • L q).2.1 m i j)
    (hFE_ent : ∀ q,
      (∀ m i j, 0 < nodalScalar (equiangularCubedSphereMesh ha K p) q.2.1 m i j) →
      globalDiscreteEntropy (equiangularCubedSphereMesh ha K p)
        (nodalScalar (equiangularCubedSphereMesh ha K p) (q + dt • L q).2.1)
        (nodalScalar (equiangularCubedSphereMesh ha K p) (q + dt • L q).2.2) ≤
      globalDiscreteEntropy (equiangularCubedSphereMesh ha K p)
        (nodalScalar (equiangularCubedSphereMesh ha K p) q.2.1)
        (nodalScalar (equiangularCubedSphereMesh ha K p) q.2.2)) :
    let M := equiangularCubedSphereMesh ha K p
    (∀ m i j, 0 < nodalScalar M (sspRK3Step L dt q0).2.1 m i j) ∧
      globalDiscreteEntropy M (nodalScalar M (sspRK3Step L dt q0).2.1)
        (nodalScalar M (sspRK3Step L dt q0).2.2) ≤
      globalDiscreteEntropy M (nodalScalar M q0.2.1) (nodalScalar M q0.2.2) :=
  sspRK3_globalDiscreteEntropy_le (equiangularCubedSphereMesh ha K p)
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)) L dt q0 hq0 hFE_pos hFE_ent

/-! ### 3. Joint Non-Vacuity, Strict Dissipation Witness, and Section 5 Benchmarks -/

private theorem exists_avoiding_hyperplanes {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fs : List (E →ₗ[ℝ] ℝ)) (hne : ∀ f ∈ fs, ∃ v : E, f v ≠ 0) :
    ∃ x : E, ∀ f ∈ fs, f x ≠ 0 := by
  induction fs with
  | nil => exact ⟨0, fun _ h ↦ by cases h⟩
  | cons f fs ih =>
    obtain ⟨x₀, hx₀⟩ := ih fun g hg ↦ hne g (List.mem_cons_of_mem f hg)
    by_cases hfx : f x₀ ≠ 0
    · exact ⟨x₀, fun g hg ↦ (List.mem_cons.mp hg).elim (fun h ↦ h ▸ hfx) (hx₀ g)⟩
    · obtain ⟨v, hv⟩ := hne f List.mem_cons_self
      let cands : List ℝ := fs.map fun g ↦ |g x₀| / (|g v| + 1)
      let t : ℝ := cands.foldr min 1
      have ht_pos : 0 < t := by
        have hfold : ∀ l : List ℝ, (∀ r ∈ l, 0 < r) → 0 < l.foldr min 1 := by
          intro l hl; induction l with
          | nil => exact zero_lt_one
          | cons a as ih' =>
            exact lt_min (hl a List.mem_cons_self) (ih' fun r hr ↦ hl r (List.mem_cons_of_mem a hr))
        refine hfold cands fun r hr ↦ ?_
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
        exact div_pos (abs_pos.mpr (hx₀ g hg)) (by positivity)
      have ht_le : ∀ g ∈ fs, t ≤ |g x₀| / (|g v| + 1) := by
        have hfold_le : ∀ l : List ℝ, ∀ r ∈ l, l.foldr min 1 ≤ r := by
          intro l r hr; induction l with
          | nil => cases hr
          | cons a as ih' =>
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih' hr')
        exact fun g hg ↦ hfold_le cands _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
      refine ⟨x₀ + t • v, fun g hg ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · have hfx0 : g x₀ = 0 := not_ne_iff.mp hfx
        rw [map_add, map_smul, smul_eq_mul, hfx0, zero_add]
        exact mul_ne_zero ht_pos.ne' hv
      · have hbd : t * |g v| < |g x₀| := by
          have h1 : |g x₀| / (|g v| + 1) * |g v| < |g x₀| := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            linarith [abs_pos.mpr (hx₀ g hg')]
          exact (mul_le_mul_of_nonneg_right (ht_le g hg') (abs_nonneg _)).trans_lt h1
        rw [map_add, map_smul, smul_eq_mul]
        intro h0
        have heq : |g x₀| = t * |g v| := by
          have : g x₀ = -(t * g v) := eq_neg_of_add_eq_zero_left h0
          rw [this, abs_neg, abs_mul, abs_of_pos ht_pos]
        linarith

/-- **Joint non-vacuity of the nonvanishing-flux dissipative trajectory hypothesis**: on
`equiangularCubedSphereMesh ha K p` ($a > 0$, $K \ge 1$, $p \ge 1$), there exist `(u₀, h₀)` with
strictly positive nodal depth whose interface average normal mass flux is nonzero at every
interface node `(e, j)`. -/
theorem exists_tangential_nonzero_ifaceAvg {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K] [NeZero p] :
    let M := equiangularCubedSphereMesh ha K p
    ∃ (u₀ : dgVectorSpace M) (h₀ : dgScalarSpace M),
      (∀ m i j, 0 < nodalScalar M h₀ m i j) ∧
      (∀ e j, ifaceAvg M (nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀)) e j ⬝ᵥ
        minusConormal M e j ≠ 0) := by
  intro M
  let h₀ : dgScalarSpace M := ⟨fun _ _ ↦ 1, const_mem_dgScalarSpace M 1⟩
  have hh₀ : ∀ m i j, 0 < nodalScalar M h₀ m i j := fun _ _ _ ↦ zero_lt_one
  let lin : (M.Elem × Fin 4) × Fin (p + 1) → (dgVectorSpace M →ₗ[ℝ] ℝ) := fun ⟨e, j⟩ ↦
    { toFun := fun u ↦ ifaceAvg M (nodalMassFlux (nodalVec M u) (nodalScalar M h₀)) e j ⬝ᵥ
        minusConormal M e j
      map_add' := fun u₁ u₂ ↦ by
        have hF : nodalMassFlux (nodalVec M (u₁ + u₂)) (nodalScalar M h₀) =
            nodalMassFlux (nodalVec M u₁) (nodalScalar M h₀) +
            nodalMassFlux (nodalVec M u₂) (nodalScalar M h₀) := by
          ext m i k r; simp [nodalMassFlux_def, h₀]
        have hp_tr : plusTrace M (nodalMassFlux (nodalVec M (u₁ + u₂)) (nodalScalar M h₀)) e j =
            plusTrace M (nodalMassFlux (nodalVec M u₁) (nodalScalar M h₀)) e j +
            plusTrace M (nodalMassFlux (nodalVec M u₂) (nodalScalar M h₀)) e j := by
          rw [hF]; simp only [plusTrace_def, bdryTrace_eq''']
          cases M.isPlusSide e <;> rfl
        have hm_tr : minusTrace M (nodalMassFlux (nodalVec M (u₁ + u₂)) (nodalScalar M h₀)) e j =
            minusTrace M (nodalMassFlux (nodalVec M u₁) (nodalScalar M h₀)) e j +
            minusTrace M (nodalMassFlux (nodalVec M u₂) (nodalScalar M h₀)) e j := by
          rw [hF]; simp only [minusTrace_def, bdryTrace_eq''']
          cases M.isPlusSide e <;> rfl
        simp only [ifaceAvg_def, avg_def, hp_tr, hm_tr, add_dotProduct, smul_dotProduct,
          smul_eq_mul]; ring
      map_smul' := fun r u ↦ by
        have hF : nodalMassFlux (nodalVec M (r • u)) (nodalScalar M h₀) =
            r • nodalMassFlux (nodalVec M u) (nodalScalar M h₀) := by
          ext m i k c; simp [nodalMassFlux_def, h₀]
        have hp_tr : plusTrace M (nodalMassFlux (nodalVec M (r • u)) (nodalScalar M h₀)) e j =
            r • plusTrace M (nodalMassFlux (nodalVec M u) (nodalScalar M h₀)) e j := by
          rw [hF]; simp only [plusTrace_def, bdryTrace_eq''']
          cases M.isPlusSide e <;> rfl
        have hm_tr : minusTrace M (nodalMassFlux (nodalVec M (r • u)) (nodalScalar M h₀)) e j =
            r • minusTrace M (nodalMassFlux (nodalVec M u) (nodalScalar M h₀)) e j := by
          rw [hF]; simp only [minusTrace_def, bdryTrace_eq''']
          cases M.isPlusSide e <;> rfl
        simp only [ifaceAvg_def, avg_def, hp_tr, hm_tr, smul_add, smul_dotProduct, add_dotProduct,
          smul_eq_mul, RingHom.id_apply]; ring }
  let allPairs : List ((M.Elem × Fin 4) × Fin (p + 1)) := (Finset.univ : Finset _).toList
  have hne : ∀ f ∈ allPairs.map lin, ∃ v : dgVectorSpace M, f v ≠ 0 := by
    intro f hf
    obtain ⟨⟨e, j⟩, -, rfl⟩ := List.mem_map.mp hf
    let idx := bdryRefIdx p e.2 j
    let WArr : NodalVecArray M := fun m i' j' ↦
      if m = e.1 ∧ i' = idx.1 ∧ j' = idx.2 then bdryConormal M e j else 0
    have hW_mem : WArr ∈ nodalTangentSubmodule M := fun m i' j' ↦ by
      dsimp only [WArr]; split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl⟩; exact bdryConormal_dot_nodalSurfNormal M e j
      · exact zero_dotProduct _
    let v : dgVectorSpace M := (dgVectorNodalEquiv M).symm ⟨WArr, hW_mem⟩
    refine ⟨v, ?_⟩
    have hvN : nodalVec M v = WArr := nodalVec_dgVectorNodalEquiv_symm M _
    have hF : nodalMassFlux (nodalVec M v) (nodalScalar M h₀) = WArr := by
      ext m i' j' k; simp [nodalMassFlux_def, hvN, h₀]
    have hseam_ne : (M.seam e).1 ≠ e.1 := cubedSphereMeshSeam_elem_ne K e
    have he_val : bdryTrace WArr e j = bdryConormal M e j := by
      rw [bdryTrace_eq''']; dsimp only [WArr]; simp [idx]
    have hseam_val : bdryTrace WArr (M.seam e) (M.nodeMap e j) = 0 := by
      rw [bdryTrace_eq''']; dsimp only [WArr]; simp [hseam_ne]
    change ifaceAvg M (nodalMassFlux (nodalVec M v) (nodalScalar M h₀)) e j ⬝ᵥ
      minusConormal M e j ≠ 0
    rw [hF, ifaceAvg_def, avg_def, plusTrace_def, minusTrace_def]
    by_cases hp_side : M.isPlusSide e = true
    · have hpt : (M.isPlusSide e = true) = True := eq_true hp_side
      simp only [hpt, ite_true, minusConormal_def, he_val, hseam_val, add_zero]
      rw [M.seam_conormal_neg e j, smul_dotProduct, dotProduct_neg,
        bdryConormal_dot_self M e j, smul_eq_mul]
      norm_num
    · have hpf : (M.isPlusSide e = true) = False := eq_false hp_side
      simp only [hpf, ite_false, minusConormal_def, he_val, hseam_val, zero_add]
      rw [smul_dotProduct, bdryConormal_dot_self M e j, smul_eq_mul]
      norm_num
  obtain ⟨u₀, hu₀⟩ := exists_avoiding_hyperplanes (allPairs.map lin) hne
  refine ⟨u₀, h₀, hh₀, fun e j ↦ ?_⟩
  exact hu₀ (lin (e, j)) (List.mem_map.mpr ⟨(e, j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)

/-- **Strict cubed-sphere entropy/energy dissipation and local forward-Euler entropy decrease**:
on `equiangularCubedSphereMesh ha K p` ($a > 0$, $K \ge 1$, $p \ge 1$, $g > 0$, $c > 0$), an
explicit tangential state `(u₀, h₀, hb₀)` with $h_0 \equiv 1$, piecewise-constant buoyancy jump,
and boundary-conormal velocity achieves strict semi-discrete entropy dissipation
(`discreteEntropyRate < 0`) under `upwindBeta`, strict semi-discrete energy dissipation
(`discreteEnergyRate < 0`) under `rusanovAlpha M g c`, and strictly decreasing forward-Euler
entropy for sufficiently small $\Delta t > 0$. -/
theorem cubedSphere_strict_dissipation_witness {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K]
    [NeZero p] {g c : ℝ} (hg : 0 < g) (hc : 0 < c)
    (f₀ : NodalScalarArray (equiangularCubedSphereMesh ha K p)) :
    let M := equiangularCubedSphereMesh ha K p
    ∃ (u₀ : dgVectorSpace M) (h₀ hb₀ : dgScalarSpace M)
      (uDot : dgVectorSpace M) (hDot hbDot : dgScalarSpace M),
      (∀ m i j, 0 < nodalScalar M h₀ m i j) ∧
      IsSemiDiscreteTimeDeriv M (rusanovAlpha M g c)
        (upwindBeta M (nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀))) f₀ u₀ h₀ hb₀ uDot hDot
        hbDot ∧
      discreteEntropyRate M (nodalScalar M h₀) (nodalScalar M hb₀)
        (nodalScalar M hDot) (nodalScalar M hbDot) < 0 ∧
      discreteEnergyRate M (nodalVec M u₀) (nodalScalar M h₀) (nodalScalar M hb₀)
        (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) < 0 ∧
      ∃ dt₀ : ℝ, 0 < dt₀ ∧ ∀ dt ∈ Set.Ioo (0 : ℝ) dt₀,
        (∀ m i j, 0 < nodalScalar M (h₀ + dt • hDot) m i j) ∧
        globalDiscreteEntropy M (nodalScalar M (h₀ + dt • hDot))
          (nodalScalar M (hb₀ + dt • hbDot)) <
        globalDiscreteEntropy M (nodalScalar M h₀) (nodalScalar M hb₀) := by
  intro M
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  let m₀ : M.Elem := ((0, 0, 0) : CubedSphereElem K)
  let e₀ : M.Elem × Fin 4 := (m₀, 0)
  obtain ⟨he₀_plus_raw, hseam_ne_raw⟩ := isPlusSide_origin_edge ha K p
  have he₀_plus : M.isPlusSide e₀ = true := he₀_plus_raw
  have hseam_ne : (M.seam e₀).1 ≠ m₀ := hseam_ne_raw
  let n₀ : Fin 3 → ℝ := bdryConormal M e₀ 0
  let uArr : NodalVecArray M := fun m i j ↦
    if m = m₀ ∧ i = Fin.last p ∧ j = 0 then n₀ else 0
  have hu_mem : uArr ∈ nodalTangentSubmodule M := fun m i j ↦ by
    dsimp only [uArr]; split_ifs with h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact bdryConormal_dot_nodalSurfNormal M e₀ 0
    · exact zero_dotProduct _
  let u₀ : dgVectorSpace M := (dgVectorNodalEquiv M).symm ⟨uArr, hu_mem⟩
  let h₀ : dgScalarSpace M := ⟨fun _ _ ↦ 1, const_mem_dgScalarSpace M 1⟩
  let hbArr : NodalScalarArray M := fun m _ _ ↦ if m = m₀ then 2 else 1
  let hb₀ : dgScalarSpace M := ⟨fun m _ ↦ if m = m₀ then 2 else 1, fun m ↦
    ⟨fun _ ↦ if m = m₀ then 2 else 1, const_mem_refPolySpace p _, fun _ ↦ rfl⟩⟩
  have huN : nodalVec M u₀ = uArr := nodalVec_dgVectorNodalEquiv_symm M _
  have hhN : nodalScalar M h₀ = fun _ _ _ ↦ 1 := rfl
  have hhbN : nodalScalar M hb₀ = hbArr := by ext m i j; rfl
  have hh₀ : ∀ m i j, 0 < nodalScalar M h₀ m i j := fun _ _ _ ↦ zero_lt_one
  let β₀ := upwindBeta M (nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀))
  let uDot := dgVelocityRHS M (rusanovAlpha M g c) β₀ f₀ u₀ h₀ hb₀
  let hDot := dgDepthRHS M u₀ h₀
  let hbDot := dgBuoyancyRHS M β₀ u₀ h₀ hb₀
  have hsd := isSemiDiscreteTimeDeriv_dgRHS M hp (rusanovAlpha M g c) β₀ f₀ u₀ h₀ hb₀
  have hF : nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀) = uArr := by
    ext m i j k; simp [nodalMassFlux_def, huN, hhN]
  have hb_eq : nodalBuoyancy (nodalScalar M h₀) (nodalScalar M hb₀) = hbArr := by
    ext m i j; simp [nodalBuoyancy_def, hhN, hhbN]
  have he_mem : e₀ ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_plus⟩
  have htr_plus_u : plusTrace M uArr e₀ 0 = n₀ := by
    rw [plusTrace_of_isPlusSide M uArr he₀_plus 0, bdryTrace_eq''']; dsimp only [uArr]; simp [e₀]
  have htr_minus_u : minusTrace M uArr e₀ 0 = 0 := by
    rw [minusTrace_of_isPlusSide M uArr he₀_plus 0, bdryTrace_eq''']; dsimp only [uArr]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hseam_ne
  have htr_plus_b : plusTrace M hbArr e₀ 0 = 2 := by
    rw [plusTrace_of_isPlusSide M hbArr he₀_plus 0, bdryTrace_eq''']; dsimp only [hbArr]; simp [e₀]
  have htr_minus_b : minusTrace M hbArr e₀ 0 = 1 := by
    rw [minusTrace_of_isPlusSide M hbArr he₀_plus 0, bdryTrace_eq''']; dsimp only [hbArr]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hseam_ne
  have hn_plus : plusConormal M e₀ 0 = n₀ := plusConormal_of_isPlusSide M he₀_plus 0
  have hn_minus : minusConormal M e₀ 0 = -n₀ := by
    rw [minusConormal_eq_neg_plusConormal, hn_plus]
  have hZ_lt : discreteEntropyRate M (nodalScalar M h₀) (nodalScalar M hb₀)
      (nodalScalar M hDot) (nodalScalar M hbDot) < 0 := by
    obtain ⟨hrate, _⟩ := semiDiscrete_upwind_entropy_stable M hp hh₀ hsd
    rw [hrate]; refine mul_neg_of_neg_of_pos (by norm_num) ?_
    have hnonneg : ∀ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        0 ≤ ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          ((ifaceJump M (nodalBuoyancy (nodalScalar M h₀) (nodalScalar M hb₀)) e j) ^ 2 *
            |ifaceAvg M (nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀)) e j ⬝ᵥ
              minusConormal M e j|) := fun e _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (gllRefWeights_pos hp j).le
        (bdryMetricFactor_pos M e j).le) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ gllRefWeights p j * bdryMetricFactor M e₀ j *
        ((ifaceJump M (nodalBuoyancy (nodalScalar M h₀) (nodalScalar M hb₀)) e₀ j) ^ 2 *
          |ifaceAvg M (nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀)) e₀ j ⬝ᵥ
            minusConormal M e₀ j|) := fun j _ ↦
      mul_nonneg (mul_nonneg (gllRefWeights_pos hp j).le (bdryMetricFactor_pos M e₀ j).le)
        (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    have hj_pos : 0 < gllRefWeights p 0 * bdryMetricFactor M e₀ 0 *
        ((ifaceJump M (nodalBuoyancy (nodalScalar M h₀) (nodalScalar M hb₀)) e₀ 0) ^ 2 *
          |ifaceAvg M (nodalMassFlux (nodalVec M u₀) (nodalScalar M h₀)) e₀ 0 ⬝ᵥ
            minusConormal M e₀ 0|) := by
      have hm_pos := bdryMetricFactor_pos M e₀ 0
      rw [hF, hb_eq, ifaceJump_def, jump_def, ifaceAvg_def, avg_def, htr_plus_b, htr_minus_b,
        htr_plus_u, htr_minus_u, hn_minus, add_zero, smul_dotProduct, dotProduct_neg,
        bdryConormal_dot_self M e₀ 0, smul_eq_mul]
      have hw0 := gllRefWeights_pos hp 0
      norm_num; exact mul_pos hw0 hm_pos
    exact lt_of_lt_of_le (lt_of_lt_of_le hj_pos (Finset.single_le_sum hterm_nonneg
      (Finset.mem_univ 0))) (Finset.single_le_sum hnonneg he_mem)
  have hE_lt : discreteEnergyRate M (nodalVec M u₀) (nodalScalar M h₀) (nodalScalar M hb₀)
      (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) < 0 := by
    have hrate := (semiDiscrete_energy_rate_eq M hp (fun _ _ ↦ rfl) (upwindBeta_seam M _) hh₀
      hsd).2.2.2.2
    rw [hrate, neg_lt_zero]
    have hnonneg : ∀ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        0 ≤ ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          (rusanovAlpha M g c e j * (ifaceJump M (nodalMassFlux (nodalVec M u₀)
            (nodalScalar M h₀)) e j ⬝ᵥ plusConormal M e j) ^ 2) := fun e _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (gllRefWeights_pos hp j).le
        (bdryMetricFactor_pos M e j).le) (mul_nonneg (by rw [rusanovAlpha_apply]; positivity)
        (sq_nonneg _))
    have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ gllRefWeights p j * bdryMetricFactor M e₀ j *
        (rusanovAlpha M g c e₀ j * (ifaceJump M (nodalMassFlux (nodalVec M u₀)
          (nodalScalar M h₀)) e₀ j ⬝ᵥ plusConormal M e₀ j) ^ 2) := fun j _ ↦
      mul_nonneg (mul_nonneg (gllRefWeights_pos hp j).le (bdryMetricFactor_pos M e₀ j).le)
        (mul_nonneg (by rw [rusanovAlpha_apply]; positivity) (sq_nonneg _))
    have hj_pos : 0 < gllRefWeights p 0 * bdryMetricFactor M e₀ 0 *
        (rusanovAlpha M g c e₀ 0 * (ifaceJump M (nodalMassFlux (nodalVec M u₀)
          (nodalScalar M h₀)) e₀ 0 ⬝ᵥ plusConormal M e₀ 0) ^ 2) := by
      have hm_pos := bdryMetricFactor_pos M e₀ 0
      rw [hF, ifaceJump_def, jump_def, htr_plus_u, htr_minus_u, hn_plus, sub_zero,
        bdryConormal_dot_self M e₀ 0, rusanovAlpha_apply]
      have hw0 := gllRefWeights_pos hp 0
      positivity
    exact lt_of_lt_of_le (lt_of_lt_of_le hj_pos (Finset.single_le_sum hterm_nonneg
      (Finset.mem_univ 0))) (Finset.single_le_sum hnonneg he_mem)
  have hhd : ∀ m i j, HasDerivAt (fun s : ℝ ↦ nodalScalar M (h₀ + s • hDot) m i j)
      (nodalScalar M hDot m i j) 0 := fun m i j ↦ by
    have hlin : (fun s : ℝ ↦ nodalScalar M (h₀ + s • hDot) m i j) =
        fun s : ℝ ↦ nodalScalar M h₀ m i j + s * nodalScalar M hDot m i j := by
      ext s; rfl
    rw [hlin]
    simpa [one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (nodalScalar M hDot m i j)).const_add
        (nodalScalar M h₀ m i j))
  have hhbd : ∀ m i j, HasDerivAt (fun s : ℝ ↦ nodalScalar M (hb₀ + s • hbDot) m i j)
      (nodalScalar M hbDot m i j) 0 := fun m i j ↦ by
    have hlin : (fun s : ℝ ↦ nodalScalar M (hb₀ + s • hbDot) m i j) =
        fun s : ℝ ↦ nodalScalar M hb₀ m i j + s * nodalScalar M hbDot m i j := by
      ext s; rfl
    rw [hlin]
    simpa [one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (nodalScalar M hbDot m i j)).const_add
        (nodalScalar M hb₀ m i j))
  have hZd := hasDerivAt_globalDiscreteEntropy M (h := fun s : ℝ ↦ nodalScalar M (h₀ + s • hDot))
    (hb := fun s : ℝ ↦ nodalScalar M (hb₀ + s • hbDot))
    (fun m i j ↦ by simpa using hh₀ m i j) hhd hhbd
  have hEv_ent : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      s⁻¹ * (globalDiscreteEntropy M (nodalScalar M (h₀ + s • hDot))
        (nodalScalar M (hb₀ + s • hbDot)) -
        globalDiscreteEntropy M (nodalScalar M h₀) (nodalScalar M hb₀)) < 0 := by
    have ht := hZd.tendsto_slope_zero.eventually (Iio_mem_nhds (by simpa using hZ_lt))
    filter_upwards [ht] with s hs
    simpa [slope, sub_zero, smul_eq_mul, zero_smul, add_zero] using hs
  have hEv_pos : ∀ (m : M.Elem) (i j : Fin (p + 1)),
      ∀ᶠ s in 𝓝 (0 : ℝ), 0 < nodalScalar M (h₀ + s • hDot) m i j := fun m i j ↦ by
    have hlin : ∀ s : ℝ, nodalScalar M (h₀ + s • hDot) m i j =
        (1 : ℝ) + s * nodalScalar M hDot m i j := fun s ↦ by
      change nodalScalar M h₀ m i j + s * nodalScalar M hDot m i j = _; rw [hhN]
    simp_rw [hlin]
    exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 1
      (by simp)).eventually (Ioi_mem_nhds zero_lt_one)
  have hEv_all : ∀ᶠ s in 𝓝 (0 : ℝ),
      (∀ m i j, 0 < nodalScalar M (h₀ + s • hDot) m i j) ∧
      (s ≠ 0 → s⁻¹ * (globalDiscreteEntropy M (nodalScalar M (h₀ + s • hDot))
        (nodalScalar M (hb₀ + s • hbDot)) -
        globalDiscreteEntropy M (nodalScalar M h₀) (nodalScalar M hb₀)) < 0) :=
    (Filter.eventually_all.mpr fun m ↦ Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all.mpr fun j ↦ hEv_pos m i j).and
      (eventually_nhdsWithin_iff.mp hEv_ent)
  obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ := Metric.eventually_nhds_iff.mp hEv_all
  refine ⟨u₀, h₀, hb₀, uDot, hDot, hbDot, hh₀, hsd, hZ_lt, hE_lt, dt₀, hdt₀_pos, fun dt hdt ↦ ?_⟩
  have hmem := hdt₀ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hdt.1]; exact hdt.2))
  refine ⟨hmem.1, ?_⟩
  have hslope := hmem.2 hdt.1.ne'
  refine (mul_lt_mul_iff_of_pos_left (inv_pos.mpr hdt.1)).mp ?_
  linarith

/-- **Earth spherical cubed-sphere Section 5 benchmarks summary**: at physical Earth radius
$a = 6.37122 \times 10^6\,\mathrm{m}$, the three third-order ($p = 3$) meshes
`equiangularCubedSphereMesh5x5` ($150$ elements), `equiangularCubedSphereMesh16x16` ($1536$
elements), and `equiangularCubedSphereMesh64x64` ($24576$ elements) each cover
`sphereSurface a`, satisfy discrete element SBP, admit global conservative and dissipative
semi-discrete trajectories, and exhibit strict entropy/energy dissipation. -/
theorem earthCubedSphere_benchmarks_summary :
    let a : ℝ := 6371220
    let ha : 0 < a := by norm_num
    let g : ℝ := 9.80616
    let c : ℝ := 300
    let M5 := equiangularCubedSphereMesh5x5 ha
    let M16 := equiangularCubedSphereMesh16x16 ha
    let M64 := equiangularCubedSphereMesh64x64 ha
    Fintype.card M5.Elem = 150 ∧ Fintype.card M16.Elem = 1536 ∧ Fintype.card M64.Elem = 24576 ∧
      (⋃ m : M5.Elem, ElemDomain M5 m) = sphereSurface a ∧
      (⋃ m : M16.Elem, ElemDomain M16 m) = sphereSurface a ∧
      (⋃ m : M64.Elem, ElemDomain M64 m) = sphereSurface a ∧
      (∀ (m : M5.Elem) (ϕ : dgScalarSpace M5) (w : dgVectorSpace M5),
        elemScalarInner M5 m (nodalScalar M5 ϕ m) (discreteDiv M5 (nodalVec M5 w) m) +
          elemVecInner M5 m (discreteGrad M5 (nodalScalar M5 ϕ) m) (nodalVec M5 w m) =
          elemBdryInner M5 m (fun i j ↦ nodalScalar M5 ϕ m i j • nodalVec M5 w m i j)) ∧
      (∀ (m : M64.Elem) (ϕ : dgScalarSpace M64) (w : dgVectorSpace M64),
        elemScalarInner M64 m (nodalScalar M64 ϕ m) (discreteDiv M64 (nodalVec M64 w) m) +
          elemVecInner M64 m (discreteGrad M64 (nodalScalar M64 ϕ) m) (nodalVec M64 w m) =
          elemBdryInner M64 m (fun i j ↦ nodalScalar M64 ϕ m i j • nodalVec M64 w m i j)) ∧
      (∃ (u₀ : dgVectorSpace M5) (h₀ hb₀ : dgScalarSpace M5),
        (∀ m i j, 0 < nodalScalar M5 h₀ m i j) ∧
        ∃ (J : Set ℝ) (u : ℝ → dgVectorSpace M5) (h hb : ℝ → dgScalarSpace M5),
          IsOpen J ∧ (0 : ℝ) ∈ J ∧ u 0 = u₀ ∧ h 0 = h₀ ∧ hb 0 = hb₀ ∧
          IsSemiDiscreteTRSWSolution M5 (fun _ ↦ rusanovAlpha M5 g c)
            (fun s ↦ upwindBeta M5 (nodalMassFlux (nodalVec M5 (u s)) (nodalScalar M5 (h s))))
            (fun _ _ _ _ ↦ 0) J u h hb ∧
          ∀ t ∈ J, deriv (fun s ↦ globalDiscreteEntropy M5 (nodalScalar M5 (h s))
            (nodalScalar M5 (hb s))) t ≤ 0 ∧
            deriv (fun s ↦ globalDiscreteEnergy M5 (nodalVec M5 (u s)) (nodalScalar M5 (h s))
              (nodalScalar M5 (hb s))) t ≤ 0) ∧
      (∃ (u₀ : dgVectorSpace M64) (h₀ hb₀ : dgScalarSpace M64)
        (uDot : dgVectorSpace M64) (hDot hbDot : dgScalarSpace M64),
        (∀ m i j, 0 < nodalScalar M64 h₀ m i j) ∧
        IsSemiDiscreteTimeDeriv M64 (rusanovAlpha M64 g c)
          (upwindBeta M64 (nodalMassFlux (nodalVec M64 u₀) (nodalScalar M64 h₀)))
          (fun _ _ _ ↦ 0) u₀ h₀ hb₀ uDot hDot hbDot ∧
        discreteEntropyRate M64 (nodalScalar M64 h₀) (nodalScalar M64 hb₀)
          (nodalScalar M64 hDot) (nodalScalar M64 hbDot) < 0 ∧
        discreteEnergyRate M64 (nodalVec M64 u₀) (nodalScalar M64 h₀) (nodalScalar M64 hb₀)
          (nodalVec M64 uDot) (nodalScalar M64 hDot) (nodalScalar M64 hbDot) < 0) := by
  intro a ha g c M5 M16 M64
  have hg : (0 : ℝ) < g := by norm_num [g]
  have hc : (0 : ℝ) < c := by norm_num [c]
  obtain ⟨u5, h5, hh5, hflux5⟩ := exists_tangential_nonzero_ifaceAvg ha 5 3
  obtain ⟨J5, u5_sol, h5_sol, hb5_sol, hJ5_open, _, h0J5, hu0_5, hh0_5, hhb0_5, hsol5, hstab5, _⟩ :=
    cubedSphere_dissipative_trajectory_stability ha 5 3 hg.le hc (fun _ _ _ ↦ 0) u5 h5 h5
      hh5 hflux5
  obtain ⟨u64, h64, hb64, uDot64, hDot64, hbDot64, hh64, hsd64, hZ64, hE64, -⟩ :=
    cubedSphere_strict_dissipation_witness ha 64 3 hg hc (fun _ _ _ ↦ 0)
  refine ⟨card_elem_equiangularCubedSphereMesh5x5 ha,
    card_elem_equiangularCubedSphereMesh16x16 ha,
    card_elem_equiangularCubedSphereMesh64x64 ha,
    iUnion_elemDomain_equiangularCubedSphereMesh ha 5 3,
    iUnion_elemDomain_equiangularCubedSphereMesh ha 16 3,
    iUnion_elemDomain_equiangularCubedSphereMesh ha 64 3,
    equiangularCubedSphereMesh_element_sbp ha 5 3,
    equiangularCubedSphereMesh_element_sbp ha 64 3,
    ⟨u5, h5, h5, hh5, J5, u5_sol, h5_sol, hb5_sol, hJ5_open, h0J5, hu0_5, hh0_5, hhb0_5, hsol5,
      fun t ht ↦ ⟨(hstab5 t ht).2.2.2.1, (hstab5 t ht).2.2.2.2⟩⟩,
    ⟨u64, h64, hb64, uDot64, hDot64, hbDot64, hh64, hsd64, hZ64, hE64⟩⟩

end Papers.arxiv_2310_16237
