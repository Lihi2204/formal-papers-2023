module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Ostanin, Vasileios Angelidakis, Timo
   Plath, Sahar Pourandi, Anthony Thornton, Thomas Weinhart, "Rigid Clumps in the MercuryDPM
   Particle Dynamics Code", arXiv:2310.05027, https://arxiv.org/abs/2310.05027. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05027.ClumpSphereMesh

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rigid Clumps: Exact Moments and $O(1/N)$ Convergence of the Sphere Triangulation

Lean 4 formalization of the closed-form center of mass, diagonal inertia tensor, and $O(1/N)$
(and $O(1/N^2)$) mesh-refinement error bounds for the equispaced $N \times 2N$ latitude-longitude
sphere triangulation (`Section 4.1`) from Ostanin et al., *Rigid Clumps in the MercuryDPM Particle
Dynamics Code* (`arXiv:2310.05027`):

1. **Volume and mass bounds**: `surfaceSignedVolume_sphereFaces_le`,
   `sphereFaces_volume_error_sq_le`, `sphereFaces_volume_error_le`,
   `sphereFaces_mass_error_sq_le`, `sphereFaces_mass_error_le`.
2. **Exact center of mass**: `surfaceSignedFirstMoment_sphereFaces` and `surfaceCOM_sphereFaces`.
3. **Diagonal inertia tensor and convergence**: `surfaceSignedInertiaTensor_sphereFaces_zero`,
   `surfaceSignedInertiaTensor_sphereFaces`, `sphereFaces_inertia_error_sq_le`, and
   `sphereFaces_inertia_error_le`.
4. **Concrete $N = 4$ witness**: `witness_sphereMesh_N4`.

## Main declarations

- **Volume & mass convergence**: `surfaceSignedVolume_sphereFaces_le`,
  `sphereFaces_volume_error_sq_le`, `sphereFaces_volume_error_le`,
  `sphereFaces_mass_error_sq_le`, `sphereFaces_mass_error_le`.
- **Center of mass & inertia**: `surfaceSignedFirstMoment_sphereFaces`, `surfaceCOM_sphereFaces`,
  `surfaceSignedInertiaTensor_sphereFaces_zero`, `surfaceSignedInertiaTensor_sphereFaces`,
  `sphereFaces_inertia_error_sq_le`, `sphereFaces_inertia_error_le`, `witness_sphereMesh_N4`.

## Source correspondence

- `paper_arxiv.tex`, Section 4.1 (lines 541–553): convergence of
  discrete tetrahedral mass and principal moments of inertia to exact spherical moments as the
  angular refinement parameter $N$ increases.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_05027

open EuclideanGeometry
open scoped Matrix

/-! ### 1. Volume and Mass Convergence Bounds -/

section VolumeMassBounds

/-- The signed volume enclosed by the `N × (2 * N)` sphere mesh is bounded above by the exact
ball volume `(4 / 3) * π * r ^ 3` for all `2 ≤ N` and `0 ≤ r`. -/
theorem surfaceSignedVolume_sphereFaces_le {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O ≤
      (4 / 3 : ℝ) * Real.pi * r ^ 3 := by
  rw [surfaceSignedVolume_sphereFaces hN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (by positivity)
  have hδ_le : Real.pi / (N : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ N))
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le hδ_le
  have hsin_le : Real.sin (Real.pi / (N : ℝ)) ≤ Real.pi / (N : ℝ) := Real.sin_le hδ_pos.le
  have hcos_nonneg : 0 ≤ 1 + Real.cos (Real.pi / (N : ℝ)) := by
    linarith [Real.neg_one_le_cos (Real.pi / (N : ℝ))]
  have hcos_le : 1 + Real.cos (Real.pi / (N : ℝ)) ≤ 2 := by
    linarith [Real.cos_le_one (Real.pi / (N : ℝ))]
  have hprod : Real.sin (Real.pi / (N : ℝ)) * (1 + Real.cos (Real.pi / (N : ℝ))) ≤
      (Real.pi / (N : ℝ)) * 2 :=
    mul_le_mul hsin_le hcos_le hcos_nonneg (div_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
  have hN_nonneg : (0 : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) * r ^ 3 := by positivity
  calc
    (2 / 3 : ℝ) * (N : ℝ) * r ^ 3 * Real.sin (Real.pi / (N : ℝ)) *
        (1 + Real.cos (Real.pi / (N : ℝ)))
      = ((2 / 3 : ℝ) * (N : ℝ) * r ^ 3) *
          (Real.sin (Real.pi / (N : ℝ)) * (1 + Real.cos (Real.pi / (N : ℝ)))) := by ring
    _ ≤ ((2 / 3 : ℝ) * (N : ℝ) * r ^ 3) * ((Real.pi / (N : ℝ)) * 2) :=
        mul_le_mul_of_nonneg_left hprod hN_nonneg
    _ = (4 / 3 : ℝ) * Real.pi * r ^ 3 := by field_simp [hN0]; ring

/-- Quadratic-rate `O(1 / N ^ 2)` volume convergence error bound for the `N × (2 * N)` sphere
triangulation (`2 ≤ N`, `0 ≤ r`). -/
theorem sphereFaces_volume_error_sq_le {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    |(4 / 3 : ℝ) * Real.pi * r ^ 3 -
        Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O| ≤
      (2 * Real.pi ^ 3 * r ^ 3 / 3) / (N : ℝ) ^ 2 := by
  have hle := surfaceSignedVolume_sphereFaces_le hN c O hr
  rw [abs_of_nonneg (sub_nonneg.mpr hle), surfaceSignedVolume_sphereFaces hN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set δ := Real.pi / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hδ_lt2 : δ < 2 := by
    dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
  have hsin_lb : δ - δ ^ 3 / 6 ≤ Real.sin δ := (Real.sin_gt_sub_cube hδ_pos).le
  have hcos_lb : 2 - δ ^ 2 / 2 ≤ 1 + Real.cos δ := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]
  have h1_nonneg : 0 ≤ δ - δ ^ 3 / 6 := by nlinarith [sq_nonneg δ]
  have h2_nonneg : 0 ≤ 2 - δ ^ 2 / 2 := by nlinarith
  have hprod : (δ - δ ^ 3 / 6) * (2 - δ ^ 2 / 2) ≤ Real.sin δ * (1 + Real.cos δ) :=
    mul_le_mul hsin_lb hcos_lb h2_nonneg (le_trans h1_nonneg hsin_lb)
  have hpoly : 2 * δ - δ ^ 3 ≤ (δ - δ ^ 3 / 6) * (2 - δ ^ 2 / 2) := by
    have hδ5 : 0 ≤ δ ^ 5 := pow_nonneg hδ_pos.le 5
    have hδ3 : 0 ≤ δ ^ 3 := pow_nonneg hδ_pos.le 3
    linarith [show (δ - δ ^ 3 / 6) * (2 - δ ^ 2 / 2) - (2 * δ - δ ^ 3) =
      δ ^ 3 / 6 + δ ^ 5 / 12 by ring]
  have hNδ : (N : ℝ) * δ = Real.pi := by dsimp [δ]; field_simp [hN0]
  have hNδ3 : (N : ℝ) * δ ^ 3 = Real.pi ^ 3 / (N : ℝ) ^ 2 := by
    dsimp [δ]; field_simp [hN0]
  have hmain : 2 * Real.pi - Real.pi ^ 3 / (N : ℝ) ^ 2 ≤
      (N : ℝ) * (Real.sin δ * (1 + Real.cos δ)) := by
    have h := mul_le_mul_of_nonneg_left (le_trans hpoly hprod) (Nat.cast_nonneg N)
    rw [mul_sub, show (N : ℝ) * (2 * δ) = 2 * ((N : ℝ) * δ) by ring, hNδ, hNδ3] at h
    exact h
  have hr3 : 0 ≤ (2 / 3 : ℝ) * r ^ 3 := by positivity
  calc
    (4 / 3 : ℝ) * Real.pi * r ^ 3 -
        (2 / 3 : ℝ) * (N : ℝ) * r ^ 3 * Real.sin δ * (1 + Real.cos δ)
      = ((2 / 3 : ℝ) * r ^ 3) *
          (2 * Real.pi - (N : ℝ) * (Real.sin δ * (1 + Real.cos δ))) := by ring
    _ ≤ ((2 / 3 : ℝ) * r ^ 3) * (Real.pi ^ 3 / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hr3
    _ = (2 * Real.pi ^ 3 * r ^ 3 / 3) / (N : ℝ) ^ 2 := by ring

/-- First-order `O(1 / N)` volume convergence error bound for the `N × (2 * N)` sphere
triangulation (`2 ≤ N`, `0 ≤ r`). -/
theorem sphereFaces_volume_error_le {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    |(4 / 3 : ℝ) * Real.pi * r ^ 3 -
        Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O| ≤
      (2 * Real.pi ^ 3 * r ^ 3 / 3) / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hnum : 0 ≤ 2 * Real.pi ^ 3 * r ^ 3 / 3 := by positivity
  exact (sphereFaces_volume_error_sq_le hN c O hr).trans
    (div_le_div_of_nonneg_left hnum hN_pos hN_le_sq)

/-- Quadratic-rate `O(1 / N ^ 2)` mass convergence error bound for the `N × (2 * N)` sphere
triangulation (`0 ≤ ρ`, `2 ≤ N`, `0 ≤ r`). -/
theorem sphereFaces_mass_error_sq_le {ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} (hN : 2 ≤ N)
    (c O : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |Dynamics.ballMass ρ r - surfaceMass ρ (sphereFaces N) (spherePos N c r) O| ≤
      (2 * Real.pi ^ 3 * ρ * r ^ 3 / 3) / (N : ℝ) ^ 2 := by
  rw [Dynamics.ballMass_def, surfaceMass_def, ← mul_sub, abs_mul, abs_of_nonneg hρ]
  calc
    ρ * |(4 / 3 : ℝ) * Real.pi * r ^ 3 -
        Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O|
      ≤ ρ * ((2 * Real.pi ^ 3 * r ^ 3 / 3) / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sphereFaces_volume_error_sq_le hN c O hr) hρ
    _ = (2 * Real.pi ^ 3 * ρ * r ^ 3 / 3) / (N : ℝ) ^ 2 := by ring

/-- First-order `O(1 / N)` mass convergence error bound for the `N × (2 * N)` sphere
triangulation (`0 ≤ ρ`, `2 ≤ N`, `0 ≤ r`). -/
theorem sphereFaces_mass_error_le {ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} (hN : 2 ≤ N)
    (c O : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |Dynamics.ballMass ρ r - surfaceMass ρ (sphereFaces N) (spherePos N c r) O| ≤
      (2 * Real.pi ^ 3 * ρ * r ^ 3 / 3) / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hnum : 0 ≤ 2 * Real.pi ^ 3 * ρ * r ^ 3 / 3 := by positivity
  exact (sphereFaces_mass_error_sq_le hρ hN c O hr).trans
    (div_le_div_of_nonneg_left hnum hN_pos hN_le_sq)

end VolumeMassBounds

/-! ### 2. Quadrature Helpers and Exact Center of Mass -/

section SymmetryQuadrature

private def unitSpherePt (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

private def rotZ (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos φ, -Real.sin φ, 0], ![Real.sin φ, Real.cos φ, 0], ![0, 0, 1]]

private lemma fin_forall_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma rotZ_mulVec_unitSpherePt (θ φ ψ : ℝ) :
    rotZ φ *ᵥ unitSpherePt θ ψ = unitSpherePt θ (φ + ψ) := by
  ext k; fin_cases k <;>
    simp [rotZ, unitSpherePt, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Real.sin_add, Real.cos_add] <;> ring

private lemma unitSpherePt_nextPhi (N : ℕ) (hN : 2 ≤ N) (θ : ℝ) (j : Fin (2 * N)) :
    unitSpherePt θ (spherePhi N (nextAzimuth N j).val) =
      rotZ (spherePhi N j.val) *ᵥ unitSpherePt θ (Real.pi / (N : ℝ)) := by
  rw [rotZ_mulVec_unitSpherePt]
  by_cases hj : j.val + 1 < 2 * N
  · rw [show spherePhi N (nextAzimuth N j).val = spherePhi N j.val + Real.pi / (N : ℝ) by
      rw [show (nextAzimuth N j).val = j.val + 1 by simp [nextAzimuth_val, Nat.mod_eq_of_lt hj],
        spherePhi_def, spherePhi_def, Nat.cast_add, Nat.cast_one]; ring]
  · have hj_eq : j.val + 1 = 2 * N := by have := j.isLt; omega
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (nextAzimuth N j).val = 0 by simp [nextAzimuth_val, hj_eq], spherePhi_zero,
      show spherePhi N j.val + Real.pi / (N : ℝ) = 2 * Real.pi by
        rw [spherePhi_def]; calc
          (j.val : ℝ) * Real.pi / (N : ℝ) + Real.pi / (N : ℝ)
            = ((j.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by push_cast; ring
          _ = (2 * (N : ℝ)) * Real.pi / (N : ℝ) := by rw [hj_eq]; push_cast; ring
          _ = 2 * Real.pi := by field_simp [hN0]]
    ext k; fin_cases k <;> simp [unitSpherePt]

private def sphereGridPt (N i : ℕ) (j : Fin (2 * N)) : Fin 3 → ℝ :=
  unitSpherePt (sphereTheta N i) (spherePhi N j.val)

private lemma sphereGridPt_zero (N : ℕ) (j : Fin (2 * N)) :
    spherePos N 0 1 .northPole = sphereGridPt N 0 j := by
  ext k; fin_cases k <;> simp [sphereGridPt, unitSpherePt]

private lemma sphereGridPt_last (N : ℕ) (hN : 2 ≤ N) (j : Fin (2 * N)) :
    spherePos N 0 1 .southPole = sphereGridPt N N j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : sphereTheta N N = Real.pi := by rw [sphereTheta_def]; field_simp [hN0]
  ext k; fin_cases k <;> simp [sphereGridPt, unitSpherePt, hpi]

private lemma sphereGridPt_ring (N : ℕ) (i : Fin (N - 1)) (j : Fin (2 * N)) :
    spherePos N 0 1 (.ring i j) = sphereGridPt N (i.val + 1) j := by
  ext k; fin_cases k <;> simp [spherePos_ring, sphereGridPt, unitSpherePt]

private lemma sum_map_finRange {G : Type*} [AddCommMonoid G] (n : ℕ) (f : Fin n → G) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih, Fin.sum_univ_succ]; rfl

private lemma sum_sphereFaces_eq {A : Type*} [AddCommMonoid A]
    (G : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → A)
    (hdeg1 : ∀ p q, G p q p = 0) (hdeg2 : ∀ p q, G p q q = 0)
    (N : ℕ) (hN : 2 ≤ N) :
    ((sphereFaces N).map fun f ↦
        G (spherePos N 0 1 (f 0)) (spherePos N 0 1 (f 1)) (spherePos N 0 1 (f 2))).sum =
      ∑ i : Fin N, ∑ j : Fin (2 * N),
        (G (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0)
            (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1)) 0)
            (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
              (Real.pi / (N : ℝ))) +
         G (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0)
            (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
              (Real.pi / (N : ℝ)))
            (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val)
              (Real.pi / (N : ℝ)))) := by
  let S (i : ℕ) : A := ∑ j : Fin (2 * N),
    (G (sphereGridPt N i j) (sphereGridPt N (i + 1) j) (sphereGridPt N (i + 1) (nextAzimuth N j)) +
     G (sphereGridPt N i j) (sphereGridPt N (i + 1) (nextAzimuth N j))
        (sphereGridPt N i (nextAzimuth N j)))
  have hRHS : (∑ i : Fin N, S i.val) = ∑ i : Fin N, ∑ j : Fin (2 * N),
      (G (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0)
          (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1)) 0)
          (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
            (Real.pi / (N : ℝ))) +
       G (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0)
          (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
            (Real.pi / (N : ℝ)))
          (rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val)
            (Real.pi / (N : ℝ)))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [sphereGridPt, rotZ_mulVec_unitSpherePt, add_zero, ← unitSpherePt_nextPhi N hN _ j]
  rw [← hRHS]
  have hsplit_N : (∑ i : Fin N, S i.val) =
      S 0 + (∑ i : Fin (N - 2), S (i.val + 1)) + S (N - 1) := by
    have hm : (N - 2 + 1) + 1 = N := by omega
    conv_lhs => rw [← Fin.sum_congr' (fun i : Fin N ↦ S i.val) hm]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; simp [show N - 2 + 1 = N - 1 by omega]; abel
  rw [hsplit_N, sphereFaces_def]; split_ifs
  simp only [List.map_append, List.sum_append]
  have hpos_north (j : Fin (2 * N)) : (0 : Fin 3 → ℝ) + ![0, 0, 1] = sphereGridPt N 0 j := by
    ext k; fin_cases k <;> simp [sphereGridPt, unitSpherePt]
  have hpos_south (j : Fin (2 * N)) : (0 : Fin 3 → ℝ) + ![0, 0, -1] = sphereGridPt N N j := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : sphereTheta N N = Real.pi := by rw [sphereTheta_def]; field_simp [hN0]
    ext k; fin_cases k <;> simp [sphereGridPt, unitSpherePt, hpi]
  have hpos_ring (k : ℕ) (j : Fin (2 * N)) :
      (0 : Fin 3 → ℝ) + (1 : ℝ) •
        ![Real.sin (sphereTheta N k) * Real.cos (spherePhi N j.val),
          Real.sin (sphereTheta N k) * Real.sin (spherePhi N j.val),
          Real.cos (sphereTheta N k)] = sphereGridPt N k j := by
    ext r; fin_cases r <;> simp [sphereGridPt, unitSpherePt]
  have hnorth : ((sphereNorthFaces N hN).map fun f ↦
      G (spherePos N 0 1 (f 0)) (spherePos N 0 1 (f 1)) (spherePos N 0 1 (f 2))).sum = S 0 := by
    rw [sphereNorthFaces_def, List.map_ofFn, Fin.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [S]
    rw [hpos_north j, hpos_ring 1 j, ← nextAzimuth_val, hpos_ring 1 (nextAzimuth N j),
      show G (sphereGridPt N 0 j) (sphereGridPt N 1 (nextAzimuth N j))
          (sphereGridPt N 0 (nextAzimuth N j)) = 0 by
        rw [← sphereGridPt_zero N j, ← sphereGridPt_zero N (nextAzimuth N j)]; exact hdeg1 _ _,
      add_zero]
  have hsouth : ((sphereSouthFaces N hN).map fun f ↦
      G (spherePos N 0 1 (f 0)) (spherePos N 0 1 (f 1)) (spherePos N 0 1 (f 2))).sum =
      S (N - 1) := by
    rw [sphereSouthFaces_def, List.map_ofFn, Fin.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [S]
    have hN1 : N - 1 + 1 = N := by omega
    have hN2 : N - 2 + 1 = N - 1 := by omega
    simp_rw [hN1, hN2]
    rw [hpos_ring (N - 1) j, hpos_south (nextAzimuth N j), ← nextAzimuth_val,
      hpos_ring (N - 1) (nextAzimuth N j),
      show G (sphereGridPt N (N - 1) j) (sphereGridPt N N j)
          (sphereGridPt N N (nextAzimuth N j)) = 0 by
        rw [← sphereGridPt_last N hN j, ← sphereGridPt_last N hN (nextAzimuth N j)]
        exact hdeg2 _ _,
      zero_add]
  have hmids : (((List.finRange (N - 2)).flatMap (sphereBandFaces N hN)).map fun f ↦
      G (spherePos N 0 1 (f 0)) (spherePos N 0 1 (f 1)) (spherePos N 0 1 (f 2))).sum =
      ∑ i : Fin (N - 2), S (i.val + 1) := by
    have hm : ∀ (L : List (Fin (N - 2))) (F : Fin (N - 2) → List (Fin 3 → SphereVertex N))
        (g : (Fin 3 → SphereVertex N) → A),
        ((L.flatMap F).map g).sum = (L.map fun i ↦ ((F i).map g).sum).sum := by
      intro L F g; induction L with | nil => simp | cons x xs ih => simp [ih]
    rw [hm, sum_map_finRange]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sphereBandFaces_def, List.map_append, List.sum_append, List.map_ofFn, List.map_ofFn,
      Fin.sum_ofFn, Fin.sum_ofFn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [S]
    rw [hpos_ring (i.val + 1) j, hpos_ring (i.val + 1 + 1) j, ← nextAzimuth_val,
      hpos_ring (i.val + 1 + 1) (nextAzimuth N j), hpos_ring (i.val + 1) (nextAzimuth N j)]
  rw [hnorth, hmids, hsouth]

private lemma sum_fin_succ_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) (N : ℕ) :
    (∑ i : Fin N, (f (i.val + 1) - f i.val)) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; abel

private lemma sum_azimuth_cos_sin {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    (∑ j : Fin (2 * N), Real.cos ((k : ℝ) * ((j.val : ℝ) * Real.pi / (N : ℝ)))) = 0 ∧
    (∑ j : Fin (2 * N), Real.sin ((k : ℝ) * ((j.val : ℝ) * Real.pi / (N : ℝ)))) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let α : ℝ := (k : ℝ) * Real.pi / (N : ℝ)
  have hα_pos : 0 < α / 2 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); dsimp [α]; positivity
  have hα_lt : α / 2 < Real.pi := by
    have hk_le : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [α]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hs_ne : Real.sin (α / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).ne'
  have h2N : ((2 * N : ℕ) : ℝ) * α = ((k : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp [α]; push_cast; field_simp [hN0]
  simp_rw [show ∀ j : ℕ, (k : ℝ) * ((j : ℝ) * Real.pi / (N : ℝ)) = (j : ℝ) * α from
    fun j ↦ by dsimp [α]; ring]
  have hcos_mul : (2 * Real.sin (α / 2)) * (∑ j : Fin (2 * N), Real.cos ((j.val : ℝ) * α)) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ show 2 * Real.sin (α / 2) *
        Real.cos ((j.val : ℝ) * α) = Real.sin (((j.val + 1 : ℕ) : ℝ) * α - α / 2) -
          Real.sin ((j.val : ℝ) * α - α / 2) by
      rw [show (((j.val + 1 : ℕ) : ℝ) * α - α / 2) = (j.val : ℝ) * α + α / 2 by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring,
      sum_fin_succ_sub (fun j ↦ Real.sin ((j : ℝ) * α - α / 2)) (2 * N),
      show (((2 * N : ℕ) : ℝ) * α - α / 2) = -(α / 2) + ((k : ℤ) : ℝ) * (2 * Real.pi) by
        linarith [h2N], Real.sin_add_int_mul_two_pi]
    simp
  have hsin_mul : (2 * Real.sin (α / 2)) * (∑ j : Fin (2 * N), Real.sin ((j.val : ℝ) * α)) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ show 2 * Real.sin (α / 2) *
        Real.sin ((j.val : ℝ) * α) = (-Real.cos (((j.val + 1 : ℕ) : ℝ) * α - α / 2)) -
          (-Real.cos ((j.val : ℝ) * α - α / 2)) by
      rw [show (((j.val + 1 : ℕ) : ℝ) * α - α / 2) = (j.val : ℝ) * α + α / 2 by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring,
      sum_fin_succ_sub (fun j ↦ -Real.cos ((j : ℝ) * α - α / 2)) (2 * N),
      show (((2 * N : ℕ) : ℝ) * α - α / 2) = -(α / 2) + ((k : ℤ) : ℝ) * (2 * Real.pi) by
        linarith [h2N], Real.cos_add_int_mul_two_pi]
    simp
  exact ⟨(mul_eq_zero.mp hcos_mul).resolve_left (mul_ne_zero two_ne_zero hs_ne),
    (mul_eq_zero.mp hsin_mul).resolve_left (mul_ne_zero two_ne_zero hs_ne)⟩

private lemma sum_rotZ_mulVec {N : ℕ} (hN : 2 ≤ N) (w : Fin 3 → ℝ) :
    (∑ j : Fin (2 * N), rotZ (spherePhi N j.val) *ᵥ w) = ![0, 0, (2 * N : ℝ) * w 2] := by
  have h1 := sum_azimuth_cos_sin hN (k := 1) le_rfl (by omega)
  simp only [Nat.cast_one, one_mul] at h1
  have hc : (∑ j : Fin (2 * N), Real.cos (spherePhi N j.val)) = 0 := by
    simpa [spherePhi_def] using h1.1
  have hs : (∑ j : Fin (2 * N), Real.sin (spherePhi N j.val)) = 0 := by
    simpa [spherePhi_def] using h1.2
  ext k; revert k; rw [fin_forall_three]
  simp only [Finset.sum_apply, rotZ, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, add_zero,
    zero_add, one_mul, neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hc, hs]; ring
  · simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc, hs]; ring
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma det3_rotZ_mulVec (φ : ℝ) (a b c : Fin 3 → ℝ) :
    Matrix.det ![rotZ φ *ᵥ a, rotZ φ *ᵥ b, rotZ φ *ᵥ c] = Matrix.det ![a, b, c] := by
  rw [show Matrix.det ![rotZ φ *ᵥ a, rotZ φ *ᵥ b, rotZ φ *ᵥ c] =
      Matrix.det (Matrix.of ![rotZ φ *ᵥ a, rotZ φ *ᵥ b, rotZ φ *ᵥ c]) from rfl,
    show Matrix.det ![a, b, c] = Matrix.det (Matrix.of ![a, b, c]) from rfl,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring_nf; simp only [Real.sin_sq]; ring

private lemma signedTetVolume_origin_rotZ (φ : ℝ) (a b c : Fin 3 → ℝ) :
    signedTetVolume ![0, rotZ φ *ᵥ a, rotZ φ *ᵥ b, rotZ φ *ᵥ c] =
      signedTetVolume ![0, a, b, c] := by
  simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_zero]; rw [det3_rotZ_mulVec]

private lemma tetCentroid_origin_rotZ (φ : ℝ) (a b c : Fin 3 → ℝ) :
    Dynamics.tetCentroid ![0, rotZ φ *ᵥ a, rotZ φ *ᵥ b, rotZ φ *ᵥ c] =
      rotZ φ *ᵥ Dynamics.tetCentroid ![0, a, b, c] := by
  ext k; fin_cases k <;>
    simp [Dynamics.tetCentroid_apply, rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma wedge_vol1_vol2 (θ₀ θ₁ δ : ℝ) (hθ : θ₁ = θ₀ + δ) :
    signedTetVolume ![0, unitSpherePt θ₀ 0, unitSpherePt θ₁ 0, unitSpherePt θ₁ δ] =
        (1 / 6 : ℝ) * Real.sin δ ^ 2 * Real.sin θ₁ ∧
      signedTetVolume ![0, unitSpherePt θ₀ 0, unitSpherePt θ₁ δ, unitSpherePt θ₀ δ] =
        (1 / 6 : ℝ) * Real.sin δ ^ 2 * Real.sin θ₀ := by
  have hcross : Real.sin θ₁ * Real.cos θ₀ - Real.sin θ₀ * Real.cos θ₁ = Real.sin δ := by
    rw [hθ, Real.sin_add, Real.cos_add]; ring_nf; simp only [Real.sin_sq]; ring
  simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_zero]
  rw [show Matrix.det ![unitSpherePt θ₀ 0, unitSpherePt θ₁ 0, unitSpherePt θ₁ δ] =
      Matrix.det (Matrix.of ![unitSpherePt θ₀ 0, unitSpherePt θ₁ 0, unitSpherePt θ₁ δ]) from rfl,
    show Matrix.det ![unitSpherePt θ₀ 0, unitSpherePt θ₁ δ, unitSpherePt θ₀ δ] =
      Matrix.det (Matrix.of ![unitSpherePt θ₀ 0, unitSpherePt θ₁ δ, unitSpherePt θ₀ δ]) from rfl,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [unitSpherePt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  constructor <;> (rw [← hcross]; ring)

private lemma surfaceSignedFirstMoment_unit {N : ℕ} (hN : 2 ≤ N) :
    Dynamics.surfaceSignedFirstMoment (sphereFaces N) (spherePos N 0 1) 0 = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Dynamics.surfaceSignedFirstMoment_def, Dynamics.triOriginTet_def]
  rw [sum_sphereFaces_eq
    (fun a b c ↦ signedTetVolume ![0, a, b, c] • Dynamics.tetCentroid ![0, a, b, c])
    (fun p q ↦ by
      have hv : signedTetVolume ![0, p, q, p] = 0 := by
        simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero]
        rw [show Matrix.det ![p, q, p] = Matrix.det (Matrix.of ![p, q, p]) from rfl,
          Matrix.det_fin_three]; simp; ring
      simp [hv])
    (fun p q ↦ by
      have hv : signedTetVolume ![0, p, q, q] = 0 := by
        simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero]
        rw [show Matrix.det ![p, q, q] = Matrix.det (Matrix.of ![p, q, q]) from rfl,
          Matrix.det_fin_three]; simp; ring
      simp [hv])
    N hN]
  simp only [signedTetVolume_origin_rotZ, tetCentroid_origin_rotZ, ← Matrix.mulVec_smul,
    ← Matrix.mulVec_add]
  rw [Finset.sum_congr rfl fun i _ ↦ sum_rotZ_mulVec hN _]
  ext k; revert k; rw [fin_forall_three]
  simp only [Pi.zero_apply, Finset.sum_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Finset.sum_const_zero]
  refine ⟨trivial, trivial, ?_⟩
  rw [← Finset.mul_sum]
  suffices hsum : (∑ i : Fin N,
      (signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ))] •
        Dynamics.tetCentroid ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ))] +
       signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ)),
          unitSpherePt (sphereTheta N i.val) (Real.pi / (N : ℝ))] •
        Dynamics.tetCentroid ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ)),
          unitSpherePt (sphereTheta N i.val) (Real.pi / (N : ℝ))]) 2) = 0 by
    rw [hsum, mul_zero]
  let δ := Real.pi / (N : ℝ)
  let g (i : Fin N) : ℝ :=
    Real.sin (2 * sphereTheta N (i.val + 1)) + Real.sin (2 * sphereTheta N i.val) +
      Real.sin (sphereTheta N i.val + sphereTheta N (i.val + 1))
  have hterm (i : Fin N) :
      (signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) δ] •
        Dynamics.tetCentroid ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) δ] +
       signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) δ,
          unitSpherePt (sphereTheta N i.val) δ] •
        Dynamics.tetCentroid ![0, unitSpherePt (sphereTheta N i.val) 0,
          unitSpherePt (sphereTheta N (i.val + 1)) δ,
          unitSpherePt (sphereTheta N i.val) δ]) 2 =
      ((1 / 24 : ℝ) * Real.sin δ ^ 2) * g i := by
    have hθ : sphereTheta N (i.val + 1) = sphereTheta N i.val + δ := by
      simp only [sphereTheta_def, δ, Nat.cast_add, Nat.cast_one]; ring
    have hv := wedge_vol1_vol2 _ _ _ hθ
    rw [hv.1, hv.2]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Dynamics.tetCentroid_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      unitSpherePt, g, Real.sin_two_mul, Real.sin_add]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  have hrev : (∑ i : Fin N, g i) = - ∑ i : Fin N, g i := by
    conv_lhs => rw [← Equiv.sum_comp (Fin.revPerm) g]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < N := i.isLt
    have h1 : sphereTheta N ((Fin.revPerm i).val + 1) = Real.pi - sphereTheta N i.val := by
      simp only [Fin.revPerm_apply, Fin.val_rev, sphereTheta_def]
      rw [show N - (i.val + 1) + 1 = N - i.val by omega, Nat.cast_sub hi.le]
      field_simp [hN0]
    have h2 : sphereTheta N (Fin.revPerm i).val = Real.pi - sphereTheta N (i.val + 1) := by
      simp only [Fin.revPerm_apply, Fin.val_rev, sphereTheta_def]
      rw [Nat.cast_sub (by omega : i.val + 1 ≤ N)]
      field_simp [hN0]
    dsimp [g]; rw [h1, h2]
    rw [show 2 * (Real.pi - sphereTheta N i.val) =
          -(2 * sphereTheta N i.val) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by ring,
      show 2 * (Real.pi - sphereTheta N (i.val + 1)) =
          -(2 * sphereTheta N (i.val + 1)) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by ring,
      show (Real.pi - sphereTheta N (i.val + 1)) + (Real.pi - sphereTheta N i.val) =
          -(sphereTheta N i.val + sphereTheta N (i.val + 1)) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by
        ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.sin_neg, Real.sin_neg, Real.sin_neg]
    ring
  have hg0 : (∑ i : Fin N, g i) = 0 := by linarith
  rw [hg0, mul_zero]

private lemma spherePos_eq_add_center (N : ℕ) (c : Fin 3 → ℝ) (r : ℝ) :
    spherePos N c r = fun v ↦ spherePos N 0 r v + c := by
  ext v k
  cases v with
  | northPole =>
    rw [spherePos_northPole, Pi.add_apply, spherePos_northPole]
    fin_cases k <;> simp [add_comm]
  | southPole =>
    rw [spherePos_southPole, Pi.add_apply, spherePos_southPole]
    fin_cases k <;> simp [add_comm]
  | ring i j =>
    rw [spherePos_ring, Pi.add_apply, spherePos_ring]
    fin_cases k <;> simp [add_comm]

private lemma spherePos_zero_eq_smul (N : ℕ) (r : ℝ) (v : SphereVertex N) :
    spherePos N 0 r v = r • spherePos N 0 1 v := by
  cases v with
  | northPole =>
    rw [spherePos_northPole, spherePos_northPole]
    ext k; fin_cases k <;> simp
  | southPole =>
    rw [spherePos_southPole, spherePos_southPole]
    ext k; fin_cases k <;> simp
  | ring i j =>
    rw [spherePos_ring, spherePos_ring]
    ext k; fin_cases k <;> simp

/-- Exact signed first moment of the `N × (2 * N)` sphere triangulation (`2 ≤ N`):
`surfaceSignedFirstMoment (sphereFaces N) (spherePos N c r) O = V_N • c`. -/
theorem surfaceSignedFirstMoment_sphereFaces {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ) (r : ℝ) :
    Dynamics.surfaceSignedFirstMoment (sphereFaces N) (spherePos N c r) O =
      Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O • c := by
  rw [spherePos_eq_add_center N c r,
    surfaceSignedFirstMoment_add_const (isClosedTriSurface_sphereFaces N),
    surfaceSignedVolume_add_const (isClosedTriSurface_sphereFaces N),
    Dynamics.surfaceSignedFirstMoment_eq (isClosedTriSurface_sphereFaces N) (spherePos N 0 r) O 0]
  have hscale := spherePos_zero_eq_smul N r
  have hfm_sc : Dynamics.surfaceSignedFirstMoment (sphereFaces N) (spherePos N 0 r) 0 =
      r ^ 4 • Dynamics.surfaceSignedFirstMoment (sphereFaces N) (spherePos N 0 1) 0 := by
    simp only [Dynamics.surfaceSignedFirstMoment_def, Dynamics.triOriginTet_def]
    have hmap : ∀ f : Fin 3 → SphereVertex N,
        signedTetVolume ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)] •
          Dynamics.tetCentroid
            ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)] =
        r ^ 4 • (signedTetVolume
            ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)] •
          Dynamics.tetCentroid
            ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)]) := by
      intro f
      have hv : signedTetVolume
            ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)] =
          r ^ 3 * signedTetVolume
            ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)] := by
        simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero, hscale]
        rw [show Matrix.det ![r • spherePos N 0 1 (f 0), r • spherePos N 0 1 (f 1),
            r • spherePos N 0 1 (f 2)] =
            Matrix.det (r • Matrix.of ![spherePos N 0 1 (f 0), spherePos N 0 1 (f 1),
              spherePos N 0 1 (f 2)]) by
          congr 1; ext i j; fin_cases i <;> rfl,
          Matrix.det_smul, show Fintype.card (Fin 3) = 3 from rfl]
        ring_nf; rfl
      have hc : Dynamics.tetCentroid
            ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)] =
          r • Dynamics.tetCentroid
            ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)] := by
        ext k; simp only [Dynamics.tetCentroid_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hscale]; ring
      rw [hv, hc, smul_smul, ← mul_smul]
      congr 1; ring
    rw [List.map_congr_left fun f _ ↦ hmap f]
    clear hscale hmap
    induction (sphereFaces N) with | nil => simp | cons f fs ih => simp [ih, smul_add]
  rw [hfm_sc, surfaceSignedFirstMoment_unit hN, smul_zero, zero_add]

/-- Exact center of mass of the `N × (2 * N)` sphere triangulation (`2 ≤ N`, `0 < r`):
`surfaceCOM (sphereFaces N) (spherePos N c r) O = c`. -/
theorem surfaceCOM_sphereFaces {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) :
    surfaceCOM (sphereFaces N) (spherePos N c r) O = c := by
  have hV : Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O ≠ 0 :=
    (surfaceSignedVolume_sphereFaces_pos hN c O hr).ne'
  rw [surfaceCOM_def, surfaceSignedFirstMoment_sphereFaces hN, smul_smul,
    inv_mul_cancel₀ hV, one_smul]

end SymmetryQuadrature

/-! ### 3. Closed-Form Diagonal Inertia Tensor and Convergence -/

section SphereInertia

private def triQ (a b c : Fin 3 → ℝ) (p q : Fin 3) : ℝ :=
  2 * (a p * a q + b p * b q + c p * c q) +
    (a p * b q + b p * a q + a p * c q + c p * a q + b p * c q + c p * b q)

private lemma symmQuadSum_origin_eq_triQ (a b c : Fin 3 → ℝ) (p q : Fin 3) :
    Dynamics.tononSymmQuadSum (fun k : Fin 4 ↦ ![0, a, b, c] k p)
        (fun k : Fin 4 ↦ ![0, a, b, c] k q) = triQ a b c p q := by
  simp only [Dynamics.tononSymmQuadSum_eq_expanded, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.zero_apply, triQ]; ring

private lemma tononInertiaMatrix_origin_rotZ (ρ V φ : ℝ) (a b c : Fin 3 → ℝ) :
    Dynamics.tononInertiaMatrix ρ V ![0, rotZ φ *ᵥ a, rotZ φ *ᵥ b, rotZ φ *ᵥ c] =
      rotZ φ * Dynamics.tononInertiaMatrix ρ V ![0, a, b, c] * (rotZ φ)ᵀ := by
  have hQ0 : ∀ u : Fin 3 → ℝ, (rotZ φ *ᵥ u) 0 = Real.cos φ * u 0 - Real.sin φ * u 1 := fun u ↦ by
    simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hQ1 : ∀ u : Fin 3 → ℝ, (rotZ φ *ᵥ u) 1 = Real.sin φ * u 0 + Real.cos φ * u 1 := fun u ↦ by
    simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQ2 : ∀ u : Fin 3 → ℝ, (rotZ φ *ᵥ u) 2 = u 2 := fun u ↦ by
    simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  set q00 := triQ a b c 0 0; set q11 := triQ a b c 1 1; set q22 := triQ a b c 2 2
  set q01 := triQ a b c 0 1; set q02 := triQ a b c 0 2; set q12 := triQ a b c 1 2
  have hq00 : triQ (rotZ φ *ᵥ a) (rotZ φ *ᵥ b) (rotZ φ *ᵥ c) 0 0 =
      Real.cos φ ^ 2 * q00 - 2 * Real.cos φ * Real.sin φ * q01 + Real.sin φ ^ 2 * q11 := by
    simp only [triQ, hQ0, q00, q01, q11]; ring
  have hq11 : triQ (rotZ φ *ᵥ a) (rotZ φ *ᵥ b) (rotZ φ *ᵥ c) 1 1 =
      Real.sin φ ^ 2 * q00 + 2 * Real.cos φ * Real.sin φ * q01 + Real.cos φ ^ 2 * q11 := by
    simp only [triQ, hQ1, q00, q01, q11]; ring
  have hq22 : triQ (rotZ φ *ᵥ a) (rotZ φ *ᵥ b) (rotZ φ *ᵥ c) 2 2 = q22 := by
    simp only [triQ, hQ2, q22]
  have hq01 : triQ (rotZ φ *ᵥ a) (rotZ φ *ᵥ b) (rotZ φ *ᵥ c) 0 1 =
      Real.cos φ * Real.sin φ * (q00 - q11) + (Real.cos φ ^ 2 - Real.sin φ ^ 2) * q01 := by
    simp only [triQ, hQ0, hQ1, q00, q11, q01]; ring
  have hq02 : triQ (rotZ φ *ᵥ a) (rotZ φ *ᵥ b) (rotZ φ *ᵥ c) 0 2 =
      Real.cos φ * q02 - Real.sin φ * q12 := by simp only [triQ, hQ0, hQ2, q02, q12]; ring
  have hq12 : triQ (rotZ φ *ᵥ a) (rotZ φ *ᵥ b) (rotZ φ *ᵥ c) 1 2 =
      Real.sin φ * q02 + Real.cos φ * q12 := by simp only [triQ, hQ1, hQ2, q02, q12]; ring
  have hsym : ∀ u v w : Fin 3 → ℝ, ∀ p q, triQ u v w p q = triQ u v w q p := fun u v w p q ↦ by
    simp only [triQ]; ring
  ext r s; revert r s; rw [fin_forall_three]
  simp_rw [fin_forall_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Dynamics.tononInertiaMatrix_apply_eq_symmQuadSum, symmQuadSum_origin_eq_triQ,
    Fin.sum_univ_three, hsym _ _ _ 1 0, hsym _ _ _ 2 0, hsym _ _ _ 2 1,
    hq00, hq11, hq22, hq01, hq02, hq12]
  simp only [show triQ a b c 0 0 = q00 from rfl, show triQ a b c 1 1 = q11 from rfl,
    show triQ a b c 2 2 = q22 from rfl, show triQ a b c 0 1 = q01 from rfl,
    show triQ a b c 0 2 = q02 from rfl, show triQ a b c 1 2 = q12 from rfl,
    rotZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring_nf
  all_goals (simp only [Real.sin_sq]; ring)

private lemma sum_rotZ_conj {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A 1 0 = A 0 1) :
    (∑ j : Fin (2 * N), rotZ (spherePhi N j.val) * A * (rotZ (spherePhi N j.val))ᵀ) =
      Matrix.diagonal ![(N : ℝ) * (A 0 0 + A 1 1), (N : ℝ) * (A 0 0 + A 1 1),
        (2 * N : ℝ) * A 2 2] := by
  have h1 := sum_azimuth_cos_sin hN (k := 1) le_rfl (by omega)
  have h2 := sum_azimuth_cos_sin hN (k := 2) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2
  have hc1 : (∑ j : Fin (2 * N), Real.cos (spherePhi N j.val)) = 0 := by
    simpa [spherePhi_def] using h1.1
  have hs1 : (∑ j : Fin (2 * N), Real.sin (spherePhi N j.val)) = 0 := by
    simpa [spherePhi_def] using h1.2
  have hc2 : (∑ j : Fin (2 * N), Real.cos (2 * spherePhi N j.val)) = 0 := by
    simpa [spherePhi_def, mul_div_assoc] using h2.1
  have hs2 : (∑ j : Fin (2 * N), Real.sin (2 * spherePhi N j.val)) = 0 := by
    simpa [spherePhi_def, mul_div_assoc] using h2.2
  have hcc : (∑ j : Fin (2 * N), Real.cos (spherePhi N j.val) ^ 2) = (N : ℝ) := by
    simp_rw [show ∀ φ, Real.cos φ ^ 2 = (1 + Real.cos (2 * φ)) / 2 from
        fun φ ↦ by rw [Real.cos_two_mul]; ring, add_div, Finset.sum_add_distrib,
      ← Finset.sum_div, hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hss : (∑ j : Fin (2 * N), Real.sin (spherePhi N j.val) ^ 2) = (N : ℝ) := by
    simp_rw [show ∀ φ, Real.sin φ ^ 2 = (1 - Real.cos (2 * φ)) / 2 from
        fun φ ↦ by rw [Real.cos_two_mul, Real.sin_sq]; ring, sub_div, Finset.sum_sub_distrib,
      ← Finset.sum_div, hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hcs : (∑ j : Fin (2 * N), Real.cos (spherePhi N j.val) * Real.sin (spherePhi N j.val)) =
      0 := by
    simp_rw [show ∀ φ, Real.cos φ * Real.sin φ = Real.sin (2 * φ) / 2 from
        fun φ ↦ by rw [Real.sin_two_mul]; ring, ← Finset.sum_div, hs2, zero_div]
  have hstep {f : Fin (2 * N) → ℝ} (α β γ δ ε : ℝ)
      (hf : ∀ j, f j = α * Real.cos (spherePhi N j.val) ^ 2 +
        β * Real.sin (spherePhi N j.val) ^ 2 +
        γ * (Real.cos (spherePhi N j.val) * Real.sin (spherePhi N j.val)) +
        δ * Real.cos (spherePhi N j.val) + ε * Real.sin (spherePhi N j.val)) :
      (∑ j : Fin (2 * N), f j) = (N : ℝ) * (α + β) := by
    simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum, hcc, hss, hcs, hc1, hs1]; ring
  ext r s; revert r s; rw [fin_forall_three]; simp_rw [fin_forall_three]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    rotZ, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
    one_mul, mul_one, neg_mul, mul_neg]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hstep (A 0 0) (A 1 1) (-(A 1 0 + A 0 1)) 0 0 fun j ↦ by ring]
  · rw [hstep (A 0 1) (-A 1 0) (A 0 0 - A 1 1) 0 0 fun j ↦ by ring, hA]; ring
  · rw [hstep 0 0 0 (A 0 2) (-A 1 2) fun j ↦ by ring]; ring
  · rw [hstep (A 1 0) (-A 0 1) (A 0 0 - A 1 1) 0 0 fun j ↦ by ring, hA]; ring
  · rw [hstep (A 1 1) (A 0 0) (A 1 0 + A 0 1) 0 0 fun j ↦ by ring]; ring
  · rw [hstep 0 0 0 (A 1 2) (A 0 2) fun j ↦ by ring]; ring
  · rw [hstep 0 0 0 (A 2 0) (-A 2 1) fun j ↦ by ring]; ring
  · rw [hstep 0 0 0 (A 2 1) (A 2 0) fun j ↦ by ring]; ring
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_polar_odd_half {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : k = 1 ∨ k = 3) :
    let t := Real.pi / (2 * (N : ℝ))
    (∑ i : Fin N, Real.sin ((k : ℝ) * ((2 * (i.val : ℝ) + 1) * t))) =
      1 / Real.sin ((k : ℝ) * t) := by
  intro t
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_pos : 0 < (k : ℝ) * t := by
    have : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
    dsimp [t]; positivity
  have ht_lt : (k : ℝ) * t < Real.pi := by
    have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rcases hk with rfl | rfl <;>
      (dsimp [t]; rw [mul_div, div_lt_iff₀ (by positivity)]; norm_num; nlinarith [Real.pi_pos])
  have hs_ne : Real.sin ((k : ℝ) * t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne'
  have h2Nt : 2 * (N : ℝ) * ((k : ℝ) * t) = (k : ℝ) * Real.pi := by dsimp [t]; field_simp [hN0]
  have hmul : (2 * Real.sin ((k : ℝ) * t)) *
      (∑ i : Fin N, Real.sin ((k : ℝ) * ((2 * (i.val : ℝ) + 1) * t))) = 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ show 2 * Real.sin ((k : ℝ) * t) *
        Real.sin ((k : ℝ) * ((2 * (i.val : ℝ) + 1) * t)) =
          (-Real.cos (2 * ((i.val + 1 : ℕ) : ℝ) * ((k : ℝ) * t))) -
            (-Real.cos (2 * (i.val : ℝ) * ((k : ℝ) * t))) by
      have harg1 : (k : ℝ) * ((2 * (i.val : ℝ) + 1) * t) =
          (2 * (i.val : ℝ) + 1) * ((k : ℝ) * t) := by ring
      have harg2 : 2 * ((i.val + 1 : ℕ) : ℝ) * ((k : ℝ) * t) =
          (2 * (i.val : ℝ) + 1) * ((k : ℝ) * t) + (k : ℝ) * t := by push_cast; ring
      have harg0 : 2 * (i.val : ℝ) * ((k : ℝ) * t) =
          (2 * (i.val : ℝ) + 1) * ((k : ℝ) * t) - (k : ℝ) * t := by ring
      rw [harg1, harg2, harg0, Real.cos_add, Real.cos_sub]; ring,
      sum_fin_succ_sub (fun i ↦ -Real.cos (2 * (i : ℝ) * ((k : ℝ) * t))) N]
    have hcosN : Real.cos (2 * (N : ℝ) * ((k : ℝ) * t)) = -1 := by
      rw [h2Nt]; rcases hk with rfl | rfl
      · simp
      · rw [show (3 : ℕ) * Real.pi = Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_pi]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, hcosN]; ring
  rw [eq_div_iff hs_ne]; linarith

private lemma sum_polar_odd_half_cube {N : ℕ} (hN : 2 ≤ N) :
    let δ := Real.pi / (N : ℝ)
    let t := Real.pi / (2 * (N : ℝ))
    (∑ i : Fin N, Real.sin ((2 * (i.val : ℝ) + 1) * t) ^ 3) =
      (3 * Real.cos δ + 1) / (2 * Real.sin t * (2 * Real.cos δ + 1)) := by
  intro δ t
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : t < Real.pi := by
    dsimp [t]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne'
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hN_ge
  have hc_nonneg : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_le⟩
  have hden : 2 * Real.cos δ + 1 ≠ 0 := by linarith
  have hs1 := sum_polar_odd_half hN (Or.inl rfl)
  have hs3 := sum_polar_odd_half hN (Or.inr rfl)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hs1 hs3
  have hsin3 (x : ℝ) : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
    rw [show 3 * x = 2 * x + x by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    ring_nf; rw [Real.cos_sq']; ring
  have hδ2 : δ = 2 * t := by dsimp [δ, t]; ring
  have hsin3t : Real.sin (3 * t) = Real.sin t * (2 * Real.cos δ + 1) := by
    rw [hsin3 t, show Real.cos δ = Real.cos (2 * t) by rw [hδ2], Real.cos_two_mul,
      Real.cos_sq']; ring
  have hcube : (∑ i : Fin N, Real.sin ((2 * (i.val : ℝ) + 1) * t) ^ 3) =
      ((3 : ℝ) * (∑ i : Fin N, Real.sin ((2 * (i.val : ℝ) + 1) * t)) -
        (∑ i : Fin N, Real.sin (3 * ((2 * (i.val : ℝ) + 1) * t)))) / 4 := by
    rw [eq_div_iff (by norm_num), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hsin3]; ring
  rw [hcube, hs1, hs3, hsin3t]
  change ((3 : ℝ) * (1 / Real.sin t) - 1 / (Real.sin t * (2 * Real.cos δ + 1))) / 4 =
    (3 * Real.cos δ + 1) / (2 * Real.sin t * (2 * Real.cos δ + 1))
  field_simp [hst, hden]; ring

private lemma wedge_inertia_sums (ρ m t : ℝ) :
    let δ := 2 * t
    let θ₀ := m - t
    let θ₁ := m + t
    let T₁ := ![0, unitSpherePt θ₀ 0, unitSpherePt θ₁ 0, unitSpherePt θ₁ δ]
    let T₂ := ![0, unitSpherePt θ₀ 0, unitSpherePt θ₁ δ, unitSpherePt θ₀ δ]
    let W := Dynamics.tononInertiaMatrix ρ ((1 / 6 : ℝ) * Real.sin δ ^ 2 * Real.sin θ₁) T₁ +
             Dynamics.tononInertiaMatrix ρ ((1 / 6 : ℝ) * Real.sin δ ^ 2 * Real.sin θ₀) T₂
    W 0 0 + W 1 1 = ((1 / 60 : ℝ) * ρ * Real.sin δ ^ 2) *
        (4 * Real.cos t * ((2 + Real.cos δ) * (Real.cos δ * Real.sin m ^ 3 +
            Real.sin t ^ 2 * Real.sin m) +
          2 * ((3 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2) * Real.sin m -
            3 * (Real.cos t ^ 2 - Real.sin t ^ 2) * Real.sin m ^ 3))) ∧
      W 2 2 = ((1 / 60 : ℝ) * ρ * Real.sin δ ^ 2) *
        (4 * Real.cos t * (2 + Real.cos δ) *
          (Real.cos δ * Real.sin m ^ 3 + Real.sin t ^ 2 * Real.sin m)) := by
  intro δ θ₀ θ₁ T₁ T₂ W
  simp only [W, Matrix.add_apply, Dynamics.tononInertiaMatrix_apply_eq_symmQuadSum,
    symmQuadSum_origin_eq_triQ, Fin.sum_univ_three, ↓reduceIte,
    T₁, T₂, triQ, unitSpherePt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  have hδ2 : δ = 2 * t := rfl
  have hcosδ : Real.cos δ = 1 - 2 * Real.sin t ^ 2 := by
    rw [hδ2, Real.cos_two_mul, Real.cos_sq']; ring
  have hsd2 : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := Real.sin_sq δ
  have hsd4 : Real.sin δ ^ 4 = (1 - Real.cos δ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsd2]
  have hcm2 : Real.cos m ^ 2 = 1 - Real.sin m ^ 2 := Real.cos_sq' m
  have hct2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := Real.cos_sq' t
  have hct3 : Real.cos t ^ 3 = (1 - Real.sin t ^ 2) * Real.cos t := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hct2]
  simp only [θ₀, θ₁, Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
  constructor
  · ring_nf; rw [hsd4, hsd2, hcosδ, hcm2, hct3]; ring
  · ring_nf; rw [hsd4, hsd2, hcosδ, hcm2, hct3]; ring

private lemma surfaceSignedInertiaTensor_unit (ρ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    let δ := Real.pi / (N : ℝ)
    let I_eq := ρ * (N : ℝ) * Real.sin δ * (1 + Real.cos δ) *
      (Real.cos δ ^ 3 + 6 * Real.cos δ ^ 2 + 13 * Real.cos δ + 4) /
      (30 * (2 * Real.cos δ + 1))
    let I_ax := ρ * (N : ℝ) * Real.sin δ * (1 + Real.cos δ) ^ 3 *
      (2 + Real.cos δ) / (15 * (2 * Real.cos δ + 1))
    Dynamics.surfaceSignedInertiaTensor ρ (sphereFaces N) (spherePos N 0 1) 0 =
      Matrix.diagonal ![I_eq, I_eq, I_ax] := by
  intro δ I_eq I_ax
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ Real.pi / 2 := by
    dsimp [δ]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hN_ge
  have hc_nonneg : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_le⟩
  have hden : 2 * Real.cos δ + 1 ≠ 0 := by linarith
  let t := Real.pi / (2 * (N : ℝ))
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : t < Real.pi := by
    dsimp [t]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne'
  simp only [Dynamics.surfaceSignedInertiaTensor_def, Dynamics.triOriginTet_def]
  rw [sum_sphereFaces_eq
    (fun a b c ↦ Dynamics.tononInertiaMatrix ρ (signedTetVolume ![0, a, b, c]) ![0, a, b, c])
    (fun p q ↦ by
      have hv : signedTetVolume ![0, p, q, p] = 0 := by
        simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero]
        rw [show Matrix.det ![p, q, p] = Matrix.det (Matrix.of ![p, q, p]) from rfl,
          Matrix.det_fin_three]; simp; ring
      rw [hv, Dynamics.tononInertiaMatrix_zero_vol])
    (fun p q ↦ by
      have hv : signedTetVolume ![0, p, q, q] = 0 := by
        simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero]
        rw [show Matrix.det ![p, q, q] = Matrix.det (Matrix.of ![p, q, q]) from rfl,
          Matrix.det_fin_three]; simp; ring
      rw [hv, Dynamics.tononInertiaMatrix_zero_vol])
    N hN]
  simp only [signedTetVolume_origin_rotZ, tononInertiaMatrix_origin_rotZ]
  let W (i : Fin N) : Matrix (Fin 3) (Fin 3) ℝ :=
    Dynamics.tononInertiaMatrix ρ
      ((1 / 6 : ℝ) * Real.sin δ ^ 2 * Real.sin (sphereTheta N (i.val + 1)))
      ![0, unitSpherePt (sphereTheta N i.val) 0,
        unitSpherePt (sphereTheta N (i.val + 1)) 0,
        unitSpherePt (sphereTheta N (i.val + 1)) δ] +
    Dynamics.tononInertiaMatrix ρ
      ((1 / 6 : ℝ) * Real.sin δ ^ 2 * Real.sin (sphereTheta N i.val))
      ![0, unitSpherePt (sphereTheta N i.val) 0,
        unitSpherePt (sphereTheta N (i.val + 1)) δ,
        unitSpherePt (sphereTheta N i.val) δ]
  have hcell (i : Fin N) (j : Fin (2 * N)) :
      rotZ (spherePhi N j.val) *
          Dynamics.tononInertiaMatrix ρ
            (signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) δ])
            ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) δ] *
          (rotZ (spherePhi N j.val))ᵀ +
        rotZ (spherePhi N j.val) *
          Dynamics.tononInertiaMatrix ρ
            (signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) δ,
              unitSpherePt (sphereTheta N i.val) δ])
            ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) δ,
              unitSpherePt (sphereTheta N i.val) δ] *
          (rotZ (spherePhi N j.val))ᵀ =
      rotZ (spherePhi N j.val) * W i * (rotZ (spherePhi N j.val))ᵀ := by
    have hθ : sphereTheta N (i.val + 1) = sphereTheta N i.val + δ := by
      simp only [sphereTheta_def, δ, Nat.cast_add, Nat.cast_one]; ring
    have hv := wedge_vol1_vol2 _ _ _ hθ
    simp only [W, hv.1, hv.2, mul_add, add_mul]
  have hW_symm (i : Fin N) : W i 1 0 = W i 0 1 := by
    simp only [W, Matrix.add_apply]
    rw [← Matrix.transpose_apply (Dynamics.tononInertiaMatrix _ _ _),
      ← Matrix.transpose_apply (Dynamics.tononInertiaMatrix _ _ _),
      Dynamics.tononInertiaMatrix_transpose, Dynamics.tononInertiaMatrix_transpose]
  have hsum_rot : (∑ i : Fin N, ∑ j : Fin (2 * N),
      (rotZ (spherePhi N j.val) *
          Dynamics.tononInertiaMatrix ρ
            (signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ))])
            ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ))] *
          (rotZ (spherePhi N j.val))ᵀ +
        rotZ (spherePhi N j.val) *
          Dynamics.tononInertiaMatrix ρ
            (signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ)),
              unitSpherePt (sphereTheta N i.val) (Real.pi / (N : ℝ))])
            ![0, unitSpherePt (sphereTheta N i.val) 0,
              unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ)),
              unitSpherePt (sphereTheta N i.val) (Real.pi / (N : ℝ))] *
          (rotZ (spherePhi N j.val))ᵀ)) =
      ∑ i : Fin N, Matrix.diagonal ![(N : ℝ) * (W i 0 0 + W i 1 1),
        (N : ℝ) * (W i 0 0 + W i 1 1), (2 * N : ℝ) * W i 2 2] :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ hcell i j, sum_rotZ_conj hN (W i) (hW_symm i)]
  rw [hsum_rot]
  have hW_eval (i : Fin N) :
      W i 0 0 + W i 1 1 = ((1 / 60 : ℝ) * ρ * Real.sin δ ^ 2) *
          (4 * Real.cos t * ((2 + Real.cos δ) *
              (Real.cos δ * Real.sin ((2 * (i.val : ℝ) + 1) * t) ^ 3 +
                Real.sin t ^ 2 * Real.sin ((2 * (i.val : ℝ) + 1) * t)) +
            2 * ((3 * Real.cos t ^ 2 - 2 * Real.sin t ^ 2) *
                Real.sin ((2 * (i.val : ℝ) + 1) * t) -
              3 * (Real.cos t ^ 2 - Real.sin t ^ 2) *
                Real.sin ((2 * (i.val : ℝ) + 1) * t) ^ 3))) ∧
        W i 2 2 = ((1 / 60 : ℝ) * ρ * Real.sin δ ^ 2) *
          (4 * Real.cos t * (2 + Real.cos δ) *
            (Real.cos δ * Real.sin ((2 * (i.val : ℝ) + 1) * t) ^ 3 +
              Real.sin t ^ 2 * Real.sin ((2 * (i.val : ℝ) + 1) * t))) := by
    have hθ₀ : sphereTheta N i.val = (2 * (i.val : ℝ) + 1) * t - t := by
      simp only [sphereTheta_def, t]; ring
    have hθ₁ : sphereTheta N (i.val + 1) = (2 * (i.val : ℝ) + 1) * t + t := by
      simp only [sphereTheta_def, t, Nat.cast_add, Nat.cast_one]; ring
    have hδ2 : δ = 2 * t := by dsimp [δ, t]; ring
    have hw := wedge_inertia_sums ρ ((2 * (i.val : ℝ) + 1) * t) t
    simpa only [W, hθ₀, hθ₁, hδ2] using hw
  have hs1 := sum_polar_odd_half hN (Or.inl rfl)
  simp only [Nat.cast_one, one_mul] at hs1
  have hs3 := sum_polar_odd_half_cube hN
  have hs1_t : (∑ i : Fin N, Real.sin ((2 * (i.val : ℝ) + 1) * t)) = 1 / Real.sin t := hs1
  have hs3_t : (∑ i : Fin N, Real.sin ((2 * (i.val : ℝ) + 1) * t) ^ 3) =
      (3 * Real.cos δ + 1) / (2 * Real.sin t * (2 * Real.cos δ + 1)) := hs3
  have hsinδ : Real.sin δ = 2 * Real.sin t * Real.cos t := by
    rw [show δ = 2 * t by dsimp [δ, t]; ring, Real.sin_two_mul]
  have hcosδ : Real.cos δ = 2 * Real.cos t ^ 2 - 1 := by
    rw [show δ = 2 * t by dsimp [δ, t]; ring, Real.cos_two_mul]
  have hden' : -1 + Real.cos t ^ 2 * 4 ≠ 0 := by
    intro h0; apply hden; rw [hcosδ]; linear_combination h0
  have hsin_sq_t : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  have hsum_xy : (∑ i : Fin N, (N : ℝ) * (W i 0 0 + W i 1 1)) = I_eq := by
    simp_rw [fun i ↦ (hW_eval i).1, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs1_t, hs3_t]
    dsimp [I_eq]
    rw [hsinδ, hcosδ, hsin_sq_t]
    set S := Real.sin t
    field_simp [hst]
    ring_nf
    apply mul_right_cancel₀ hden'
    have hinv : (-1 + Real.cos t ^ 2 * 4)⁻¹ * (-1 + Real.cos t ^ 2 * 4) = 1 :=
      inv_mul_cancel₀ hden'
    generalize (-1 + Real.cos t ^ 2 * 4)⁻¹ = D at hinv ⊢
    linear_combination
      (240 * Real.cos t ^ 3 * ρ * (2 * Real.cos t - 1) * (2 * Real.cos t + 1) *
        (2 * Real.cos t ^ 4 - 11 * Real.cos t ^ 2 + 3)) * hinv
  have hsum_z : (∑ i : Fin N, (2 * (N : ℝ)) * W i 2 2) = I_ax := by
    simp_rw [fun i ↦ (hW_eval i).2, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs1_t, hs3_t]
    dsimp [I_ax]
    rw [hsinδ, hcosδ, hsin_sq_t]
    set S := Real.sin t
    field_simp [hst]
    ring_nf
    apply mul_right_cancel₀ hden'
    have hinv : (-1 + Real.cos t ^ 2 * 4)⁻¹ * (-1 + Real.cos t ^ 2 * 4) = 1 := inv_mul_cancel₀ hden'
    generalize (-1 + Real.cos t ^ 2 * 4)⁻¹ = D at hinv ⊢
    linear_combination
      (240 * Real.cos t ^ 3 * ρ * (Real.cos t - 1) * (Real.cos t + 1) *
        (2 * Real.cos t - 1) * (2 * Real.cos t + 1) * (2 * Real.cos t ^ 2 + 1)) * hinv
  ext r s; revert r s; rw [fin_forall_three]; simp_rw [fin_forall_three]
  simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.sum_const_zero]
  exact ⟨⟨hsum_xy, trivial, trivial⟩, ⟨trivial, hsum_xy, trivial⟩, ⟨trivial, trivial, hsum_z⟩⟩

private lemma tononInertiaMatrix_origin_smul (ρ V r : ℝ) (a b c : Fin 3 → ℝ) :
    Dynamics.tononInertiaMatrix ρ (r ^ 3 * V) ![0, r • a, r • b, r • c] =
      (r ^ 5) • Dynamics.tononInertiaMatrix ρ V ![0, a, b, c] := by
  ext p q
  simp only [Matrix.smul_apply, smul_eq_mul,
    Dynamics.tononInertiaMatrix_apply_eq_symmQuadSum, symmQuadSum_origin_eq_triQ,
    Fin.sum_univ_three, triQ, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Closed-form diagonal inertia tensor of the origin-centered `N × (2 * N)` sphere
triangulation (`2 ≤ N`) with radius `r` and density `ρ`, for any apex `O : Fin 3 → ℝ`. -/
theorem surfaceSignedInertiaTensor_sphereFaces_zero (ρ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (O : Fin 3 → ℝ) (r : ℝ) :
    let δ := Real.pi / (N : ℝ)
    let I_eq := ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + Real.cos δ) *
      (Real.cos δ ^ 3 + 6 * Real.cos δ ^ 2 + 13 * Real.cos δ + 4) /
      (30 * (2 * Real.cos δ + 1))
    let I_ax := ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + Real.cos δ) ^ 3 *
      (2 + Real.cos δ) / (15 * (2 * Real.cos δ + 1))
    Dynamics.surfaceSignedInertiaTensor ρ (sphereFaces N) (spherePos N 0 r) O =
      Matrix.diagonal ![I_eq, I_eq, I_ax] := by
  intro δ I_eq I_ax
  rw [Dynamics.surfaceSignedInertiaTensor_eq (isClosedTriSurface_sphereFaces N) ρ
    (spherePos N 0 r) O 0]
  have hscale := spherePos_zero_eq_smul N r
  have hsc : Dynamics.surfaceSignedInertiaTensor ρ (sphereFaces N) (spherePos N 0 r) 0 =
      (r ^ 5) • Dynamics.surfaceSignedInertiaTensor ρ (sphereFaces N) (spherePos N 0 1) 0 := by
    simp only [Dynamics.surfaceSignedInertiaTensor_def, Dynamics.triOriginTet_def]
    have hmap : ∀ f : Fin 3 → SphereVertex N,
        Dynamics.tononInertiaMatrix ρ
            (signedTetVolume
              ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)])
            ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)] =
          (r ^ 5) • Dynamics.tononInertiaMatrix ρ
            (signedTetVolume
              ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)])
            ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)] := by
      intro f
      have hv : signedTetVolume
            ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)] =
          r ^ 3 * signedTetVolume
            ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)] := by
        simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero, hscale]
        rw [show Matrix.det ![r • spherePos N 0 1 (f 0), r • spherePos N 0 1 (f 1),
            r • spherePos N 0 1 (f 2)] =
            Matrix.det (r • Matrix.of ![spherePos N 0 1 (f 0), spherePos N 0 1 (f 1),
              spherePos N 0 1 (f 2)]) by
          congr 1; ext i j; fin_cases i <;> rfl,
          Matrix.det_smul, show Fintype.card (Fin 3) = 3 from rfl]
        ring_nf; rfl
      rw [hv, hscale, hscale, hscale, tononInertiaMatrix_origin_smul]
    rw [List.map_congr_left fun f _ ↦ hmap f]
    clear hscale hmap
    induction (sphereFaces N) with | nil => simp | cons f fs ih => simp [ih, smul_add]
  rw [hsc, surfaceSignedInertiaTensor_unit ρ hN]
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [I_eq, I_ax] <;> ring

/-- Closed-form diagonal inertia tensor and parallel-axis decomposition of the `N × (2 * N)`
sphere triangulation (`2 ≤ N`) centered at `c` with radius `r`, density `ρ`, and apex `O`. -/
theorem surfaceSignedInertiaTensor_sphereFaces (ρ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (c O : Fin 3 → ℝ) (r : ℝ) :
    let δ := Real.pi / (N : ℝ)
    let I_eq := ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + Real.cos δ) *
      (Real.cos δ ^ 3 + 6 * Real.cos δ ^ 2 + 13 * Real.cos δ + 4) /
      (30 * (2 * Real.cos δ + 1))
    let I_ax := ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + Real.cos δ) ^ 3 *
      (2 + Real.cos δ) / (15 * (2 * Real.cos δ + 1))
    Dynamics.surfaceSignedInertiaTensor ρ (sphereFaces N) (spherePos N c r) O =
      Matrix.diagonal ![I_eq, I_eq, I_ax] +
        Dynamics.pointInertiaMatrix (surfaceMass ρ (sphereFaces N) (spherePos N c r) O) c := by
  intro δ I_eq I_ax
  rcases eq_or_ne r 0 with rfl | hr
  · have hzero : spherePos N c 0 = fun _ ↦ c := by
      funext v; rw [spherePos_eq_add_center]; dsimp only; rw [spherePos_zero_eq_smul]; simp
    have hV0 : Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c 0) O = 0 := by
      rw [surfaceSignedVolume_sphereFaces hN]; ring
    rw [Dynamics.surfaceSignedInertiaTensor_eq (isClosedTriSurface_sphereFaces N) ρ
      (spherePos N c 0) O c, Dynamics.surfaceSignedInertiaTensor_def]
    have hmap0 : ∀ f : Fin 3 → SphereVertex N,
        Dynamics.tononInertiaMatrix ρ
            (signedTetVolume (Dynamics.triOriginTet (spherePos N c 0) c f))
            (Dynamics.triOriginTet (spherePos N c 0) c f) = 0 := fun f ↦ by
      have hv0 : signedTetVolume (Dynamics.triOriginTet (spherePos N c 0) c f) = 0 := by
        simp only [signedTetVolume_def, Dynamics.triOriginTet_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hzero, sub_self]
        rw [show Matrix.det ![(0 : Fin 3 → ℝ), 0, 0] =
            Matrix.det (Matrix.of ![(0 : Fin 3 → ℝ), 0, 0]) from rfl, Matrix.det_fin_three]
        simp
      rw [hv0, Dynamics.tononInertiaMatrix_zero_vol]
    rw [List.map_congr_left fun f _ ↦ hmap0 f]
    have hsum0 : ∀ L : List (Fin 3 → SphereVertex N),
        (L.map fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ)).sum = 0 := fun L ↦ by
      induction L with | nil => simp | cons _ _ ih => simp
    rw [hsum0]
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [surfaceMass_def, hV0, Dynamics.pointInertiaMatrix_zero_mass, I_eq, I_ax]
  · have hV : Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O ≠ 0 := by
      rw [surfaceSignedVolume_sphereFaces hN]
      have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hδ_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (by positivity)
      have hδ_lt : Real.pi / (N : ℝ) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      have hs : Real.sin (Real.pi / (N : ℝ)) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt).ne'
      have hc : 1 + Real.cos (Real.pi / (N : ℝ)) ≠ 0 := by
        have hle : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hN_ge
        have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
        linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 3 hr)) hs) hc
    have hcom : surfaceCOM (sphereFaces N) (spherePos N c r) O = c := by
      rw [surfaceCOM_def, surfaceSignedFirstMoment_sphereFaces hN, smul_smul,
        inv_mul_cancel₀ hV, one_smul]
    have hshift := surfaceSignedInertiaTensor_shift (isClosedTriSurface_sphereFaces N) ρ
      (spherePos N c r) O hV
    dsimp only at hshift
    rw [hcom] at hshift
    have hsub : (fun v ↦ spherePos N c r v - c) = spherePos N 0 r := by
      funext v; rw [spherePos_eq_add_center]; exact add_sub_cancel_right _ _
    rw [hshift, hsub, surfaceSignedInertiaTensor_sphereFaces_zero ρ hN 0 r]

/-- Quadratic-rate `O(1 / N ^ 2)` entrywise convergence of the centroidal `N × (2 * N)` sphere
mesh inertia tensor to `Dynamics.setInertiaTensorAbout ρ (Metric.closedBall c r) c`. -/
theorem sphereFaces_inertia_error_sq_le {ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} (hN : 2 ≤ N)
    (c O : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) (p q : Fin 3) :
    |Dynamics.setInertiaTensorAbout ρ (Metric.closedBall (WithLp.toLp 2 c) r)
        (WithLp.toLp 2 c) p q -
      Dynamics.surfaceSignedInertiaTensor ρ (sphereFaces N)
        (fun v ↦ spherePos N c r v - c) O p q| ≤
      (16 * Real.pi ^ 3 * ρ * r ^ 5 / 15) / (N : ℝ) ^ 2 := by
  have hsub : (fun v ↦ spherePos N c r v - c) = spherePos N 0 r := by
    funext v; rw [spherePos_eq_add_center]; exact add_sub_cancel_right _ _
  rw [hsub, Dynamics.setInertiaTensorAbout_closedBall_center ρ _ hr,
    Dynamics.ballMass_def, surfaceSignedInertiaTensor_sphereFaces_zero ρ hN O r]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set δ := Real.pi / (N : ℝ)
  set u := Real.cos δ
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hδ_le : δ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hN_ge
  have hδ_lt2 : δ < 2 := by linarith [Real.pi_lt_four]
  have hu_nonneg : 0 ≤ u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_le⟩
  have hu_le1 : u ≤ 1 := Real.cos_le_one δ
  have h1u_nonneg : 0 ≤ 1 - u := by linarith
  have hden_pos : 0 < 2 * u + 1 := by linarith
  have h1u_ub : 1 - u ≤ δ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]
  have hsin_nonneg : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le (by linarith)
  have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  have hsin_lb : δ - δ ^ 3 / 6 ≤ Real.sin δ := (Real.sin_gt_sub_cube hδ_pos).le
  have hNδ : (N : ℝ) * δ = Real.pi := by dsimp [δ]; field_simp [hN0]
  have hNδ3 : (N : ℝ) * δ ^ 3 = Real.pi ^ 3 / (N : ℝ) ^ 2 := by dsimp [δ]; field_simp [hN0]
  have hNsin_le : (N : ℝ) * Real.sin δ ≤ Real.pi := by
    calc (N : ℝ) * Real.sin δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_left hsin_le (Nat.cast_nonneg N)
    _ = Real.pi := hNδ
  have hNsin_lb : Real.pi - Real.pi ^ 3 / (6 * (N : ℝ) ^ 2) ≤ (N : ℝ) * Real.sin δ := by
    have h := mul_le_mul_of_nonneg_left hsin_lb (Nat.cast_nonneg N)
    rw [mul_sub, hNδ, show (N : ℝ) * (δ ^ 3 / 6) = ((N : ℝ) * δ ^ 3) / 6 by ring, hNδ3,
      div_div, mul_comm ((N : ℝ) ^ 2) 6] at h
    exact h
  have hNsin_nonneg : 0 ≤ (N : ℝ) * Real.sin δ := mul_nonneg (Nat.cast_nonneg N) hsin_nonneg
  have hbound_f {f : ℝ} (hf_nonneg : 0 ≤ f) (hf_le : f ≤ 8 / 15)
      (hf_diff : 8 / 15 - f ≤ (14 / 15 : ℝ) * δ ^ 2) :
      |((2 / 5 : ℝ) * (ρ * ((4 / 3 : ℝ) * Real.pi * r ^ 3)) * r ^ 2) -
          ρ * (N : ℝ) * r ^ 5 * Real.sin δ * f| ≤
        (16 * Real.pi ^ 3 * ρ * r ^ 5 / 15) / (N : ℝ) ^ 2 := by
    have hinner_nonneg : 0 ≤ (8 / 15 : ℝ) * Real.pi - (N : ℝ) * Real.sin δ * f := by
      have h1 : (N : ℝ) * Real.sin δ * f ≤ Real.pi * (8 / 15) :=
        mul_le_mul hNsin_le hf_le hf_nonneg Real.pi_pos.le
      linarith
    have hπδ2 : Real.pi * δ ^ 2 = Real.pi ^ 3 / (N : ℝ) ^ 2 := by dsimp [δ]; field_simp [hN0]
    have hinner_ub : (8 / 15 : ℝ) * Real.pi - (N : ℝ) * Real.sin δ * f ≤
        (16 * Real.pi ^ 3 / 15) / (N : ℝ) ^ 2 := by
      have h1 : (8 / 15 - f) * ((N : ℝ) * Real.sin δ) ≤ ((14 / 15 : ℝ) * δ ^ 2) * Real.pi :=
        mul_le_mul hf_diff hNsin_le hNsin_nonneg (by positivity)
      have h2 : (8 / 15 : ℝ) * (Real.pi - (N : ℝ) * Real.sin δ) ≤
          (8 / 15 : ℝ) * (Real.pi ^ 3 / (6 * (N : ℝ) ^ 2)) := by linarith [hNsin_lb]
      have hπ3_nonneg : 0 ≤ Real.pi ^ 3 / (N : ℝ) ^ 2 := by positivity
      calc
        (8 / 15 : ℝ) * Real.pi - (N : ℝ) * Real.sin δ * f
          = (8 / 15 - f) * ((N : ℝ) * Real.sin δ) +
              (8 / 15 : ℝ) * (Real.pi - (N : ℝ) * Real.sin δ) := by ring
        _ ≤ ((14 / 15 : ℝ) * δ ^ 2) * Real.pi +
              (8 / 15 : ℝ) * (Real.pi ^ 3 / (6 * (N : ℝ) ^ 2)) := add_le_add h1 h2
        _ = (46 / 45 : ℝ) * (Real.pi ^ 3 / (N : ℝ) ^ 2) := by
            rw [show ((14 / 15 : ℝ) * δ ^ 2) * Real.pi = (14 / 15 : ℝ) * (Real.pi * δ ^ 2) by ring,
              hπδ2]; ring
        _ ≤ (16 / 15 : ℝ) * (Real.pi ^ 3 / (N : ℝ) ^ 2) := by linarith
        _ = (16 * Real.pi ^ 3 / 15) / (N : ℝ) ^ 2 := by ring
    have hfac : ((2 / 5 : ℝ) * (ρ * ((4 / 3 : ℝ) * Real.pi * r ^ 3)) * r ^ 2) -
        ρ * (N : ℝ) * r ^ 5 * Real.sin δ * f =
        (ρ * r ^ 5) * ((8 / 15 : ℝ) * Real.pi - (N : ℝ) * Real.sin δ * f) := by ring
    have hρr5 : 0 ≤ ρ * r ^ 5 := by positivity
    rw [hfac, abs_of_nonneg (mul_nonneg hρr5 hinner_nonneg)]
    calc
      (ρ * r ^ 5) * ((8 / 15 : ℝ) * Real.pi - (N : ℝ) * Real.sin δ * f)
        ≤ (ρ * r ^ 5) * ((16 * Real.pi ^ 3 / 15) / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_ub hρr5
      _ = (16 * Real.pi ^ 3 * ρ * r ^ 5 / 15) / (N : ℝ) ^ 2 := by ring
  have hf0 : |((2 / 5 : ℝ) * (ρ * ((4 / 3 : ℝ) * Real.pi * r ^ 3)) * r ^ 2) -
      ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + u) *
        (u ^ 3 + 6 * u ^ 2 + 13 * u + 4) / (30 * (2 * u + 1))| ≤
      (16 * Real.pi ^ 3 * ρ * r ^ 5 / 15) / (N : ℝ) ^ 2 := by
    let f₀ := (1 + u) * (u ^ 3 + 6 * u ^ 2 + 13 * u + 4) / (30 * (2 * u + 1))
    rw [show ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + u) *
        (u ^ 3 + 6 * u ^ 2 + 13 * u + 4) / (30 * (2 * u + 1)) =
        ρ * (N : ℝ) * r ^ 5 * Real.sin δ * f₀ by dsimp [f₀]; ring]
    have hid : 8 / 15 - f₀ = (1 - u) * (12 + 27 * u + 8 * u ^ 2 + u ^ 3) /
        (30 * (2 * u + 1)) := by dsimp [f₀]; field_simp [hden_pos.ne']; ring
    have hdiff_nonneg : 0 ≤ 8 / 15 - f₀ := by rw [hid]; positivity
    refine hbound_f (by dsimp [f₀]; positivity) (by linarith) ?_
    rw [hid]
    have hnum : (1 - u) * (12 + 27 * u + 8 * u ^ 2 + u ^ 3) ≤ (δ ^ 2 / 2) * 48 :=
      mul_le_mul h1u_ub (by nlinarith [sq_nonneg u]) (by positivity) (by positivity)
    have hquot : (1 - u) * (12 + 27 * u + 8 * u ^ 2 + u ^ 3) / (30 * (2 * u + 1)) ≤
        ((δ ^ 2 / 2) * 48) / 30 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hf2 : |((2 / 5 : ℝ) * (ρ * ((4 / 3 : ℝ) * Real.pi * r ^ 3)) * r ^ 2) -
      ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + u) ^ 3 * (2 + u) / (15 * (2 * u + 1))| ≤
      (16 * Real.pi ^ 3 * ρ * r ^ 5 / 15) / (N : ℝ) ^ 2 := by
    let f₂ := (1 + u) ^ 3 * (2 + u) / (15 * (2 * u + 1))
    rw [show ρ * (N : ℝ) * r ^ 5 * Real.sin δ * (1 + u) ^ 3 * (2 + u) / (15 * (2 * u + 1)) =
        ρ * (N : ℝ) * r ^ 5 * Real.sin δ * f₂ by dsimp [f₂]; ring]
    have hid : 8 / 15 - f₂ = (1 - u) * (6 + 15 * u + 6 * u ^ 2 + u ^ 3) /
        (15 * (2 * u + 1)) := by dsimp [f₂]; field_simp [hden_pos.ne']; ring
    have hdiff_nonneg : 0 ≤ 8 / 15 - f₂ := by rw [hid]; positivity
    refine hbound_f (by dsimp [f₂]; positivity) (by linarith) ?_
    rw [hid]
    have hnum : (1 - u) * (6 + 15 * u + 6 * u ^ 2 + u ^ 3) ≤ (δ ^ 2 / 2) * 28 :=
      mul_le_mul h1u_ub (by nlinarith [sq_nonneg u]) (by positivity) (by positivity)
    have hquot : (1 - u) * (6 + 15 * u + 6 * u ^ 2 + u ^ 3) / (15 * (2 * u + 1)) ≤
        ((δ ^ 2 / 2) * 28) / 15 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      ↓reduceIte, smul_eq_mul, mul_one, δ, u]
  · exact hf0
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, ↓reduceIte, mul_zero,
      sub_self, abs_zero]; positivity
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero,
      sub_self, abs_zero]; positivity
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte, mul_zero,
      sub_self, abs_zero]; positivity
  · exact hf0
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero,
      sub_self, abs_zero]; positivity
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
      sub_self, abs_zero]; positivity
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
      sub_self, abs_zero]; positivity
  · exact hf2

/-- First-order `O(1 / N)` entrywise convergence of the centroidal `N × (2 * N)` sphere mesh
inertia tensor to `Dynamics.setInertiaTensorAbout ρ (Metric.closedBall c r) c`. -/
theorem sphereFaces_inertia_error_le {ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} (hN : 2 ≤ N)
    (c O : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) (p q : Fin 3) :
    |Dynamics.setInertiaTensorAbout ρ (Metric.closedBall (WithLp.toLp 2 c) r)
        (WithLp.toLp 2 c) p q -
      Dynamics.surfaceSignedInertiaTensor ρ (sphereFaces N)
        (fun v ↦ spherePos N c r v - c) O p q| ≤
      (16 * Real.pi ^ 3 * ρ * r ^ 5 / 15) / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hnum : 0 ≤ 16 * Real.pi ^ 3 * ρ * r ^ 5 / 15 := by positivity
  exact (sphereFaces_inertia_error_sq_le hρ hN c O hr p q).trans
    (div_le_div_of_nonneg_left hnum hN_pos hN_le_sq)

end SphereInertia

/-! ### 4. Concrete N = 4 Verification Witness -/

section Witness

/-- Concrete numerical verification witness on the `4 × 8` sphere triangulation (`N = 4`,
`r = 1`, `ρ = 1`, `c = 0`, `O = 0`): evaluates the closed-form face count (`48`), volume and
mass `(4 / 3) * (1 + √2)`, center of mass `0`, and confirms the `O(1 / N)` volume, mass, and
inertia error bounds. -/
theorem witness_sphereMesh_N4 :
    (sphereFaces 4).length = 48 ∧
    Dynamics.surfaceSignedVolume (sphereFaces 4) (spherePos 4 0 1) 0 =
      (4 / 3 : ℝ) * (1 + Real.sqrt 2) ∧
    surfaceMass 1 (sphereFaces 4) (spherePos 4 0 1) 0 =
      (4 / 3 : ℝ) * (1 + Real.sqrt 2) ∧
    surfaceCOM (sphereFaces 4) (spherePos 4 0 1) 0 = 0 ∧
    |(4 / 3 : ℝ) * Real.pi * 1 ^ 3 -
        Dynamics.surfaceSignedVolume (sphereFaces 4) (spherePos 4 0 1) 0| ≤
      (2 * Real.pi ^ 3 * 1 ^ 3 / 3) / 4 ∧
    |Dynamics.ballMass 1 1 - surfaceMass 1 (sphereFaces 4) (spherePos 4 0 1) 0| ≤
      (2 * Real.pi ^ 3 * 1 * 1 ^ 3 / 3) / 4 ∧
    ∀ p q : Fin 3,
      |Dynamics.setInertiaTensorAbout 1 (Metric.closedBall 0 1) 0 p q -
          Dynamics.surfaceSignedInertiaTensor 1 (sphereFaces 4) (spherePos 4 0 1) 0 p q| ≤
        (16 * Real.pi ^ 3 * 1 * 1 ^ 5 / 15) / 4 := by
  have hN : 2 ≤ 4 := by decide
  have hvol : Dynamics.surfaceSignedVolume (sphereFaces 4) (spherePos 4 0 1) 0 =
      (4 / 3 : ℝ) * (1 + Real.sqrt 2) := by
    rw [surfaceSignedVolume_sphereFaces hN]
    norm_num [Real.sin_pi_div_four, Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmass : surfaceMass 1 (sphereFaces 4) (spherePos 4 0 1) 0 =
      (4 / 3 : ℝ) * (1 + Real.sqrt 2) := by
    rw [surfaceMass_def, hvol, one_mul]
  refine ⟨by simp [sphereFaces_length], hvol, hmass,
    surfaceCOM_sphereFaces hN 0 0 zero_lt_one, ?_, ?_, ?_⟩
  · simpa using sphereFaces_volume_error_le hN 0 0 zero_le_one
  · simpa using sphereFaces_mass_error_le zero_le_one hN 0 0 zero_le_one
  · intro p q
    simpa using sphereFaces_inertia_error_le zero_le_one hN 0 0 zero_le_one p q

end Witness

end Papers.arxiv_2310_05027

end
