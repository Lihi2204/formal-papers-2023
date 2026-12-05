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

public import PaperLib.Dynamics.RigidBody.ContinuousInertia
public import PaperLib.Dynamics.RigidBody.TetrahedralInertia
public import Papers.arxiv_2310_05027.ClumpTetrahedral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rigid Clumps: Equispaced Latitude-Longitude Sphere Triangulation

Lean 4 formalization of the equispaced $N \times 2N$ latitude-longitude sphere triangulation
and closed-form volume and mass formulas (Section 4.1) from Ostanin et al., *Rigid Clumps in the
MercuryDPM Particle Dynamics Code* (`arXiv:2310.05027`):

- **Equispaced $N \times 2N$ sphere triangulation**: explicit `SphereVertex`, polar/azimuthal
  angles `sphereTheta` and `spherePhi`, spherical vertex coordinates `spherePos`, polar fans
  `sphereNorthFaces` / `sphereSouthFaces`, intermediate bands `sphereBandFaces`, full face list
  `sphereFaces`, combinatorial closure `isClosedTriSurface_sphereFaces`, and closed-form signed
  volume `surfaceSignedVolume_sphereFaces`, positivity `surfaceSignedVolume_sphereFaces_pos`,
  and mass `surfaceMass_sphereFaces`.

## Main declarations

- **Sec. 4.1 sphere mesh & volume/mass**: `SphereVertex`, `sphereTheta`, `sphereTheta_def`,
  `sphereTheta_zero`, `spherePhi`, `spherePhi_def`, `spherePhi_zero`, `spherePos`, `spherePos_def`,
  `spherePos_northPole`, `spherePos_southPole`, `spherePos_ring`, `spherePos_dist_sq`,
  `nextAzimuth`, `nextAzimuth_def`, `nextAzimuth_val`, `sphereNorthFaces`,
  `sphereNorthFaces_def`, `sphereBandFaces`, `sphereBandFaces_def`, `sphereSouthFaces`,
  `sphereSouthFaces_def`, `sphereFaces`, `sphereFaces_def`, `sphereFaces_lt_two`,
  `sphereFaces_length`, `isClosedTriSurface_sphereFaces`, `surfaceSignedVolume_sphereFaces`,
  `surfaceSignedVolume_sphereFaces_pos`, `surfaceMass_sphereFaces`.

## Source correspondence

- `paper_arxiv.tex`, Section 4.1 (lines 541–553): equispaced
  $N \times 2N$ sphere triangulation (`SphereVertex`, `sphereTheta`, `spherePhi`, `spherePos`,
  `sphereFaces`) and closed-form mesh volume and mass (`surfaceSignedVolume_sphereFaces`,
  `surfaceMass_sphereFaces`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_05027

open EuclideanGeometry
open scoped Matrix

/-! ### 1. Equispaced Latitude-Longitude Sphere Mesh -/

section SphereMesh

/-- Vertex index type for the equispaced `N × (2 * N)` latitude-longitude triangulation of a
sphere (`northPole`, `southPole`, and `N - 1` interior latitude rings of `2 * N` vertices). -/
inductive SphereVertex (N : ℕ) : Type
  | northPole
  | southPole
  | ring (i : Fin (N - 1)) (j : Fin (2 * N))
  deriving DecidableEq

/-- Polar latitude angle `θ_i = i * π / N` for the `N × (2 * N)` sphere mesh. -/
def sphereTheta (N i : ℕ) : ℝ :=
  (i : ℝ) * Real.pi / (N : ℝ)

/-- Definitional unfolding of `sphereTheta`. -/
theorem sphereTheta_def (N i : ℕ) : sphereTheta N i = (i : ℝ) * Real.pi / (N : ℝ) := rfl

/-- Zero polar angle at the north pole (`i = 0`). -/
@[simp, grind =]
theorem sphereTheta_zero (N : ℕ) : sphereTheta N 0 = 0 := by
  simp [sphereTheta_def]

/-- Azimuthal longitude angle `φ_j = j * π / N` for the `N × (2 * N)` sphere mesh. -/
def spherePhi (N j : ℕ) : ℝ :=
  (j : ℝ) * Real.pi / (N : ℝ)

/-- Definitional unfolding of `spherePhi`. -/
theorem spherePhi_def (N j : ℕ) : spherePhi N j = (j : ℝ) * Real.pi / (N : ℝ) := rfl

/-- Zero azimuthal angle at `j = 0`. -/
@[simp, grind =]
theorem spherePhi_zero (N : ℕ) : spherePhi N 0 = 0 := by
  simp [spherePhi_def]

/-- Vertex positions on the sphere of radius `r` centered at `c` for the `N × (2 * N)`
latitude-longitude mesh. -/
def spherePos (N : ℕ) (c : Fin 3 → ℝ) (r : ℝ) : SphereVertex N → Fin 3 → ℝ
  | .northPole => c + ![0, 0, r]
  | .southPole => c + ![0, 0, -r]
  | .ring i j =>
      let θ := sphereTheta N (i.val + 1)
      let φ := spherePhi N j.val
      c + r • ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Definitional unfolding of `spherePos`. -/
theorem spherePos_def (N : ℕ) (c : Fin 3 → ℝ) (r : ℝ) (v : SphereVertex N) :
    spherePos N c r v = match v with
      | .northPole => c + ![0, 0, r]
      | .southPole => c + ![0, 0, -r]
      | .ring i j =>
          let θ := sphereTheta N (i.val + 1)
          let φ := spherePhi N j.val
          c + r • ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  cases v <;> rfl

/-- North-pole vertex position on `spherePos`. -/
@[simp, grind =]
theorem spherePos_northPole (N : ℕ) (c : Fin 3 → ℝ) (r : ℝ) :
    spherePos N c r .northPole = c + ![0, 0, r] := rfl

/-- South-pole vertex position on `spherePos`. -/
@[simp, grind =]
theorem spherePos_southPole (N : ℕ) (c : Fin 3 → ℝ) (r : ℝ) :
    spherePos N c r .southPole = c + ![0, 0, -r] := rfl

/-- Interior latitude-ring vertex position on `spherePos`. -/
@[simp, grind =]
theorem spherePos_ring (N : ℕ) (c : Fin 3 → ℝ) (r : ℝ) (i : Fin (N - 1)) (j : Fin (2 * N)) :
    spherePos N c r (.ring i j) =
      c + r • ![Real.sin (sphereTheta N (i.val + 1)) * Real.cos (spherePhi N j.val),
        Real.sin (sphereTheta N (i.val + 1)) * Real.sin (spherePhi N j.val),
        Real.cos (sphereTheta N (i.val + 1))] := rfl

/-- Every vertex of `spherePos N c r` lies at squared Euclidean distance `r ^ 2` from `c`. -/
theorem spherePos_dist_sq (N : ℕ) (c : Fin 3 → ℝ) (r : ℝ) (v : SphereVertex N) :
    (spherePos N c r v - c) ⬝ᵥ (spherePos N c r v - c) = r ^ 2 := by
  cases v with
  | northPole =>
    simp only [spherePos_northPole, add_sub_cancel_left, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  | southPole =>
    simp only [spherePos_southPole, add_sub_cancel_left, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  | ring i j =>
    simp only [spherePos_ring, add_sub_cancel_left, dotProduct, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set θ := sphereTheta N (i.val + 1); set φ := spherePhi N j.val
    rw [show (r * (Real.sin θ * Real.cos φ)) * (r * (Real.sin θ * Real.cos φ)) +
        (r * (Real.sin θ * Real.sin φ)) * (r * (Real.sin θ * Real.sin φ)) =
        r ^ 2 * Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one,
      show r ^ 2 * Real.sin θ ^ 2 + r * Real.cos θ * (r * Real.cos θ) =
        r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring,
      Real.sin_sq_add_cos_sq, mul_one]

/-- Cyclic successor `(j + 1) mod (2 * N)` along an azimuthal latitude ring. -/
def nextAzimuth (N : ℕ) (j : Fin (2 * N)) : Fin (2 * N) :=
  ⟨(j.val + 1) % (2 * N), Nat.mod_lt _ (Fin.pos j)⟩

/-- Definitional unfolding of `nextAzimuth`. -/
theorem nextAzimuth_def (N : ℕ) (j : Fin (2 * N)) :
    nextAzimuth N j = ⟨(j.val + 1) % (2 * N), Nat.mod_lt _ (Fin.pos j)⟩ := rfl

/-- Underlying natural-number index of `nextAzimuth N j`. -/
@[simp, grind =]
theorem nextAzimuth_val (N : ℕ) (j : Fin (2 * N)) :
    (nextAzimuth N j).val = (j.val + 1) % (2 * N) := rfl

private def prevAzimuth (N : ℕ) (j : Fin (2 * N)) : Fin (2 * N) :=
  ⟨(j.val + (2 * N - 1)) % (2 * N), Nat.mod_lt _ (Fin.pos j)⟩

private def nextAzimuthEquiv (N : ℕ) : Equiv.Perm (Fin (2 * N)) where
  toFun := nextAzimuth N
  invFun := prevAzimuth N
  left_inv j := by
    ext; dsimp [nextAzimuth, prevAzimuth]; have hpos := Fin.pos j; have hj := j.isLt
    rw [Nat.mod_add_mod, show j.val + 1 + (2 * N - 1) = j.val + 2 * N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  right_inv j := by
    ext; dsimp [nextAzimuth, prevAzimuth]; have hpos := Fin.pos j; have hj := j.isLt
    rw [Nat.mod_add_mod, show j.val + (2 * N - 1) + 1 = j.val + 2 * N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- North polar fan of `2 * N` outward-oriented triangles for `2 ≤ N`. -/
def sphereNorthFaces (N : ℕ) (hN : 2 ≤ N) : List (Fin 3 → SphereVertex N) :=
  List.ofFn fun j : Fin (2 * N) ↦
    ![.northPole, .ring ⟨0, by omega⟩ j, .ring ⟨0, by omega⟩ (nextAzimuth N j)]

/-- Definitional unfolding of `sphereNorthFaces`. -/
theorem sphereNorthFaces_def (N : ℕ) (hN : 2 ≤ N) :
    sphereNorthFaces N hN = List.ofFn fun j : Fin (2 * N) ↦
      ![.northPole, .ring ⟨0, by omega⟩ j, .ring ⟨0, by omega⟩ (nextAzimuth N j)] := rfl

/-- Intermediate latitude band `i` of `4 * N` outward-oriented triangles for `2 ≤ N`. -/
def sphereBandFaces (N : ℕ) (hN : 2 ≤ N) (i : Fin (N - 2)) : List (Fin 3 → SphereVertex N) :=
  List.ofFn (fun j : Fin (2 * N) ↦
    ![.ring ⟨i.val, by omega⟩ j, .ring ⟨i.val + 1, by omega⟩ j,
      .ring ⟨i.val + 1, by omega⟩ (nextAzimuth N j)]) ++
  List.ofFn (fun j : Fin (2 * N) ↦
    ![.ring ⟨i.val, by omega⟩ j, .ring ⟨i.val + 1, by omega⟩ (nextAzimuth N j),
      .ring ⟨i.val, by omega⟩ (nextAzimuth N j)])

/-- Definitional unfolding of `sphereBandFaces`. -/
theorem sphereBandFaces_def (N : ℕ) (hN : 2 ≤ N) (i : Fin (N - 2)) :
    sphereBandFaces N hN i =
      List.ofFn (fun j : Fin (2 * N) ↦
        ![.ring ⟨i.val, by omega⟩ j, .ring ⟨i.val + 1, by omega⟩ j,
          .ring ⟨i.val + 1, by omega⟩ (nextAzimuth N j)]) ++
      List.ofFn (fun j : Fin (2 * N) ↦
        ![.ring ⟨i.val, by omega⟩ j, .ring ⟨i.val + 1, by omega⟩ (nextAzimuth N j),
          .ring ⟨i.val, by omega⟩ (nextAzimuth N j)]) := rfl

/-- South polar fan of `2 * N` outward-oriented triangles for `2 ≤ N`. -/
def sphereSouthFaces (N : ℕ) (hN : 2 ≤ N) : List (Fin 3 → SphereVertex N) :=
  List.ofFn fun j : Fin (2 * N) ↦
    ![.ring ⟨N - 2, by omega⟩ j, .southPole, .ring ⟨N - 2, by omega⟩ (nextAzimuth N j)]

/-- Definitional unfolding of `sphereSouthFaces`. -/
theorem sphereSouthFaces_def (N : ℕ) (hN : 2 ≤ N) :
    sphereSouthFaces N hN = List.ofFn fun j : Fin (2 * N) ↦
      ![.ring ⟨N - 2, by omega⟩ j, .southPole, .ring ⟨N - 2, by omega⟩ (nextAzimuth N j)] := rfl

/-- Outward-oriented triangle face list for the equispaced `N × (2 * N)` sphere triangulation
(empty for `N < 2`, and `4 * N * (N - 1)` triangles for `2 ≤ N`). -/
def sphereFaces (N : ℕ) : List (Fin 3 → SphereVertex N) :=
  if hN : 2 ≤ N then
    sphereNorthFaces N hN ++
      (List.finRange (N - 2)).flatMap (sphereBandFaces N hN) ++
      sphereSouthFaces N hN
  else []

/-- Definitional unfolding of `sphereFaces`. -/
theorem sphereFaces_def (N : ℕ) :
    sphereFaces N =
      if hN : 2 ≤ N then
        sphereNorthFaces N hN ++
          (List.finRange (N - 2)).flatMap (sphereBandFaces N hN) ++
          sphereSouthFaces N hN
      else [] := rfl

/-- For `N < 2`, `sphereFaces N` is empty. -/
@[simp, grind =]
theorem sphereFaces_lt_two {N : ℕ} (hN : N < 2) : sphereFaces N = [] := by
  rw [sphereFaces_def]; split_ifs <;> first | omega | rfl

/-- Total triangle count of `sphereFaces N`: `4 * N * (N - 1)` when `2 ≤ N` and `0` otherwise. -/
theorem sphereFaces_length (N : ℕ) :
    (sphereFaces N).length = if 2 ≤ N then 4 * N * (N - 1) else 0 := by
  by_cases hN : 2 ≤ N
  · rw [sphereFaces_def]; split_ifs
    simp only [List.length_append, sphereNorthFaces_def, sphereSouthFaces_def, List.length_ofFn]
    have hband : ((List.finRange (N - 2)).flatMap (sphereBandFaces N hN)).length =
        (N - 2) * (4 * N) := by
      have hlen : ∀ i ∈ List.finRange (N - 2), (sphereBandFaces N hN i).length = 4 * N :=
        fun i _ ↦ by simp [sphereBandFaces_def]; omega
      rw [List.length_flatMap, List.map_congr_left hlen, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
    rw [hband, show N - 1 = (N - 2) + 1 from by omega]; ring
  · rw [sphereFaces_def]; split_ifs; rfl

private def netEdge {ι : Type*} [DecidableEq ι] (a b x y : ι) : ℤ :=
  (if x = a ∧ y = b then 1 else 0) - (if x = b ∧ y = a then 1 else 0)

private lemma netEdge_skew {ι : Type*} [DecidableEq ι] (a b x y : ι) :
    netEdge a b x y = -netEdge a b y x := by
  simp only [netEdge, and_comm (a := y = a), and_comm (a := y = b)]; split_ifs <;> ring

private lemma count_sub_count_eq_sum_netEdge {ι : Type*} [DecidableEq ι]
    (faces : List (Fin 3 → ι)) (a b : ι) :
    ((faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (a, b) : ℤ) -
      ((faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (b, a) : ℤ) =
      (faces.map fun f ↦
        netEdge a b (f 0) (f 1) + netEdge a b (f 1) (f 2) + netEdge a b (f 2) (f 0)).sum := by
  induction faces with
  | nil => simp
  | cons f fs ih =>
    simp only [List.flatMap_cons, List.count_append, List.count_cons, List.count_nil, zero_add,
      beq_iff_eq, Prod.mk.injEq, Nat.cast_add, List.map_cons, List.sum_cons, ← ih]
    dsimp [netEdge]; split_ifs <;> omega

private lemma sum_netEdge_ofFn {n : ℕ} {ι : Type*} [DecidableEq ι]
    (g : Fin n → Fin 3 → ι) (a b : ι) :
    ((List.ofFn g).map fun f ↦
        netEdge a b (f 0) (f 1) + netEdge a b (f 1) (f 2) + netEdge a b (f 2) (f 0)).sum =
      ∑ j : Fin n, (netEdge a b (g j 0) (g j 1) + netEdge a b (g j 1) (g j 2) +
        netEdge a b (g j 2) (g j 0)) := by
  rw [List.map_ofFn, Fin.sum_ofFn]; rfl

private lemma sum_map_finRange {G : Type*} [AddCommMonoid G] (n : ℕ) (f : Fin n → G) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih, Fin.sum_univ_succ]; rfl

private lemma sum_telescope {G : Type*} [AddCommGroup G] {m : ℕ} (f : Fin (m + 1) → G) :
    (∑ i : Fin m, (f ⟨i.val + 1, by omega⟩ - f ⟨i.val, by omega⟩)) =
      f ⟨m, by omega⟩ - f ⟨0, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun j ↦ f ⟨j.val, by omega⟩)]; abel

private lemma sum_netEdge_rot_cancel (N : ℕ) (a b : SphereVertex N)
    (u w : Fin (2 * N) → SphereVertex N) :
    (∑ j : Fin (2 * N), netEdge a b (u j) (w j)) +
      (∑ j : Fin (2 * N), netEdge a b (w (nextAzimuth N j)) (u (nextAzimuth N j))) = 0 := by
  have hs := Equiv.sum_comp (nextAzimuthEquiv N) (fun j ↦ netEdge a b (u j) (w j))
  change _ = ∑ j : Fin (2 * N), netEdge a b (u j) (w j) at hs
  rw [← hs, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by
    dsimp [nextAzimuthEquiv]; rw [netEdge_skew a b (u _), neg_add_cancel]

/-- The equispaced `N × (2 * N)` sphere triangulation is a closed oriented triangulated surface
for every `N` (`EuclideanGeometry.IsClosedTriSurface`). -/
theorem isClosedTriSurface_sphereFaces (N : ℕ) : IsClosedTriSurface (sphereFaces N) := by
  rw [isClosedTriSurface_iff]; intro a b
  by_cases hN : 2 ≤ N
  · have hdiff :
        (((sphereFaces N).flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count
            (a, b) : ℤ) -
          (((sphereFaces N).flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count
            (b, a) : ℤ) = 0 := by
      rw [count_sub_count_eq_sum_netEdge, sphereFaces_def]; split_ifs
      simp only [List.map_append, List.sum_append]
      let H (k : Fin (N - 1)) : ℤ :=
        ∑ j : Fin (2 * N), netEdge a b (.ring k j) (.ring k (nextAzimuth N j))
      have hnorth : ((sphereNorthFaces N hN).map fun f ↦
          netEdge a b (f 0) (f 1) + netEdge a b (f 1) (f 2) + netEdge a b (f 2) (f 0)).sum =
          H ⟨0, by omega⟩ := by
        rw [sphereNorthFaces_def, sum_netEdge_ofFn]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Finset.sum_add_distrib]
        have := sum_netEdge_rot_cancel N a b (fun _ ↦ .northPole) (fun j ↦ .ring ⟨0, by omega⟩ j)
        linarith
      have hsouth : ((sphereSouthFaces N hN).map fun f ↦
          netEdge a b (f 0) (f 1) + netEdge a b (f 1) (f 2) + netEdge a b (f 2) (f 0)).sum =
          -H ⟨N - 2, by omega⟩ := by
        rw [sphereSouthFaces_def, sum_netEdge_ofFn]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Finset.sum_add_distrib]
        have := sum_netEdge_rot_cancel N a b
          (fun j ↦ .ring ⟨N - 2, by omega⟩ j) (fun _ ↦ .southPole)
        have hrev : (∑ j : Fin (2 * N), netEdge a b
            (.ring ⟨N - 2, by omega⟩ (nextAzimuth N j)) (.ring ⟨N - 2, by omega⟩ j)) =
            -H ⟨N - 2, by omega⟩ := by
          dsimp [H]; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ netEdge_skew a b _ _
        linarith
      have hband (i : Fin (N - 2)) :
          ((sphereBandFaces N hN i).map fun f ↦
              netEdge a b (f 0) (f 1) + netEdge a b (f 1) (f 2) +
                netEdge a b (f 2) (f 0)).sum =
            H ⟨i.val + 1, by omega⟩ - H ⟨i.val, by omega⟩ := by
        rw [sphereBandFaces_def, List.map_append, List.sum_append, sum_netEdge_ofFn,
          sum_netEdge_ofFn]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Finset.sum_add_distrib]
        have hdiag : (∑ j : Fin (2 * N), netEdge a b
              (.ring ⟨i.val + 1, by omega⟩ (nextAzimuth N j)) (.ring ⟨i.val, by omega⟩ j)) +
            (∑ j : Fin (2 * N), netEdge a b
              (.ring ⟨i.val, by omega⟩ j) (.ring ⟨i.val + 1, by omega⟩ (nextAzimuth N j))) = 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ by
            rw [netEdge_skew a b (.ring ⟨i.val + 1, by omega⟩ _), neg_add_cancel]
        have hvert := sum_netEdge_rot_cancel N a b
          (fun j ↦ .ring ⟨i.val, by omega⟩ j) (fun j ↦ .ring ⟨i.val + 1, by omega⟩ j)
        have htop : (∑ j : Fin (2 * N), netEdge a b
              (.ring ⟨i.val, by omega⟩ (nextAzimuth N j)) (.ring ⟨i.val, by omega⟩ j)) =
            -H ⟨i.val, by omega⟩ := by
          dsimp [H]; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ netEdge_skew a b _ _
        change _ = H ⟨i.val + 1, by omega⟩ - H ⟨i.val, by omega⟩; linarith
      have hflat : (((List.finRange (N - 2)).flatMap (sphereBandFaces N hN)).map fun f ↦
              netEdge a b (f 0) (f 1) + netEdge a b (f 1) (f 2) + netEdge a b (f 2) (f 0)).sum =
          H ⟨N - 2, by omega⟩ - H ⟨0, by omega⟩ := by
        have hm : ∀ (L : List (Fin (N - 2))) (F : Fin (N - 2) → List (Fin 3 → SphereVertex N))
            (g : (Fin 3 → SphereVertex N) → ℤ),
            ((L.flatMap F).map g).sum = (L.map fun i ↦ ((F i).map g).sum).sum := by
          intro L F g; induction L with | nil => simp | cons x xs ih => simp [ih]
        rw [hm, List.map_congr_left fun i _ ↦ hband i, sum_map_finRange]
        simpa using sum_telescope (m := N - 2) (fun k : Fin ((N - 2) + 1) ↦ H ⟨k.val, by omega⟩)
      rw [hnorth, hflat, hsouth]; ring
    omega
  · rw [sphereFaces_def]; split_ifs; simp

private def unitSpherePt (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

private def rotZ (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos φ, -Real.sin φ, 0], ![Real.sin φ, Real.cos φ, 0], ![0, 0, 1]]

private lemma rotZ_mulVec_unitSpherePt (θ φ ψ : ℝ) :
    rotZ φ *ᵥ unitSpherePt θ ψ = unitSpherePt θ (φ + ψ) := by
  ext k; fin_cases k <;>
    simp [rotZ, unitSpherePt, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Real.sin_add, Real.cos_add] <;> ring

private lemma spherePos_zero_one_ring_eq (N : ℕ) (i : Fin (N - 1)) (j : Fin (2 * N)) :
    spherePos N 0 1 (.ring i j) =
      unitSpherePt (sphereTheta N (i.val + 1)) (spherePhi N j.val) := by
  ext k; fin_cases k <;> simp [spherePos_ring, unitSpherePt]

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
    spherePos N 0 1 (.ring i j) = sphereGridPt N (i.val + 1) j :=
  spherePos_zero_one_ring_eq N i j

private lemma sum_sphereFaces_eq {A : Type*} [AddCommMonoid A]
    (G : (Fin 3 → Fin 3 → ℝ) → A)
    (hdeg1 : ∀ p q, G ![p, q, p] = 0) (hdeg2 : ∀ p q, G ![p, q, q] = 0)
    (N : ℕ) (hN : 2 ≤ N) :
    ((sphereFaces N).map fun f ↦ G (spherePos N 0 1 ∘ f)).sum =
      ∑ i : Fin N, ∑ j : Fin (2 * N),
        (G ![rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0,
            rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1)) 0,
            rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
              (Real.pi / (N : ℝ))] +
         G ![rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0,
            rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
              (Real.pi / (N : ℝ)),
            rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val)
              (Real.pi / (N : ℝ))]) := by
  let S (i : ℕ) : A := ∑ j : Fin (2 * N),
    (G ![sphereGridPt N i j, sphereGridPt N (i + 1) j, sphereGridPt N (i + 1) (nextAzimuth N j)] +
     G ![sphereGridPt N i j, sphereGridPt N (i + 1) (nextAzimuth N j),
        sphereGridPt N i (nextAzimuth N j)])
  have hRHS : (∑ i : Fin N, S i.val) = ∑ i : Fin N, ∑ j : Fin (2 * N),
      (G ![rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0,
          rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1)) 0,
          rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
            (Real.pi / (N : ℝ))] +
       G ![rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val) 0,
          rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N (i.val + 1))
            (Real.pi / (N : ℝ)),
          rotZ (spherePhi N j.val) *ᵥ unitSpherePt (sphereTheta N i.val)
            (Real.pi / (N : ℝ))]) :=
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
  have htri3 {v₀ v₁ v₂ : SphereVertex N} {w₀ w₁ w₂ : Fin 3 → ℝ}
      (h₀ : spherePos N 0 1 v₀ = w₀) (h₁ : spherePos N 0 1 v₁ = w₁)
      (h₂ : spherePos N 0 1 v₂ = w₂) : spherePos N 0 1 ∘ ![v₀, v₁, v₂] = ![w₀, w₁, w₂] := by
    funext k; fin_cases k <;> simp [h₀, h₁, h₂]
  have hnorth : ((sphereNorthFaces N hN).map fun f ↦ G (spherePos N 0 1 ∘ f)).sum = S 0 := by
    rw [sphereNorthFaces_def, List.map_ofFn, Fin.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [S]
    rw [htri3 (sphereGridPt_zero N j) (sphereGridPt_ring N ⟨0, by omega⟩ j)
        (sphereGridPt_ring N ⟨0, by omega⟩ (nextAzimuth N j)),
      show G ![sphereGridPt N 0 j, sphereGridPt N 1 (nextAzimuth N j),
          sphereGridPt N 0 (nextAzimuth N j)] = 0 by
        rw [← sphereGridPt_zero N j, ← sphereGridPt_zero N (nextAzimuth N j)]; exact hdeg1 _ _,
      add_zero]
  have hsouth : ((sphereSouthFaces N hN).map fun f ↦ G (spherePos N 0 1 ∘ f)).sum =
      S (N - 1) := by
    rw [sphereSouthFaces_def, List.map_ofFn, Fin.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [S]
    have hN1 : N - 1 + 1 = N := by omega
    have hN2 : N - 2 + 1 = N - 1 := by omega
    simp_rw [hN1]
    rw [htri3 (by simpa [hN2] using sphereGridPt_ring N ⟨N - 2, by omega⟩ j)
        (sphereGridPt_last N hN (nextAzimuth N j))
        (by simpa [hN2] using sphereGridPt_ring N ⟨N - 2, by omega⟩ (nextAzimuth N j)),
      show G ![sphereGridPt N (N - 1) j, sphereGridPt N N j,
          sphereGridPt N N (nextAzimuth N j)] = 0 by
        rw [← sphereGridPt_last N hN j, ← sphereGridPt_last N hN (nextAzimuth N j)]
        exact hdeg2 _ _,
      zero_add]
  have hmids : (((List.finRange (N - 2)).flatMap (sphereBandFaces N hN)).map fun f ↦
      G (spherePos N 0 1 ∘ f)).sum = ∑ i : Fin (N - 2), S (i.val + 1) := by
    have hm : ∀ (L : List (Fin (N - 2))) (F : Fin (N - 2) → List (Fin 3 → SphereVertex N))
        (g : (Fin 3 → SphereVertex N) → A),
        ((L.flatMap F).map g).sum = (L.map fun i ↦ ((F i).map g).sum).sum := by
      intro L F g; induction L with | nil => simp | cons x xs ih => simp [ih]
    rw [hm, sum_map_finRange]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sphereBandFaces_def, List.map_append, List.sum_append, List.map_ofFn, List.map_ofFn,
      Fin.sum_ofFn, Fin.sum_ofFn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [S]
    rw [htri3 (sphereGridPt_ring N ⟨i.val, by omega⟩ j)
        (by simpa [add_assoc] using sphereGridPt_ring N ⟨i.val + 1, by omega⟩ j)
        (by simpa [add_assoc] using sphereGridPt_ring N ⟨i.val + 1, by omega⟩ (nextAzimuth N j)),
      htri3 (sphereGridPt_ring N ⟨i.val, by omega⟩ j)
        (by simpa [add_assoc] using sphereGridPt_ring N ⟨i.val + 1, by omega⟩ (nextAzimuth N j))
        (sphereGridPt_ring N ⟨i.val, by omega⟩ (nextAzimuth N j))]
  rw [hnorth, hmids, hsouth]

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

private def triQ (a b c : Fin 3 → ℝ) (p q : Fin 3) : ℝ :=
  2 * (a p * a q + b p * b q + c p * c q) +
    (a p * b q + b p * a q + a p * c q + c p * a q + b p * c q + c p * b q)

private lemma symmQuadSum_origin_eq_triQ (a b c : Fin 3 → ℝ) (p q : Fin 3) :
    Dynamics.tononSymmQuadSum (fun k : Fin 4 ↦ ![0, a, b, c] k p)
        (fun k : Fin 4 ↦ ![0, a, b, c] k q) = triQ a b c p q := by
  simp only [Dynamics.tononSymmQuadSum_eq_expanded, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.zero_apply, triQ]; ring

private lemma fin_forall_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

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

private lemma sum_polar_sin {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : k = 1 ∨ k = 3) :
    (∑ i : Fin N, Real.sin ((k : ℝ) * sphereTheta N i.val)) =
      Real.cos ((k : ℝ) * Real.pi / (2 * N)) / Real.sin ((k : ℝ) * Real.pi / (2 * N)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let δ : ℝ := (k : ℝ) * Real.pi / (N : ℝ)
  have ht_pos : 0 < δ / 2 := by
    have : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); dsimp [δ]; positivity
  have ht_lt : δ / 2 < Real.pi := by
    have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rcases hk with rfl | rfl <;>
      (dsimp [δ]; rw [div_div, div_lt_iff₀ (by positivity)]; norm_num; nlinarith [Real.pi_pos])
  have hs_ne : Real.sin (δ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne'
  have hNδ : (N : ℝ) * δ = (k : ℝ) * Real.pi := by dsimp [δ]; field_simp [hN0]
  simp_rw [show ∀ i : ℕ, (k : ℝ) * sphereTheta N i = (i : ℝ) * δ from
    fun i ↦ by rw [sphereTheta_def]; dsimp [δ]; ring]
  have hmul : (2 * Real.sin (δ / 2)) * (∑ i : Fin N, Real.sin ((i.val : ℝ) * δ)) =
      2 * Real.cos (δ / 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ show 2 * Real.sin (δ / 2) *
        Real.sin ((i.val : ℝ) * δ) = (-Real.cos (((i.val + 1 : ℕ) : ℝ) * δ - δ / 2)) -
          (-Real.cos ((i.val : ℝ) * δ - δ / 2)) by
      rw [show (((i.val + 1 : ℕ) : ℝ) * δ - δ / 2) = (i.val : ℝ) * δ + δ / 2 by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring,
      sum_fin_succ_sub (fun i ↦ -Real.cos ((i : ℝ) * δ - δ / 2)) N]
    have hcosN : Real.cos ((N : ℝ) * δ - δ / 2) = -Real.cos (δ / 2) := by
      rcases hk with rfl | rfl
      · rw [hNδ, Nat.cast_one, one_mul, Real.cos_pi_sub]
      · rw [hNδ, Nat.cast_ofNat, show 3 * Real.pi - δ / 2 =
            (Real.pi - δ / 2) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
    simp only [Nat.cast_zero, zero_mul, zero_sub, Real.cos_neg, hcosN]; ring
  rw [show (k : ℝ) * Real.pi / (2 * N) = δ / 2 by dsimp [δ]; ring]
  rw [eq_div_iff hs_ne]; linarith

private lemma sum_polar_sin_cube_and_cos_sq {N : ℕ} (hN : 2 ≤ N) :
    let δ := Real.pi / (N : ℝ)
    Real.sin δ * (∑ i : Fin N, Real.sin (sphereTheta N i.val) ^ 3) =
        (1 + Real.cos δ) ^ 2 / (2 * Real.cos δ + 1) ∧
      Real.sin δ * (∑ i : Fin N,
          Real.sin (sphereTheta N i.val) * Real.cos (sphereTheta N i.val) ^ 2) =
        Real.cos δ * (1 + Real.cos δ) / (2 * Real.cos δ + 1) := by
  intro δ
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hδ_le : δ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hN_ge
  have hc_nonneg : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_le⟩
  have hden : 2 * Real.cos δ + 1 ≠ 0 := by linarith
  let t := δ / 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : t < Real.pi := by dsimp [t]; linarith [Real.pi_pos]
  have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne'
  have h3t_pos : 0 < 3 * t := by positivity
  have h3t_lt : 3 * t < Real.pi := by dsimp [t]; nlinarith [Real.pi_pos]
  have hs3t : Real.sin (3 * t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h3t_pos h3t_lt).ne'
  have hs1 := sum_polar_sin hN (Or.inl rfl)
  have hs3 := sum_polar_sin hN (Or.inr rfl)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hs1 hs3
  rw [show Real.pi / (2 * (N : ℝ)) = t by dsimp [t, δ]; ring] at hs1
  rw [show 3 * Real.pi / (2 * (N : ℝ)) = 3 * t by dsimp [t, δ]; ring] at hs3
  have hsin3t : Real.sin (3 * t) = Real.sin t * (2 * Real.cos δ + 1) := by
    rw [show 3 * t = 2 * t + t by ring, Real.sin_add, Real.sin_two_mul,
      show δ = 2 * t by dsimp [t]; ring]
    simp only [Real.cos_two_mul]; ring
  have hcos3t : Real.cos (3 * t) = Real.cos t * (2 * Real.cos δ - 1) := by
    rw [Real.cos_three_mul, show δ = 2 * t by dsimp [t]; ring, Real.cos_two_mul]; ring
  have hsinδ : Real.sin δ = 2 * Real.sin t * Real.cos t := by
    rw [show δ = 2 * t by dsimp [t]; ring, Real.sin_two_mul]
  have hcosδ : 1 + Real.cos δ = 2 * Real.cos t ^ 2 := by
    rw [show δ = 2 * t by dsimp [t]; ring, Real.cos_two_mul]; ring
  have hsin3 (x : ℝ) : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
    rw [show 3 * x = 2 * x + x by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination 4 * Real.sin x * Real.sin_sq_add_cos_sq x
  constructor
  · have hcube : (∑ i : Fin N, Real.sin (sphereTheta N i.val) ^ 3) =
        ((3 : ℝ) * (∑ i : Fin N, Real.sin (sphereTheta N i.val)) -
          (∑ i : Fin N, Real.sin (3 * sphereTheta N i.val))) / 4 := by
      rw [eq_div_iff (by norm_num), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hsin3]; ring
    rw [hcube, hs1, hs3, hsin3t, hcos3t, hsinδ]
    field_simp [hst, hden]; linear_combination (-4 - 4 * Real.cos δ) * hcosδ
  · have hmix : (∑ i : Fin N,
        Real.sin (sphereTheta N i.val) * Real.cos (sphereTheta N i.val) ^ 2) =
        ((∑ i : Fin N, Real.sin (sphereTheta N i.val)) +
          (∑ i : Fin N, Real.sin (3 * sphereTheta N i.val))) / 4 := by
      rw [eq_div_iff (by norm_num), Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsin3]
      linear_combination 4 * Real.sin (sphereTheta N i.val) *
        Real.sin_sq_add_cos_sq (sphereTheta N i.val)
    rw [hmix, hs1, hs3, hsin3t, hcos3t, hsinδ, hcosδ]
    field_simp [hst, hden]; ring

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
  constructor
  · rw [← hcross]; ring
  · rw [← hcross]; ring

private lemma sphereSignedVolume_unit {N : ℕ} (hN : 2 ≤ N) :
    Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N 0 1) 0 =
      (2 / 3 : ℝ) * (N : ℝ) * Real.sin (Real.pi / (N : ℝ)) *
        (1 + Real.cos (Real.pi / (N : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Dynamics.surfaceSignedVolume_def, Dynamics.triOriginTet_def]
  refine (sum_sphereFaces_eq (fun T ↦ signedTetVolume ![0, T 0, T 1, T 2])
    (fun p q ↦ by
      simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero]
      rw [show Matrix.det ![p, q, p] = Matrix.det (Matrix.of ![p, q, p]) from rfl,
        Matrix.det_fin_three]; simp; ring)
    (fun p q ↦ by
      simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero]
      rw [show Matrix.det ![p, q, q] = Matrix.det (Matrix.of ![p, q, q]) from rfl,
        Matrix.det_fin_three]; simp; ring)
    N hN).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    signedTetVolume_origin_rotZ]
  have hw (i : Fin N) : signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
        unitSpherePt (sphereTheta N (i.val + 1)) 0,
        unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ))] +
      signedTetVolume ![0, unitSpherePt (sphereTheta N i.val) 0,
        unitSpherePt (sphereTheta N (i.val + 1)) (Real.pi / (N : ℝ)),
        unitSpherePt (sphereTheta N i.val) (Real.pi / (N : ℝ))] =
      (1 / 6 : ℝ) * Real.sin (Real.pi / (N : ℝ)) ^ 2 *
        (Real.sin (sphereTheta N (i.val + 1)) + Real.sin (sphereTheta N i.val)) := by
    have hθ : sphereTheta N (i.val + 1) = sphereTheta N i.val + Real.pi / (N : ℝ) := by
      simp only [sphereTheta_def, Nat.cast_add, Nat.cast_one]; ring
    have hv := wedge_vol1_vol2 _ _ _ hθ
    rw [hv.1, hv.2]; ring
  simp_rw [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have htel : (∑ i : Fin N, Real.sin (sphereTheta N (i.val + 1))) =
      ∑ i : Fin N, Real.sin (sphereTheta N i.val) := by
    have h := sum_fin_succ_sub (fun i ↦ Real.sin (sphereTheta N i)) N
    have hpi : sphereTheta N N = Real.pi := by rw [sphereTheta_def]; field_simp [hN0]
    rw [sphereTheta_zero, hpi, Real.sin_zero, Real.sin_pi, sub_self,
      Finset.sum_sub_distrib] at h
    linarith
  have hs1 := sum_polar_sin hN (Or.inl rfl)
  simp only [Nat.cast_one, one_mul] at hs1
  have hsin_sum : (∑ i : Fin N, (Real.sin (sphereTheta N (i.val + 1)) +
      Real.sin (sphereTheta N i.val))) =
      2 * (Real.cos (Real.pi / (2 * (N : ℝ))) / Real.sin (Real.pi / (2 * (N : ℝ)))) := by
    rw [Finset.sum_add_distrib, htel, hs1]; ring
  rw [hsin_sum]
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_pos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  have ht_lt : Real.pi / (2 * (N : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hst : Real.sin (Real.pi / (2 * (N : ℝ))) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne'
  rw [show Real.pi / (N : ℝ) = 2 * (Real.pi / (2 * (N : ℝ))) by ring,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [hst]; push_cast; ring

/-- Closed-form signed volume of the `N × (2 * N)` sphere mesh `sphereFaces N` (`2 ≤ N`) centered at
`c` with radius `r`: `V_N = (2 / 3) * N * r^3 * sin(π / N) * (1 + cos(π / N))`. -/
theorem surfaceSignedVolume_sphereFaces {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ) (r : ℝ) :
    Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O =
      (2 / 3 : ℝ) * (N : ℝ) * r ^ 3 * Real.sin (Real.pi / (N : ℝ)) *
        (1 + Real.cos (Real.pi / (N : ℝ))) := by
  have hadd : spherePos N c r = fun v ↦ spherePos N 0 r v + c := by
    ext v k; cases v <;> fin_cases k <;> simp [spherePos, add_comm] <;> rfl
  rw [hadd, surfaceSignedVolume_add_const (isClosedTriSurface_sphereFaces N),
    Dynamics.surfaceSignedVolume_eq (isClosedTriSurface_sphereFaces N) (spherePos N 0 r) O 0]
  have hscale : ∀ v, spherePos N 0 r v = r • spherePos N 0 1 v := fun v ↦ by
    cases v with
    | northPole | southPole => ext k; fin_cases k <;> simp [spherePos]
    | ring i j => simp [spherePos]
  have hvol_sc : Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N 0 r) 0 =
      r ^ 3 * Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N 0 1) 0 := by
    simp only [Dynamics.surfaceSignedVolume_def, Dynamics.triOriginTet_def]
    have hmap : ∀ f : Fin 3 → SphereVertex N,
        signedTetVolume ![0, spherePos N 0 r (f 0), spherePos N 0 r (f 1), spherePos N 0 r (f 2)] =
          r ^ 3 * signedTetVolume
            ![0, spherePos N 0 1 (f 0), spherePos N 0 1 (f 1), spherePos N 0 1 (f 2)] := by
      intro f
      simp only [signedTetVolume_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_zero, hscale]
      rw [show Matrix.det ![r • spherePos N 0 1 (f 0), r • spherePos N 0 1 (f 1),
          r • spherePos N 0 1 (f 2)] =
          Matrix.det (r • Matrix.of ![spherePos N 0 1 (f 0), spherePos N 0 1 (f 1),
            spherePos N 0 1 (f 2)]) by
        congr 1; ext i j; fin_cases i <;> rfl,
        Matrix.det_smul, show Fintype.card (Fin 3) = 3 from rfl]
      ring_nf; rfl
    rw [List.map_congr_left fun f _ ↦ hmap f]
    clear hadd hscale hmap
    induction (sphereFaces N) with | nil => simp | cons f fs ih => simp [ih, mul_add]
  rw [hvol_sc, sphereSignedVolume_unit hN]; ring

/-- For `2 ≤ N` and `0 < r`, the signed volume enclosed by `sphereFaces N` is strictly positive. -/
theorem surfaceSignedVolume_sphereFaces_pos {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ) {r : ℝ}
    (hr : 0 < r) :
    0 < Dynamics.surfaceSignedVolume (sphereFaces N) (spherePos N c r) O := by
  rw [surfaceSignedVolume_sphereFaces hN]
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (by positivity)
  have hδ_lt : Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin (Real.pi / (N : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt
  have hc : 0 < 1 + Real.cos (Real.pi / (N : ℝ)) := by
    have := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hN_ge⟩
    linarith
  positivity

/-- Closed-form mass of the `N × (2 * N)` sphere mesh (`2 ≤ N`). -/
theorem surfaceMass_sphereFaces (ρ : ℝ) {N : ℕ} (hN : 2 ≤ N) (c O : Fin 3 → ℝ) (r : ℝ) :
    surfaceMass ρ (sphereFaces N) (spherePos N c r) O =
      (2 / 3 : ℝ) * ρ * (N : ℝ) * r ^ 3 * Real.sin (Real.pi / (N : ℝ)) *
        (1 + Real.cos (Real.pi / (N : ℝ))) := by
  rw [surfaceMass_def, surfaceSignedVolume_sphereFaces hN]; ring

end SphereMesh

end Papers.arxiv_2310_05027

end
