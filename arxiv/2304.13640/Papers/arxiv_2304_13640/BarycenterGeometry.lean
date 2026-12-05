module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Abdulhamid N. M. Ansari,
   Maurizio Magarini, "Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive
   Molecular Communication Channels", arXiv:2304.13640 (v1), https://arxiv.org/abs/2304.13640.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13640.BarycenterAnalysis
public import Papers.arxiv_2304_13640.MultiReceiverChannel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.VecNotation

/-!
# 3D Spatial Barycenter Geometry in SITO and SIMO Diffusive Channels

Formalization of the 3D vector geometry of the heuristic barycenter model in Section III
(`sec:Barycenter_analysis`) and the concrete multi-receiver topologies in Section IV
(`sec:simulation_results`) of Vakilipoor, Ansari, and Magarini (`arXiv:2304.13640v1`):

- **Closest surface point** (`closestSurfacePoint`, Eqs. 14, 25, 31, 32): the point
  `S_{(R_i, P)} = C_i + (R_i / ‖P - C_i‖) (P - C_i)` on the sphere `Metric.sphere C_i R_i` closest
  to a source or neighboring receiver center `P`.
- **Attraction and repulsion barycenters** (`attractionBarycenter` Eq. 14 / Eq. 31,
  `repulsionBarycenter` Eq. 25 / Eq. 32): convex/affine combinations along the receiver diameter,
  proving exact distance `|γ| R_i` from `C_i` and containment in `Metric.closedBall C_i R_i` when
  `|γ| ≤ 1`.
- **Gravitational interaction weights and composite barycenters** (`gravitationalCoupling`,
  `simoSelfWeight`, `simoMutualWeight`, `simoBarycenter`, `sitoBarycenter₁`, `sitoBarycenter₂`,
  Eqs. 13, 26–35): partition-of-unity properties, receiver-ball containment
  `B_i ∈ Metric.closedBall C_i R_i` for arbitrary `p`-receiver SIMO topologies, specialization
  from `p = 2` SIMO to SITO, and the centered-barycenter limit `B_i → C_i` as `γ → 0`.
- **Analytical `γ(d, t)` instantiation and Laplace-domain separation bridge**
  (`analyticalSitoBarycenter₁`, `analyticalSitoBarycenter₂`, `analyticalSimoBarycenter`,
  `analyticalSimoBarycenter_mem_closedBall`, `tendsto_analyticalSimoBarycenter_atTop_time`,
  `dist_center_barycenter_gt_radius`, `sitoLaplaceDet_pos_of_barycenter`): connects
  `analyticalGamma` and `tendsto_analyticalGamma_atTop_time` from `BarycenterAnalysis` with
  `sitoLaplaceDet_pos` from `MultiReceiverChannel`.
- **Section IV physical scenario instantiations**: concrete verification on the equal-radius SITO
  (Fig. 4), touching-receiver SITO (`d = 2 μm`, Fig. 7), and 5-receiver SIMO (Fig. 9) topologies.

## Main declarations

- `closestSurfacePoint`, `closestSurfacePoint_mem_sphere`, `dist_closestSurfacePoint_le`:
  spherical surface-point projection and nearest-point optimality on `Metric.closedBall C R`.
- `attractionBarycenter`, `repulsionBarycenter`, `attractionBarycenter_mem_closedBall`,
  `repulsionBarycenter_mem_closedBall`: single-source attraction and repulsion barycenters.
- `simoSelfWeight`, `simoMutualWeight`, `simoWeights_sum_eq_one`: normalized gravitational
  weights (Eqs. 26–27, 34–35).
- `simoBarycenter`, `sitoBarycenter₁`, `sitoBarycenter₂`, `simoBarycenter_mem_closedBall`,
  `simoBarycenter_two_eq_sitoBarycenter₁`, `simoBarycenter_eq_center_of_gamma_zero`: composite
  barycenter formulas (Eqs. 13, 28–30), ball containment, SITO reduction, and far-field limit.
- `analyticalSitoBarycenter₁`, `analyticalSitoBarycenter₂`, `analyticalSimoBarycenter`,
  `analyticalSimoBarycenter_mem_closedBall`, `tendsto_analyticalSimoBarycenter_atTop_time`,
  `sitoLaplaceDet_pos_of_barycenter`: analytical `γ` instantiation and multi-receiver Laplace
  determinant bridge.
- `equalRadiusSitoBenchmark_barycenter_mem_closedBall`,
  `touchingSitoBenchmark_barycenter_mem_closedBall`,
  `fiveReceiverSimoBenchmark_barycenter_mem_closedBall`: Section IV benchmark instantiations.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2304_13640

/-- Abbreviation for 3D Euclidean physical space `ℝ³`. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-! ### Closest point on a spherical receiver surface (Eqs. 14, 25, 31, 32) -/

/-- Closest point `S_{(R, P)}` on the spherical surface of receiver `R` (centered at `C` with
radius `R`) to a point `P` (transmitter `T` or neighboring receiver center `C_j`). -/
def closestSurfacePoint (C : Space3) (R : ℝ) (P : Space3) : Space3 :=
  C + (R / dist P C) • (P - C)

/-- Unfolding lemma for `closestSurfacePoint`. -/
theorem closestSurfacePoint_def (C : Space3) (R : ℝ) (P : Space3) :
    closestSurfacePoint C R P = C + (R / dist P C) • (P - C) := rfl

/-- When `0 ≤ R` and `P ≠ C`, `closestSurfacePoint C R P` lies on `Metric.sphere C R`. -/
theorem closestSurfacePoint_mem_sphere {C P : Space3} {R : ℝ} (hR : 0 ≤ R) (hPC : P ≠ C) :
    closestSurfacePoint C R P ∈ Metric.sphere C R := by
  rw [Metric.mem_sphere, closestSurfacePoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_div, abs_of_nonneg hR, abs_of_nonneg dist_nonneg, ← dist_eq_norm]
  have hd : dist P C ≠ 0 := dist_ne_zero.mpr hPC
  exact div_mul_cancel₀ R hd

/-- Exact distance `dist (closestSurfacePoint C R P) C = R` for `0 ≤ R` and `P ≠ C`. -/
theorem dist_closestSurfacePoint_center {C P : Space3} {R : ℝ} (hR : 0 ≤ R) (hPC : P ≠ C) :
    dist (closestSurfacePoint C R P) C = R :=
  Metric.mem_sphere.mp (closestSurfacePoint_mem_sphere hR hPC)

/-- When `0 ≤ R` and `P ≠ C`, `closestSurfacePoint C R P` belongs to `Metric.closedBall C R`. -/
theorem closestSurfacePoint_mem_closedBall {C P : Space3} {R : ℝ} (hR : 0 ≤ R) (hPC : P ≠ C) :
    closestSurfacePoint C R P ∈ Metric.closedBall C R :=
  Metric.sphere_subset_closedBall (closestSurfacePoint_mem_sphere hR hPC)

/-- Distance from `P` to `closestSurfacePoint C R P` equals `dist P C - R` when
`0 ≤ R ≤ dist P C`. -/
theorem dist_closestSurfacePoint {C P : Space3} {R : ℝ} (hR : 0 ≤ R) (hdR : R ≤ dist P C) :
    dist P (closestSurfacePoint C R P) = dist P C - R := by
  by_cases hPC : P = C
  · subst hPC
    simp only [dist_self] at hdR ⊢
    have hR0 : R = 0 := le_antisymm hdR hR
    simp [closestSurfacePoint_def, hR0]
  · have hd_pos : 0 < dist P C := dist_pos.mpr hPC
    rw [closestSurfacePoint_def, dist_eq_norm]
    have hvec : P - (C + (R / dist P C) • (P - C)) = (1 - R / dist P C) • (P - C) := by
      module
    rw [hvec, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    have hcoeff : 0 ≤ 1 - R / dist P C := sub_nonneg.mpr ((div_le_one hd_pos).mpr hdR)
    rw [abs_of_nonneg hcoeff]
    field_simp [hd_pos.ne']

/-- Nearest-point optimality: for any `x ∈ Metric.closedBall C R` and `0 ≤ R ≤ dist P C`,
`dist P (closestSurfacePoint C R P) ≤ dist P x`. -/
theorem dist_closestSurfacePoint_le {C P x : Space3} {R : ℝ}
    (hR : 0 ≤ R) (hdR : R ≤ dist P C) (hx : x ∈ Metric.closedBall C R) :
    dist P (closestSurfacePoint C R P) ≤ dist P x := by
  rw [dist_closestSurfacePoint hR hdR]
  have htri : dist P C ≤ dist P x + dist x C := dist_triangle P x C
  have hxR : dist x C ≤ R := Metric.mem_closedBall.mp hx
  linarith

/-! ### Single-source attraction and negative-source repulsion barycenters (Eqs. 14, 25, 31, 32) -/

/-- Barycenter contribution `B_{(R_i, T)} = γ S_{(R_i, T)} + (1 - γ) C_i` of the transmitter `T`
on receiver `R_i` (Eqs. 14 and 31 of `arXiv:2304.13640v1`). -/
def attractionBarycenter (C T : Space3) (R γ : ℝ) : Space3 :=
  γ • closestSurfacePoint C R T + (1 - γ) • C

/-- Unfolding lemma for `attractionBarycenter`. -/
theorem attractionBarycenter_def (C T : Space3) (R γ : ℝ) :
    attractionBarycenter C T R γ = γ • closestSurfacePoint C R T + (1 - γ) • C := rfl

/-- Center-offset form `B_{(R_i, T)} = C_i + (γ R / dist T C_i) (T - C_i)`. -/
theorem attractionBarycenter_eq_center_add (C T : Space3) (R γ : ℝ) :
    attractionBarycenter C T R γ = C + (γ * R / dist T C) • (T - C) := by
  rw [attractionBarycenter_def, closestSurfacePoint_def, smul_add, smul_smul]
  have hlin : γ • C + (1 - γ) • C = C := by
    rw [← add_smul]
    simp
  calc
    γ • C + (γ * (R / dist T C)) • (T - C) + (1 - γ) • C
        = (γ • C + (1 - γ) • C) + (γ * R / dist T C) • (T - C) := by
          rw [mul_div_assoc]; abel
    _ = C + (γ * R / dist T C) • (T - C) := by rw [hlin]

/-- At `γ = 0`, `attractionBarycenter` coincides with the receiver center `C`. -/
@[simp]
theorem attractionBarycenter_zero (C T : Space3) (R : ℝ) :
    attractionBarycenter C T R 0 = C := by
  simp [attractionBarycenter_def]

/-- At `γ = 1`, `attractionBarycenter` coincides with the surface point `S_{(R, T)}`. -/
@[simp]
theorem attractionBarycenter_one (C T : Space3) (R : ℝ) :
    attractionBarycenter C T R 1 = closestSurfacePoint C R T := by
  simp [attractionBarycenter_def]

/-- Exact distance from `attractionBarycenter C T R γ` to `C` equals `|γ| * R`
for `0 ≤ R` and `T ≠ C`. -/
theorem dist_attractionBarycenter_center {C T : Space3} {R γ : ℝ} (hR : 0 ≤ R) (hTC : T ≠ C) :
    dist (attractionBarycenter C T R γ) C = |γ| * R := by
  rw [attractionBarycenter_eq_center_add, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hR, abs_of_nonneg dist_nonneg,
    ← dist_eq_norm]
  have hd : dist T C ≠ 0 := dist_ne_zero.mpr hTC
  exact div_mul_cancel₀ (|γ| * R) hd

/-- Containment in the receiver ball: `attractionBarycenter C T R γ ∈ Metric.closedBall C R`
whenever `|γ| ≤ 1`, `0 ≤ R`, and `T ≠ C`. -/
theorem attractionBarycenter_mem_closedBall {C T : Space3} {R γ : ℝ}
    (hR : 0 ≤ R) (hTC : T ≠ C) (hγ : |γ| ≤ 1) :
    attractionBarycenter C T R γ ∈ Metric.closedBall C R := by
  rw [Metric.mem_closedBall, dist_attractionBarycenter_center hR hTC]
  nlinarith

/-- Barycenter contribution `B_{(R_i, R_j)} = -γ S_{(R_i, R_j)} + (1 + γ) C_i` of the negative
point source `R_j` on receiver `R_i` (Eqs. 25 and 32 of `arXiv:2304.13640v1`). -/
def repulsionBarycenter (Cᵢ Cⱼ : Space3) (Rᵢ γ : ℝ) : Space3 :=
  (-γ) • closestSurfacePoint Cᵢ Rᵢ Cⱼ + (1 + γ) • Cᵢ

/-- Unfolding lemma for `repulsionBarycenter`. -/
theorem repulsionBarycenter_def (Cᵢ Cⱼ : Space3) (Rᵢ γ : ℝ) :
    repulsionBarycenter Cᵢ Cⱼ Rᵢ γ = (-γ) • closestSurfacePoint Cᵢ Rᵢ Cⱼ + (1 + γ) • Cᵢ := rfl

/-- Center-offset form `B_{(R_i, R_j)} = C_i - (γ R_i / dist C_j C_i) (C_j - C_i)`. -/
theorem repulsionBarycenter_eq_center_sub (Cᵢ Cⱼ : Space3) (Rᵢ γ : ℝ) :
    repulsionBarycenter Cᵢ Cⱼ Rᵢ γ = Cᵢ - (γ * Rᵢ / dist Cⱼ Cᵢ) • (Cⱼ - Cᵢ) := by
  rw [repulsionBarycenter_def, closestSurfacePoint_def, mul_div_assoc]
  module

/-- At `γ = 0`, `repulsionBarycenter` coincides with the receiver center `Cᵢ`. -/
@[simp]
theorem repulsionBarycenter_zero (Cᵢ Cⱼ : Space3) (Rᵢ : ℝ) :
    repulsionBarycenter Cᵢ Cⱼ Rᵢ 0 = Cᵢ := by
  simp [repulsionBarycenter_def]

/-- At `γ = 1`, `repulsionBarycenter` reaches the antipodal surface point farthest from `Cⱼ`. -/
@[simp]
theorem repulsionBarycenter_one (Cᵢ Cⱼ : Space3) (Rᵢ : ℝ) :
    repulsionBarycenter Cᵢ Cⱼ Rᵢ 1 = (2 : ℝ) • Cᵢ - closestSurfacePoint Cᵢ Rᵢ Cⱼ := by
  rw [repulsionBarycenter_def]
  module

/-- Exact distance from `repulsionBarycenter Cᵢ Cⱼ Rᵢ γ` to `Cᵢ` equals `|γ| * Rᵢ`. -/
theorem dist_repulsionBarycenter_center {Cᵢ Cⱼ : Space3} {Rᵢ γ : ℝ} (hR : 0 ≤ Rᵢ) (hCC : Cⱼ ≠ Cᵢ) :
    dist (repulsionBarycenter Cᵢ Cⱼ Rᵢ γ) Cᵢ = |γ| * Rᵢ := by
  rw [repulsionBarycenter_eq_center_sub, sub_eq_add_neg, dist_eq_norm, add_sub_cancel_left,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hR,
    abs_of_nonneg dist_nonneg, ← dist_eq_norm]
  have hd : dist Cⱼ Cᵢ ≠ 0 := dist_ne_zero.mpr hCC
  exact div_mul_cancel₀ (|γ| * Rᵢ) hd

/-- Containment in the receiver ball: `repulsionBarycenter Cᵢ Cⱼ Rᵢ γ ∈ Metric.closedBall Cᵢ Rᵢ`
whenever `|γ| ≤ 1`, `0 ≤ Rᵢ`, and `Cⱼ ≠ Cᵢ`. -/
theorem repulsionBarycenter_mem_closedBall {Cᵢ Cⱼ : Space3} {Rᵢ γ : ℝ}
    (hR : 0 ≤ Rᵢ) (hCC : Cⱼ ≠ Cᵢ) (hγ : |γ| ≤ 1) :
    repulsionBarycenter Cᵢ Cⱼ Rᵢ γ ∈ Metric.closedBall Cᵢ Rᵢ := by
  rw [Metric.mem_closedBall, dist_repulsionBarycenter_center hR hCC]
  nlinarith

/-! ### Gravitational interaction weights and composite SITO/SIMO barycenters (Eqs. 13, 26–35) -/

/-- Newton-inspired dimensionless gravitational coupling factor `R_i R_j / d_{(C_i, C_j)}²`
between receivers `R_i` and `R_j` (Section III-A & III-B of `arXiv:2304.13640v1`). -/
def gravitationalCoupling (Rᵢ Rⱼ dᵢⱼ : ℝ) : ℝ :=
  (Rᵢ * Rⱼ) / dᵢⱼ ^ 2

/-- Unfolding lemma for `gravitationalCoupling`. -/
theorem gravitationalCoupling_def (Rᵢ Rⱼ dᵢⱼ : ℝ) :
    gravitationalCoupling Rᵢ Rⱼ dᵢⱼ = (Rᵢ * Rⱼ) / dᵢⱼ ^ 2 := rfl

/-- Transmitter contribution weight `ζ_{(i, i)}` for receiver `i` in a `p`-receiver SIMO system
(Eq. 26 for `p = 2` and Eq. 34 for general `p`). -/
def simoSelfWeight {p : ℕ} (R : Fin p → ℝ) (C : Fin p → Space3) (i : Fin p) : ℝ :=
  1 / (1 + ∑ k ∈ Finset.univ.erase i, gravitationalCoupling (R i) (R k) (dist (C i) (C k)))

/-- Neighboring receiver `j`'s contribution weight `ζ_{(i, j)}` on receiver `i` in a `p`-receiver
SIMO system (Eq. 27 for `p = 2` and Eq. 35 for general `p`). -/
def simoMutualWeight {p : ℕ} (R : Fin p → ℝ) (C : Fin p → Space3) (i j : Fin p) : ℝ :=
  gravitationalCoupling (R i) (R j) (dist (C i) (C j)) /
    (1 + ∑ k ∈ Finset.univ.erase i, gravitationalCoupling (R i) (R k) (dist (C i) (C k)))

/-- Non-negativity of `gravitationalCoupling` for non-negative radii. -/
theorem gravitationalCoupling_nonneg {Rᵢ Rⱼ dᵢⱼ : ℝ} (hRᵢ : 0 ≤ Rᵢ) (hRⱼ : 0 ≤ Rⱼ) :
    0 ≤ gravitationalCoupling Rᵢ Rⱼ dᵢⱼ := by
  rw [gravitationalCoupling_def]
  positivity

/-- Positivity of the normalization denominator `1 + ∑_{k ≠ i} R_i R_k / d_{(C_i, C_k)}²`. -/
theorem simoWeightDenom_pos {p : ℕ} {R : Fin p → ℝ} (hR : ∀ k, 0 ≤ R k) (C : Fin p → Space3)
    (i : Fin p) :
    0 < 1 + ∑ k ∈ Finset.univ.erase i, gravitationalCoupling (R i) (R k) (dist (C i) (C k)) := by
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i,
      gravitationalCoupling (R i) (R k) (dist (C i) (C k)) :=
    Finset.sum_nonneg fun k _ ↦ gravitationalCoupling_nonneg (hR i) (hR k)
  linarith

/-- Strict positivity of `simoSelfWeight`. -/
theorem simoSelfWeight_pos {p : ℕ} {R : Fin p → ℝ} (hR : ∀ k, 0 ≤ R k) (C : Fin p → Space3)
    (i : Fin p) : 0 < simoSelfWeight R C i :=
  div_pos one_pos (simoWeightDenom_pos hR C i)

/-- Non-negativity of `simoMutualWeight`. -/
theorem simoMutualWeight_nonneg {p : ℕ} {R : Fin p → ℝ} (hR : ∀ k, 0 ≤ R k) (C : Fin p → Space3)
    (i j : Fin p) : 0 ≤ simoMutualWeight R C i j :=
  div_nonneg (gravitationalCoupling_nonneg (hR i) (hR j)) (simoWeightDenom_pos hR C i).le

/-- Partition of unity for the SIMO barycenter weights:
`ζ_{(i, i)} + ∑_{j ≠ i} ζ_{(i, j)} = 1`. -/
theorem simoWeights_sum_eq_one {p : ℕ} {R : Fin p → ℝ} (hR : ∀ k, 0 ≤ R k) (C : Fin p → Space3)
    (i : Fin p) :
    simoSelfWeight R C i + ∑ j ∈ Finset.univ.erase i, simoMutualWeight R C i j = 1 := by
  unfold simoSelfWeight simoMutualWeight
  rw [← Finset.sum_div, ← add_div]
  exact div_self (simoWeightDenom_pos hR C i).ne'

/-- Composite SIMO barycenter `B_i` of receiver `R_i` in a `p`-receiver diffusive MC channel
(Eq. 30, `\label{eq:RRi+RT}` of `arXiv:2304.13640v1`). -/
def simoBarycenter {p : ℕ} (R : Fin p → ℝ) (C : Fin p → Space3) (T : Space3)
    (γT : Fin p → ℝ) (γR : Fin p → Fin p → ℝ) (i : Fin p) : Space3 :=
  simoSelfWeight R C i • attractionBarycenter (C i) T (R i) (γT i) +
    ∑ j ∈ Finset.univ.erase i,
      simoMutualWeight R C i j • repulsionBarycenter (C i) (C j) (R i) (γR i j)

/-- Receiver-ball containment (Section III-A, line 386): for any `p`-receiver SIMO system with
distinct centers, `T ≠ C_i`, `|γT i| ≤ 1`, and `|γR i j| ≤ 1`, the composite barycenter `B_i`
lies inside the closed receiver ball `Metric.closedBall (C i) (R i)`. -/
theorem simoBarycenter_mem_closedBall {p : ℕ} {R : Fin p → ℝ} (hR : ∀ k, 0 ≤ R k)
    {C : Fin p → Space3} {T : Space3} {γT : Fin p → ℝ} {γR : Fin p → Fin p → ℝ} {i : Fin p}
    (hTC : T ≠ C i) (hCC : ∀ j, j ≠ i → C j ≠ C i)
    (hγT : |γT i| ≤ 1) (hγR : ∀ j, j ≠ i → |γR i j| ≤ 1) :
    simoBarycenter R C T γT γR i ∈ Metric.closedBall (C i) (R i) := by
  let S : Finset (Option (Fin p)) := insert none ((Finset.univ.erase i).image some)
  let w : Option (Fin p) → ℝ := fun o ↦ match o with
    | none => simoSelfWeight R C i
    | some j => simoMutualWeight R C i j
  let z : Option (Fin p) → Space3 := fun o ↦ match o with
    | none => attractionBarycenter (C i) T (R i) (γT i)
    | some j => repulsionBarycenter (C i) (C j) (R i) (γR i j)
  have hnone_not_mem : (none : Option (Fin p)) ∉ (Finset.univ.erase i).image some := by simp
  have hsum_w : ∑ o ∈ S, w o = 1 := by
    rw [Finset.sum_insert hnone_not_mem,
      Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
    exact simoWeights_sum_eq_one hR C i
  have hsum_z : ∑ o ∈ S, w o • z o = simoBarycenter R C T γT γR i := by
    rw [Finset.sum_insert hnone_not_mem,
      Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
    rfl
  rw [← hsum_z]
  refine (convex_closedBall (C i) (R i)).sum_mem ?_ hsum_w ?_
  · intro o ho
    rcases o with _ | j
    · exact (simoSelfWeight_pos hR C i).le
    · exact simoMutualWeight_nonneg hR C i j
  · intro o ho
    rcases o with _ | j
    · exact attractionBarycenter_mem_closedBall (hR i) hTC hγT
    · have hj : j ≠ i := by
        simp only [S, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, Option.some.injEq, exists_eq_right, false_or] at ho
        exact ho
      exact repulsionBarycenter_mem_closedBall (hR i) (hCC j hj) (hγR j hj)

/-- SITO barycenter `B₁` of receiver `R₁` (Eq. 28, `\label{eq:RR1+RT_SITO}`). -/
def sitoBarycenter₁ (R₁ R₂ : ℝ) (C₁ C₂ T : Space3) (γ₁T γ₁₂ : ℝ) : Space3 :=
  ((1 : ℝ) / (1 + R₁ * R₂ / dist C₁ C₂ ^ 2)) •
      (attractionBarycenter C₁ T R₁ γ₁T +
        (R₁ * R₂ / dist C₁ C₂ ^ 2) • repulsionBarycenter C₁ C₂ R₁ γ₁₂)

/-- SITO barycenter `B₂` of receiver `R₂` (Eq. 29, `\label{eq:RR2+RT_SITO}`). -/
def sitoBarycenter₂ (R₁ R₂ : ℝ) (C₁ C₂ T : Space3) (γ₂T γ₂₁ : ℝ) : Space3 :=
  ((1 : ℝ) / (R₂ * R₁ / dist C₂ C₁ ^ 2 + 1)) •
      ((R₂ * R₁ / dist C₂ C₁ ^ 2) • repulsionBarycenter C₂ C₁ R₂ γ₂₁ +
        attractionBarycenter C₂ T R₂ γ₂T)

/-- Exact equivalence between `p = 2` SIMO barycenter `B_0` (Eq. 30) and SITO `B₁` (Eq. 28). -/
theorem simoBarycenter_two_eq_sitoBarycenter₁ (R₁ R₂ : ℝ) (C₁ C₂ T : Space3) (γ₁T γ₁₂ : ℝ) :
    simoBarycenter ![R₁, R₂] ![C₁, C₂] T ![γ₁T, 0] ![![0, γ₁₂], ![0, 0]] 0 =
      sitoBarycenter₁ R₁ R₂ C₁ C₂ T γ₁T γ₁₂ := by
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  unfold simoBarycenter sitoBarycenter₁ simoSelfWeight simoMutualWeight gravitationalCoupling
  rw [herase, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  module

/-- Exact equivalence between `p = 2` SIMO barycenter `B_1` (Eq. 30) and SITO `B₂` (Eq. 29). -/
theorem simoBarycenter_two_eq_sitoBarycenter₂ (R₁ R₂ : ℝ) (C₁ C₂ T : Space3) (γ₂T γ₂₁ : ℝ) :
    simoBarycenter ![R₁, R₂] ![C₁, C₂] T ![0, γ₂T] ![![0, 0], ![γ₂₁, 0]] 1 =
      sitoBarycenter₂ R₁ R₂ C₁ C₂ T γ₂T γ₂₁ := by
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  unfold simoBarycenter sitoBarycenter₂ simoSelfWeight simoMutualWeight gravitationalCoupling
  rw [herase, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [add_comm (1 : ℝ)]
  module

/-- Far-field / large-time centered-barycenter simplification (Section III-A, line 563 & Section V,
line 723): when all `γ` coefficients vanish, `B_i = C_i`. -/
theorem simoBarycenter_eq_center_of_gamma_zero {p : ℕ} {R : Fin p → ℝ} (hR : ∀ k, 0 ≤ R k)
    (C : Fin p → Space3) (T : Space3) (i : Fin p) :
    simoBarycenter R C T (fun _ ↦ 0) (fun _ _ ↦ 0) i = C i := by
  unfold simoBarycenter
  simp only [attractionBarycenter_zero, repulsionBarycenter_zero]
  rw [← Finset.sum_smul, ← add_smul, simoWeights_sum_eq_one hR C i, one_smul]

/-! ### Analytical `γ(d, t)` instantiation and Laplace separation bridge -/

/-- Analytical SITO barycenter `B₁(t)` obtained by substituting `γ(d, t)` (Eq. 24) into Eq. (28). -/
def analyticalSitoBarycenter₁ (R₁ R₂ D t : ℝ) (C₁ C₂ T : Space3) : Space3 :=
  sitoBarycenter₁ R₁ R₂ C₁ C₂ T
    (analyticalGamma (dist T C₁) R₁ D t) (analyticalGamma (dist C₂ C₁) R₁ D t)

/-- Analytical SITO barycenter `B₂(t)` obtained by substituting `γ(d, t)` (Eq. 24) into Eq. (29). -/
def analyticalSitoBarycenter₂ (R₁ R₂ D t : ℝ) (C₁ C₂ T : Space3) : Space3 :=
  sitoBarycenter₂ R₁ R₂ C₁ C₂ T
    (analyticalGamma (dist T C₂) R₂ D t) (analyticalGamma (dist C₁ C₂) R₂ D t)

/-- Analytical `p`-receiver SIMO barycenter `B_i(t)` obtained by substituting `γ(d, t)` (Eq. 24)
into Eq. (30). -/
def analyticalSimoBarycenter {p : ℕ} (R : Fin p → ℝ) (C : Fin p → Space3) (T : Space3)
    (D t : ℝ) (i : Fin p) : Space3 :=
  simoBarycenter R C T
    (fun k ↦ analyticalGamma (dist T (C k)) (R k) D t)
    (fun k j ↦ analyticalGamma (dist (C j) (C k)) (R k) D t) i

/-- Receiver-ball containment `B_i(t) ∈ Metric.closedBall (C i) (R i)` for the analytical SIMO
barycenter under the separated/diffusive regime of `abs_analyticalGamma_lt_one`. -/
theorem analyticalSimoBarycenter_mem_closedBall {p : ℕ} {R : Fin p → ℝ}
    (hR_nonneg : ∀ k, 0 ≤ R k) {C : Fin p → Space3} {T : Space3} {D t : ℝ} {i : Fin p}
    (hRi : 0 < R i) (hD : 0 < D) (ht : 0 < t)
    (hsepT : 2 * R i ≤ dist T (C i))
    (hsmallT : dist T (C i) + R i ≤ 2 * Real.sqrt (D * t))
    (hdomT : 400 * R i * (dist T (C i) + R i) < dist T (C i) * Real.sqrt (D * t))
    (hsepR : ∀ j, j ≠ i → 2 * R i ≤ dist (C j) (C i))
    (hsmallR : ∀ j, j ≠ i → dist (C j) (C i) + R i ≤ 2 * Real.sqrt (D * t))
    (hdomR : ∀ j, j ≠ i →
      400 * R i * (dist (C j) (C i) + R i) < dist (C j) (C i) * Real.sqrt (D * t)) :
    analyticalSimoBarycenter R C T D t i ∈ Metric.closedBall (C i) (R i) := by
  have hTC : T ≠ C i := dist_ne_zero.mp (by linarith)
  have hCC : ∀ j, j ≠ i → C j ≠ C i := fun j hj ↦ dist_ne_zero.mp (by have := hsepR j hj; linarith)
  have hγT : |analyticalGamma (dist T (C i)) (R i) D t| ≤ 1 :=
    (abs_analyticalGamma_lt_one hRi hsepT hD ht hsmallT hdomT).2.le
  have hγR : ∀ j, j ≠ i → |analyticalGamma (dist (C j) (C i)) (R i) D t| ≤ 1 := fun j hj ↦
    (abs_analyticalGamma_lt_one hRi (hsepR j hj) hD ht (hsmallR j hj) (hdomR j hj)).2.le
  exact simoBarycenter_mem_closedBall hR_nonneg hTC hCC hγT hγR

/-- Receiver-ball containment `B₁(t) ∈ Metric.closedBall C₁ R₁` for the analytical SITO
barycenter `analyticalSitoBarycenter₁`. -/
theorem analyticalSitoBarycenter₁_mem_closedBall {R₁ R₂ D t : ℝ} {C₁ C₂ T : Space3}
    (hR₁ : 0 < R₁) (hR₂ : 0 ≤ R₂) (hD : 0 < D) (ht : 0 < t)
    (hsepT : 2 * R₁ ≤ dist T C₁)
    (hsmallT : dist T C₁ + R₁ ≤ 2 * Real.sqrt (D * t))
    (hdomT : 400 * R₁ * (dist T C₁ + R₁) < dist T C₁ * Real.sqrt (D * t))
    (hsepR : 2 * R₁ ≤ dist C₂ C₁)
    (hsmallR : dist C₂ C₁ + R₁ ≤ 2 * Real.sqrt (D * t))
    (hdomR : 400 * R₁ * (dist C₂ C₁ + R₁) < dist C₂ C₁ * Real.sqrt (D * t)) :
    analyticalSitoBarycenter₁ R₁ R₂ D t C₁ C₂ T ∈ Metric.closedBall C₁ R₁ := by
  have hR_nn : ∀ k : Fin 2, 0 ≤ (![R₁, R₂] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> [exact hR₁.le; exact hR₂]
  have hmem := analyticalSimoBarycenter_mem_closedBall (p := 2) hR_nn (C := ![C₁, C₂]) (T := T)
    (i := 0) hR₁ hD ht hsepT hsmallT hdomT
    (fun j hj ↦ by fin_cases j <;> simp_all)
    (fun j hj ↦ by fin_cases j <;> simp_all)
    (fun j hj ↦ by fin_cases j <;> simp_all)
  have hrew : analyticalSimoBarycenter ![R₁, R₂] ![C₁, C₂] T D t 0 =
      analyticalSitoBarycenter₁ R₁ R₂ D t C₁ C₂ T := by
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    unfold analyticalSimoBarycenter analyticalSitoBarycenter₁ simoBarycenter sitoBarycenter₁
      simoSelfWeight simoMutualWeight gravitationalCoupling
    rw [herase, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    module
  rwa [hrew] at hmem

/-- Large-time convergence of the analytical SIMO barycenter `B_i(t)` to the stationary SIMO
barycenter as `t → ∞` (combining Eq. 30 with `tendsto_analyticalGamma_atTop_time`). -/
theorem tendsto_analyticalSimoBarycenter_atTop_time {p : ℕ} (R : Fin p → ℝ) (C : Fin p → Space3)
    (T : Space3) (D : ℝ) (i : Fin p) (hRi : 0 < R i) (hD : 0 < D)
    (hsepT : 2 * R i ≤ dist T (C i))
    (hsepR : ∀ j, j ≠ i → 2 * R i ≤ dist (C j) (C i)) :
    Tendsto (fun t : ℝ ↦ analyticalSimoBarycenter R C T D t i) atTop
      (𝓝 (simoBarycenter R C T
        (fun k ↦ stationaryGamma (dist T (C k)) (R k))
        (fun k j ↦ stationaryGamma (dist (C j) (C k)) (R k)) i)) := by
  unfold analyticalSimoBarycenter simoBarycenter attractionBarycenter repulsionBarycenter
  have hlimT : Tendsto (fun t : ℝ ↦ analyticalGamma (dist T (C i)) (R i) D t) atTop
      (𝓝 (stationaryGamma (dist T (C i)) (R i))) :=
    tendsto_analyticalGamma_atTop_time hRi hsepT hD
  have hlimR : ∀ j, j ≠ i →
      Tendsto (fun t : ℝ ↦ analyticalGamma (dist (C j) (C i)) (R i) D t) atTop
        (𝓝 (stationaryGamma (dist (C j) (C i)) (R i))) := fun j hj ↦
    tendsto_analyticalGamma_atTop_time hRi (hsepR j hj) hD
  have hsum_lim : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
      simoMutualWeight R C i j • repulsionBarycenter (C i) (C j) (R i)
        (analyticalGamma (dist (C j) (C i)) (R i) D t)) atTop
      (𝓝 (∑ j ∈ Finset.univ.erase i,
        simoMutualWeight R C i j • repulsionBarycenter (C i) (C j) (R i)
          (stationaryGamma (dist (C j) (C i)) (R i)))) := by
    generalize hS : Finset.univ.erase i = S
    have hsubset : S ⊆ Finset.univ.erase i := hS ▸ Finset.Subset.rfl
    clear hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_ne : a ≠ i := (Finset.mem_erase.mp (hsubset (Finset.mem_insert_self a s))).1
      simp only [Finset.sum_insert ha]
      exact (tendsto_const_nhds.smul
        (((hlimR a ha_ne).neg.smul tendsto_const_nhds).add
          ((tendsto_const_nhds.add (hlimR a ha_ne)).smul tendsto_const_nhds))).add
        (ih (Finset.Subset.trans (Finset.subset_insert a s) hsubset))
  refine Tendsto.add ?_ hsum_lim
  exact tendsto_const_nhds.smul
    ((hlimT.smul tendsto_const_nhds).add ((tendsto_const_nhds.sub hlimT).smul tendsto_const_nhds))

/-- Strict receiver separation: if `B_j ∈ Metric.closedBall (C j) (R j)` and the receiver balls
are strictly disjoint (`R i + R j < dist (C i) (C j)`), then `R i < dist (C i) B_j`, ensuring
that `B_j` lies strictly outside receiver `R_i` as required by the multi-receiver Laplace
equations (`MultiReceiverChannel`). -/
theorem dist_center_barycenter_gt_radius {Cᵢ Cⱼ Bⱼ : Space3} {Rᵢ Rⱼ : ℝ}
    (hsep : Rᵢ + Rⱼ < dist Cᵢ Cⱼ) (hB : Bⱼ ∈ Metric.closedBall Cⱼ Rⱼ) :
    Rᵢ < dist Cᵢ Bⱼ := by
  have htri : dist Cᵢ Cⱼ ≤ dist Cᵢ Bⱼ + dist Bⱼ Cⱼ := dist_triangle Cᵢ Bⱼ Cⱼ
  have hBR : dist Bⱼ Cⱼ ≤ Rⱼ := Metric.mem_closedBall.mp hB
  linarith

/-- End-to-end SITO geometry-to-Laplace bridge: for disjoint spherical receivers with `|γ| ≤ 1`,
the resulting barycenters `B₁, B₂` lie outside the opposite receiver spheres and guarantee
strict positivity of the `2 × 2` Laplace determinant `sitoLaplaceDet` (Eqs. 8–9). -/
theorem sitoLaplaceDet_pos_of_barycenter {R₁ R₂ D s : ℝ} {C₁ C₂ T : Space3}
    {γ₁T γ₁₂ γ₂T γ₂₁ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hD : 0 < D) (hs : 0 < s)
    (hTC₁ : T ≠ C₁) (hTC₂ : T ≠ C₂)
    (hCC : R₁ + R₂ < dist C₁ C₂)
    (hγ₁T : |γ₁T| ≤ 1) (hγ₁₂ : |γ₁₂| ≤ 1) (hγ₂T : |γ₂T| ≤ 1) (hγ₂₁ : |γ₂₁| ≤ 1) :
    let B₁ := sitoBarycenter₁ R₁ R₂ C₁ C₂ T γ₁T γ₁₂
    let B₂ := sitoBarycenter₂ R₁ R₂ C₁ C₂ T γ₂T γ₂₁
    R₁ < dist C₁ B₂ ∧ R₂ < dist C₂ B₁ ∧
      0 < sitoLaplaceDet (dist C₁ B₂) (dist C₂ B₁) R₁ R₂ D s := by
  intro B₁ B₂
  have hR_nn : ∀ k : Fin 2, 0 ≤ (![R₁, R₂] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> [exact hR₁.le; exact hR₂.le]
  have hC12 : C₂ ≠ C₁ := dist_ne_zero.mp (by rw [dist_comm]; linarith)
  have hC21 : C₁ ≠ C₂ := hC12.symm
  have hB₁_mem : B₁ ∈ Metric.closedBall C₁ R₁ := by
    have hm := simoBarycenter_mem_closedBall (p := 2) hR_nn (C := ![C₁, C₂]) (T := T)
      (γT := ![γ₁T, 0]) (γR := ![![0, γ₁₂], ![0, 0]]) (i := 0) hTC₁
      (fun j hj ↦ by fin_cases j <;> simp_all) (by simpa using hγ₁T)
      (fun j hj ↦ by fin_cases j <;> simp_all)
    simpa [B₁, simoBarycenter_two_eq_sitoBarycenter₁] using hm
  have hB₂_mem : B₂ ∈ Metric.closedBall C₂ R₂ := by
    have hm := simoBarycenter_mem_closedBall (p := 2) hR_nn (C := ![C₁, C₂]) (T := T)
      (γT := ![0, γ₂T]) (γR := ![![0, 0], ![γ₂₁, 0]]) (i := 1) hTC₂
      (fun j hj ↦ by fin_cases j <;> simp_all) (by simpa using hγ₂T)
      (fun j hj ↦ by fin_cases j <;> simp_all)
    simpa [B₂, simoBarycenter_two_eq_sitoBarycenter₂] using hm
  have hd₁ : R₁ < dist C₁ B₂ := dist_center_barycenter_gt_radius hCC hB₂_mem
  have hd₂ : R₂ < dist C₂ B₁ :=
    dist_center_barycenter_gt_radius (by rw [add_comm, dist_comm]; exact hCC) hB₁_mem
  exact ⟨hd₁, hd₂, sitoLaplaceDet_pos hR₁ hd₁ hR₂ hd₂ hD hs⟩

/-! ### Non-vacuity instantiations on Section IV simulation topologies (Table I, Figs. 4, 7, 9) -/

/-- Helper constructor for points in `Space3 = EuclideanSpace ℝ (Fin 3)` from `(x, y, z)`. -/
def vec3 (x y z : ℝ) : Space3 := !₂[x, y, z]

/-- Section IV equal-radius SITO benchmark (Fig. 4, `MAIN.tex:621`): `R₁ = R₂ = 1 μm`,
`C₁ = (6, 0, 0)`, `C₂ = (6 + d₁₂ cos Ω, d₁₂ sin Ω, 0)` with `d₁₂ > 0` (`d₁₂ ∈ {2,4,6,8,10,12}`),
transmitter at origin: verifies `B₁ ∈ Metric.closedBall C₁ 1` for all `|γ| ≤ 1` and `Ω : ℝ`. -/
theorem equalRadiusSitoBenchmark_barycenter_mem_closedBall {d₁₂ Ω γ₁T γ₁₂ : ℝ}
    (hd₁₂ : 0 < d₁₂) (hγ₁T : |γ₁T| ≤ 1) (hγ₁₂ : |γ₁₂| ≤ 1) :
    let T := vec3 0 0 0
    let C₁ := vec3 6 0 0
    let C₂ := vec3 (6 + d₁₂ * Real.cos Ω) (d₁₂ * Real.sin Ω) 0
    sitoBarycenter₁ 1 1 C₁ C₂ T γ₁T γ₁₂ ∈ Metric.closedBall C₁ 1 := by
  intro T C₁ C₂
  have hR : ∀ k : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hTC : T ≠ C₁ := by
    intro h
    have h0 : T.ofLp 0 = C₁.ofLp 0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h
    simp [T, C₁, vec3] at h0
  have hCC : C₂ ≠ C₁ := by
    intro h
    have h0 : C₂.ofLp 0 = C₁.ofLp 0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h
    have h1 : C₂.ofLp 1 = C₁.ofLp 1 := congrArg (fun v : Space3 ↦ v.ofLp 1) h
    have hcos : d₁₂ * Real.cos Ω = 0 := by simpa [C₁, C₂, vec3] using h0
    have hsin : d₁₂ * Real.sin Ω = 0 := by simpa [C₁, C₂, vec3] using h1
    have hsc := Real.sin_sq_add_cos_sq Ω
    have hd_sq : 0 < d₁₂ ^ 2 := sq_pos_of_pos hd₁₂
    nlinarith [sq_nonneg (Real.cos Ω), sq_nonneg (Real.sin Ω)]
  have hmem := simoBarycenter_mem_closedBall (p := 2) hR (C := ![C₁, C₂]) (T := T)
    (γT := ![γ₁T, 0]) (γR := ![![0, γ₁₂], ![0, 0]]) (i := 0) hTC
    (fun j hj ↦ by fin_cases j <;> simp_all) (by simpa using hγ₁T)
    (fun j hj ↦ by fin_cases j <;> simp_all)
  simpa [simoBarycenter_two_eq_sitoBarycenter₁] using hmem

/-- Section IV touching-receiver SITO benchmark (`d_{(C_1, C_2)} = 2 μm`, `R_1 = R_2 = 1 μm`,
`C_1 = (6, 0, 0)`, `C_2 = (6 + 2 cos(70°), 2 sin(70°), 0)`, transmitter at origin, Fig. 7):
verifies `C_2 ≠ C_1`, `T ≠ C_i`, and `B_1 ∈ Metric.closedBall C_1 1` for all `|γ| ≤ 1`. -/
theorem touchingSitoBenchmark_barycenter_mem_closedBall {θ γ₁T γ₁₂ : ℝ}
    (hγ₁T : |γ₁T| ≤ 1) (hγ₁₂ : |γ₁₂| ≤ 1) :
    let T := vec3 0 0 0
    let C₁ := vec3 6 0 0
    let C₂ := vec3 (6 + 2 * Real.cos θ) (2 * Real.sin θ) 0
    sitoBarycenter₁ 1 1 C₁ C₂ T γ₁T γ₁₂ ∈ Metric.closedBall C₁ 1 :=
  equalRadiusSitoBenchmark_barycenter_mem_closedBall two_pos hγ₁T hγ₁₂

/-- Section IV 5-receiver SIMO benchmark (Fig. 9, `MAIN.tex:704`): transmitter at `(0, 0, 0)`,
four fixed receivers at `(-2, 0, 0)`, `(8, -2, 0)`, `(8, 2, 0)`, `(0, 3, 0)`, and revolving
receiver `R₂` at `(6 cos α, 6 sin α, 0)` (all radii `1 μm`): verifies all pairwise center
separations and `B_i ∈ Metric.closedBall C_i 1` for all `i : Fin 5` and `α : ℝ`. -/
theorem fiveReceiverSimoBenchmark_barycenter_mem_closedBall (α : ℝ)
    {γT : Fin 5 → ℝ} {γR : Fin 5 → Fin 5 → ℝ}
    (hγT : ∀ k, |γT k| ≤ 1) (hγR : ∀ k j, j ≠ k → |γR k j| ≤ 1) (i : Fin 5) :
    let T := vec3 0 0 0
    let R : Fin 5 → ℝ := fun _ ↦ 1
    let C : Fin 5 → Space3 := ![vec3 (-2) 0 0, vec3 (6 * Real.cos α) (6 * Real.sin α) 0,
      vec3 8 (-2) 0, vec3 8 2 0, vec3 0 3 0]
    simoBarycenter R C T γT γR i ∈ Metric.closedBall (C i) 1 := by
  intro T R C
  have hsc := Real.sin_sq_add_cos_sq α
  have hTC : ∀ k : Fin 5, T ≠ C k := by
    intro k h
    have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : Space3 ↦ v.ofLp 1) h
    fin_cases k <;> simp [T, C, vec3] at h0 h1; nlinarith
  have hC01 : C 0 ≠ C 1 := by
    intro h
    have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : Space3 ↦ v.ofLp 1) h
    simp [C, vec3] at h0 h1
    nlinarith
  have hC12 : C 1 ≠ C 2 := by
    intro h
    have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : Space3 ↦ v.ofLp 1) h
    simp [C, vec3] at h0 h1
    nlinarith
  have hC13 : C 1 ≠ C 3 := by
    intro h
    have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : Space3 ↦ v.ofLp 1) h
    simp [C, vec3] at h0 h1
    nlinarith
  have hC14 : C 1 ≠ C 4 := by
    intro h
    have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : Space3 ↦ v.ofLp 1) h
    simp [C, vec3] at h0 h1
    nlinarith
  have hC02 : C 0 ≠ C 2 := by
    intro h; have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h; simp [C, vec3] at h0; norm_num at h0
  have hC03 : C 0 ≠ C 3 := by
    intro h; have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h; simp [C, vec3] at h0; norm_num at h0
  have hC04 : C 0 ≠ C 4 := by
    intro h; have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h; simp [C, vec3] at h0
  have hC23 : C 2 ≠ C 3 := by
    intro h; have h1 := congrArg (fun v : Space3 ↦ v.ofLp 1) h; simp [C, vec3] at h1; norm_num at h1
  have hC24 : C 2 ≠ C 4 := by
    intro h; have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h; simp [C, vec3] at h0
  have hC34 : C 3 ≠ C 4 := by
    intro h; have h0 := congrArg (fun v : Space3 ↦ v.ofLp 0) h; simp [C, vec3] at h0
  have hCC : ∀ j, j ≠ i → C j ≠ C i := by
    intro j hj
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hj
      | exact hC01 | exact hC01.symm
      | exact hC02 | exact hC02.symm
      | exact hC03 | exact hC03.symm
      | exact hC04 | exact hC04.symm
      | exact hC12 | exact hC12.symm
      | exact hC13 | exact hC13.symm
      | exact hC14 | exact hC14.symm
      | exact hC23 | exact hC23.symm
      | exact hC24 | exact hC24.symm
      | exact hC34 | exact hC34.symm
  exact simoBarycenter_mem_closedBall (fun _ ↦ zero_le_one) (hTC i) hCC (hγT i) (hγR i)

end Papers.arxiv_2304_13640
