module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.Basic
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Workspace Morse Theory and Gradient Flow of Hooke Energy (`arXiv:2301.09314v1`)

Formalizes Sections 2.2, 2.3, and 2.4 of Khimshiashvili and Siersma (*"Hooke and Coulomb Energy of
Tripod Spiders"*, `arXiv:2301.09314v1`): Lemma 1 (boundary-circle extrema), Proposition 1
(`maxDiscWorkspace`), Proposition 2 (`\label{p:3holes}` on `threeHoleWorkspace`), Remark 1
(negative gradient trajectories, conflict rays, and visibility points), weighted extensions, and a
rational witness.

## Source correspondence

- Lemma 1 (`Spider3Leg_Jan12.tex`, lines 149–159): constrained extrema on `boundaryCircle P R`.
- Proposition 1 (`Spider3Leg_Jan12.tex`, lines 161–184): unique minimum at `Z`, contractible
  sublevel sets, and downward-feasible directions on `maxDiscWorkspace`.
- Proposition 2 & Remark 1 (`Spider3Leg_Jan12.tex`, lines 191–204): 3 boundary saddles at
  `circleOppRayPoint P Z r_P` (outer intersections relative to `Z`), noncritical inward descent at
  `circleRayPoint P Z r_P`, gradient flow, 3 conflict rays, and visibility points.
- Section 2.4 (`Spider3Leg_Jan12.tex`, lines 214–224): weighted extensions for `0 < α + β + γ`.

## Formalization Notes

- In `Spider3Leg_Jan12.tex` lines 208–210 (Remark 2), the Betti/Morse indices contain typos
  (`\mu_1 = 1, \mu_i = 0 (i \ge 1)` and `b_2 = 3, \mu_1 = 1, \mu_1 = 3`); for the 3-hole disc,
  $b_0 = \mu_0 = 1$ (minimum at $Z$) and $b_1 = \mu_1 = 3$ (the 3 outer boundary saddles).
-/

public section

open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2301_09314

/-! ### Section 1: Planar Orthogonal Frame and Circle Parametrization -/

/-- Counterclockwise $90^\circ$ rotation in `Plane`. -/
@[expose] noncomputable def planePerp (v : Plane) : Plane := WithLp.toLp 2 ![-v 1, v 0]

/-- Exact defining formula for `planePerp`. -/
theorem planePerp_def (v : Plane) : planePerp v = WithLp.toLp 2 ![-v 1, v 0] := rfl

private lemma plane_inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma plane_norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner_eq]; ring

private lemma plane_ext_iff {u v : Plane} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

@[simp] theorem planePerp_zero_coord (v : Plane) : (planePerp v) 0 = -v 1 := rfl
@[simp] theorem planePerp_one_coord (v : Plane) : (planePerp v) 1 = v 0 := rfl

/-- `planePerp v` is orthogonal to `v`. -/
@[simp] theorem inner_planePerp_self (v : Plane) : ⟪v, planePerp v⟫ = 0 := by
  rw [plane_inner_eq, planePerp_zero_coord, planePerp_one_coord]; ring

/-- `planePerp v` is orthogonal to `v` on the left. -/
@[simp] theorem inner_planePerp_right (v : Plane) : ⟪planePerp v, v⟫ = 0 := by
  rw [plane_inner_eq, planePerp_zero_coord, planePerp_one_coord]; ring

/-- `planePerp v` has the same norm as `v`. -/
@[simp] theorem norm_planePerp (v : Plane) : ‖planePerp v‖ = ‖v‖ := by
  have hsq : ‖planePerp v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [plane_norm_sq_eq, plane_norm_sq_eq, planePerp_zero_coord, planePerp_one_coord]; ring
  nlinarith [norm_nonneg (planePerp v), norm_nonneg v]

/-- Orthogonal decomposition of any planar vector in `{u, planePerp u}` for `u ≠ 0`. -/
theorem plane_decompose_ortho {u : Plane} (hu : u ≠ 0) (v : Plane) :
    v = (⟪v, u⟫ / ‖u‖ ^ 2) • u + (⟪v, planePerp u⟫ / ‖u‖ ^ 2) • planePerp u := by
  have hdenom : u 0 ^ 2 + u 1 ^ 2 ≠ 0 :=
    (plane_norm_sq_eq u).symm ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [plane_ext_iff]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePerp_zero_coord,
    planePerp_one_coord, plane_inner_eq, plane_norm_sq_eq]
  constructor <;> field_simp [hdenom] <;> ring

/-- A vector `w` orthogonal to every vector orthogonal to `u ≠ 0` is a scalar multiple of `u`. -/
theorem ortho_to_perp_iff_exists_smul {u w : Plane} (hu : u ≠ 0) :
    (∀ v : Plane, ⟪u, v⟫ = 0 → ⟪w, v⟫ = 0) ↔ ∃ lam : ℝ, w = lam • u := by
  refine ⟨fun h ↦ ?_, fun ⟨lam, hlam⟩ v hv ↦ by rw [hlam, real_inner_smul_left, hv, mul_zero]⟩
  have hw := plane_decompose_ortho hu w
  rw [h (planePerp u) (inner_planePerp_self u), zero_div, zero_smul, add_zero] at hw; exact ⟨_, hw⟩

/-- Trigonometric parametrization of `boundaryCircle P R` starting along `u`. -/
@[expose] noncomputable def circleParam (P u : Plane) (R θ : ℝ) : Plane :=
  P + R • (Real.cos θ • u + Real.sin θ • planePerp u)

/-- Exact defining formula for `circleParam`. -/
theorem circleParam_def (P u : Plane) (R θ : ℝ) :
    circleParam P u R θ = P + R • (Real.cos θ • u + Real.sin θ • planePerp u) := rfl

private lemma unit_ortho_comb_norm_sq {u : Plane} (hu : ‖u‖ = 1) (a b : ℝ) :
    ‖a • u + b • planePerp u‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simp [norm_add_sq_real, norm_smul, hu, real_inner_smul_left, real_inner_smul_right]

private lemma unit_ray_norm {P Z : Plane} (hZP : Z ≠ P) : ‖(dist Z P)⁻¹ • (Z - P)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm,
    inv_mul_cancel₀ (dist_ne_zero.mpr hZP)]

private lemma circleParam_inner_unit {P u : Plane} (hu : ‖u‖ = 1) (R θ : ℝ) :
    ⟪circleParam P u R θ - P, u⟫ = R * Real.cos θ := by
  simp [circleParam_def, inner_add_left, real_inner_smul_left, hu]

private lemma circleParam_inner_perp {P u : Plane} (hu : ‖u‖ = 1) (R θ : ℝ) :
    ⟪circleParam P u R θ - P, planePerp u⟫ = R * Real.sin θ := by
  simp [circleParam_def, inner_add_left, real_inner_smul_left, hu]

/-- `circleParam P u R θ` lies on `boundaryCircle P R` when `‖u‖ = 1` and `0 ≤ R`. -/
theorem circleParam_mem_boundaryCircle {P u : Plane} {R : ℝ} (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    (θ : ℝ) : circleParam P u R θ ∈ boundaryCircle P R := by
  rw [mem_boundaryCircle_iff, circleParam_def, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hR]
  have hsq : ‖Real.cos θ • u + Real.sin θ • planePerp u‖ ^ 2 = 1 := by
    rw [unit_ortho_comb_norm_sq hu, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • planePerp u)]

/-- At `θ = 0`, `circleParam` along `(dist Z P)⁻¹ • (Z - P)` equals `circleRayPoint P Z R`. -/
theorem circleParam_zero_eq_circleRayPoint (P Z : Plane) (R : ℝ) :
    circleParam P ((dist Z P)⁻¹ • (Z - P)) R 0 = circleRayPoint P Z R := by
  simp [circleParam_def, circleRayPoint_def, smul_smul, div_eq_mul_inv]

/-- At `θ = π`, `circleParam` along `(dist Z P)⁻¹ • (Z - P)` equals `circleOppRayPoint P Z R`. -/
theorem circleParam_pi_eq_circleOppRayPoint (P Z : Plane) (R : ℝ) :
    circleParam P ((dist Z P)⁻¹ • (Z - P)) R Real.pi = circleOppRayPoint P Z R := by
  simp [circleParam_def, circleOppRayPoint_def, smul_smul, div_eq_mul_inv, sub_eq_add_neg]; module

/-! ### Section 2: Lemma 1 — Constrained Extrema on Boundary Circles -/

/-- Exact vector identity connecting `Z - A` to `AB + AC` for Lemma 1. -/
theorem centroid_sub_eq (A B C : Plane) :
    centroid A B C - A = ((3 : ℝ)⁻¹) • ((B - A) + (C - A)) := by
  rw [centroid_def]; module

private lemma ray_sub_center {P Z : Plane} {R s : ℝ} (hs : s = 1 ∨ s = -1) (hR : R ≠ 0)
    (hZP : Z ≠ P) :
    (P + (s * (R / dist Z P)) • (Z - P)) - Z =
      ((R - s * dist Z P) / R) • ((P + (s * (R / dist Z P)) • (Z - P)) - P) := by
  have hd := dist_ne_zero.mpr hZP; rw [add_sub_cancel_left, smul_smul]
  rw [show P + (s * (R / dist Z P)) • (Z - P) - Z = (s * (R / dist Z P) - 1) • (Z - P) by module]
  congr 1; rcases hs with rfl | rfl
  · field_simp [hd, hR]
  · field_simp [hd, hR]; ring

private lemma fderiv_weightedHookeEnergy_ray (A B C P : Plane) {α β γ R s : ℝ}
    (hs : s = 1 ∨ s = -1) (hsum : α + β + γ ≠ 0) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) :
    fderiv ℝ (weightedHookeEnergy A B C α β γ)
        (P + (s * (R / dist (weightedBarycenter A B C α β γ) P)) •
          (weightedBarycenter A B C α β γ - P)) =
      (2 * (α + β + γ) * (R - s * dist (weightedBarycenter A B C α β γ) P) / R) •
        innerSL ℝ ((P + (s * (R / dist (weightedBarycenter A B C α β γ) P)) •
          (weightedBarycenter A B C α β γ - P)) - P) := by
  rw [(hasFDerivAt_weightedHookeEnergy A B C _ hsum).fderiv]; ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ray_sub_center hs hR.ne' hZP,
    real_inner_smul_left]; ring

/-- Exact Lagrange multiplier for `weightedHookeEnergy` at `circleRayPoint P Z R`. -/
theorem fderiv_weightedHookeEnergy_circleRayPoint
    (A B C P : Plane) {α β γ R : ℝ} (hsum : α + β + γ ≠ 0) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) :
    fderiv ℝ (weightedHookeEnergy A B C α β γ)
        (circleRayPoint P (weightedBarycenter A B C α β γ) R) =
      (2 * (α + β + γ) * (R - dist (weightedBarycenter A B C α β γ) P) / R) •
        innerSL ℝ (circleRayPoint P (weightedBarycenter A B C α β γ) R - P) := by
  simpa [circleRayPoint_def] using
    fderiv_weightedHookeEnergy_ray A B C P (Or.inl rfl) hsum hR hZP

/-- Exact Lagrange multiplier for `weightedHookeEnergy` at `circleOppRayPoint P Z R`. -/
theorem fderiv_weightedHookeEnergy_circleOppRayPoint
    (A B C P : Plane) {α β γ R : ℝ} (hsum : α + β + γ ≠ 0) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) :
    fderiv ℝ (weightedHookeEnergy A B C α β γ)
        (circleOppRayPoint P (weightedBarycenter A B C α β γ) R) =
      (2 * (α + β + γ) * (R + dist (weightedBarycenter A B C α β γ) P) / R) •
        innerSL ℝ (circleOppRayPoint P (weightedBarycenter A B C α β γ) R - P) := by
  have h := fderiv_weightedHookeEnergy_ray A B C P (Or.inr rfl) hsum hR hZP
  rw [show P + (-1 * (R / dist (weightedBarycenter A B C α β γ) P)) •
      (weightedBarycenter A B C α β γ - P) =
      circleOppRayPoint P (weightedBarycenter A B C α β γ) R by
    rw [circleOppRayPoint_def]; module] at h
  rw [h]; congr 1; ring

/-- Lagrange multiplier criterion on `boundaryCircle P R`. -/
theorem weightedHookeEnergy_circle_critical_iff_exists_multiplier
    (A B C P Y : Plane) {α β γ R : ℝ} (hsum : α + β + γ ≠ 0) (hR : 0 < R)
    (hY : Y ∈ boundaryCircle P R) :
    (∀ v : Plane, ⟪Y - P, v⟫ = 0 → fderiv ℝ (weightedHookeEnergy A B C α β γ) Y v = 0) ↔
      ∃ lam : ℝ, fderiv ℝ (weightedHookeEnergy A B C α β γ) Y = lam • innerSL ℝ (Y - P) := by
  have hfd := (hasFDerivAt_weightedHookeEnergy A B C Y hsum).fderiv
  have hYP_ne : Y - P ≠ 0 :=
    norm_ne_zero_iff.mp ((dist_eq_norm Y P ▸ mem_boundaryCircle_iff.mp hY) ▸ hR.ne')
  refine ⟨fun hcrit ↦ ?_, fun ⟨lam, hlam⟩ v hv ↦ by
    rw [hlam, smul_apply, innerSL_apply_apply, hv, smul_zero]⟩
  obtain ⟨μ, hμ⟩ := (ortho_to_perp_iff_exists_smul hYP_ne).mp fun v hv ↦ by
    have h0 := hcrit v hv; rw [hfd, smul_apply, innerSL_apply_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hsum)
  refine ⟨2 * (α + β + γ) * μ, ?_⟩; ext v
  simp only [hfd, smul_apply, innerSL_apply_apply, hμ, real_inner_smul_left, smul_eq_mul]; ring

/-- Lemma 1 (weighted): `Y ∈ boundaryCircle P R` is a constrained critical point of
`weightedHookeEnergy A B C α β γ` iff `Y = circleRayPoint P Z R` or
`Y = circleOppRayPoint P Z R`. -/
theorem weightedHookeEnergy_circle_critical_iff
    (A B C P Y : Plane) {α β γ R : ℝ} (hsum : α + β + γ ≠ 0) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (hY : Y ∈ boundaryCircle P R) :
    (∀ v : Plane, ⟪Y - P, v⟫ = 0 → fderiv ℝ (weightedHookeEnergy A B C α β γ) Y v = 0) ↔
      Y = circleRayPoint P (weightedBarycenter A B C α β γ) R ∨
        Y = circleOppRayPoint P (weightedBarycenter A B C α β γ) R := by
  let Z := weightedBarycenter A B C α β γ
  have hdistY : ‖Y - P‖ = R := dist_eq_norm Y P ▸ mem_boundaryCircle_iff.mp hY
  have hfd := (hasFDerivAt_weightedHookeEnergy A B C Y hsum).fderiv
  have h2sum := mul_ne_zero two_ne_zero hsum; have hd : dist Z P ≠ 0 := dist_ne_zero.mpr hZP
  rw [weightedHookeEnergy_circle_critical_iff_exists_multiplier A B C P Y hsum hR hY]
  refine ⟨fun ⟨lam, hlam⟩ ↦ ?_, fun h ↦ h.elim
    (fun heq ↦ heq ▸ ⟨_, fderiv_weightedHookeEnergy_circleRayPoint A B C P hsum hR hZP⟩)
    (fun heq ↦ heq ▸ ⟨_, fderiv_weightedHookeEnergy_circleOppRayPoint A B C P hsum hR hZP⟩)⟩
  have heq_vec : (2 * (α + β + γ)) • (Y - Z) = lam • (Y - P) := by
    have hv := DFunLike.congr_fun (hfd.symm.trans hlam)
      ((2 * (α + β + γ)) • (Y - Z) - lam • (Y - P))
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hv
    have h0 : ⟪(2 * (α + β + γ)) • (Y - Z) - lam • (Y - P),
        (2 * (α + β + γ)) • (Y - Z) - lam • (Y - P)⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv, sub_self]
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  let c : ℝ := 1 - lam / (2 * (α + β + γ))
  have hZP_smul : Z - P = c • (Y - P) := by
    have h1 := congrArg ((2 * (α + β + γ))⁻¹ • ·) heq_vec
    rw [smul_smul, inv_mul_cancel₀ h2sum, one_smul, smul_smul] at h1
    rw [show Z - P = (1 : ℝ) • (Y - P) - (Y - Z) by module, h1, ← sub_smul]
    congr 1; dsimp [c]; ring
  have hc_sq : c ^ 2 = (dist Z P / R) ^ 2 := by
    have hn : dist Z P = |c| * R := by
      rw [dist_eq_norm, hZP_smul, norm_smul, Real.norm_eq_abs, hdistY]
    rw [hn, div_pow, mul_pow, sq_abs]; field_simp [hR.ne']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hc_pos | hc_neg
  · left; rw [circleRayPoint_def]; refine eq_add_of_sub_eq' ?_
    rw [hZP_smul, hc_pos, smul_smul, show R / dist (weightedBarycenter A B C α β γ) P *
      (dist Z P / R) = 1 by dsimp [Z]; field_simp [dist_ne_zero.mpr hZP, hR.ne'], one_smul]
  · right; rw [circleOppRayPoint_def, sub_eq_add_neg]; refine eq_add_of_sub_eq' ?_
    rw [hZP_smul, hc_neg, smul_smul, show R / dist (weightedBarycenter A B C α β γ) P *
      -(dist Z P / R) = -1 by dsimp [Z]; field_simp [dist_ne_zero.mpr hZP, hR.ne'],
      neg_one_smul, neg_neg]

private lemma norm_sub_sq_circle {P Z Y : Plane} {R : ℝ} (hY : Y ∈ boundaryCircle P R) :
    ‖Y - Z‖ ^ 2 = R ^ 2 + dist Z P ^ 2 - 2 * ⟪Y - P, Z - P⟫ := by
  have hYP : ‖Y - P‖ = R := dist_eq_norm Y P ▸ mem_boundaryCircle_iff.mp hY
  rw [show Y - Z = (Y - P) - (Z - P) by abel, norm_sub_sq_real, hYP, ← dist_eq_norm]; ring

private lemma s_inner_circle_lt {P Z Y : Plane} {R s : ℝ} (hs : s = 1 ∨ s = -1)
    (hR : 0 < R) (hZP : Z ≠ P) (hY : Y ∈ boundaryCircle P R)
    (hne : Y ≠ P + (s * (R / dist Z P)) • (Z - P)) : s * ⟪Y - P, Z - P⟫ < R * dist Z P := by
  have hYP : ‖Y - P‖ = R := dist_eq_norm Y P ▸ mem_boundaryCircle_iff.mp hY
  have hd := dist_ne_zero.mpr hZP
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hle : s * ⟪Y - P, Z - P⟫ ≤ R * dist Z P := by
    rw [← real_inner_smul_left]
    calc ⟪s • (Y - P), Z - P⟫ ≤ ‖s • (Y - P)‖ * ‖Z - P‖ := real_inner_le_norm _ _
      _ = R * dist Z P := by
          rw [norm_smul, Real.norm_eq_abs, hYP, dist_eq_norm]
          rcases hs with rfl | rfl <;> norm_num
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hsq : ‖dist Z P • (Y - P) - (s * R) • (Z - P)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg dist_nonneg, hYP, ← dist_eq_norm, real_inner_smul_left,
      real_inner_smul_right, mul_pow (|s * R|), sq_abs]
    linear_combination R ^ 2 * dist Z P ^ 2 * hs2 - 2 * R * dist Z P * heq
  have h1 := congrArg ((dist Z P)⁻¹ • ·)
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  rw [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_smul] at h1
  refine eq_add_of_sub_eq' (h1.trans ?_); congr 1; field_simp [hd]

private lemma weightedHookeEnergy_circle_strict_extremum
    (A B C P Y : Plane) {α β γ R s : ℝ} (hs : s = 1 ∨ s = -1) (hsum : 0 < α + β + γ)
    (hR : 0 < R) (hZP : weightedBarycenter A B C α β γ ≠ P) (hY : Y ∈ boundaryCircle P R)
    (hne : Y ≠ P + (s * (R / dist (weightedBarycenter A B C α β γ) P)) •
      (weightedBarycenter A B C α β γ - P)) :
    s * weightedHookeEnergy A B C α β γ
      (P + (s * (R / dist (weightedBarycenter A B C α β γ) P)) •
        (weightedBarycenter A B C α β γ - P)) < s * weightedHookeEnergy A B C α β γ Y := by
  let Z := weightedBarycenter A B C α β γ; let E₀ := P + (s * (R / dist Z P)) • (Z - P)
  have hE₀ : E₀ ∈ boundaryCircle P R := by
    rw [mem_boundaryCircle_iff, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (div_nonneg hR.le dist_nonneg), ← dist_eq_norm, mul_assoc,
      div_mul_cancel₀ _ (dist_ne_zero.mpr hZP)]
    rcases hs with rfl | rfl <;> norm_num
  have hE₀_in : ⟪E₀ - P, Z - P⟫ = s * (R * dist Z P) := by
    dsimp [E₀]; rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← dist_eq_norm]; field_simp [dist_ne_zero.mpr hZP]
  have hlt := s_inner_circle_lt hs hR hZP hY hne
  rw [weightedHookeEnergy_eq_weightedBarycenter A B C E₀ hsum.ne',
    weightedHookeEnergy_eq_weightedBarycenter A B C Y hsum.ne', norm_sub_sq_circle hE₀,
    norm_sub_sq_circle hY]
  change s * ((α + β + γ) * (R ^ 2 + dist Z P ^ 2 - 2 * ⟪E₀ - P, Z - P⟫) + _) <
    s * ((α + β + γ) * (R ^ 2 + dist Z P ^ 2 - 2 * ⟪Y - P, Z - P⟫) + _)
  rw [hE₀_in]; rcases hs with rfl | rfl <;> nlinarith

/-- On `boundaryCircle P R`, `circleRayPoint P Z R` strictly minimizes `weightedHookeEnergy`. -/
theorem weightedHookeEnergy_circleRayPoint_strict_min
    (A B C P Y : Plane) {α β γ R : ℝ} (hsum : 0 < α + β + γ) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (hY : Y ∈ boundaryCircle P R)
    (hne : Y ≠ circleRayPoint P (weightedBarycenter A B C α β γ) R) :
    weightedHookeEnergy A B C α β γ (circleRayPoint P (weightedBarycenter A B C α β γ) R) <
      weightedHookeEnergy A B C α β γ Y := by
  simpa [circleRayPoint_def] using weightedHookeEnergy_circle_strict_extremum
    A B C P Y (Or.inl rfl) hsum hR hZP hY (by simpa [circleRayPoint_def] using hne)

/-- Non-strict minimality of `circleRayPoint P Z R` on `boundaryCircle P R`. -/
theorem weightedHookeEnergy_circleRayPoint_min
    (A B C P Y : Plane) {α β γ R : ℝ} (hsum : 0 < α + β + γ) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (hY : Y ∈ boundaryCircle P R) :
    weightedHookeEnergy A B C α β γ (circleRayPoint P (weightedBarycenter A B C α β γ) R) ≤
      weightedHookeEnergy A B C α β γ Y :=
  (eq_or_ne Y _).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (weightedHookeEnergy_circleRayPoint_strict_min A B C P Y hsum hR hZP hY h).le

/-- On `boundaryCircle P R`, `circleOppRayPoint P Z R` strictly maximizes `weightedHookeEnergy`. -/
theorem weightedHookeEnergy_circleOppRayPoint_strict_max
    (A B C P Y : Plane) {α β γ R : ℝ} (hsum : 0 < α + β + γ) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (hY : Y ∈ boundaryCircle P R)
    (hne : Y ≠ circleOppRayPoint P (weightedBarycenter A B C α β γ) R) :
    weightedHookeEnergy A B C α β γ Y <
      weightedHookeEnergy A B C α β γ
        (circleOppRayPoint P (weightedBarycenter A B C α β γ) R) := by
  have h := weightedHookeEnergy_circle_strict_extremum A B C P Y (Or.inr rfl) hsum hR hZP hY
    (fun h ↦ hne (h.trans (by rw [circleOppRayPoint_def]; module)))
  rw [show P + (-1 * (R / dist (weightedBarycenter A B C α β γ) P)) •
      (weightedBarycenter A B C α β γ - P) =
      circleOppRayPoint P (weightedBarycenter A B C α β γ) R by
    rw [circleOppRayPoint_def]; module] at h
  linarith

/-- Non-strict maximality of `circleOppRayPoint P Z R` on `boundaryCircle P R`. -/
theorem weightedHookeEnergy_circleOppRayPoint_max
    (A B C P Y : Plane) {α β γ R : ℝ} (hsum : 0 < α + β + γ) (hR : 0 < R)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (hY : Y ∈ boundaryCircle P R) :
    weightedHookeEnergy A B C α β γ Y ≤
      weightedHookeEnergy A B C α β γ
        (circleOppRayPoint P (weightedBarycenter A B C α β γ) R) :=
  (eq_or_ne Y _).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (weightedHookeEnergy_circleOppRayPoint_strict_max A B C P Y hsum hR hZP hY h).le

private lemma quad_circleParam_eq {E : Plane → ℝ} {Z P u : Plane} {k c₀ : ℝ}
    (hE : ∀ x, E x = k * ‖x - Z‖ ^ 2 + c₀) (hu : ‖u‖ = 1)
    (hZ_sub : Z - P = dist Z P • u) (R θ : ℝ) :
    E (circleParam P u R θ) =
      k * (R ^ 2 + dist Z P ^ 2 - 2 * R * dist Z P * Real.cos θ) + c₀ := by
  have hsub : circleParam P u R θ - Z =
      (R * Real.cos θ - dist Z P) • u + (R * Real.sin θ) • planePerp u := by
    rw [circleParam_def, show P + R • (Real.cos θ • u + Real.sin θ • planePerp u) - Z =
      R • (Real.cos θ • u + Real.sin θ • planePerp u) - (Z - P) by abel, hZ_sub]; module
  rw [hE, hsub, unit_ortho_comb_norm_sq hu]; congr 1
  linear_combination k * R ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Exact trigonometric expansion of `weightedHookeEnergy` along `circleParam`. -/
theorem weightedHookeEnergy_circleParam_eq
    (A B C P : Plane) {α β γ : ℝ} (hsum : α + β + γ ≠ 0)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (R θ : ℝ) :
    weightedHookeEnergy A B C α β γ
        (circleParam P ((dist (weightedBarycenter A B C α β γ) P)⁻¹ •
          (weightedBarycenter A B C α β γ - P)) R θ) =
      (α + β + γ) * (R ^ 2 + dist (weightedBarycenter A B C α β γ) P ^ 2 -
        2 * R * dist (weightedBarycenter A B C α β γ) P * Real.cos θ) +
      weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) :=
  quad_circleParam_eq (fun x ↦ weightedHookeEnergy_eq_weightedBarycenter A B C x hsum)
    (unit_ray_norm hZP) (by rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hZP), one_smul]) R θ

/-- First angular derivative of `weightedHookeEnergy` along `circleParam`. -/
theorem hasDerivAt_weightedHookeEnergy_circleParam
    (A B C P : Plane) {α β γ : ℝ} (hsum : α + β + γ ≠ 0)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (R θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weightedHookeEnergy A B C α β γ
        (circleParam P ((dist (weightedBarycenter A B C α β γ) P)⁻¹ •
          (weightedBarycenter A B C α β γ - P)) R t))
      (2 * (α + β + γ) * R * dist (weightedBarycenter A B C α β γ) P * Real.sin θ) θ := by
  rw [show (fun t : ℝ ↦ weightedHookeEnergy A B C α β γ (circleParam P _ R t)) = _ from
    funext fun t ↦ weightedHookeEnergy_circleParam_eq A B C P hsum hZP R t]
  convert (((Real.hasDerivAt_cos θ).const_mul
    (2 * R * dist (weightedBarycenter A B C α β γ) P)).const_sub _).const_mul (α + β + γ)
    |>.add_const _ using 1; ring

/-- Second angular derivative of `weightedHookeEnergy` along `circleParam`. -/
theorem hasDerivAt_deriv_weightedHookeEnergy_circleParam
    (A B C P : Plane) {α β γ : ℝ} (hsum : α + β + γ ≠ 0)
    (hZP : weightedBarycenter A B C α β γ ≠ P) (R θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ weightedHookeEnergy A B C α β γ
        (circleParam P ((dist (weightedBarycenter A B C α β γ) P)⁻¹ •
          (weightedBarycenter A B C α β γ - P)) R s)) t)
      (2 * (α + β + γ) * R * dist (weightedBarycenter A B C α β γ) P * Real.cos θ) θ := by
  rw [show (fun t : ℝ ↦ deriv _ t) = _ from
    funext fun t ↦ (hasDerivAt_weightedHookeEnergy_circleParam A B C P hsum hZP R t).deriv]
  convert (Real.hasDerivAt_sin θ).const_mul _ using 1

private lemma weighted_one_fun (A B C : Plane) :
    weightedHookeEnergy A B C 1 1 1 = hookeEnergy A B C :=
  funext (weightedHookeEnergy_one A B C)

/-- Lemma 1 (unweighted): critical point criterion on `boundaryCircle P R`. -/
theorem hookeEnergy_circle_critical_iff
    (A B C P Y : Plane) {R : ℝ} (hR : 0 < R) (hZP : centroid A B C ≠ P)
    (hY : Y ∈ boundaryCircle P R) :
    (∀ v : Plane, ⟪Y - P, v⟫ = 0 → fderiv ℝ (hookeEnergy A B C) Y v = 0) ↔
      Y = circleRayPoint P (centroid A B C) R ∨ Y = circleOppRayPoint P (centroid A B C) R := by
  have h := weightedHookeEnergy_circle_critical_iff A B C P Y (α := 1) (β := 1) (γ := 1)
    (by norm_num) hR (by simpa using hZP) hY
  rwa [weighted_one_fun, weightedBarycenter_one] at h

/-- Exact Lagrange multiplier for `hookeEnergy` at `circleRayPoint P Z R`. -/
theorem fderiv_hookeEnergy_circleRayPoint
    (A B C P : Plane) {R : ℝ} (hR : 0 < R) (hZP : centroid A B C ≠ P) :
    fderiv ℝ (hookeEnergy A B C) (circleRayPoint P (centroid A B C) R) =
      (6 * (R - dist (centroid A B C) P) / R) •
        innerSL ℝ (circleRayPoint P (centroid A B C) R - P) := by
  have h := fderiv_weightedHookeEnergy_circleRayPoint A B C P (α := 1) (β := 1) (γ := 1)
    (by norm_num) hR (by simpa using hZP)
  rw [weighted_one_fun, weightedBarycenter_one] at h; rw [h]; congr 1; ring

/-- Exact Lagrange multiplier for `hookeEnergy` at `circleOppRayPoint P Z R`. -/
theorem fderiv_hookeEnergy_circleOppRayPoint
    (A B C P : Plane) {R : ℝ} (hR : 0 < R) (hZP : centroid A B C ≠ P) :
    fderiv ℝ (hookeEnergy A B C) (circleOppRayPoint P (centroid A B C) R) =
      (6 * (R + dist (centroid A B C) P) / R) •
        innerSL ℝ (circleOppRayPoint P (centroid A B C) R - P) := by
  have h := fderiv_weightedHookeEnergy_circleOppRayPoint A B C P (α := 1) (β := 1) (γ := 1)
    (by norm_num) hR (by simpa using hZP)
  rw [weighted_one_fun, weightedBarycenter_one] at h; rw [h]; congr 1; ring

/-- On `boundaryCircle P R`, `circleRayPoint P (centroid A B C) R` strictly minimizes
`hookeEnergy A B C`. -/
theorem hookeEnergy_circleRayPoint_strict_min
    (A B C P Y : Plane) {R : ℝ} (hR : 0 < R) (hZP : centroid A B C ≠ P)
    (hY : Y ∈ boundaryCircle P R) (hne : Y ≠ circleRayPoint P (centroid A B C) R) :
    hookeEnergy A B C (circleRayPoint P (centroid A B C) R) < hookeEnergy A B C Y := by
  simpa using weightedHookeEnergy_circleRayPoint_strict_min A B C P Y
    (α := 1) (β := 1) (γ := 1) (by norm_num) hR (by simpa using hZP) hY (by simpa using hne)

/-- On `boundaryCircle P R`, `circleOppRayPoint P (centroid A B C) R` strictly maximizes
`hookeEnergy A B C`. -/
theorem hookeEnergy_circleOppRayPoint_strict_max
    (A B C P Y : Plane) {R : ℝ} (hR : 0 < R) (hZP : centroid A B C ≠ P)
    (hY : Y ∈ boundaryCircle P R) (hne : Y ≠ circleOppRayPoint P (centroid A B C) R) :
    hookeEnergy A B C Y < hookeEnergy A B C (circleOppRayPoint P (centroid A B C) R) := by
  simpa using weightedHookeEnergy_circleOppRayPoint_strict_max A B C P Y
    (α := 1) (β := 1) (γ := 1) (by norm_num) hR (by simpa using hZP) hY (by simpa using hne)

/-! ### Section 3: Proposition 1 — Maximal-Length Disc Intersection Workspace -/

private lemma maxDiscWorkspace_eq_inter (A B C : Plane) (R_A R_B R_C : ℝ) :
    maxDiscWorkspace A B C R_A R_B R_C =
      Metric.closedBall A R_A ∩ Metric.closedBall B R_B ∩ Metric.closedBall C R_C := by
  ext y; simp [and_assoc]

/-- Exact characterization of the interior of `maxDiscWorkspace`. -/
@[simp] theorem mem_interior_maxDiscWorkspace_iff {A B C x : Plane} {R_A R_B R_C : ℝ} :
    x ∈ interior (maxDiscWorkspace A B C R_A R_B R_C) ↔
      dist x A < R_A ∧ dist x B < R_B ∧ dist x C < R_C := by
  rw [maxDiscWorkspace_eq_inter, interior_inter, interior_inter, interior_closedBall',
    interior_closedBall', interior_closedBall']; simp [and_assoc]

/-- `maxDiscWorkspace A B C R_A R_B R_C` is convex. -/
theorem convex_maxDiscWorkspace (A B C : Plane) (R_A R_B R_C : ℝ) :
    Convex ℝ (maxDiscWorkspace A B C R_A R_B R_C) :=
  (maxDiscWorkspace_eq_inter A B C R_A R_B R_C).symm ▸
    ((convex_closedBall A R_A).inter (convex_closedBall B R_B)).inter (convex_closedBall C R_C)

/-- `maxDiscWorkspace A B C R_A R_B R_C` is closed. -/
theorem isClosed_maxDiscWorkspace (A B C : Plane) (R_A R_B R_C : ℝ) :
    IsClosed (maxDiscWorkspace A B C R_A R_B R_C) :=
  (maxDiscWorkspace_eq_inter A B C R_A R_B R_C).symm ▸
    ((Metric.isClosed_closedBall).inter Metric.isClosed_closedBall).inter Metric.isClosed_closedBall

private lemma weightedHookeEnergy_sublevel_eq_closedBall (A B C : Plane) {α β γ c : ℝ}
    (hsum : 0 < α + β + γ)
    (hc : weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) ≤ c) :
    {x : Plane | weightedHookeEnergy A B C α β γ x ≤ c} = Metric.closedBall
      (weightedBarycenter A B C α β γ) (Real.sqrt ((c - weightedHookeEnergy A B C α β γ
        (weightedBarycenter A B C α β γ)) / (α + β + γ))) := by
  let Z := weightedBarycenter A B C α β γ
  have hdiff : 0 ≤ (c - weightedHookeEnergy A B C α β γ Z) / (α + β + γ) :=
    div_nonneg (sub_nonneg.mpr hc) hsum.le
  ext x; rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm,
    weightedHookeEnergy_eq_weightedBarycenter A B C x hsum.ne']
  refine ⟨fun hx ↦ Real.le_sqrt_of_sq_le ((le_div_iff₀' hsum).mpr (by linarith)), fun hx ↦ ?_⟩
  have hsq : ‖x - Z‖ ^ 2 ≤ (c - weightedHookeEnergy A B C α β γ Z) / (α + β + γ) := by
    have hsq' := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [Real.sq_sqrt hdiff] at hsq'
  linarith [(le_div_iff₀' hsum).mp hsq]

/-- Every sublevel set of `weightedHookeEnergy` inside `maxDiscWorkspace` is convex when
`0 < α + β + γ`. -/
theorem convex_weightedHookeEnergy_sublevel_maxDiscWorkspace
    (A B C : Plane) {α β γ : ℝ} (hsum : 0 < α + β + γ) (R_A R_B R_C c : ℝ) :
    Convex ℝ {x : Plane | x ∈ maxDiscWorkspace A B C R_A R_B R_C ∧
      weightedHookeEnergy A B C α β γ x ≤ c} := by
  by_cases hc : weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) ≤ c
  · change Convex ℝ (maxDiscWorkspace A B C R_A R_B R_C ∩
      {x : Plane | weightedHookeEnergy A B C α β γ x ≤ c})
    rw [weightedHookeEnergy_sublevel_eq_closedBall A B C hsum hc]
    exact (convex_maxDiscWorkspace A B C R_A R_B R_C).inter (convex_closedBall _ _)
  · suffices {x : Plane | x ∈ maxDiscWorkspace A B C R_A R_B R_C ∧
        weightedHookeEnergy A B C α β γ x ≤ c} = ∅ by rw [this]; exact convex_empty
    exact Set.eq_empty_of_forall_notMem fun x ⟨_, hx⟩ ↦ by
      rw [weightedHookeEnergy_eq_weightedBarycenter A B C x hsum.ne'] at hx
      linarith [mul_nonneg hsum.le (sq_nonneg ‖x - weightedBarycenter A B C α β γ‖),
        lt_of_not_ge hc]

/-- Every nonempty sublevel set of `weightedHookeEnergy` in `maxDiscWorkspace` is contractible. -/
theorem contractibleSpace_weightedHookeEnergy_sublevel_maxDiscWorkspace
    {A B C : Plane} {α β γ R_A R_B R_C c : ℝ} (hsum : 0 < α + β + γ)
    (hZ : weightedBarycenter A B C α β γ ∈ maxDiscWorkspace A B C R_A R_B R_C)
    (hc : weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) ≤ c) :
    ContractibleSpace {x : Plane // x ∈ maxDiscWorkspace A B C R_A R_B R_C ∧
      weightedHookeEnergy A B C α β γ x ≤ c} :=
  (convex_weightedHookeEnergy_sublevel_maxDiscWorkspace A B C hsum R_A R_B R_C c).contractibleSpace
    ⟨weightedBarycenter A B C α β γ, hZ, hc⟩

private lemma convex_combo_mem_interior_of_mem_interior {s : Set Plane} (hs : Convex ℝ s)
    {x y : Plane} (hx : x ∈ s) (hy : y ∈ interior s) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior s := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hy
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t * ε, mul_pos ht0 hε, ?_⟩)
    intro z hz; let w : Plane := y + t⁻¹ • (z - ((1 - t) • x + t • y))
    have hw_dist : dist w y < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht0), ← dist_eq_norm]; exact (inv_mul_lt_iff₀ ht0).mpr hz
    rw [show z = (1 - t) • x + t • w by
      simp only [w, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel]
    exact hs hx (hball hw_dist) (by linarith) ht0.le (by linarith)

/-- Boundary and corner downward-feasible direction lemma (Proposition 1). -/
theorem maxDiscWorkspace_downward_feasible
    {A B C x : Plane} {α β γ R_A R_B R_C : ℝ} (hsum : 0 < α + β + γ)
    (hZ : weightedBarycenter A B C α β γ ∈ maxDiscWorkspace A B C R_A R_B R_C)
    (hx : x ∈ maxDiscWorkspace A B C R_A R_B R_C)
    (hne : x ≠ weightedBarycenter A B C α β γ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • x + t • weightedBarycenter A B C α β γ ∈ maxDiscWorkspace A B C R_A R_B R_C) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      weightedHookeEnergy A B C α β γ ((1 - t) • x + t • weightedBarycenter A B C α β γ) <
        weightedHookeEnergy A B C α β γ x) ∧
    fderiv ℝ (weightedHookeEnergy A B C α β γ) x (weightedBarycenter A B C α β γ - x) =
      -(2 * (α + β + γ)) * ‖x - weightedBarycenter A B C α β γ‖ ^ 2 ∧
    fderiv ℝ (weightedHookeEnergy A B C α β γ) x (weightedBarycenter A B C α β γ - x) < 0 := by
  let Z := weightedBarycenter A B C α β γ
  have hfd_val : fderiv ℝ (weightedHookeEnergy A B C α β γ) x (Z - x) =
      -(2 * (α + β + γ)) * ‖x - Z‖ ^ 2 := by
    rw [(hasFDerivAt_weightedHookeEnergy A B C x hsum.ne').fderiv, smul_apply, innerSL_apply_apply,
      smul_eq_mul, ← neg_sub x Z, inner_neg_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_pos : 0 < ‖x - Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  refine ⟨fun t ht ↦ convex_maxDiscWorkspace A B C R_A R_B R_C hx hZ
    (sub_nonneg.mpr ht.2) ht.1 (by ring), ?_, hfd_val, by rw [hfd_val]; nlinarith⟩
  intro t ht
  rw [weightedHookeEnergy_eq_weightedBarycenter A B C _ hsum.ne',
    weightedHookeEnergy_eq_weightedBarycenter A B C x hsum.ne',
    show (1 - t) • x + t • Z - Z = (1 - t) • (x - Z) by module,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq : (1 - t) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  linarith [mul_lt_mul_of_pos_left (show (1 - t) ^ 2 * ‖x - Z‖ ^ 2 < ‖x - Z‖ ^ 2 by nlinarith)
    hsum]

/-- Inward normal `P - Y` into `closedDisc P R` at both circle extrema is strictly downward. -/
theorem closedDisc_critical_inward_neg
    (A B C P : Plane) {α β γ R : ℝ} (hsum : 0 < α + β + γ)
    (hZP : weightedBarycenter A B C α β γ ≠ P)
    (hdist : dist (weightedBarycenter A B C α β γ) P < R) :
    fderiv ℝ (weightedHookeEnergy A B C α β γ)
        (circleRayPoint P (weightedBarycenter A B C α β γ) R)
        (P - circleRayPoint P (weightedBarycenter A B C α β γ) R) < 0 ∧
    fderiv ℝ (weightedHookeEnergy A B C α β γ)
        (circleOppRayPoint P (weightedBarycenter A B C α β γ) R)
        (P - circleOppRayPoint P (weightedBarycenter A B C α β γ) R) < 0 := by
  let Z := weightedBarycenter A B C α β γ; have hR : 0 < R := lt_of_le_of_lt dist_nonneg hdist
  have hCR : ‖circleRayPoint P Z R - P‖ = R := by
    rw [← dist_eq_norm, ← mem_boundaryCircle_iff]; exact circleRayPoint_mem_boundaryCircle hR.le hZP
  have hCO : ‖circleOppRayPoint P Z R - P‖ = R := by
    rw [← dist_eq_norm, ← mem_boundaryCircle_iff]
    exact circleOppRayPoint_mem_boundaryCircle hR.le hZP
  have hrad : ∀ (Y : Plane) (k : ℝ), 0 < k → ‖Y - P‖ = R →
      fderiv ℝ (weightedHookeEnergy A B C α β γ) Y = k • innerSL ℝ (Y - P) →
      fderiv ℝ (weightedHookeEnergy A B C α β γ) Y (P - Y) < 0 := fun Y k hk hYP hfd ↦ by
    rw [hfd, smul_apply, innerSL_apply_apply, smul_eq_mul, ← neg_sub Y P, inner_neg_right,
      real_inner_self_eq_norm_sq, hYP]; nlinarith [sq_pos_of_pos hR]
  exact ⟨hrad _ _ (div_pos (mul_pos (mul_pos two_pos hsum) (sub_pos.mpr hdist)) hR) hCR
      (fderiv_weightedHookeEnergy_circleRayPoint A B C P hsum.ne' hR hZP),
    hrad _ _ (div_pos (mul_pos (mul_pos two_pos hsum)
        (add_pos_of_pos_of_nonneg hR dist_nonneg)) hR)
      hCO (fderiv_weightedHookeEnergy_circleOppRayPoint A B C P hsum.ne' hR hZP)⟩

/-- Proposition 1 (Section 2.2) for weighted Hooke energy (`0 < α + β + γ`). -/
theorem prop1_weighted_maxDiscWorkspace
    {A B C : Plane} {α β γ R_A R_B R_C : ℝ} (hsum : 0 < α + β + γ)
    (hZ : weightedBarycenter A B C α β γ ∈ interior (maxDiscWorkspace A B C R_A R_B R_C)) :
    (∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C, x ≠ weightedBarycenter A B C α β γ →
        weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) <
          weightedHookeEnergy A B C α β γ x) ∧
    (∀ x : Plane, fderiv ℝ (weightedHookeEnergy A B C α β γ) x = 0 ↔
        x = weightedBarycenter A B C α β γ) ∧
    (∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C, x ≠ weightedBarycenter A B C α β γ →
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (1 - t) • x + t • weightedBarycenter A B C α β γ ∈
            interior (maxDiscWorkspace A B C R_A R_B R_C) ∧
          weightedHookeEnergy A B C α β γ ((1 - t) • x + t • weightedBarycenter A B C α β γ) <
            weightedHookeEnergy A B C α β γ x) ∧
        fderiv ℝ (weightedHookeEnergy A B C α β γ) x (weightedBarycenter A B C α β γ - x) < 0) ∧
    (∀ c : ℝ, weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) ≤ c →
        ContractibleSpace {x : Plane // x ∈ maxDiscWorkspace A B C R_A R_B R_C ∧
          weightedHookeEnergy A B C α β γ x ≤ c}) := by
  have hZW := interior_subset hZ
  refine ⟨fun x _ hne ↦ ?_, fun x ↦ fderiv_weightedHookeEnergy_eq_zero_iff A B C x hsum.ne', ?_,
    fun c hc ↦ contractibleSpace_weightedHookeEnergy_sublevel_maxDiscWorkspace hsum hZW hc⟩
  · rw [weightedHookeEnergy_eq_weightedBarycenter A B C x hsum.ne']
    linarith [mul_pos hsum (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
  · intro x hx hne; have hdown := maxDiscWorkspace_downward_feasible hsum hZW hx hne
    exact ⟨fun t ht ↦ ⟨convex_combo_mem_interior_of_mem_interior
      (convex_maxDiscWorkspace A B C R_A R_B R_C) hx hZ ht.1 ht.2, hdown.2.1 t ht⟩, hdown.2.2.2⟩

/-- Proposition 1 (Section 2.2): unweighted specialization on `maxDiscWorkspace`. -/
theorem prop1_maxDiscWorkspace
    {A B C : Plane} {R_A R_B R_C : ℝ}
    (hZ : centroid A B C ∈ interior (maxDiscWorkspace A B C R_A R_B R_C)) :
    (∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C,
        x ≠ centroid A B C → hookeEnergy A B C (centroid A B C) < hookeEnergy A B C x) ∧
    (∀ x : Plane, fderiv ℝ (hookeEnergy A B C) x = 0 ↔ x = centroid A B C) ∧
    (∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C, x ≠ centroid A B C →
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (1 - t) • x + t • centroid A B C ∈ interior (maxDiscWorkspace A B C R_A R_B R_C) ∧
          hookeEnergy A B C ((1 - t) • x + t • centroid A B C) < hookeEnergy A B C x) ∧
        fderiv ℝ (hookeEnergy A B C) x (centroid A B C - x) < 0) ∧
    (∀ c : ℝ, hookeEnergy A B C (centroid A B C) ≤ c →
        ContractibleSpace {x : Plane // x ∈ maxDiscWorkspace A B C R_A R_B R_C ∧
          hookeEnergy A B C x ≤ c}) := by
  have h := prop1_weighted_maxDiscWorkspace (α := 1) (β := 1) (γ := 1) (by norm_num)
    (by simpa using hZ)
  simp_rw [weighted_one_fun, weightedBarycenter_one] at h
  have hcast : ∀ {p q : Plane → Prop}, p = q →
      ContractibleSpace {x // p x} → ContractibleSpace {x // q x} := by rintro p q rfl hp; exact hp
  exact ⟨h.1, h.2.1, h.2.2.1, fun c hc ↦
    hcast (funext fun x ↦ by simp [weightedHookeEnergy_one]) (h.2.2.2 c hc)⟩

/-! ### Section 4: Proposition 2 — Two-Sided Workspace with 3 Holes -/

/-- Geometric standing hypotheses for `threeHoleWorkspace` being a disc with three
pairwise-separated interior holes avoiding `Z`. -/
structure ThreeHoleHypothesis (A B C Z : Plane) (R_A R_B R_C r_A r_B r_C : ℝ) : Prop where
  /-- Positive first hole radius. -/ rA_pos : 0 < r_A
  /-- Positive second hole radius. -/ rB_pos : 0 < r_B
  /-- Positive third hole radius. -/ rC_pos : 0 < r_C
  /-- `Z` strictly inside `closedDisc A R_A`. -/ dist_ZA_lt : dist Z A < R_A
  /-- `Z` strictly inside `closedDisc B R_B`. -/ dist_ZB_lt : dist Z B < R_B
  /-- `Z` strictly inside `closedDisc C R_C`. -/ dist_ZC_lt : dist Z C < R_C
  /-- `Z` strictly outside `closedDisc A r_A`. -/ rA_lt_dist_ZA : r_A < dist Z A
  /-- `Z` strictly outside `closedDisc B r_B`. -/ rB_lt_dist_ZB : r_B < dist Z B
  /-- `Z` strictly outside `closedDisc C r_C`. -/ rC_lt_dist_ZC : r_C < dist Z C
  /-- Holes `A, B` strictly separated. -/ holes_disjoint_AB : r_A + r_B < dist A B
  /-- Holes `B, C` strictly separated. -/ holes_disjoint_BC : r_B + r_C < dist B C
  /-- Holes `C, A` strictly separated. -/ holes_disjoint_CA : r_C + r_A < dist C A
  /-- Hole `A` inside `closedDisc B R_B`. -/ holeA_in_B : dist A B + r_A < R_B
  /-- Hole `A` inside `closedDisc C R_C`. -/ holeA_in_C : dist A C + r_A < R_C
  /-- Hole `B` inside `closedDisc A R_A`. -/ holeB_in_A : dist B A + r_B < R_A
  /-- Hole `B` inside `closedDisc C R_C`. -/ holeB_in_C : dist B C + r_B < R_C
  /-- Hole `C` inside `closedDisc A R_A`. -/ holeC_in_A : dist C A + r_C < R_A
  /-- Hole `C` inside `closedDisc B R_B`. -/ holeC_in_B : dist C B + r_C < R_B

/-- Under `ThreeHoleHypothesis`, `Z` lies in the interior of `threeHoleWorkspace`. -/
theorem ThreeHoleHypothesis.center_mem_interior_workspace
    {A B C Z : Plane} {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    Z ∈ interior (threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) := by
  let ho : Plane → ℝ → ℝ → Set Plane := fun P r R ↦ {y : Plane | r < dist y P ∧ dist y P < R}
  have hopen : ∀ P r R, IsOpen (ho P r R) := fun P r R ↦
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hsub : ho A r_A R_A ∩ (ho B r_B R_B ∩ ho C r_C R_C) ⊆
      threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C := fun _ ⟨h1, h2, h3⟩ ↦
    mem_threeHoleWorkspace_iff.mpr ⟨h1.1.le, h1.2.le, h2.1.le, h2.2.le, h3.1.le, h3.2.le⟩
  exact interior_maximal hsub ((hopen A r_A R_A).inter ((hopen B r_B R_B).inter (hopen C r_C R_C)))
    ⟨⟨hH.rA_lt_dist_ZA, hH.dist_ZA_lt⟩, ⟨hH.rB_lt_dist_ZB, hH.dist_ZB_lt⟩,
      ⟨hH.rC_lt_dist_ZC, hH.dist_ZC_lt⟩⟩

/-- Under `ThreeHoleHypothesis`, `Z` belongs to `threeHoleWorkspace`. -/
theorem ThreeHoleHypothesis.center_mem_workspace
    {A B C Z : Plane} {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    Z ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C :=
  interior_subset hH.center_mem_interior_workspace

private lemma single_hole_circle_in_W2 {A B C P Q₁ Q₂ : Plane}
    {R_A R_B R_C r_A r_B r_C r_P r₁ r₂ : ℝ}
    (hperm : ∀ x : Plane, r_P ≤ dist x P → r₁ ≤ dist x Q₁ → r₂ ≤ dist x Q₂ →
      dist x A ≤ R_A → dist x B ≤ R_B → dist x C ≤ R_C →
      x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C)
    (hRA : dist P A + r_P < R_A) (hRB : dist P B + r_P < R_B) (hRC : dist P C + r_P < R_C)
    (hsep1 : r_P + r₁ < dist P Q₁) (hsep2 : r_P + r₂ < dist P Q₂) :
    boundaryCircle P r_P ⊆ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C := by
  intro x hx; rw [mem_boundaryCircle_iff] at hx
  exact hperm x hx.ge (by linarith [dist_triangle P x Q₁, dist_comm P x])
    (by linarith [dist_triangle P x Q₂, dist_comm P x]) (by linarith [dist_triangle x P A])
    (by linarith [dist_triangle x P B]) (by linarith [dist_triangle x P C])

/-- All three inner hole boundary circles lie inside `threeHoleWorkspace`. -/
theorem ThreeHoleHypothesis.boundaryCircles_subset_workspace
    {A B C Z : Plane} {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    boundaryCircle A r_A ⊆ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C ∧
    boundaryCircle B r_B ⊆ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C ∧
    boundaryCircle C r_C ⊆ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C :=
  ⟨single_hole_circle_in_W2
      (fun _ h1 h2 h3 ha hb hc ↦ mem_threeHoleWorkspace_iff.mpr ⟨h1, ha, h2, hb, h3, hc⟩)
      (by simpa [dist_self] using hH.rA_lt_dist_ZA.trans hH.dist_ZA_lt) hH.holeA_in_B hH.holeA_in_C
      hH.holes_disjoint_AB (by rw [dist_comm, add_comm]; exact hH.holes_disjoint_CA),
   single_hole_circle_in_W2
      (fun _ h1 h2 h3 ha hb hc ↦ mem_threeHoleWorkspace_iff.mpr ⟨h2, ha, h1, hb, h3, hc⟩)
      hH.holeB_in_A (by simpa [dist_self] using hH.rB_lt_dist_ZB.trans hH.dist_ZB_lt) hH.holeB_in_C
      (by rw [dist_comm, add_comm]; exact hH.holes_disjoint_AB) hH.holes_disjoint_BC,
   single_hole_circle_in_W2
      (fun _ h1 h2 h3 ha hb hc ↦ mem_threeHoleWorkspace_iff.mpr ⟨h2, ha, h3, hb, h1, hc⟩)
      hH.holeC_in_A hH.holeC_in_B (by simpa [dist_self] using hH.rC_lt_dist_ZC.trans hH.dist_ZC_lt)
      hH.holes_disjoint_CA (by rw [dist_comm, add_comm]; exact hH.holes_disjoint_BC)⟩

/-- Every outer boundary point (including corners) moves immediately into `interior W₂` along
`Z - x` while strictly decreasing `weightedHookeEnergy`. -/
theorem ThreeHoleHypothesis.outerBoundary_downward_feasible
    {A B C : Plane} {α β γ R_A R_B R_C r_A r_B r_C : ℝ} (hsum : 0 < α + β + γ)
    (hH : ThreeHoleHypothesis A B C (weightedBarycenter A B C α β γ) R_A R_B R_C r_A r_B r_C)
    {x : Plane} (hx : x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C)
    (houter : dist x A = R_A ∨ dist x B = R_B ∨ dist x C = R_C) :
    (r_A < dist x A ∧ r_B < dist x B ∧ r_C < dist x C) ∧
    (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      (1 - t) • x + t • weightedBarycenter A B C α β γ ∈
        interior (threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) ∧
      weightedHookeEnergy A B C α β γ
        ((1 - t) • x + t • weightedBarycenter A B C α β γ) <
          weightedHookeEnergy A B C α β γ x) ∧
    fderiv ℝ (weightedHookeEnergy A B C α β γ) x (weightedBarycenter A B C α β γ - x) < 0 := by
  let Z := weightedBarycenter A B C α β γ
  have hstrict : r_A < dist x A ∧ r_B < dist x B ∧ r_C < dist x C := by
    rcases mem_threeHoleWorkspace_iff.mp hx with ⟨hA1, _, hB1, _, hC1, _⟩
    refine ⟨lt_of_le_of_ne hA1 fun heq ↦ ?_, lt_of_le_of_ne hB1 fun heq ↦ ?_,
      lt_of_le_of_ne hC1 fun heq ↦ ?_⟩ <;> rcases houter with h | h | h <;>
      first
      | linarith [hH.rA_lt_dist_ZA, hH.dist_ZA_lt, hH.rB_lt_dist_ZB, hH.dist_ZB_lt,
          hH.rC_lt_dist_ZC, hH.dist_ZC_lt]
      | linarith [dist_triangle x A B, hH.holeA_in_B, dist_triangle x A C, hH.holeA_in_C,
          dist_triangle x B A, hH.holeB_in_A, dist_triangle x B C, hH.holeB_in_C,
          dist_triangle x C A, hH.holeC_in_A, dist_triangle x C B, hH.holeC_in_B]
  have hx_ne : x ≠ Z := by
    rintro rfl; rcases houter with h | h | h <;>
      linarith [hH.dist_ZA_lt, hH.dist_ZB_lt, hH.dist_ZC_lt]
  have hZW := mem_interior_maxDiscWorkspace_iff.mpr ⟨hH.dist_ZA_lt, hH.dist_ZB_lt, hH.dist_ZC_lt⟩
  have hxM : x ∈ maxDiscWorkspace A B C R_A R_B R_C := by
    rw [mem_threeHoleWorkspace_iff] at hx
    exact mem_maxDiscWorkspace_iff.mpr ⟨hx.2.1, hx.2.2.2.1, hx.2.2.2.2.2⟩
  have hdown := maxDiscWorkspace_downward_feasible hsum (interior_subset hZW) hxM hx_ne
  have hopen : IsOpen {y : Plane | r_A < dist y A ∧ r_B < dist y B ∧ r_C < dist y C} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)))
  rcases Metric.mem_nhds_iff.mp (hopen.mem_nhds hstrict) with ⟨ε, hε, hball⟩
  have hxZ_pos : 0 < dist Z x := dist_pos.mpr hx_ne.symm
  refine ⟨hstrict, ⟨min 1 (ε / dist Z x), lt_min one_pos (div_pos hε hxZ_pos), fun t ht ↦ ?_⟩,
    hdown.2.2.2⟩
  have ht1 : t ≤ 1 := (ht.2.le).trans (min_le_left _ _)
  have hdist_xt : dist ((1 - t) • x + t • Z) x < ε := by
    rw [dist_eq_norm, show (1 - t) • x + t • Z - x = t • (Z - x) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht.1, ← dist_eq_norm]
    exact (lt_div_iff₀ hxZ_pos).mp (lt_of_lt_of_le ht.2 (min_le_right _ _))
  refine ⟨interior_maximal (fun y hy ↦ ?_) (isOpen_interior.inter hopen)
    ⟨convex_combo_mem_interior_of_mem_interior (convex_maxDiscWorkspace A B C R_A R_B R_C)
      hxM hZW ht.1 ht1, hball hdist_xt⟩, hdown.2.1 t ⟨ht.1, ht1⟩⟩
  rw [mem_threeHoleWorkspace_iff]; have hyM := mem_maxDiscWorkspace_iff.mp (interior_subset hy.1)
  exact ⟨hy.2.1.le, hyM.1, hy.2.2.1.le, hyM.2.1, hy.2.2.2.le, hyM.2.2⟩

private lemma quad_radial_fderiv_signs {E : Plane → ℝ} {Z P u : Plane} {k r_P : ℝ}
    (hk : 0 < k) (hfd : ∀ x, fderiv ℝ E x = (2 * k) • innerSL ℝ (x - Z))
    (hr_pos : 0 < r_P) (hr_lt : r_P < dist Z P) (hu : ‖u‖ = 1)
    (hZ_sub : Z - P = dist Z P • u) :
    0 < fderiv ℝ E (P - r_P • u) (-u) ∧ fderiv ℝ E (P + r_P • u) u < 0 := by
  have hSZ : P - r_P • u - Z = -(dist Z P + r_P) • u := by
    rw [show P - r_P • u - Z = -r_P • u - (Z - P) by module, hZ_sub]; module
  have hNZ : P + r_P • u - Z = -(dist Z P - r_P) • u := by
    rw [show P + r_P • u - Z = r_P • u - (Z - P) by module, hZ_sub]; module
  refine ⟨?_, ?_⟩
  · rw [hfd, smul_apply, innerSL_apply_apply, smul_eq_mul, hSZ, neg_smul, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one]; exact mul_pos (mul_pos two_pos hk) (add_pos (lt_trans hr_pos hr_lt) hr_pos)
  · rw [hfd, smul_apply, innerSL_apply_apply, smul_eq_mul, hNZ, neg_smul, inner_neg_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    linarith [mul_pos (mul_pos two_pos hk) (sub_pos.mpr hr_lt)]

private lemma quad_circle_saddle_sublevel_split {E : Plane → ℝ} {Z P u : Plane} {k c₀ r_P c : ℝ}
    (W₂ : Set Plane) (hk : 0 < k) (hE : ∀ x, E x = k * ‖x - Z‖ ^ 2 + c₀)
    (hr_pos : 0 < r_P) (hr_lt : r_P < dist Z P) (hu : ‖u‖ = 1) (hZ_sub : Z - P = dist Z P • u)
    (hcirc : boundaryCircle P r_P ⊆ W₂) (hr_mem : ∀ x ∈ W₂, r_P ≤ dist x P)
    (hc_lo : E (circleParam P u r_P (3 * Real.pi / 4)) ≤ c) (hc_hi : c < E (P - r_P • u)) :
    ¬ IsPreconnected {x : Plane | x ∈ W₂ ∧ ⟪x - P, u⟫ < 0 ∧ E x ≤ c} := by
  intro hpre
  let U := {x : Plane | x ∈ W₂ ∧ ⟪x - P, u⟫ < 0 ∧ E x ≤ c}
  let V₁ := {x : Plane | 0 < ⟪x - P, planePerp u⟫}
  let V₂ := {x : Plane | ⟪x - P, planePerp u⟫ < 0}
  have hV₁ : IsOpen V₁ :=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hV₂ : IsOpen V₂ :=
    isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
  have hsub : U ⊆ V₁ ∪ V₂ := fun x hx ↦ by
    rcases lt_trichotomy ⟪x - P, planePerp u⟫ 0 with hlt | heq0 | hgt
    · exact Or.inr hlt
    · exfalso
      have hx_ortho := plane_decompose_ortho (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)) (x - P)
      rw [hu, one_pow, div_one, div_one, heq0, zero_smul, add_zero] at hx_ortho
      let s := -⟪x - P, u⟫
      have hr_le : r_P ≤ s := by
        have hd : dist x P = s := by
          rw [dist_eq_norm, hx_ortho, norm_smul, Real.norm_eq_abs, abs_of_neg hx.2.1, hu, mul_one]
        exact hd ▸ hr_mem x hx.1
      have hxZ_sq : ‖x - Z‖ ^ 2 = (s + dist Z P) ^ 2 := by
        rw [show x - Z = -(s + dist Z P) • u by
          rw [show x - Z = (x - P) - (Z - P) by abel, hx_ortho, hZ_sub]; simp only [s]; module]
        simp [norm_smul, hu]; ring
      have hSZ_sq : ‖(P - r_P • u) - Z‖ ^ 2 = (r_P + dist Z P) ^ 2 := by
        rw [show (P - r_P • u) - Z = -(r_P + dist Z P) • u by
          rw [show (P - r_P • u) - Z = -r_P • u - (Z - P) by module, hZ_sub]; module]
        simp [norm_smul, hu]; ring
      have hsq : (r_P + dist Z P) ^ 2 ≤ (s + dist Z P) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hr_pos, hr_lt]) (by linarith) 2
      have hle : E (P - r_P • u) ≤ E x := by rw [hE, hE, hSZ_sq, hxZ_sq]; nlinarith
      linarith [hx.2.2]
    · exact Or.inl hgt
  have hcos34 : Real.cos (3 * Real.pi / 4) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin34 : 0 < Real.sin (3 * Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h54 : (5 * Real.pi / 4 : ℝ) = 2 * Real.pi - 3 * Real.pi / 4 := by ring
  have hY1 : circleParam P u r_P (3 * Real.pi / 4) ∈ U ∩ V₁ :=
    ⟨⟨hcirc (circleParam_mem_boundaryCircle hu hr_pos.le _),
      by rw [circleParam_inner_unit hu]; exact mul_neg_of_pos_of_neg hr_pos hcos34, hc_lo⟩,
      by change 0 < ⟪circleParam P u r_P (3 * Real.pi / 4) - P, planePerp u⟫
         rw [circleParam_inner_perp hu]; exact mul_pos hr_pos hsin34⟩
  have hY2 : circleParam P u r_P (5 * Real.pi / 4) ∈ U ∩ V₂ :=
    ⟨⟨hcirc (circleParam_mem_boundaryCircle hu hr_pos.le _),
      by rw [circleParam_inner_unit hu, h54, Real.cos_two_pi_sub]
         exact mul_neg_of_pos_of_neg hr_pos hcos34,
      by rw [quad_circleParam_eq hE hu hZ_sub, h54, Real.cos_two_pi_sub,
           ← quad_circleParam_eq hE hu hZ_sub]; exact hc_lo⟩,
      by change ⟪circleParam P u r_P (5 * Real.pi / 4) - P, planePerp u⟫ < 0
         rw [circleParam_inner_perp hu, h54, Real.sin_two_pi_sub]
         exact mul_neg_of_pos_of_neg hr_pos (neg_neg_of_pos hsin34)⟩
  rcases hpre V₁ V₂ hV₁ hV₂ hsub ⟨_, hY1⟩ ⟨_, hY2⟩ with ⟨x, _, h1, h2⟩
  change 0 < ⟪x - P, planePerp u⟫ at h1; change ⟪x - P, planePerp u⟫ < 0 at h2; linarith

private lemma quad_circle_min_nhds_downward
    {E : Plane → ℝ} {Z P Q₁ Q₂ u : Plane}
    {k c₀ R_A R_B R_C r_A r_B r_C r_P r₁ r₂ : ℝ} {A B C : Plane}
    (hk : 0 < k) (hE : ∀ x, E x = k * ‖x - Z‖ ^ 2 + c₀)
    (hr_pos : 0 < r_P) (hr_lt : r_P < dist Z P) (hu : ‖u‖ = 1) (hZ_sub : Z - P = dist Z P • u)
    (hRA : dist P A + r_P < R_A) (hRB : dist P B + r_P < R_B) (hRC : dist P C + r_P < R_C)
    (hsep1 : r_P + r₁ < dist P Q₁) (hsep2 : r_P + r₂ < dist P Q₂)
    (hr_mem : ∀ x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C, r_P ≤ dist x P)
    (hW_of : ∀ y : Plane, dist y A < R_A → dist y B < R_B → dist y C < R_C →
      r_P ≤ dist y P → r₁ ≤ dist y Q₁ → r₂ ≤ dist y Q₂ →
      y ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) :
    ∃ δ > 0, ∀ x ∈ Metric.ball (P + r_P • u) δ ∩
        threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C,
      ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        x + t • u ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C ∧ E (x + t • u) < E x := by
  let N := P + r_P • u
  let δ₀ := min (min (R_A - (dist P A + r_P)) (min (R_B - (dist P B + r_P))
    (R_C - (dist P C + r_P)))) (min (dist P Q₁ - (r_P + r₁)) (dist P Q₂ - (r_P + r₂)))
  have hδ₀ : 0 < δ₀ := by simp only [δ₀, lt_min_iff, sub_pos]; exact ⟨⟨hRA, hRB, hRC⟩, hsep1, hsep2⟩
  let δ := min (δ₀ / 2) (min (r_P / 2) ((dist Z P - r_P) / 2))
  have hδ_lt_r : δ ≤ r_P / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_lt_Z : δ ≤ (dist Z P - r_P) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min (half_pos hδ₀) (lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hr_lt))),
    fun x hx t ht ↦ ?_⟩
  have hxt_P : dist (x + t • u) P < r_P + δ₀ := by
    have hle : ‖(x + t • u) - P‖ ≤ ‖x - N‖ + ‖(r_P + t) • u‖ :=
      (show x + t • u - P = (x - N) + (r_P + t) • u by dsimp [N]; module) ▸ norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos hr_pos ht.1), hu, mul_one,
      ← dist_eq_norm, ← dist_eq_norm] at hle
    linarith [Metric.mem_ball.mp hx.1, ht.2, (min_le_left _ _ : δ ≤ δ₀ / 2)]
  have hxN_cs : |⟪x - N, u⟫| ≤ dist x N :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [hu, mul_one, dist_eq_norm])
  have hx_dot_P : r_P / 2 < ⟪x - P, u⟫ := by
    rw [show x - P = r_P • u + (x - N) by dsimp [N]; abel, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    linarith [Metric.mem_ball.mp hx.1, (abs_le.mp hxN_cs).1]
  have hx_dot_Z : ⟪x - Z, u⟫ < -(dist Z P - r_P) / 2 := by
    rw [show x - Z = -(dist Z P - r_P) • u + (x - N) by
        rw [show x - Z = (x - N) + (r_P • u - (Z - P)) by dsimp [N]; abel, hZ_sub]; module,
      inner_add_left, neg_smul, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    linarith [Metric.mem_ball.mp hx.1, (abs_le.mp hxN_cs).2]
  have hnorm_P_gt : r_P ≤ dist (x + t • u) P := by
    have hsq : r_P ^ 2 < ‖(x + t • u) - P‖ ^ 2 := by
      rw [show x + t • u - P = (x - P) + t • u by abel, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht.1, hu, mul_one, real_inner_smul_right]
      nlinarith [ht.1, pow_le_pow_left₀ hr_pos.le (dist_eq_norm x P ▸ hr_mem x hx.2) 2]
    rw [dist_eq_norm]; nlinarith [norm_nonneg (x + t • u - P)]
  have ⟨h1, h2, h3, h4, h5⟩ : δ₀ ≤ R_A - (dist P A + r_P) ∧ δ₀ ≤ R_B - (dist P B + r_P) ∧
      δ₀ ≤ R_C - (dist P C + r_P) ∧ δ₀ ≤ dist P Q₁ - (r_P + r₁) ∧
      δ₀ ≤ dist P Q₂ - (r_P + r₂) := by simp [δ₀, min_le_iff]
  refine ⟨hW_of _ (by linarith [dist_triangle (x + t • u) P A])
    (by linarith [dist_triangle (x + t • u) P B]) (by linarith [dist_triangle (x + t • u) P C])
    hnorm_P_gt (by linarith [dist_triangle P (x + t • u) Q₁, dist_comm P (x + t • u)])
    (by linarith [dist_triangle P (x + t • u) Q₂, dist_comm P (x + t • u)]), ?_⟩
  rw [hE, hE]
  have hsq_lt : ‖(x + t • u) - Z‖ ^ 2 < ‖x - Z‖ ^ 2 := by
    rw [show x + t • u - Z = (x - Z) + t • u by abel, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht.1, hu, mul_one, real_inner_smul_right]
    nlinarith [ht.1, ht.2]
  linarith [mul_lt_mul_of_pos_left hsq_lt hk]

private lemma hole_one_foot_prop2
    {A B C P Q₁ Q₂ : Plane} {α β γ R_A R_B R_C r_A r_B r_C r_P r₁ r₂ : ℝ}
    (hsum : 0 < α + β + γ) (hr_pos : 0 < r_P)
    (hr_lt : r_P < dist (weightedBarycenter A B C α β γ) P)
    (hRA : dist P A + r_P < R_A) (hRB : dist P B + r_P < R_B) (hRC : dist P C + r_P < R_C)
    (hsep1 : r_P + r₁ < dist P Q₁) (hsep2 : r_P + r₂ < dist P Q₂)
    (hcirc : boundaryCircle P r_P ⊆ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C)
    (hr_mem : ∀ x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C, r_P ≤ dist x P)
    (hW_of : ∀ y : Plane, dist y A < R_A → dist y B < R_B → dist y C < R_C →
      r_P ≤ dist y P → r₁ ≤ dist y Q₁ → r₂ ≤ dist y Q₂ →
      y ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) :
    let Z := weightedBarycenter A B C α β γ
    let W₂ := threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C
    let S := circleOppRayPoint P Z r_P; let N := circleRayPoint P Z r_P
    let u := (dist Z P)⁻¹ • (Z - P)
    S ∈ boundaryCircle P r_P ∩ W₂ ∧
    deriv (deriv (fun t ↦ weightedHookeEnergy A B C α β γ (circleParam P u r_P t))) Real.pi < 0 ∧
    0 < fderiv ℝ (weightedHookeEnergy A B C α β γ) S (-u) ∧
    (∀ c : ℝ,
      weightedHookeEnergy A B C α β γ (circleParam P u r_P (3 * Real.pi / 4)) ≤ c →
      c < weightedHookeEnergy A B C α β γ S →
      ¬ IsPreconnected {x : Plane | x ∈ W₂ ∧ ⟪x - P, u⟫ < 0 ∧
        weightedHookeEnergy A B C α β γ x ≤ c}) ∧
    N ∈ boundaryCircle P r_P ∩ W₂ ∧
    0 < deriv (deriv (fun t ↦ weightedHookeEnergy A B C α β γ (circleParam P u r_P t))) 0 ∧
    fderiv ℝ (weightedHookeEnergy A B C α β γ) N u < 0 ∧
    ∃ δ > 0, ∀ x ∈ Metric.ball N δ ∩ W₂, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      x + t • u ∈ W₂ ∧
      weightedHookeEnergy A B C α β γ (x + t • u) < weightedHookeEnergy A B C α β γ x := by
  intro Z W₂ S N u
  have hZP : Z ≠ P := dist_pos.mp (lt_trans hr_pos hr_lt); have hu : ‖u‖ = 1 := unit_ray_norm hZP
  have hZ_sub : Z - P = dist Z P • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hZP), one_smul]
  have hS_eq : S = P - r_P • u := by
    dsimp [S, u]; rw [circleOppRayPoint_def, smul_smul, div_eq_mul_inv]
  have hN_eq : N = P + r_P • u := by
    dsimp [N, u]; rw [circleRayPoint_def, smul_smul, div_eq_mul_inv]
  have hE : ∀ x, weightedHookeEnergy A B C α β γ x =
      (α + β + γ) * ‖x - Z‖ ^ 2 + weightedHookeEnergy A B C α β γ Z :=
    fun x ↦ weightedHookeEnergy_eq_weightedBarycenter A B C x hsum.ne'
  have hrad := quad_radial_fderiv_signs hsum
    (fun x ↦ (hasFDerivAt_weightedHookeEnergy A B C x hsum.ne').fderiv) hr_pos hr_lt hu hZ_sub
  have h2_pi :=
    (hasDerivAt_deriv_weightedHookeEnergy_circleParam A B C P hsum.ne' hZP r_P Real.pi).deriv
  have h2_0 := (hasDerivAt_deriv_weightedHookeEnergy_circleParam A B C P hsum.ne' hZP r_P 0).deriv
  rw [Real.cos_pi] at h2_pi; rw [Real.cos_zero, mul_one] at h2_0
  have hpos_d := mul_pos (mul_pos (mul_pos two_pos hsum) hr_pos) (dist_pos.mpr hZP)
  refine ⟨⟨circleOppRayPoint_mem_boundaryCircle hr_pos.le hZP,
      hcirc (circleOppRayPoint_mem_boundaryCircle hr_pos.le hZP)⟩,
    by rw [h2_pi]; linarith, hS_eq ▸ hrad.1,
    fun c hc1 hc2 ↦ quad_circle_saddle_sublevel_split W₂ hsum hE hr_pos hr_lt hu hZ_sub hcirc
      hr_mem hc1 (hS_eq ▸ hc2),
    ⟨circleRayPoint_mem_boundaryCircle hr_pos.le hZP,
      hcirc (circleRayPoint_mem_boundaryCircle hr_pos.le hZP)⟩,
    by rw [h2_0]; exact hpos_d, hN_eq ▸ hrad.2, hN_eq ▸
    quad_circle_min_nhds_downward hsum hE hr_pos hr_lt hu hZ_sub hRA hRB hRC hsep1 hsep2 hr_mem
      hW_of⟩

/-- Weighted Proposition 2: under `ThreeHoleHypothesis` for
`Z = weightedBarycenter A B C α β γ` (`0 < α + β + γ`), `Z` is the strict global minimum in the
interior of `W₂`, all three hole boundary circles lie in `W₂`, each outer ray intersection
`circleOppRayPoint P Z r_P` is a boundary saddle, and each inner ray intersection
`circleRayPoint P Z r_P` is a tangential minimum with a uniformly downward-feasible inward
direction. -/
theorem prop2_weighted_threeHoleWorkspace
    {A B C : Plane} {α β γ R_A R_B R_C r_A r_B r_C : ℝ} (hsum : 0 < α + β + γ)
    (hH : ThreeHoleHypothesis A B C (weightedBarycenter A B C α β γ)
      R_A R_B R_C r_A r_B r_C) :
    let Z := weightedBarycenter A B C α β γ
    let W₂ := threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C
    Z ∈ interior W₂ ∧
    (∀ x ∈ W₂, x ≠ Z →
      weightedHookeEnergy A B C α β γ Z < weightedHookeEnergy A B C α β γ x) ∧
    (boundaryCircle A r_A ⊆ W₂ ∧ boundaryCircle B r_B ⊆ W₂ ∧ boundaryCircle C r_C ⊆ W₂) ∧
    (∀ (P : Plane) (r_P : ℝ),
      (P = A ∧ r_P = r_A) ∨ (P = B ∧ r_P = r_B) ∨ (P = C ∧ r_P = r_C) →
      let S := circleOppRayPoint P Z r_P; let N := circleRayPoint P Z r_P
      let u := (dist Z P)⁻¹ • (Z - P)
      S ∈ boundaryCircle P r_P ∩ W₂ ∧
      deriv (deriv (fun t ↦ weightedHookeEnergy A B C α β γ (circleParam P u r_P t))) Real.pi < 0 ∧
      0 < fderiv ℝ (weightedHookeEnergy A B C α β γ) S (-u) ∧
      (∀ c : ℝ,
        weightedHookeEnergy A B C α β γ (circleParam P u r_P (3 * Real.pi / 4)) ≤ c →
        c < weightedHookeEnergy A B C α β γ S →
        ¬ IsPreconnected {x : Plane | x ∈ W₂ ∧ ⟪x - P, u⟫ < 0 ∧
          weightedHookeEnergy A B C α β γ x ≤ c}) ∧
      N ∈ boundaryCircle P r_P ∩ W₂ ∧
      0 < deriv (deriv (fun t ↦ weightedHookeEnergy A B C α β γ (circleParam P u r_P t))) 0 ∧
      fderiv ℝ (weightedHookeEnergy A B C α β γ) N u < 0 ∧
      ∃ δ > 0, ∀ x ∈ Metric.ball N δ ∩ W₂, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        x + t • u ∈ W₂ ∧
        weightedHookeEnergy A B C α β γ (x + t • u) < weightedHookeEnergy A B C α β γ x) := by
  intro Z W₂; have hcircs := hH.boundaryCircles_subset_workspace
  refine ⟨hH.center_mem_interior_workspace, fun x _ hne ↦ ?_, hcircs, ?_⟩
  · rw [weightedHookeEnergy_eq_weightedBarycenter A B C x hsum.ne']
    linarith [mul_pos hsum (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
  · rintro P r_P (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hole_one_foot_prop2 hsum hH.rA_pos hH.rA_lt_dist_ZA
        (by simpa [dist_self] using hH.rA_lt_dist_ZA.trans hH.dist_ZA_lt)
        hH.holeA_in_B hH.holeA_in_C hH.holes_disjoint_AB
        (by rw [dist_comm, add_comm]; exact hH.holes_disjoint_CA) hcircs.1
        (fun x hx ↦ (mem_threeHoleWorkspace_iff.mp hx).1)
        fun y hy1 hy2 hy3 hr1 hr2 hr3 ↦ mem_threeHoleWorkspace_iff.mpr ⟨hr1, hy1.le, hr2, hy2.le,
          hr3, hy3.le⟩
    · exact hole_one_foot_prop2 hsum hH.rB_pos hH.rB_lt_dist_ZB
        hH.holeB_in_A (by simpa [dist_self] using hH.rB_lt_dist_ZB.trans hH.dist_ZB_lt)
        hH.holeB_in_C (by rw [dist_comm, add_comm]; exact hH.holes_disjoint_AB)
        hH.holes_disjoint_BC hcircs.2.1 (fun x hx ↦ (mem_threeHoleWorkspace_iff.mp hx).2.2.1)
        fun y hy1 hy2 hy3 hr1 hr2 hr3 ↦ mem_threeHoleWorkspace_iff.mpr ⟨hr2, hy1.le, hr1, hy2.le,
          hr3, hy3.le⟩
    · exact hole_one_foot_prop2 hsum hH.rC_pos hH.rC_lt_dist_ZC
        hH.holeC_in_A hH.holeC_in_B
        (by simpa [dist_self] using hH.rC_lt_dist_ZC.trans hH.dist_ZC_lt)
        hH.holes_disjoint_CA (by rw [dist_comm, add_comm]; exact hH.holes_disjoint_BC) hcircs.2.2
        (fun x hx ↦ (mem_threeHoleWorkspace_iff.mp hx).2.2.2.2.1)
        fun y hy1 hy2 hy3 hr1 hr2 hr3 ↦ mem_threeHoleWorkspace_iff.mpr ⟨hr2, hy1.le, hr3, hy2.le,
          hr1, hy3.le⟩

/-- Proposition 2: unweighted specialization on `threeHoleWorkspace`. -/
theorem prop2_threeHoleWorkspace
    {A B C : Plane} {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C (centroid A B C) R_A R_B R_C r_A r_B r_C) :
    let Z := centroid A B C; let W₂ := threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C
    Z ∈ interior W₂ ∧
    (∀ x ∈ W₂, x ≠ Z → hookeEnergy A B C Z < hookeEnergy A B C x) ∧
    (boundaryCircle A r_A ⊆ W₂ ∧ boundaryCircle B r_B ⊆ W₂ ∧ boundaryCircle C r_C ⊆ W₂) ∧
    (∀ (P : Plane) (r_P : ℝ),
      (P = A ∧ r_P = r_A) ∨ (P = B ∧ r_P = r_B) ∨ (P = C ∧ r_P = r_C) →
      let S := circleOppRayPoint P Z r_P; let N := circleRayPoint P Z r_P
      let u := (dist Z P)⁻¹ • (Z - P)
      S ∈ boundaryCircle P r_P ∩ W₂ ∧
      deriv (deriv (fun t ↦ hookeEnergy A B C (circleParam P u r_P t))) Real.pi < 0 ∧
      0 < fderiv ℝ (hookeEnergy A B C) S (-u) ∧
      (∀ c : ℝ,
        hookeEnergy A B C (circleParam P u r_P (3 * Real.pi / 4)) ≤ c →
        c < hookeEnergy A B C S →
        ¬ IsPreconnected {x : Plane | x ∈ W₂ ∧ ⟪x - P, u⟫ < 0 ∧ hookeEnergy A B C x ≤ c}) ∧
      N ∈ boundaryCircle P r_P ∩ W₂ ∧
      0 < deriv (deriv (fun t ↦ hookeEnergy A B C (circleParam P u r_P t))) 0 ∧
      fderiv ℝ (hookeEnergy A B C) N u < 0 ∧
      ∃ δ > 0, ∀ x ∈ Metric.ball N δ ∩ W₂, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        x + t • u ∈ W₂ ∧ hookeEnergy A B C (x + t • u) < hookeEnergy A B C x) := by
  have h := prop2_weighted_threeHoleWorkspace (α := 1) (β := 1) (γ := 1) (by norm_num) (by simpa)
  simp_rw [weighted_one_fun, weightedBarycenter_one] at h; exact h

/-! ### Section 5: Remark 1 — Gradient Flow, Conflict Rays & Visibility Points -/

/-- Negative gradient vector field $-\nabla H_{\alpha,\beta,\gamma}(x)$. -/
@[expose] noncomputable def negWeightedHookeGrad (A B C : Plane) (α β γ : ℝ) (x : Plane) : Plane :=
  -(2 * (α + β + γ)) • (x - weightedBarycenter A B C α β γ)

/-- Negative gradient vector field $-\nabla H(x) = -6(x - Z)$ of the unweighted Hooke energy. -/
@[expose] noncomputable def negHookeGrad (A B C x : Plane) : Plane :=
  -(6 : ℝ) • (x - centroid A B C)

/-- Exact integral curve $Z + e^{-2(\alpha+\beta+\gamma)t}(x_0 - Z)$ of
$-\nabla H_{\alpha,\beta,\gamma}$. -/
@[expose] noncomputable def weightedHookeFlow (A B C : Plane) (α β γ : ℝ)
    (x₀ : Plane) (t : ℝ) : Plane :=
  weightedBarycenter A B C α β γ +
    Real.exp (-(2 * (α + β + γ)) * t) • (x₀ - weightedBarycenter A B C α β γ)

/-- Exact integral curve $Z + e^{-6t}(x_0 - Z)$ of $-\nabla H$. -/
@[expose] noncomputable def hookeFlow (A B C x₀ : Plane) (t : ℝ) : Plane :=
  centroid A B C + Real.exp (-6 * t) • (x₀ - centroid A B C)

/-- Unweighted `hookeFlow` agrees with `weightedHookeFlow` for unit weights. -/
@[simp] theorem weightedHookeFlow_one (A B C x₀ : Plane) (t : ℝ) :
    weightedHookeFlow A B C 1 1 1 x₀ t = hookeFlow A B C x₀ t := by
  simp only [weightedHookeFlow, hookeFlow, weightedBarycenter_one]; norm_num

/-- `negWeightedHookeGrad` represents `-fderiv ℝ (weightedHookeEnergy A B C α β γ) x`. -/
theorem inner_negWeightedHookeGrad (A B C x v : Plane) {α β γ : ℝ} (hsum : α + β + γ ≠ 0) :
    ⟪negWeightedHookeGrad A B C α β γ x, v⟫ =
      -fderiv ℝ (weightedHookeEnergy A B C α β γ) x v := by
  rw [(hasFDerivAt_weightedHookeEnergy A B C x hsum).fderiv, negWeightedHookeGrad, smul_apply,
    innerSL_apply_apply, smul_eq_mul, neg_smul, inner_neg_left, real_inner_smul_left]

/-- `weightedHookeFlow` solves $\gamma'(t) = -\nabla H_{\alpha,\beta,\gamma}(\gamma(t))$. -/
theorem hasDerivAt_weightedHookeFlow (A B C : Plane) (α β γ : ℝ) (x₀ : Plane) (t : ℝ) :
    HasDerivAt (weightedHookeFlow A B C α β γ x₀)
      (negWeightedHookeGrad A B C α β γ (weightedHookeFlow A B C α β γ x₀ t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * (α + β + γ)) * s) (-(2 * (α + β + γ))) t := by
    simpa using (hasDerivAt_id t).const_mul (-(2 * (α + β + γ)))
  refine ((hlin.exp.smul_const (x₀ - weightedBarycenter A B C α β γ)).const_add
    (weightedBarycenter A B C α β γ)).congr_deriv ?_
  simp [negWeightedHookeGrad, weightedHookeFlow, smul_smul, mul_comm]

/-- Uniqueness of integral curves of `negWeightedHookeGrad`. -/
theorem weightedHookeFlow_unique {A B C : Plane} {α β γ : ℝ} {x₀ : Plane} {γ_curve : ℝ → Plane}
    (h0 : γ_curve 0 = x₀)
    (hode : ∀ t : ℝ, HasDerivAt γ_curve (negWeightedHookeGrad A B C α β γ (γ_curve t)) t) :
    γ_curve = weightedHookeFlow A B C α β γ x₀ := by
  let Z := weightedBarycenter A B C α β γ; let k := 2 * (α + β + γ)
  let ψ : ℝ → Plane := fun t ↦ Real.exp (k * t) • (γ_curve t - Z)
  have hψ : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k t := by simpa using (hasDerivAt_id t).const_mul k
    have hsub : HasDerivAt (fun s : ℝ ↦ γ_curve s - Z) (-k • (γ_curve t - Z)) t := by
      simpa [negWeightedHookeGrad, k, Z] using (hode t).sub_const Z
    convert hlin.exp.smul hsub using 1; simp [smul_smul, mul_comm]
  have hconst := fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hψ s).differentiableAt)
    (fun s ↦ (hψ s).deriv) t 0
  funext t; have ht := congrArg (Real.exp (-k * t) • ·) (hconst t)
  simp only [ψ, mul_zero, Real.exp_zero, one_smul, h0, smul_smul, ← Real.exp_add] at ht
  rw [show -k * t + k * t = 0 by ring, Real.exp_zero, one_smul] at ht
  rw [show γ_curve t = Z + (γ_curve t - Z) by abel, ht]; rfl

/-- `weightedHookeFlow` converges to `Z` as `t → +∞` when `0 < α + β + γ`. -/
theorem tendsto_weightedHookeFlow (A B C : Plane) {α β γ : ℝ} (hsum : 0 < α + β + γ)
    (x₀ : Plane) :
    Filter.Tendsto (weightedHookeFlow A B C α β γ x₀) Filter.atTop
      (nhds (weightedBarycenter A B C α β γ)) := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -(2 * (α + β + γ)) * t) Filter.atTop Filter.atBot := by
    simpa [mul_comm] using
      Filter.Tendsto.atTop_mul_const_of_neg (by linarith : -(2 * (α + β + γ)) < 0) Filter.tendsto_id
  have hadd : Filter.Tendsto (weightedHookeFlow A B C α β γ x₀) Filter.atTop
      (nhds (weightedBarycenter A B C α β γ +
        (0 : ℝ) • (x₀ - weightedBarycenter A B C α β γ))) :=
    (tendsto_const_nhds (x := weightedBarycenter A B C α β γ)).add
      ((Real.tendsto_exp_atBot.comp hlin).smul_const (x₀ - weightedBarycenter A B C α β γ))
  simpa only [zero_smul, add_zero] using hadd

/-- A negative-gradient trajectory in `W₂` stays in `W₂` for `t ≥ 0` iff it avoids all 3 open
holes. -/
theorem weightedHookeFlow_mem_threeHoleWorkspace_iff
    {A B C : Plane} {α β γ R_A R_B R_C r_A r_B r_C : ℝ} (hsum : 0 < α + β + γ)
    (hH : ThreeHoleHypothesis A B C (weightedBarycenter A B C α β γ) R_A R_B R_C r_A r_B r_C)
    {x₀ : Plane} (hx₀ : x₀ ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) :
    (∀ t : ℝ, 0 ≤ t →
      weightedHookeFlow A B C α β γ x₀ t ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) ↔
    (∀ t : ℝ, 0 ≤ t →
      weightedHookeFlow A B C α β γ x₀ t ∉ openDisc A r_A ∪ openDisc B r_B ∪ openDisc C r_C) := by
  let Z := weightedBarycenter A B C α β γ
  have hZW : Z ∈ maxDiscWorkspace A B C R_A R_B R_C :=
    mem_maxDiscWorkspace_iff.mpr ⟨hH.dist_ZA_lt.le, hH.dist_ZB_lt.le, hH.dist_ZC_lt.le⟩
  have hxM : x₀ ∈ maxDiscWorkspace A B C R_A R_B R_C := by
    rw [mem_threeHoleWorkspace_iff] at hx₀
    exact mem_maxDiscWorkspace_iff.mpr ⟨hx₀.2.1, hx₀.2.2.2.1, hx₀.2.2.2.2.2⟩
  refine ⟨fun h t ht hbad ↦ ?_, fun h t ht ↦ ?_⟩
  · have hmem := mem_threeHoleWorkspace_iff.mp (h t ht)
    simp only [Set.mem_union, mem_openDisc_iff] at hbad
    rcases hbad with (hA | hB) | hC <;> linarith
  · have hlam_le : Real.exp (-(2 * (α + β + γ)) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hflowM := mem_maxDiscWorkspace_iff.mp
      ((show weightedHookeFlow A B C α β γ x₀ t = (1 - Real.exp (-(2 * (α + β + γ)) * t)) • Z +
        Real.exp (-(2 * (α + β + γ)) * t) • x₀ by dsimp [weightedHookeFlow]; module) ▸
      convex_maxDiscWorkspace A B C R_A R_B R_C hZW hxM
        (sub_nonneg.mpr hlam_le) (Real.exp_pos _).le (by ring))
    have havoid := h t ht; simp only [Set.mem_union, mem_openDisc_iff, not_or, not_lt] at havoid
    exact mem_threeHoleWorkspace_iff.mpr
      ⟨havoid.1.1, hflowM.1, havoid.1.2, hflowM.2.1, havoid.2, hflowM.2.2⟩

/-- Conflict ray behind hole `(P, r)` relative to `Z`. -/
@[expose] noncomputable def conflictRay (P Z : Plane) (r : ℝ) : Set Plane :=
  {x : Plane | ∃ s : ℝ, r ≤ s ∧ x = P - (s / dist Z P) • (Z - P)}

private lemma conflictRay_flow_rw {A B C P : Plane} {α β γ : ℝ}
    (hd : dist (weightedBarycenter A B C α β γ) P ≠ 0) (s t : ℝ) :
    weightedHookeFlow A B C α β γ (P - (s / dist (weightedBarycenter A B C α β γ) P) •
        (weightedBarycenter A B C α β γ - P)) t =
      P - ((Real.exp (-(2 * (α + β + γ)) * t) *
        (dist (weightedBarycenter A B C α β γ) P + s) -
          dist (weightedBarycenter A B C α β γ) P) /
        dist (weightedBarycenter A B C α β γ) P) • (weightedBarycenter A B C α β γ - P) := by
  let Z := weightedBarycenter A B C α β γ
  rw [weightedHookeFlow, show P - (s / dist Z P) • (Z - P) - Z = (-1 - s / dist Z P) • (Z - P) by
    module, smul_smul, show Z + (Real.exp (-(2 * (α + β + γ)) * t) *
      (-1 - s / dist Z P)) • (Z - P) = P - (-(1 + Real.exp (-(2 * (α + β + γ)) * t) *
      (-1 - s / dist Z P))) • (Z - P) by module]
  congr 2; dsimp [Z]; field_simp [hd]; ring

/-- Every point on `conflictRay P Z r` beyond `boundaryCircle P r` flows into
`circleOppRayPoint P Z r` and enters `openDisc P r`, and hitting `circleOppRayPoint P Z r` under
`weightedHookeFlow` characterizes `conflictRay P Z r`. -/
theorem conflictRay_flow_characterization
    {A B C P : Plane} {α β γ r : ℝ} (hsum : 0 < α + β + γ) (hr : 0 < r)
    (hrZ : r < dist (weightedBarycenter A B C α β γ) P) (x₀ : Plane) :
    (x₀ ∈ conflictRay P (weightedBarycenter A B C α β γ) r ↔
      ∃ t ≥ (0 : ℝ),
        weightedHookeFlow A B C α β γ x₀ t =
          circleOppRayPoint P (weightedBarycenter A B C α β γ) r) ∧
    (x₀ ∈ conflictRay P (weightedBarycenter A B C α β γ) r → r < dist x₀ P →
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
        weightedHookeFlow A B C α β γ x₀ t₁ =
          circleOppRayPoint P (weightedBarycenter A B C α β γ) r ∧
        ∀ t ∈ Set.Ioo t₁ t₂,
          weightedHookeFlow A B C α β γ x₀ t ∈ openDisc P r) := by
  let Z := weightedBarycenter A B C α β γ
  have hd_pos : 0 < dist Z P := lt_trans hr hrZ; have hd := hd_pos.ne'
  have hinv : 0 < (2 * (α + β + γ))⁻¹ := inv_pos.mpr (mul_pos two_pos hsum)
  have hhit_at : ∀ s : ℝ, 0 < dist Z P + s →
      weightedHookeFlow A B C α β γ (P - (s / dist Z P) • (Z - P))
        (-(2 * (α + β + γ))⁻¹ * Real.log ((dist Z P + r) / (dist Z P + s))) =
        circleOppRayPoint P Z r := fun s hs_pos ↦ by
    rw [conflictRay_flow_rw hd, show -(2 * (α + β + γ)) *
        (-(2 * (α + β + γ))⁻¹ * Real.log ((dist Z P + r) / (dist Z P + s))) =
        Real.log ((dist Z P + r) / (dist Z P + s)) by field_simp [hsum.ne'],
      Real.exp_log (div_pos (add_pos hd_pos hr) hs_pos), div_mul_cancel₀ _ hs_pos.ne',
      add_sub_cancel_left, circleOppRayPoint_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hq_pos : 0 < (dist Z P + r) / (dist Z P + s) := div_pos (add_pos hd_pos hr) (by linarith)
    have hlog := Real.log_nonpos hq_pos.le ((div_le_one (by linarith)).mpr (by linarith))
    exact ⟨_, by nlinarith, hhit_at s (by linarith)⟩
  · rintro ⟨t, ht, hhit⟩; dsimp [weightedHookeFlow] at hhit
    have hx_sub : x₀ - Z = Real.exp (2 * (α + β + γ) * t) • (circleOppRayPoint P Z r - Z) := by
      have h2 := congrArg (Real.exp (2 * (α + β + γ) * t) • ·) (eq_sub_of_add_eq' hhit)
      rwa [smul_smul, ← Real.exp_add, show 2 * (α + β + γ) * t + -(2 * (α + β + γ)) * t = 0
        by ring, Real.exp_zero, one_smul] at h2
    let s := Real.exp (2 * (α + β + γ) * t) * (dist Z P + r) - dist Z P
    have hexp_ge := Real.one_le_exp (by nlinarith : 0 ≤ 2 * (α + β + γ) * t)
    refine ⟨s, by dsimp [s]; nlinarith [add_pos hd_pos hr], ?_⟩
    rw [show x₀ = Z + (x₀ - Z) by abel, hx_sub, circleOppRayPoint_def,
      show P - (r / dist Z P) • (Z - P) - Z = (-1 - r / dist Z P) • (Z - P) by module,
      smul_smul, show Z + (Real.exp (2 * (α + β + γ) * t) * (-1 - r / dist Z P)) • (Z - P) =
        P - (-(1 + Real.exp (2 * (α + β + γ) * t) * (-1 - r / dist Z P))) • (Z - P) by module]
    dsimp [Z] at hd; congr 2; dsimp [s, Z]; field_simp [hd]; ring
  · rintro ⟨s, hs, rfl⟩ hdist_gt
    have hs_gt : r < s := by
      have hds : dist (P - (s / dist Z P) • (Z - P)) P = s := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by linarith) hd_pos.le), ← dist_eq_norm, div_mul_cancel₀ _ hd]
      linarith
    have hds_pos : 0 < dist Z P + s := by linarith
    let q₁ := (dist Z P + r) / (dist Z P + s); let q₂ := (dist Z P - r) / (dist Z P + s)
    have hq₁_pos : 0 < q₁ := div_pos (add_pos hd_pos hr) hds_pos
    have hq₂_pos : 0 < q₂ := div_pos (sub_pos.mpr hrZ) hds_pos
    let t₁ := -(2 * (α + β + γ))⁻¹ * Real.log q₁; let t₂ := -(2 * (α + β + γ))⁻¹ * Real.log q₂
    have ht₁_pos : 0 < t₁ := by
      have hlog := Real.log_neg hq₁_pos ((div_lt_one hds_pos).mpr (by linarith)); nlinarith
    have ht₁_lt_t₂ : t₁ < t₂ := by
      have hlog := Real.log_lt_log hq₂_pos
        (div_lt_div_of_pos_right (by linarith : dist Z P - r < dist Z P + r) hds_pos)
      nlinarith
    refine ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, hhit_at s hds_pos, fun t ht ↦ ?_⟩
    rw [mem_openDisc_iff, conflictRay_flow_rw hd, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm, abs_div, abs_of_pos hd_pos,
      div_mul_cancel₀ _ hd]
    have hlog_lo : Real.log q₂ < -(2 * (α + β + γ)) * t := by
      have hm := mul_lt_mul_of_pos_left ht.2 (mul_pos two_pos hsum)
      rw [show 2 * (α + β + γ) * t₂ = -Real.log q₂ by dsimp [t₂]; field_simp [hsum.ne']] at hm
      linarith
    have hlog_hi : -(2 * (α + β + γ)) * t < Real.log q₁ := by
      have hm := mul_lt_mul_of_pos_left ht.1 (mul_pos two_pos hsum)
      rw [show 2 * (α + β + γ) * t₁ = -Real.log q₁ by dsimp [t₁]; field_simp [hsum.ne']] at hm
      linarith
    have hnum_lo := (div_lt_iff₀ hds_pos).mp (Real.exp_log hq₂_pos ▸ Real.exp_lt_exp.mpr hlog_lo)
    have hnum_hi := (lt_div_iff₀ hds_pos).mp (Real.exp_log hq₁_pos ▸ Real.exp_lt_exp.mpr hlog_hi)
    change |Real.exp (-(2 * (α + β + γ)) * t) * (dist Z P + s) - dist Z P| < r
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Positive-orientation tangency ("visibility") point on `boundaryCircle P r` from `Z`. -/
@[expose] noncomputable def visibilityPointPos (P Z : Plane) (r : ℝ) : Plane :=
  circleParam P ((dist Z P)⁻¹ • (Z - P)) r (Real.arccos (r / dist Z P))

/-- Negative-orientation tangency ("visibility") point on `boundaryCircle P r` from `Z`. -/
@[expose] noncomputable def visibilityPointNeg (P Z : Plane) (r : ℝ) : Plane :=
  circleParam P ((dist Z P)⁻¹ • (Z - P)) r (-Real.arccos (r / dist Z P))

private lemma visibility_aux {P Z u : Plane} {r : ℝ} (hr : 0 < r) (hrZ : r < dist Z P)
    (hu : ‖u‖ = 1) (hZ_sub : Z - P = dist Z P • u) :
    let Yp := circleParam P u r (Real.arccos (r / dist Z P))
    let Yn := circleParam P u r (-Real.arccos (r / dist Z P))
    Yp ∈ boundaryCircle P r ∧ Yn ∈ boundaryCircle P r ∧ Yp ≠ Yn ∧
    ⟪Yp - Z, Yp - P⟫ = 0 ∧ ⟪Yn - Z, Yn - P⟫ = 0 ∧
    dist Yp Z = Real.sqrt (dist Z P ^ 2 - r ^ 2) ∧
    (∀ Y ∈ boundaryCircle P r, ⟪Y - Z, Y - P⟫ = 0 ↔ Y = Yp ∨ Y = Yn) ∧
    (∀ Y ∈ boundaryCircle P r,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ dist ((1 - t) • Y + t • Z) P) ↔ ⟪Y - Z, Y - P⟫ ≤ 0) := by
  intro Yp Yn; have hd_pos : 0 < dist Z P := lt_trans hr hrZ
  have hcos : Real.cos (Real.arccos (r / dist Z P)) = r / dist Z P :=
    Real.cos_arccos (by linarith [div_pos hr hd_pos]) ((div_le_one hd_pos).mpr hrZ.le)
  have hpos_r : 0 < 1 - (r / dist Z P) ^ 2 := by
    nlinarith [(div_lt_one hd_pos).mpr hrZ, div_pos hr hd_pos]
  have hsin_sq : Real.sin (Real.arccos (r / dist Z P)) ^ 2 = 1 - (r / dist Z P) ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt hpos_r.le]
  have hYP_sq : ∀ Y ∈ boundaryCircle P r, ‖Y - P‖ ^ 2 = r ^ 2 := fun Y hY ↦ by
    rw [← dist_eq_norm, mem_boundaryCircle_iff.mp hY]
  have horth_calc : ∀ Y ∈ boundaryCircle P r, ⟪Y - Z, Y - P⟫ = r ^ 2 - ⟪Y - P, Z - P⟫ := by
    intro Y hY; rw [show Y - Z = (Y - P) - (Z - P) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, hYP_sq Y hY, real_inner_comm (Z - P)]
  have hdot_param : ∀ θ : ℝ, ⟪circleParam P u r θ - P, Z - P⟫ = r * dist Z P * Real.cos θ :=
    fun θ ↦ by rw [hZ_sub, real_inner_smul_right, circleParam_inner_unit hu]; ring
  have horth_p : ∀ θ : ℝ, ⟪circleParam P u r θ - Z, circleParam P u r θ - P⟫ =
      r ^ 2 - r * dist Z P * Real.cos θ := fun θ ↦ by
    rw [horth_calc _ (circleParam_mem_boundaryCircle hu hr.le θ), hdot_param]
  have hYp_mem := circleParam_mem_boundaryCircle (P := P) hu hr.le (Real.arccos (r / dist Z P))
  have hYn_mem := circleParam_mem_boundaryCircle (P := P) hu hr.le (-Real.arccos (r / dist Z P))
  have hYp_orth : ⟪Yp - Z, Yp - P⟫ = 0 := by rw [horth_p, hcos]; field_simp [hd_pos.ne']; ring
  have hYn_orth : ⟪Yn - Z, Yn - P⟫ = 0 := by
    rw [horth_p, Real.cos_neg, hcos]; field_simp [hd_pos.ne']; ring
  have hYp_ne : Yp ≠ Yn := fun heq ↦ by
    have hdiff := congrArg (⟪· - P, planePerp u⟫) heq; dsimp only [Yp, Yn] at hdiff
    rw [circleParam_inner_perp hu, circleParam_inner_perp hu, Real.sin_neg] at hdiff
    linarith [mul_pos hr ((Real.sin_arccos _).symm ▸ Real.sqrt_pos.mpr hpos_r)]
  have hYp_dist : dist Yp Z = Real.sqrt (dist Z P ^ 2 - r ^ 2) := by
    have hsq : ‖Yp - Z‖ ^ 2 = dist Z P ^ 2 - r ^ 2 := by
      rw [norm_sub_sq_circle hYp_mem, hdot_param, hcos]; field_simp [hd_pos.ne']; ring
    rw [dist_eq_norm, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hYp_mem, hYn_mem, hYp_ne, hYp_orth, hYn_orth, hYp_dist, ?_, ?_⟩
  · intro Y hY; refine ⟨fun horth ↦ ?_, by rintro (rfl | rfl) <;> [exact hYp_orth; exact hYn_orth]⟩
    have hdot : ⟪Y - P, u⟫ = r ^ 2 / dist Z P := by
      have h0 : ⟪Y - P, Z - P⟫ = r ^ 2 := by linarith [horth_calc Y hY]
      rw [hZ_sub, real_inner_smul_right] at h0; exact (eq_div_iff hd_pos.ne').mpr (by linarith)
    have hdecomp := plane_decompose_ortho (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)) (Y - P)
    rw [hu, one_pow, div_one, div_one, hdot] at hdecomp
    have hw_sq : ⟪Y - P, planePerp u⟫ ^ 2 = (r * Real.sin (Real.arccos (r / dist Z P))) ^ 2 := by
      have hnorm_de := congrArg (‖·‖ ^ 2) hdecomp
      rw [unit_ortho_comb_norm_sq hu, hYP_sq Y hY] at hnorm_de
      rw [mul_pow, hsin_sq, show ⟪Y - P, planePerp u⟫ ^ 2 = r ^ 2 - (r ^ 2 / dist Z P) ^ 2 by
        linarith]; field_simp [hd_pos.ne']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hw | hw
    · left; refine sub_left_inj.mp (hdecomp.trans ?_)
      simp [Yp, circleParam_def, smul_add, smul_smul, hcos, hw,
        show r * (r / dist Z P) = r ^ 2 / dist Z P by ring]
    · right; refine sub_left_inj.mp (hdecomp.trans ?_)
      simp [Yn, circleParam_def, smul_add, smul_smul, hcos, hw,
        show r * (r / dist Z P) = r ^ 2 / dist Z P by ring]
  · intro Y hY
    have hquad : ∀ t : ℝ, ‖(1 - t) • Y + t • Z - P‖ ^ 2 =
        r ^ 2 - 2 * t * ⟪Y - Z, Y - P⟫ + t ^ 2 * ‖Y - Z‖ ^ 2 := fun t ↦ by
      rw [show (1 - t) • Y + t • Z - P = (Y - P) - t • (Y - Z) by module, norm_sub_sq_real,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hYP_sq Y hY,
        real_inner_comm (Y - P) (Y - Z)]; ring
    refine ⟨fun hvis ↦ ?_, fun hle t ht ↦ ?_⟩
    · by_contra hpos; push Not at hpos
      have hYZ_sq : 0 < ‖Y - Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos)
      let t := min (1 : ℝ) (⟪Y - Z, Y - P⟫ / ‖Y - Z‖ ^ 2)
      have ht0 : 0 < t := lt_min one_pos (div_pos hpos hYZ_sq)
      have hsq_le : r ^ 2 ≤ ‖(1 - t) • Y + t • Z - P‖ ^ 2 := by
        rw [← dist_eq_norm]; exact pow_le_pow_left₀ hr.le (hvis t ⟨ht0.le, min_le_left _ _⟩) 2
      have hmul := (le_div_iff₀ hYZ_sq).mp (min_le_right 1 (⟪Y - Z, Y - P⟫ / ‖Y - Z‖ ^ 2))
      rw [hquad] at hsq_le; nlinarith
    · have hsq : r ^ 2 ≤ ‖(1 - t) • Y + t • Z - P‖ ^ 2 := by
        rw [hquad]; nlinarith [ht.1, sq_nonneg (t * ‖Y - Z‖)]
      rw [dist_eq_norm]; nlinarith [norm_nonneg ((1 - t) • Y + t • Z - P)]

/-- Visibility / tangency analysis on `boundaryCircle P r` for `0 < r < dist Z P`. -/
theorem boundaryCircle_visibility_properties
    {P Z : Plane} {r : ℝ} (hr : 0 < r) (hrZ : r < dist Z P) :
    let Yp := visibilityPointPos P Z r; let Yn := visibilityPointNeg P Z r
    Yp ∈ boundaryCircle P r ∧ Yn ∈ boundaryCircle P r ∧ Yp ≠ Yn ∧
    ⟪Yp - Z, Yp - P⟫ = 0 ∧ ⟪Yn - Z, Yn - P⟫ = 0 ∧
    dist Yp Z = Real.sqrt (dist Z P ^ 2 - r ^ 2) ∧
    (∀ Y ∈ boundaryCircle P r, ⟪Y - Z, Y - P⟫ = 0 ↔ Y = Yp ∨ Y = Yn) ∧
    (∀ Y ∈ boundaryCircle P r,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ dist ((1 - t) • Y + t • Z) P) ↔ ⟪Y - Z, Y - P⟫ ≤ 0) :=
  visibility_aux hr hrZ (unit_ray_norm (dist_pos.mp (lt_trans hr hrZ)))
    (by rw [smul_smul, mul_inv_cancel₀ (lt_trans hr hrZ).ne', one_smul])

private lemma tangential_flow_aux (A B C P u : Plane) {α β γ r θ : ℝ} (hu : ‖u‖ = 1)
    (hZ_sub : weightedBarycenter A B C α β γ - P = dist (weightedBarycenter A B C α β γ) P • u) :
    ⟪negWeightedHookeGrad A B C α β γ (circleParam P u r θ),
      -Real.sin θ • u + Real.cos θ • planePerp u⟫ =
      -(2 * (α + β + γ) * dist (weightedBarycenter A B C α β γ) P * Real.sin θ) := by
  have hsub : circleParam P u r θ - weightedBarycenter A B C α β γ =
      (r * Real.cos θ - dist (weightedBarycenter A B C α β γ) P) • u +
      (r * Real.sin θ) • planePerp u := by
    rw [circleParam_def, show P + r • (Real.cos θ • u + Real.sin θ • planePerp u) -
      weightedBarycenter A B C α β γ = r • (Real.cos θ • u + Real.sin θ • planePerp u) -
      (weightedBarycenter A B C α β γ - P) by abel, hZ_sub]; module
  rw [negWeightedHookeGrad, neg_smul, inner_neg_left, real_inner_smul_left, hsub]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_planePerp_self, inner_planePerp_right, real_inner_self_eq_norm_sq, norm_planePerp, hu,
    one_pow]; ring

/-- Tangential projection of `negWeightedHookeGrad` along `circleParam P u r θ` flows away from
`circleOppRayPoint` (`θ = ±π`) toward the visibility points (`±arccos (r / dist Z P)`). -/
theorem circleParam_tangential_flow_eq
    (A B C P : Plane) {α β γ r θ : ℝ} (hZP : weightedBarycenter A B C α β γ ≠ P) :
    let Z := weightedBarycenter A B C α β γ; let u := (dist Z P)⁻¹ • (Z - P)
    let T := -Real.sin θ • u + Real.cos θ • planePerp u
    ⟪negWeightedHookeGrad A B C α β γ (circleParam P u r θ), T⟫ =
      -(2 * (α + β + γ) * dist Z P * Real.sin θ) :=
  tangential_flow_aux A B C P _ (unit_ray_norm hZP)
    (by rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hZP), one_smul])

/-! ### Section 6: Explicit Rational Non-Vacuity Witness -/

/-- Explicit rational witness vertex `A = (-4, 0)`. -/
@[expose] noncomputable def witnessA : Plane := WithLp.toLp 2 ![-4, 0]
/-- Explicit rational witness vertex `B = (4, 0)`. -/
@[expose] noncomputable def witnessB : Plane := WithLp.toLp 2 ![4, 0]
/-- Explicit rational witness vertex `C = (0, 3)`. -/
@[expose] noncomputable def witnessC : Plane := WithLp.toLp 2 ![0, 3]

/-- Exact centroid `(0, 1)` of `(witnessA, witnessB, witnessC)`. -/
theorem centroid_witness_eq :
    centroid witnessA witnessB witnessC = WithLp.toLp 2 ![0, 1] := by
  rw [centroid_def, plane_ext_iff]
  simp only [witnessA, witnessB, witnessC, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; norm_num

private lemma dist_lt_of_sq_lt (x y : Plane) {R : ℝ} (hR : 0 ≤ R)
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 < R ^ 2) : dist x y < R := by
  have hsq : dist x y ^ 2 < R ^ 2 := by rw [dist_eq_norm, plane_norm_sq_eq]; simpa using h
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma lt_dist_of_lt_sq (x y : Plane) {r : ℝ} (hr : 0 ≤ r)
    (h : r ^ 2 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) : r < dist x y := by
  have hsq : r ^ 2 < dist x y ^ 2 := by rw [dist_eq_norm, plane_norm_sq_eq]; simpa using h
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Non-vacuity witness: `A = (-4, 0), B = (4, 0), C = (0, 3), R = 10, r = 1` satisfies
`ThreeHoleHypothesis` at the centroid `Z = (0, 1)`. -/
theorem witness_threeHoleHypothesis :
    ThreeHoleHypothesis witnessA witnessB witnessC (centroid witnessA witnessB witnessC)
      10 10 10 1 1 1 := by
  rw [centroid_witness_eq]
  have hAB : dist witnessA witnessB < 9 :=
    dist_lt_of_sq_lt _ _ (by norm_num) (by simp [witnessA, witnessB]; norm_num)
  have hAC : dist witnessA witnessC < 9 :=
    dist_lt_of_sq_lt _ _ (by norm_num) (by simp [witnessA, witnessC]; norm_num)
  have hBC : dist witnessB witnessC < 9 :=
    dist_lt_of_sq_lt _ _ (by norm_num) (by simp [witnessB, witnessC]; norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num,
    dist_lt_of_sq_lt _ witnessA (by norm_num) (by simp [witnessA]; norm_num),
    dist_lt_of_sq_lt _ witnessB (by norm_num) (by simp [witnessB]; norm_num),
    dist_lt_of_sq_lt _ witnessC (by norm_num) (by simp [witnessC]; norm_num),
    lt_dist_of_lt_sq _ witnessA (by norm_num) (by simp [witnessA]),
    lt_dist_of_lt_sq _ witnessB (by norm_num) (by simp [witnessB]),
    lt_dist_of_lt_sq _ witnessC (by norm_num) (by simp [witnessC]; norm_num),
    lt_dist_of_lt_sq witnessA witnessB (by norm_num) (by simp [witnessA, witnessB]; norm_num),
    lt_dist_of_lt_sq witnessB witnessC (by norm_num) (by simp [witnessB, witnessC]; norm_num),
    lt_dist_of_lt_sq witnessC witnessA (by norm_num) (by simp [witnessC, witnessA]; norm_num),
    by linarith, by linarith, by rw [dist_comm]; linarith, by linarith,
    by rw [dist_comm]; linarith, by rw [dist_comm]; linarith⟩

/-- Weighted non-vacuity witness: asymmetric positive weights `(2, 2, 1)` also satisfy
`ThreeHoleHypothesis` for `witnessA, witnessB, witnessC` with `R = 10, r = 1`. -/
theorem witness_weighted_threeHoleHypothesis :
    ThreeHoleHypothesis witnessA witnessB witnessC
      (weightedBarycenter witnessA witnessB witnessC 2 2 1) 10 10 10 1 1 1 := by
  have hZ : weightedBarycenter witnessA witnessB witnessC 2 2 1 = WithLp.toLp 2 ![0, 3 / 5] := by
    rw [weightedBarycenter_def, plane_ext_iff]
    simp only [witnessA, witnessB, witnessC, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; norm_num
  rw [hZ]
  have hW := witness_threeHoleHypothesis
  exact ⟨by norm_num, by norm_num, by norm_num,
    dist_lt_of_sq_lt _ witnessA (by norm_num) (by simp [witnessA]; norm_num),
    dist_lt_of_sq_lt _ witnessB (by norm_num) (by simp [witnessB]; norm_num),
    dist_lt_of_sq_lt _ witnessC (by norm_num) (by simp [witnessC]; norm_num),
    lt_dist_of_lt_sq _ witnessA (by norm_num) (by simp [witnessA]; norm_num),
    lt_dist_of_lt_sq _ witnessB (by norm_num) (by simp [witnessB]; norm_num),
    lt_dist_of_lt_sq _ witnessC (by norm_num) (by simp [witnessC]; norm_num),
    hW.holes_disjoint_AB, hW.holes_disjoint_BC, hW.holes_disjoint_CA, hW.holeA_in_B,
    hW.holeA_in_C, hW.holeB_in_A, hW.holeB_in_C, hW.holeC_in_A, hW.holeC_in_B⟩

end Papers.arxiv_2301_09314
