module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Aaron D. Ames, "Intermittent
   Safety Filters for Event-Triggered Safety Maneuvers with Application to Satellite Orbit
   Transfers", arXiv:2304.08684 (v1), https://arxiv.org/abs/2304.08684. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08684.ImpulsiveSafety

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# 3D Satellite Orbital-Radius Safety System

Formalization of Section 3.3 ("Application to Satellite Systems") of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* `Papers.arxiv_2304_08684.satelliteBarrier`,
  `Papers.arxiv_2304_08684.satelliteBarrier_apply`,
  `Papers.arxiv_2304_08684.satelliteFlow`,
  `Papers.arxiv_2304_08684.satelliteFlow_apply`,
  `Papers.arxiv_2304_08684.satelliteJump`,
  `Papers.arxiv_2304_08684.satelliteJump_apply`,
  `Papers.arxiv_2304_08684.satelliteRadialController`,
  `Papers.arxiv_2304_08684.satelliteRadialController_apply`,
  `Papers.arxiv_2304_08684.mem_safeSet_satelliteBarrier_iff`,
  `Papers.arxiv_2304_08684.closure_safeSet_satelliteBarrier_subset`,
  `Papers.arxiv_2304_08684.hasFDerivAt_satelliteBarrier`,
  `Papers.arxiv_2304_08684.opNorm_fderiv_satelliteBarrier`,
  `Papers.arxiv_2304_08684.lieDeriv_satelliteFlow_satelliteBarrier`,
  `Papers.arxiv_2304_08684.satelliteRadialController_isSafeguarding`,
  `Papers.arxiv_2304_08684.satelliteBoundedSafeSet`,
  `Papers.arxiv_2304_08684.mem_satelliteBoundedSafeSet_iff`,
  `Papers.arxiv_2304_08684.satelliteRadialController_mem_boundedSafeSet`,
  `Papers.arxiv_2304_08684.satelliteFlow_norm_le_on_boundedSafeSet`,
  `Papers.arxiv_2304_08684.satelliteTriggerFn_lipschitzOn_boundedSafeSet`,
  `Papers.arxiv_2304_08684.satellite_orbital_safety_and_miet`.

## Formalization Notes

* **`arXiv:2304.08684v1` Section 3.3 (`main.tex:341-362`)**:
  Section 3.3 sketches an orbit-transfer safeguarding controller in prose while omitting its
  analytical formula (`main.tex:360`) and reports numerical simulation results (`main.tex:362`),
  and `satelliteBarrier` (`main.tex:358`) constrains only orbital radius `1.6 * R ≤ ‖r‖ ≤ 2.4 * R`
  while leaving velocity `v` unconstrained so `satelliteFlow` is unbounded on
  `Dynamics.safeSet (satelliteBarrier R)`. Accordingly, this module supplies the explicit analytic
  radial velocity-resetting safeguarding controller `satelliteRadialController` and establishes
  `satellite_orbital_safety_and_miet` on `satelliteBoundedSafeSet R Vmax` under an active-arc
  velocity bound `‖(x i s).2‖ ≤ Vmax`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_08684

/-! ### 3D Satellite Orbital-Radius Safety System -/

section SatelliteApplication

/-- Orbital annulus barrier function `h(r, v) = (0.4 * R)^2 - (‖r‖ - 2 * R)^2` for a satellite
orbiting a central body of mean radius `R > 0`. -/
@[expose] noncomputable def satelliteBarrier (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2

/-- Pointwise evaluation of `satelliteBarrier`. -/
@[simp, grind =]
theorem satelliteBarrier_apply (R : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    satelliteBarrier R (r, v) = (2 / 5 * R) ^ 2 - (‖r‖ - 2 * R) ^ 2 := rfl

/-- Newton two-body orbital flow vector field `(r, v) ↦ (v, -(μ / ‖r‖^3) • r)`. -/
@[expose] noncomputable def satelliteFlow (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (x.2, (-(μ / ‖x.1‖ ^ 3)) • x.1)

/-- Pointwise evaluation of `satelliteFlow`. -/
@[simp, grind =]
theorem satelliteFlow_apply (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    satelliteFlow μ (r, v) = (v, (-(μ / ‖r‖ ^ 3)) • r) := rfl

/-- Impulsive thruster reset map `((r, v), Δv) ↦ (r, v + Δv)` applying instantaneous velocity
change `Δv`. -/
@[expose] def satelliteJump
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (dv : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (x.1, x.2 + dv)

/-- Pointwise evaluation of `satelliteJump`. -/
@[simp, grind =]
theorem satelliteJump_apply (r v dv : EuclideanSpace ℝ (Fin 3)) :
    satelliteJump (r, v) dv = (r, v + dv) := rfl

/-- Safeguarding radial velocity-resetting impulsive thruster controller
`K(r, v) = -κ * ((‖r‖ - 2 * R) / ‖r‖) • r - v` with `κ = 5 * (dBar + η) / R`. -/
@[expose] noncomputable def satelliteRadialController (R dBar η : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖))) • x.1 - x.2

/-- Pointwise evaluation of `satelliteRadialController`. -/
@[simp, grind =]
theorem satelliteRadialController_apply (R dBar η : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    satelliteRadialController R dBar η (r, v) =
      (-((5 * (dBar + η) / R) * ((‖r‖ - 2 * R) / ‖r‖))) • r - v := rfl

/-- Characterization of the satellite safe orbital annulus `1.6 * R ≤ ‖r‖ ≤ 2.4 * R`. -/
theorem mem_safeSet_satelliteBarrier_iff {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    x ∈ Dynamics.safeSet (satelliteBarrier R) ↔
      (8 / 5) * R ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ (12 / 5) * R := by
  rw [Dynamics.mem_safeSet_iff, satelliteBarrier]
  have hsq : (2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2 =
      ((12 / 5) * R - ‖x.1‖) * (‖x.1‖ - (8 / 5) * R) := by ring
  constructor
  · intro hnonneg
    rw [hsq] at hnonneg
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt_lo | hgt_hi
    · have h1 : 0 < (12 / 5) * R - ‖x.1‖ := by linarith
      have h2 : ‖x.1‖ - (8 / 5) * R < 0 := sub_neg.mpr hlt_lo
      exact not_lt_of_ge hnonneg (mul_neg_of_pos_of_neg h1 h2)
    · have h1 : (12 / 5) * R - ‖x.1‖ < 0 := sub_neg.mpr hgt_hi
      have h2 : 0 < ‖x.1‖ - (8 / 5) * R := by linarith
      exact not_lt_of_ge hnonneg (mul_neg_of_neg_of_pos h1 h2)
  · rintro ⟨hlo, hhi⟩
    rw [hsq]
    exact mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)

/-- For `R > 0`, the closure of `Dynamics.safeSet (satelliteBarrier R)` avoids the gravitational
origin singularity `r = 0`. -/
theorem closure_safeSet_satelliteBarrier_subset {R : ℝ} (hR : 0 < R) :
    closure (Dynamics.safeSet (satelliteBarrier R)) ⊆
      {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | x.1 ≠ 0} := by
  have hcont : Continuous (satelliteBarrier R) :=
    continuous_const.sub ((continuous_norm.comp continuous_fst).sub continuous_const |>.pow 2)
  rw [(Dynamics.isClosed_safeSet hcont).closure_eq]
  intro x hx
  have hlo : (8 / 5) * R ≤ ‖x.1‖ := ((mem_safeSet_satelliteBarrier_iff hR x).mp hx).1
  exact norm_ne_zero_iff.mp (by linarith)

private lemma hasFDerivAt_euclidean_norm {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖) ((1 / ‖r‖) • innerSL ℝ r) r := by
  have hsq_ne : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
  have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ √(‖z‖ ^ 2))
      ((1 / (2 * √(‖r‖ ^ 2))) • (2 • innerSL ℝ r)) r :=
    (hasStrictFDerivAt_norm_sq r).hasFDerivAt.sqrt hsq_ne
  have hnorm_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ √(‖z‖ ^ 2)) = fun z ↦ ‖z‖ := by
    ext z
    exact Real.sqrt_sq (norm_nonneg z)
  rw [hnorm_eq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_sq (norm_nonneg r)]
  have hne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  field_simp

/-- Exact Fréchet derivative of `satelliteBarrier R` away from `r = 0`. -/
theorem hasFDerivAt_satelliteBarrier (R : ℝ)
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hx : x.1 ≠ 0) :
    HasFDerivAt (satelliteBarrier R)
      ((-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖)) •
        (innerSL ℝ x.1).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))
      x := by
  let fstL :
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖z.1‖)
      (((1 / ‖x.1‖) • innerSL ℝ x.1).comp fstL) x :=
    (hasFDerivAt_euclidean_norm hx).comp x fstL.hasFDerivAt
  have hdiff_rad : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖z.1‖ - 2 * R)
      (((1 / ‖x.1‖) • innerSL ℝ x.1).comp fstL) x :=
    hnorm.sub_const (2 * R)
  have hsq : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (‖z.1‖ - 2 * R) ^ 2)
      ((2 * (‖x.1‖ - 2 * R)) • (((1 / ‖x.1‖) • innerSL ℝ x.1).comp fstL)) x := by
    have hpow := hdiff_rad.pow 2
    refine hpow.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hsub := (hasFDerivAt_const ((2 / 5 * R) ^ 2) x).sub hsq
  refine hsub.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  change (0 - (2 * (‖x.1‖ - 2 * R)) * ((1 / ‖x.1‖) * inner ℝ x.1 δ.1)) =
    (-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖)) * inner ℝ x.1 δ.1
  ring

/-- Exact operator norm `‖fderiv ℝ (satelliteBarrier R) x‖ = 2 * |‖x.1‖ - 2 * R|` away from
`r = 0`. -/
theorem opNorm_fderiv_satelliteBarrier (R : ℝ)
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hx : x.1 ≠ 0) :
    ‖fderiv ℝ (satelliteBarrier R) x‖ = 2 * |‖x.1‖ - 2 * R| := by
  rw [(hasFDerivAt_satelliteBarrier R hx).fderiv]
  refine ContinuousLinearMap.opNorm_eq_of_bounds (by positivity) (fun δ ↦ ?_)
    (fun N hN hbound ↦ ?_)
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      Real.norm_eq_abs]
    change |-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 δ.1| ≤ 2 * |‖x.1‖ - 2 * R| * ‖δ‖
    have h1 : |-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 δ.1| =
        2 * (|‖x.1‖ - 2 * R| / ‖x.1‖) * |inner ℝ x.1 δ.1| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_div,
        abs_of_pos (norm_pos_iff.mpr hx)]
    rw [h1]
    have hinner : |inner ℝ x.1 δ.1| ≤ ‖x.1‖ * ‖δ.1‖ := abs_real_inner_le_norm x.1 δ.1
    have hfst : ‖δ.1‖ ≤ ‖δ‖ := norm_fst_le δ
    have hle1 : 2 * (|‖x.1‖ - 2 * R| / ‖x.1‖) * |inner ℝ x.1 δ.1| ≤
        2 * (|‖x.1‖ - 2 * R| / ‖x.1‖) * (‖x.1‖ * ‖δ.1‖) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    have hle2 : 2 * (|‖x.1‖ - 2 * R| / ‖x.1‖) * (‖x.1‖ * ‖δ.1‖) =
        2 * |‖x.1‖ - 2 * R| * ‖δ.1‖ := by
      have hx_ne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp
    have hle3 : 2 * |‖x.1‖ - 2 * R| * ‖δ.1‖ ≤ 2 * |‖x.1‖ - 2 * R| * ‖δ‖ :=
      mul_le_mul_of_nonneg_left hfst (by positivity)
    linarith
  · have hspec := hbound (x.1, 0)
    have hnorm_pair : ‖(x.1, (0 : EuclideanSpace ℝ (Fin 3)))‖ = ‖x.1‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x.1)]
    rw [hnorm_pair] at hspec
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      Real.norm_eq_abs] at hspec
    change |-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.1| ≤ N * ‖x.1‖ at hspec
    rw [real_inner_self_eq_norm_sq] at hspec
    have hx_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
    have hsimp : |-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * ‖x.1‖ ^ 2| =
        2 * |‖x.1‖ - 2 * R| * ‖x.1‖ := by
      have hx_ne : ‖x.1‖ ≠ 0 := hx_pos.ne'
      have heq : -2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * ‖x.1‖ ^ 2 =
          (-2 * (‖x.1‖ - 2 * R)) * ‖x.1‖ := by
        field_simp
      rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hx_pos]
    rw [hsimp] at hspec
    exact le_of_mul_le_mul_right hspec hx_pos

/-- Exact Lie derivative `L_{F_sat} h_sat (r, v) = -2 * ((‖r‖ - 2 * R) / ‖r‖) * ⟨r, v⟩` away
from `r = 0`. -/
theorem lieDeriv_satelliteFlow_satelliteBarrier (μ R : ℝ)
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hx : x.1 ≠ 0) :
    Dynamics.lieDeriv (satelliteFlow μ) (satelliteBarrier R) x =
      -2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.2 := by
  rw [Dynamics.lieDeriv_def, (hasFDerivAt_satelliteBarrier R hx).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  rfl

/-- The radial velocity-resetting thruster controller `satelliteRadialController R dBar η` is a
`((11 / 25) * R * (dBar + η))`-safeguarding controller across the entire orbital safe annulus
`Dynamics.safeSet (satelliteBarrier R)`. -/
theorem satelliteRadialController_isSafeguarding
    {μ R dBar η : ℝ} (hR : 0 < R) (hdBar : 0 ≤ dBar) (hη : 0 < η) :
    IsSafeguardingController (satelliteFlow μ) satelliteJump
      (satelliteRadialController R dBar η) (satelliteBarrier R) dBar
      (fun u ↦ (4 * (dBar + η) / R) * u) ((11 / 25) * R * (dBar + η)) := by
  rw [isSafeguardingController_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_nonneg : 0 ≤ satelliteBarrier R x := (Dynamics.mem_safeSet_iff _ x).mp hx
    simpa [satelliteJump, satelliteBarrier] using hx_nonneg
  · have hbounds := (mem_safeSet_satelliteBarrier_iff hR x).mp hx
    have hx_ne : x.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hnorm_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx_ne
    have hpost_eq : satelliteJump x (satelliteRadialController R dBar η x) =
        (x.1, (-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖))) • x.1) := by
      rw [satelliteJump, satelliteRadialController]
      ext <;> simp
    rw [hpost_eq, greedyTriggerFn_apply]
    have hlie := lieDeriv_satelliteFlow_satelliteBarrier μ R
      (x := (x.1, (-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖))) • x.1)) hx_ne
    have hop := opNorm_fderiv_satelliteBarrier R
      (x := (x.1, (-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖))) • x.1)) hx_ne
    rw [hlie, hop]
    dsimp only
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hlie_simp :
        -2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) *
            (-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖)) * ‖x.1‖ ^ 2) =
          (10 * (dBar + η) / R) * (‖x.1‖ - 2 * R) ^ 2 := by
      have hne : ‖x.1‖ ≠ 0 := hnorm_pos.ne'
      field_simp
      ring
    rw [hlie_simp]
    have hbar_eq :
        satelliteBarrier R (x.1, (-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖))) • x.1) =
          (2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2 := rfl
    rw [hbar_eq]
    set s : ℝ := |‖x.1‖ - 2 * R|
    have hs_sq : s ^ 2 = (‖x.1‖ - 2 * R) ^ 2 := sq_abs _
    have hamgm : 2 * s * (dBar + η) ≤
        ((5 * (dBar + η) / R) * s ^ 2 + (1 / 5) * R * (dBar + η)) := by
      have hsq_nonneg : 0 ≤ (s - (1 / 5) * R) ^ 2 := sq_nonneg _
      have hlin : (2 / 5) * R * s ≤ s ^ 2 + (1 / 25) * R ^ 2 := by nlinarith
      have hmul : 2 * s * (dBar + η) =
          (5 * (dBar + η) / R) * ((2 / 5) * R * s) := by
        field_simp
      rw [hmul]
      have hpos_coeff : 0 ≤ 5 * (dBar + η) / R := by positivity
      calc
        (5 * (dBar + η) / R) * ((2 / 5) * R * s)
            ≤ (5 * (dBar + η) / R) * (s ^ 2 + (1 / 25) * R ^ 2) :=
          mul_le_mul_of_nonneg_left hlin hpos_coeff
        _ = (5 * (dBar + η) / R) * s ^ 2 + (1 / 5) * R * (dBar + η) := by
          field_simp
          ring
    have hdBar_le : 2 * s * dBar ≤ 2 * s * (dBar + η) := by
      have hs_nonneg : 0 ≤ s := abs_nonneg _
      nlinarith
    have hfinal :
        (11 / 25) * R * (dBar + η) ≤
          (10 * (dBar + η) / R) * (‖x.1‖ - 2 * R) ^ 2 -
            ((5 * (dBar + η) / R) * s ^ 2 + (1 / 5) * R * (dBar + η)) +
            (4 * (dBar + η) / R) * ((2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2) := by
      rw [← hs_sq]
      have hid :
          (10 * (dBar + η) / R) * s ^ 2 -
              ((5 * (dBar + η) / R) * s ^ 2 + (1 / 5) * R * (dBar + η)) +
              (4 * (dBar + η) / R) * ((2 / 5 * R) ^ 2 - s ^ 2) -
            (11 / 25) * R * (dBar + η) =
          ((dBar + η) / R) * s ^ 2 := by
        field_simp
        ring
      have hpos : 0 ≤ ((dBar + η) / R) * s ^ 2 := by positivity
      linarith
    linarith

/-- Velocity-bounded safe annulus `{x ∈ Dynamics.safeSet (satelliteBarrier R) | ‖x.2‖ ≤ Vmax}`
for the 3D satellite system. -/
@[expose] def satelliteBoundedSafeSet (R Vmax : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ Dynamics.safeSet (satelliteBarrier R) | ‖x.2‖ ≤ Vmax}

/-- Membership characterization for `satelliteBoundedSafeSet`. -/
@[simp, grind =]
theorem mem_satelliteBoundedSafeSet_iff (R Vmax : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    x ∈ satelliteBoundedSafeSet R Vmax ↔
      x ∈ Dynamics.safeSet (satelliteBarrier R) ∧ ‖x.2‖ ≤ Vmax := Iff.rfl

/-- Under velocity cap `Vmax ≥ 2 * (dBar + η)`, the radial safeguarding controller maps
`Dynamics.safeSet (satelliteBarrier R)` into `satelliteBoundedSafeSet R Vmax`. -/
theorem satelliteRadialController_mem_boundedSafeSet
    {R dBar η Vmax : ℝ} (hR : 0 < R) (hdBar : 0 ≤ dBar) (hη : 0 < η)
    (hVmax : 2 * (dBar + η) ≤ Vmax)
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Dynamics.safeSet (satelliteBarrier R)) :
    satelliteJump x (satelliteRadialController R dBar η x) ∈
      satelliteBoundedSafeSet R Vmax := by
  have hbounds := (mem_safeSet_satelliteBarrier_iff hR x).mp hx
  have hx_ne : x.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx_ne
  rw [mem_satelliteBoundedSafeSet_iff]
  refine ⟨(satelliteRadialController_isSafeguarding (μ := 1) hR hdBar hη).jump_safe hx, ?_⟩
  have hpost_snd : (satelliteJump x (satelliteRadialController R dBar η x)).2 =
      (-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖))) • x.1 := by
    rw [satelliteJump, satelliteRadialController]
    simp
  rw [hpost_snd, norm_smul, Real.norm_eq_abs]
  have habs_rad : |‖x.1‖ - 2 * R| ≤ (2 / 5) * R := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hnorm_eq :
      |-((5 * (dBar + η) / R) * ((‖x.1‖ - 2 * R) / ‖x.1‖))| * ‖x.1‖ =
        (5 * (dBar + η) / R) * |‖x.1‖ - 2 * R| := by
    rw [abs_neg, abs_mul, abs_div, abs_div, abs_of_pos hnorm_pos, abs_of_pos hR,
      abs_of_nonneg (by positivity : 0 ≤ 5 * (dBar + η))]
    have hne : ‖x.1‖ ≠ 0 := hnorm_pos.ne'
    field_simp
  rw [hnorm_eq]
  have hmul : (5 * (dBar + η) / R) * |‖x.1‖ - 2 * R| ≤ (5 * (dBar + η) / R) * ((2 / 5) * R) :=
    mul_le_mul_of_nonneg_left habs_rad (by positivity)
  have hsimpl : (5 * (dBar + η) / R) * ((2 / 5) * R) = 2 * (dBar + η) := by
    field_simp
  linarith

/-- Uniform flow norm bound `‖satelliteFlow μ x‖ ≤ max Vmax (μ / ((8 / 5 * R) ^ 2))` on
`satelliteBoundedSafeSet R Vmax`. -/
theorem satelliteFlow_norm_le_on_boundedSafeSet
    {μ R Vmax : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ satelliteBoundedSafeSet R Vmax) :
    ‖satelliteFlow μ x‖ ≤ max Vmax (μ / ((8 / 5 * R) ^ 2)) := by
  rcases (mem_satelliteBoundedSafeSet_iff R Vmax x).mp hx with ⟨hx_safe, hx_vel⟩
  have hlo : (8 / 5) * R ≤ ‖x.1‖ := ((mem_safeSet_satelliteBarrier_iff hR x).mp hx_safe).1
  have hr_pos : 0 < ‖x.1‖ := by linarith
  rw [satelliteFlow, Prod.norm_def]
  refine max_le (hx_vel.trans (le_max_left _ _)) ?_
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hsimp : μ / ‖x.1‖ ^ 3 * ‖x.1‖ = μ / ‖x.1‖ ^ 2 := by
    have hne : ‖x.1‖ ≠ 0 := hr_pos.ne'
    field_simp
  rw [hsimp]
  refine (div_le_div_of_nonneg_left hμ (by positivity) ?_).trans (le_max_right _ _)
  nlinarith

/-- Existence of an explicit Lipschitz constant for `greedyTriggerFn` of the 3D
satellite system on `satelliteBoundedSafeSet R Vmax`. -/
theorem satelliteTriggerFn_lipschitzOn_boundedSafeSet
    {μ R dBar lam Vmax : ℝ} (hR : 0 < R) (hdBar : 0 ≤ dBar) (hlam : 0 ≤ lam) (hVmax : 0 ≤ Vmax) :
    ∃ L : NNReal,
      LipschitzOnWith L
        (greedyTriggerFn (satelliteFlow μ) (satelliteBarrier R) dBar
          (fun u ↦ lam * u))
        (satelliteBoundedSafeSet R Vmax) := by
  let C : ℝ :=
    2 * ((2 * R / ((8 / 5 * R) ^ 2)) * ((12 / 5 * R) * Vmax) +
      (1 / 4) * (Vmax + 12 / 5 * R)) + 2 * dBar + lam * ((4 / 5) * R)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨⟨C, hC_nonneg⟩, lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy ↦ ?_⟩
  rcases (mem_satelliteBoundedSafeSet_iff R Vmax x).mp hx with ⟨hx_safe, hx_vel⟩
  rcases (mem_satelliteBoundedSafeSet_iff R Vmax y).mp hy with ⟨hy_safe, hy_vel⟩
  obtain ⟨hx_lo, hx_hi⟩ := (mem_safeSet_satelliteBarrier_iff hR x).mp hx_safe
  obtain ⟨hy_lo, hy_hi⟩ := (mem_safeSet_satelliteBarrier_iff hR y).mp hy_safe
  have hx_ne : x.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hy_ne : y.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hx_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx_ne
  have hy_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr hy_ne
  have hΞx :
      greedyTriggerFn (satelliteFlow μ) (satelliteBarrier R) dBar
          (fun u ↦ lam * u) x =
        -2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.2 -
          2 * |‖x.1‖ - 2 * R| * dBar + lam * ((2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2) := by
    rw [greedyTriggerFn_apply, lieDeriv_satelliteFlow_satelliteBarrier μ R hx_ne,
      opNorm_fderiv_satelliteBarrier R hx_ne]
    rfl
  have hΞy :
      greedyTriggerFn (satelliteFlow μ) (satelliteBarrier R) dBar
          (fun u ↦ lam * u) y =
        -2 * ((‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ y.1 y.2 -
          2 * |‖y.1‖ - 2 * R| * dBar + lam * ((2 / 5 * R) ^ 2 - (‖y.1‖ - 2 * R) ^ 2) := by
    rw [greedyTriggerFn_apply, lieDeriv_satelliteFlow_satelliteBarrier μ R hy_ne,
      opNorm_fderiv_satelliteBarrier R hy_ne]
    rfl
  rw [Real.norm_eq_abs, hΞx, hΞy]
  have hr_diff : |‖x.1‖ - ‖y.1‖| ≤ ‖x - y‖ :=
    (abs_norm_sub_norm_le x.1 y.1).trans (norm_fst_le (x - y))
  have hv_diff : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have hratio_diff :
      |(‖x.1‖ - 2 * R) / ‖x.1‖ - (‖y.1‖ - 2 * R) / ‖y.1‖| ≤
        (2 * R / ((8 / 5 * R) ^ 2)) * ‖x - y‖ := by
    have heq : (‖x.1‖ - 2 * R) / ‖x.1‖ - (‖y.1‖ - 2 * R) / ‖y.1‖ =
        (2 * R * (‖x.1‖ - ‖y.1‖)) / (‖x.1‖ * ‖y.1‖) := by
      have hx0 : ‖x.1‖ ≠ 0 := hx_pos.ne'
      have hy0 : ‖y.1‖ ≠ 0 := hy_pos.ne'
      field_simp
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos (by positivity), abs_of_pos (mul_pos hx_pos hy_pos)]
    have hnum : 2 * R * |‖x.1‖ - ‖y.1‖| ≤ 2 * R * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hr_diff (by positivity)
    have hden : (8 / 5 * R) ^ 2 ≤ ‖x.1‖ * ‖y.1‖ := by nlinarith
    calc
      2 * R * |‖x.1‖ - ‖y.1‖| / (‖x.1‖ * ‖y.1‖)
          ≤ (2 * R * ‖x - y‖) / (‖x.1‖ * ‖y.1‖) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * R * ‖x - y‖) / ((8 / 5 * R) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (2 * R / ((8 / 5 * R) ^ 2)) * ‖x - y‖ := by ring
  have hratio_bdd : |(‖y.1‖ - 2 * R) / ‖y.1‖| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hy_pos, div_le_iff₀ hy_pos]
    have habs : |‖y.1‖ - 2 * R| ≤ (2 / 5) * R := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  have hinner_diff : |inner ℝ x.1 x.2 - inner ℝ y.1 y.2| ≤ (Vmax + 12 / 5 * R) * ‖x - y‖ := by
    have heq : inner ℝ x.1 x.2 - inner ℝ y.1 y.2 =
        inner ℝ (x.1 - y.1) x.2 + inner ℝ y.1 (x.2 - y.2) := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [heq]
    have h1 : |inner ℝ (x.1 - y.1) x.2| ≤ Vmax * ‖x - y‖ := by
      calc
        |inner ℝ (x.1 - y.1) x.2| ≤ ‖x.1 - y.1‖ * ‖x.2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - y‖ * Vmax := mul_le_mul (norm_fst_le (x - y)) hx_vel (norm_nonneg _)
          (norm_nonneg _)
        _ = Vmax * ‖x - y‖ := by ring
    have h2 : |inner ℝ y.1 (x.2 - y.2)| ≤ (12 / 5 * R) * ‖x - y‖ := by
      calc
        |inner ℝ y.1 (x.2 - y.2)| ≤ ‖y.1‖ * ‖x.2 - y.2‖ := abs_real_inner_le_norm _ _
        _ ≤ (12 / 5 * R) * ‖x - y‖ := mul_le_mul hy_hi hv_diff (norm_nonneg _) (by positivity)
    calc
      |inner ℝ (x.1 - y.1) x.2 + inner ℝ y.1 (x.2 - y.2)|
          ≤ |inner ℝ (x.1 - y.1) x.2| + |inner ℝ y.1 (x.2 - y.2)| := abs_add_le _ _
      _ ≤ Vmax * ‖x - y‖ + (12 / 5 * R) * ‖x - y‖ := add_le_add h1 h2
      _ = (Vmax + 12 / 5 * R) * ‖x - y‖ := by ring
  have hinner_bdd : |inner ℝ x.1 x.2| ≤ (12 / 5 * R) * Vmax :=
    (abs_real_inner_le_norm x.1 x.2).trans
      (mul_le_mul hx_hi hx_vel (norm_nonneg _) (by positivity))
  have hterm1 :
      |-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.2 -
          -2 * ((‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ y.1 y.2| ≤
        2 * ((2 * R / ((8 / 5 * R) ^ 2)) * ((12 / 5 * R) * Vmax) +
          (1 / 4) * (Vmax + 12 / 5 * R)) * ‖x - y‖ := by
    have heq :
        -2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.2 -
            -2 * ((‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ y.1 y.2 =
          (-2) * (((‖x.1‖ - 2 * R) / ‖x.1‖ - (‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ x.1 x.2 +
            ((‖y.1‖ - 2 * R) / ‖y.1‖) * (inner ℝ x.1 x.2 - inner ℝ y.1 y.2)) := by
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos zero_lt_two]
    have ha :
        |((‖x.1‖ - 2 * R) / ‖x.1‖ - (‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ x.1 x.2| ≤
          ((2 * R / ((8 / 5 * R) ^ 2)) * ((12 / 5 * R) * Vmax)) * ‖x - y‖ := by
      rw [abs_mul]
      calc
        |(‖x.1‖ - 2 * R) / ‖x.1‖ - (‖y.1‖ - 2 * R) / ‖y.1‖| * |inner ℝ x.1 x.2|
            ≤ ((2 * R / ((8 / 5 * R) ^ 2)) * ‖x - y‖) * ((12 / 5 * R) * Vmax) :=
          mul_le_mul hratio_diff hinner_bdd (abs_nonneg _) (by positivity)
        _ = ((2 * R / ((8 / 5 * R) ^ 2)) * ((12 / 5 * R) * Vmax)) * ‖x - y‖ := by ring
    have hb :
        |((‖y.1‖ - 2 * R) / ‖y.1‖) * (inner ℝ x.1 x.2 - inner ℝ y.1 y.2)| ≤
          ((1 / 4) * (Vmax + 12 / 5 * R)) * ‖x - y‖ := by
      rw [abs_mul]
      calc
        |(‖y.1‖ - 2 * R) / ‖y.1‖| * |inner ℝ x.1 x.2 - inner ℝ y.1 y.2|
            ≤ (1 / 4) * ((Vmax + 12 / 5 * R) * ‖x - y‖) :=
          mul_le_mul hratio_bdd hinner_diff (abs_nonneg _) (by positivity)
        _ = ((1 / 4) * (Vmax + 12 / 5 * R)) * ‖x - y‖ := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add ha hb)
    linarith
  have hterm2 : |2 * |‖x.1‖ - 2 * R| * dBar - 2 * |‖y.1‖ - 2 * R| * dBar| ≤ 2 * dBar * ‖x - y‖ := by
    have heq : 2 * |‖x.1‖ - 2 * R| * dBar - 2 * |‖y.1‖ - 2 * R| * dBar =
        (2 * dBar) * (|‖x.1‖ - 2 * R| - |‖y.1‖ - 2 * R|) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have habs : abs (|‖x.1‖ - 2 * R| - |‖y.1‖ - 2 * R|) ≤ ‖x - y‖ := by
      have hsub : (‖x.1‖ - 2 * R) - (‖y.1‖ - 2 * R) = ‖x.1‖ - ‖y.1‖ := by ring
      calc
        abs (|‖x.1‖ - 2 * R| - |‖y.1‖ - 2 * R|)
            ≤ |(‖x.1‖ - 2 * R) - (‖y.1‖ - 2 * R)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |‖x.1‖ - ‖y.1‖| := by rw [hsub]
        _ ≤ ‖x - y‖ := hr_diff
    exact mul_le_mul_of_nonneg_left habs (by positivity)
  have hterm3 :
      |lam * ((2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2) -
          lam * ((2 / 5 * R) ^ 2 - (‖y.1‖ - 2 * R) ^ 2)| ≤
        (lam * ((4 / 5) * R)) * ‖x - y‖ := by
    have heq :
        lam * ((2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2) -
            lam * ((2 / 5 * R) ^ 2 - (‖y.1‖ - 2 * R) ^ 2) =
          lam * ((4 * R - ‖x.1‖ - ‖y.1‖) * (‖x.1‖ - ‖y.1‖)) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hlam]
    have hsum_bdd : |4 * R - ‖x.1‖ - ‖y.1‖| ≤ (4 / 5) * R :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc
      lam * (|4 * R - ‖x.1‖ - ‖y.1‖| * |‖x.1‖ - ‖y.1‖|)
          ≤ lam * (((4 / 5) * R) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsum_bdd hr_diff (abs_nonneg _) (by positivity)) hlam
      _ = (lam * ((4 / 5) * R)) * ‖x - y‖ := by ring
  have hfull :
      (-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.2 -
          2 * |‖x.1‖ - 2 * R| * dBar + lam * ((2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2)) -
        (-2 * ((‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ y.1 y.2 -
          2 * |‖y.1‖ - 2 * R| * dBar + lam * ((2 / 5 * R) ^ 2 - (‖y.1‖ - 2 * R) ^ 2)) =
      ((-2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.2 -
          -2 * ((‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ y.1 y.2) -
        (2 * |‖x.1‖ - 2 * R| * dBar - 2 * |‖y.1‖ - 2 * R| * dBar)) +
        (lam * ((2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2) -
          lam * ((2 / 5 * R) ^ 2 - (‖y.1‖ - 2 * R) ^ 2)) := by ring
  rw [hfull]
  set A := -2 * ((‖x.1‖ - 2 * R) / ‖x.1‖) * inner ℝ x.1 x.2 -
    -2 * ((‖y.1‖ - 2 * R) / ‖y.1‖) * inner ℝ y.1 y.2
  set B := 2 * |‖x.1‖ - 2 * R| * dBar - 2 * |‖y.1‖ - 2 * R| * dBar
  set D := lam * ((2 / 5 * R) ^ 2 - (‖x.1‖ - 2 * R) ^ 2) -
    lam * ((2 / 5 * R) ^ 2 - (‖y.1‖ - 2 * R) ^ 2)
  have htri : |(A - B) + D| ≤ |A| + |B| + |D| :=
    (abs_add_le (A - B) D).trans (add_le_add (abs_sub A B) le_rfl)
  change |(A - B) + D| ≤ C * ‖x - y‖
  dsimp [C]
  linarith

private lemma sub_ge_of_greedyTriggerFn_le_zero_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ} {S : Set E}
    {a b c₀ B : ℝ} {L : NNReal} (hab : a ≤ b) (hc₀ : 0 < c₀)
    {y : ℝ → E} {d : ℝ → E}
    (hyCont : ContinuousOn y (Icc a b))
    (hyDeriv : ∀ s ∈ Ioo a b, HasDerivAt y (F (y s) + d s) s)
    (hd : ∀ s ∈ Ioo a b, ‖d s‖ ≤ dBar)
    (hyS : ∀ s ∈ Icc a b, y s ∈ S)
    (hstart : c₀ ≤ greedyTriggerFn F h dBar α (y a))
    (hend : greedyTriggerFn F h dBar α (y b) ≤ 0)
    (hF_bdd : ∀ z ∈ S, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) S) :
    0 < (L : ℝ) * (B + dBar) ∧ c₀ / ((L : ℝ) * (B + dBar)) ≤ b - a := by
  have hdisp : ‖y b - y a‖ ≤ (B + dBar) * (b - a) := by
    refine norm_sub_le_of_hasDerivAt_of_le hab hyCont hyDeriv fun s hs ↦ ?_
    calc
      ‖F (y s) + d s‖ ≤ ‖F (y s)‖ + ‖d s‖ := norm_add_le _ _
      _ ≤ B + dBar := add_le_add (hF_bdd (y s) (hyS s (Ioo_subset_Icc_self hs))) (hd s hs)
  have hlip : greedyTriggerFn F h dBar α (y a) -
      greedyTriggerFn F h dBar α (y b) ≤ (L : ℝ) * ‖y b - y a‖ := by
    have hdist := hΞ_lip.dist_le_mul (y a) (hyS a (left_mem_Icc.mpr hab))
      (y b) (hyS b (right_mem_Icc.mpr hab))
    rw [Real.dist_eq, dist_comm, dist_eq_norm] at hdist
    exact (le_abs_self _).trans hdist
  have hprod_ge : c₀ ≤ (L : ℝ) * (B + dBar) * (b - a) := by
    calc
      c₀ ≤ greedyTriggerFn F h dBar α (y a) -
          greedyTriggerFn F h dBar α (y b) := by linarith
      _ ≤ (L : ℝ) * ‖y b - y a‖ := hlip
      _ ≤ (L : ℝ) * ((B + dBar) * (b - a)) :=
        mul_le_mul_of_nonneg_left hdisp L.coe_nonneg
      _ = (L : ℝ) * (B + dBar) * (b - a) := by ring
  have hrate_pos : 0 < (L : ℝ) * (B + dBar) := by
    by_contra hle
    have hnonpos : (L : ℝ) * (B + dBar) ≤ 0 := le_of_not_gt hle
    have hmul_nonpos : (L : ℝ) * (B + dBar) * (b - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnonpos (sub_nonneg.mpr hab)
    linarith
  exact ⟨hrate_pos, (div_le_iff₀ hrate_pos).mpr (by linarith)⟩

/-- Positive MIET and orbital-radius annulus safety `(8 / 5) * R ≤ ‖(x i s).1‖ ≤ (12 / 5) * R`
for any greedy impulsive satellite trajectory evolving within `satelliteBoundedSafeSet R Vmax`
under the radial safeguarding thruster controller `satelliteRadialController R dBar η`. -/
theorem satellite_orbital_safety_and_miet
    {μ R dBar η Vmax : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hdBar : 0 ≤ dBar) (hη : 0 < η)
    (hVmax : 2 * (dBar + η) ≤ Vmax)
    {d : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (htraj : IsGreedyImpulsiveTrajectory (satelliteFlow μ) satelliteJump
      (satelliteRadialController R dBar η) (satelliteBarrier R) dBar
      (fun u ↦ (4 * (dBar + η) / R) * u) d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet (satelliteBarrier R))
    (hx0_buf : (11 / 25) * R * (dBar + η) ≤
      greedyTriggerFn (satelliteFlow μ) (satelliteBarrier R) dBar
        (fun u ↦ (4 * (dBar + η) / R) * u) (x 0 (t 0)))
    (hvel_Icc : ∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)), ‖(x i s).2‖ ≤ Vmax) :
    (∃ τ > 0,
      (∀ i : ℕ, (i : ℕ∞) < N → τ ≤ t (i + 1) - t i) ∧
      (N = ⊤ → Tendsto t atTop atTop)) ∧
    (∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)),
      (8 / 5) * R ≤ ‖(x i s).1‖ ∧ ‖(x i s).1‖ ≤ (12 / 5) * R) ∧
    (∀ n : ℕ, N = n → ∀ s ≥ t n,
      (8 / 5) * R ≤ ‖(x n s).1‖ ∧ ‖(x n s).1‖ ≤ (12 / 5) * R) := by
  have hVmax_nonneg : 0 ≤ Vmax := by linarith
  have hV_open : IsOpen {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst
  have hsub := closure_safeSet_satelliteBarrier_subset hR
  have hhDiff : ∀ z ∈ {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 ≠ 0},
      DifferentiableAt ℝ (satelliteBarrier R) z :=
    fun z hz ↦ (hasFDerivAt_satelliteBarrier R hz).differentiableAt
  have hα : Dynamics.IsExtendedClassK (fun u ↦ (4 * (dBar + η) / R) * u) :=
    Dynamics.IsExtendedClassK.linear (by positivity)
  have harc := htraj.1
  have htrig := htraj.2.1
  have htail := htraj.2.2
  have hsafeCtrl := satelliteRadialController_isSafeguarding (μ := μ) hR hdBar hη
  have hc : 0 < (11 / 25) * R * (dBar + η) := by positivity
  have hinv_epoch : ∀ i : ℕ, (i : ℕ∞) ≤ N →
      x i (t i) ∈ Dynamics.safeSet (satelliteBarrier R) ∧
        (11 / 25) * R * (dBar + η) ≤
          greedyTriggerFn (satelliteFlow μ) (satelliteBarrier R) dBar
            (fun u ↦ (4 * (dBar + η) / R) * u) (x i (t i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨hx0_safe, hx0_buf⟩
    | succ k ih =>
      intro hk_succ
      have hk_lt : (k : ℕ∞) < N := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk_succ
      obtain ⟨hxk_safe, _⟩ := ih hk_lt.le
      have hk_arc := harc.1 k hk_lt
      have hk_safe_Icc : ∀ s ∈ Icc (t k) (t (k + 1)),
          x k s ∈ Dynamics.safeSet (satelliteBarrier R) :=
        mem_safeSet_of_pos_greedyTriggerFn_open hV_open hsub hhDiff hα hk_arc.2.1
          hxk_safe hk_arc.2.2.1 (fun s _ ↦ hd s) (fun s hs ↦ (htrig k hk_lt).pos_of_mem_Ico hs)
      have hpre_safe : x k (t (k + 1)) ∈ Dynamics.safeSet (satelliteBarrier R) :=
        hk_safe_Icc (t (k + 1)) (right_mem_Icc.mpr hk_arc.1)
      rw [hk_arc.2.2.2]
      exact ⟨hsafeCtrl.jump_safe hpre_safe, hsafeCtrl.jump_buffered hpre_safe⟩
  have hsafe_Icc : ∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)),
      x i s ∈ Dynamics.safeSet (satelliteBarrier R) := by
    intro i hi
    have hi_arc := harc.1 i hi
    exact mem_safeSet_of_pos_greedyTriggerFn_open hV_open hsub hhDiff hα hi_arc.2.1
      (hinv_epoch i hi.le).1 hi_arc.2.2.1 (fun s _ ↦ hd s)
      (fun s hs ↦ (htrig i hi).pos_of_mem_Ico hs)
  have hsafe_ray : ∀ n : ℕ, N = n → ∀ s ≥ t n,
      x n s ∈ Dynamics.safeSet (satelliteBarrier R) := by
    intro n hn
    subst hn
    have hn_arc := harc.2 n rfl
    exact mem_safeSet_Ici_of_pos_greedyTriggerFn_open hV_open hsub hhDiff hα hn_arc.1
      (hinv_epoch n le_rfl).1 hn_arc.2 (fun s _ ↦ hd s) (htail n rfl)
  obtain ⟨L, hΞ_lip⟩ := satelliteTriggerFn_lipschitzOn_boundedSafeSet
    (μ := μ) (lam := 4 * (dBar + η) / R) hR hdBar (by positivity) hVmax_nonneg
  set B : ℝ := max Vmax (μ / ((8 / 5 * R) ^ 2))
  let τ : ℝ := if (L : ℝ) * (B + dBar) = 0 then 1 else
    ((11 / 25) * R * (dBar + η)) / ((L : ℝ) * (B + dBar))
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    split_ifs with h0
    · exact zero_lt_one
    · have hB_nonneg : 0 ≤ B := le_max_of_le_left (by positivity)
      exact div_pos hc
        (lt_of_le_of_ne (mul_nonneg L.coe_nonneg (add_nonneg hB_nonneg hdBar)) (Ne.symm h0))
  refine ⟨⟨τ, hτ_pos, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    have hi_arc := harc.1 i hi
    have hbdd_Icc : ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ satelliteBoundedSafeSet R Vmax :=
      fun s hs ↦ ⟨hsafe_Icc i hi s hs, hvel_Icc i hi s hs⟩
    have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero_on hi_arc.1 hc hi_arc.2.1
      hi_arc.2.2.1 (fun s _ ↦ hd s) hbdd_Icc (hinv_epoch i hi.le).2 (htrig i hi).nonpos
      (fun z hz ↦ satelliteFlow_norm_le_on_boundedSafeSet hR hμ hz) hΞ_lip
    dsimp [τ]
    split_ifs with h0
    · exact absurd h0 hsub_ge.1.ne'
    · exact hsub_ge.2
  · intro htop
    refine tendsto_atTop_of_step_ge hτ_pos fun i ↦ ?_
    have hi : (i : ℕ∞) < N := by rw [htop]; exact WithTop.coe_lt_top i
    have hi_arc := harc.1 i hi
    have hbdd_Icc : ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ satelliteBoundedSafeSet R Vmax :=
      fun s hs ↦ ⟨hsafe_Icc i hi s hs, hvel_Icc i hi s hs⟩
    have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero_on hi_arc.1 hc hi_arc.2.1
      hi_arc.2.2.1 (fun s _ ↦ hd s) hbdd_Icc (hinv_epoch i hi.le).2 (htrig i hi).nonpos
      (fun z hz ↦ satelliteFlow_norm_le_on_boundedSafeSet hR hμ hz) hΞ_lip
    dsimp [τ]
    split_ifs with h0
    · exact absurd h0 hsub_ge.1.ne'
    · exact hsub_ge.2
  · intro i hi s hs
    exact (mem_safeSet_satelliteBarrier_iff hR (x i s)).mp (hsafe_Icc i hi s hs)
  · intro n hn s hs
    exact (mem_safeSet_satelliteBarrier_iff hR (x n s)).mp (hsafe_ray n hn s hs)

end SatelliteApplication

end Papers.arxiv_2304_08684
