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

public import Papers.arxiv_2304_08684.SatelliteApplication

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 3D Satellite Orbital Safety Witnesses

Non-vacuity witnesses for `Papers.arxiv_2304_08684.satellite_orbital_safety_and_miet` in the 3D
satellite orbital-radius safety case study of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* `Papers.arxiv_2304_08684.satellite_circularOrbit_witness`,
  `Papers.arxiv_2304_08684.satellite_periodicImpulsive_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08684

open Filter Metric Set Topology

section SatelliteWitnesses

private lemma e0_norm :
    ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))]

private lemma e0_ne_zero :
    (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [e0_norm]; norm_num)

/-- Non-vacuity witness for the 3D satellite system (`satellite_orbital_safety_and_miet`):
with `μ = 8`, `R = 1`, `dBar = 0`, `η = 1`, `Vmax = 4`, the circular equatorial Kepler orbit
`r(s) = (2 cos s, 2 sin s, 0)`, `v(s) = (-2 sin s, 2 cos s, 0)` is an exact solution of
`satelliteFlow 8` satisfying `IsGreedyImpulsiveTrajectory` (`N = 0`) and remaining in the safe
orbital annulus `8 / 5 ≤ ‖r(s)‖ ≤ 12 / 5` for all `s ≥ 0`. -/
theorem satellite_circularOrbit_witness :
    let r : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ WithLp.toLp 2 ![2 * Real.cos s, 2 * Real.sin s, 0]
    let v : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ WithLp.toLp 2 ![-2 * Real.sin s, 2 * Real.cos s, 0]
    let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      fun _ s ↦ (r s, v s)
    let t : ℕ → ℝ := fun _ ↦ 0
    let d : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    IsGreedyImpulsiveTrajectory (satelliteFlow 8) satelliteJump
      (satelliteRadialController 1 0 1) (satelliteBarrier 1) 0
      (fun u ↦ (4 * (0 + 1) / 1) * u) d 0 t x ∧
      (∀ s ≥ 0, (8 / 5 : ℝ) ≤ ‖(x 0 s).1‖ ∧ ‖(x 0 s).1‖ ≤ 12 / 5) := by
  intro r v x t d
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hr_norm : ∀ s : ℝ, ‖r s‖ = 2 := by
    intro s
    have hsq : ‖r s‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      dsimp only [r]
      simp
      have hsc := Real.sin_sq_add_cos_sq s
      nlinarith
    nlinarith [norm_nonneg (r s)]
  have hr_ne : ∀ s : ℝ, r s ≠ 0 := fun s ↦ norm_ne_zero_iff.mp (by rw [hr_norm s]; norm_num)
  have hr_deriv : ∀ s : ℝ, HasDerivAt r (v s) s := by
    intro s
    have hpi : HasDerivAt (fun τ ↦ ![2 * Real.cos τ, 2 * Real.sin τ, 0])
        ![-2 * Real.sin s, 2 * Real.cos s, 0] s := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j
      · simpa [mul_neg] using (Real.hasDerivAt_cos s).const_mul (2 : ℝ)
      · simpa using (Real.hasDerivAt_sin s).const_mul (2 : ℝ)
      · simpa using hasDerivAt_const s (0 : ℝ)
    exact (e.hasFDerivAt.comp_hasDerivAt s hpi).congr_deriv (by rfl)
  have hv_deriv : ∀ s : ℝ, HasDerivAt v ((-(8 / ‖r s‖ ^ 3)) • r s) s := by
    intro s
    have hpi : HasDerivAt (fun τ ↦ ![-2 * Real.sin τ, 2 * Real.cos τ, 0])
        ![-2 * Real.cos s, -2 * Real.sin s, 0] s := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j
      · simpa using ((Real.hasDerivAt_sin s).const_mul (-2 : ℝ)).congr_deriv (by ring)
      · simpa using ((Real.hasDerivAt_cos s).const_mul (2 : ℝ)).congr_deriv (by ring)
      · simpa using hasDerivAt_const s (0 : ℝ)
    refine (e.hasFDerivAt.comp_hasDerivAt s hpi).congr_deriv ?_
    rw [hr_norm s]
    ext j
    fin_cases j <;> simp [e, r] <;> ring
  have hx_deriv : ∀ s : ℝ, HasDerivAt (x 0) (satelliteFlow 8 (x 0 s) + d s) s := by
    intro s
    have hpair := HasDerivAt.prodMk (hr_deriv s) (hv_deriv s)
    refine hpair.congr_deriv ?_
    dsimp only [x, d]
    rw [satelliteFlow_apply]
    simp
  have hΞ_val : ∀ s : ℝ,
      greedyTriggerFn (satelliteFlow 8) (satelliteBarrier 1) 0
        (fun u ↦ (4 * (0 + 1) / 1) * u) (x 0 s) = 16 / 25 := by
    intro s
    rw [greedyTriggerFn_apply, lieDeriv_satelliteFlow_satelliteBarrier 8 1 (hr_ne s),
      opNorm_fderiv_satelliteBarrier 1 (hr_ne s)]
    dsimp only [x]
    rw [satelliteBarrier_apply, hr_norm s]
    norm_num
  have htraj : IsGreedyImpulsiveTrajectory (satelliteFlow 8) satelliteJump
      (satelliteRadialController 1 0 1) (satelliteBarrier 1) 0
      (fun u ↦ (4 * (0 + 1) / 1) * u) d 0 t x := by
    rw [isGreedyImpulsiveTrajectory_iff]
    refine ⟨⟨fun _ hi ↦ (not_lt_zero hi).elim, fun n hn ↦ ?_⟩,
      fun _ hi ↦ (not_lt_zero hi).elim, fun n hn s _ ↦ ?_⟩
    · obtain rfl : n = 0 := Nat.cast_eq_zero.mp hn.symm
      exact ⟨Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦
        (hx_deriv s).continuousAt), fun s _ ↦ hx_deriv s⟩
    · obtain rfl : n = 0 := Nat.cast_eq_zero.mp hn.symm
      rw [hΞ_val s]
      norm_num
  have hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet (satelliteBarrier 1) := by
    rw [Dynamics.mem_safeSet_iff]
    dsimp only [x]
    rw [satelliteBarrier_apply, hr_norm (t 0)]
    norm_num
  have hx0_buf : (11 / 25 : ℝ) * 1 * (0 + 1) ≤
      greedyTriggerFn (satelliteFlow 8) (satelliteBarrier 1) 0
        (fun u ↦ (4 * (0 + 1) / 1) * u) (x 0 (t 0)) := by
    rw [hΞ_val (t 0)]
    norm_num
  have hsat := satellite_orbital_safety_and_miet (μ := 8) (R := 1) (dBar := 0) (η := 1) (Vmax := 4)
    zero_lt_one (by norm_num) le_rfl zero_lt_one (by norm_num) (fun _ ↦ by simp [d])
    htraj hx0_safe hx0_buf (fun _ hi ↦ (not_lt_zero hi).elim)
  exact ⟨htraj, fun s hs ↦ by simpa [t] using hsat.2.2 0 rfl s hs⟩

/-- Nontrivial `N = ⊤` periodic thruster-firing witness for `satellite_orbital_safety_and_miet`:
with `μ = 1`, `R = 1`, `dBar = 1 / 2`, `η = 2`, `Vmax = 5`, and `α r = 10 * r`, the satellite
oscillates radially between `‖r‖ = 11 / 5` and `‖r‖ = 9 / 5` with constant period
`t (i + 1) - t i = 4 / 25`, experiencing a bounded gravity-compensating disturbance `‖d s‖ ≤ 1 / 2`
and firing `satelliteRadialController 1 (1 / 2) 2` at every event trigger `t (i + 1)`. -/
theorem satellite_periodicImpulsive_witness :
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let t : ℕ → ℝ := fun i ↦ (4 / 25 : ℝ) * (i : ℝ)
    let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun i s ↦
      if i % 2 = 0 then ((11 / 5 - (5 / 2) * (s - t i)) • e₀, (-5 / 2 : ℝ) • e₀)
      else ((9 / 5 + (5 / 2) * (s - t i)) • e₀, (5 / 2 : ℝ) • e₀)
    let d : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun s ↦
      let q : ℤ := ⌊(25 / 4 : ℝ) * s⌋
      let τ : ℝ := s - (4 / 25 : ℝ) * (q : ℝ)
      let rPos : ℝ := if q % 2 = 0 then 11 / 5 - (5 / 2) * τ else 9 / 5 + (5 / 2) * τ
      (0, (1 / rPos ^ 2) • e₀)
    IsGreedyImpulsiveTrajectory (satelliteFlow 1) satelliteJump
      (satelliteRadialController 1 (1 / 2) 2) (satelliteBarrier 1) (1 / 2)
      (fun u ↦ 10 * u) d ⊤ t x ∧
      (∀ s : ℝ, ‖d s‖ ≤ 1 / 2) ∧
      (∀ i : ℕ, t (i + 1) - t i = 4 / 25) ∧
      Tendsto t atTop atTop ∧
      (∀ i : ℕ, ∀ s ∈ Icc (t i) (t (i + 1)),
        (8 / 5 : ℝ) ≤ ‖(x i s).1‖ ∧ ‖(x i s).1‖ ≤ 12 / 5) := by
  intro e₀ t x d
  have he₀_norm : ‖e₀‖ = 1 := e0_norm
  have he₀_ne : e₀ ≠ 0 := e0_ne_zero
  let ρ : ℕ → ℝ → ℝ := fun i s ↦
    if i % 2 = 0 then 11 / 5 - (5 / 2) * (s - t i) else 9 / 5 + (5 / 2) * (s - t i)
  let w : ℕ → ℝ := fun i ↦ if i % 2 = 0 then -5 / 2 else 5 / 2
  have hx_eq : ∀ i s, x i s = (ρ i s • e₀, w i • e₀) := by
    intro i s
    dsimp [x, ρ, w]
    split_ifs <;> rfl
  have hstep : ∀ i : ℕ, t (i + 1) - t i = 4 / 25 := fun i ↦ by
    dsimp [t]; push_cast; ring
  have hρ_bounds : ∀ i s, s ∈ Icc (t i) (t (i + 1)) → 9 / 5 ≤ ρ i s ∧ ρ i s ≤ 11 / 5 := by
    intro i s ⟨hlo, hhi⟩
    have hdiff : 0 ≤ s - t i ∧ s - t i ≤ 4 / 25 := ⟨sub_nonneg.mpr hlo, by linarith [hstep i]⟩
    dsimp [ρ]
    split_ifs <;> constructor <;> linarith
  have hρ_pos : ∀ i s, s ∈ Icc (t i) (t (i + 1)) → 0 < ρ i s := fun i s hs ↦ by
    linarith [(hρ_bounds i s hs).1]
  have hd_bdd : ∀ s : ℝ, ‖d s‖ ≤ 1 / 2 := by
    intro s
    dsimp only [d]
    set q : ℤ := ⌊(25 / 4 : ℝ) * s⌋
    set τ : ℝ := s - (4 / 25 : ℝ) * (q : ℝ)
    set rPos : ℝ := if q % 2 = 0 then 11 / 5 - (5 / 2) * τ else 9 / 5 + (5 / 2) * τ
    have hq_lo : (q : ℝ) ≤ (25 / 4 : ℝ) * s := Int.floor_le _
    have hq_hi : (25 / 4 : ℝ) * s < (q : ℝ) + 1 := Int.lt_floor_add_one _
    have hτ_lo : 0 ≤ τ := by dsimp [τ]; linarith
    have hτ_hi : τ < 4 / 25 := by dsimp [τ]; linarith
    have hrPos_bounds : 9 / 5 ≤ rPos ∧ rPos ≤ 11 / 5 := by
      dsimp [rPos]
      split_ifs <;> constructor <;> linarith
    have hrPos_pos : 0 < rPos := by linarith [hrPos_bounds.1]
    have hsq_ge : (81 / 25 : ℝ) ≤ rPos ^ 2 := by nlinarith [hrPos_bounds.1]
    have hdiv_le : 1 / rPos ^ 2 ≤ 25 / 81 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), he₀_norm, mul_one]
    linarith
  have hd_Ioo : ∀ i : ℕ, ∀ s ∈ Ioo (t i) (t (i + 1)), d s = (0, (1 / ρ i s ^ 2) • e₀) := by
    intro i s ⟨hlo, hhi⟩
    have hlo' : (i : ℝ) < (25 / 4 : ℝ) * s := by dsimp [t] at hlo; linarith
    have hhi' : (25 / 4 : ℝ) * s < (i : ℝ) + 1 := by
      dsimp [t] at hhi
      push_cast at hhi
      linarith
    have hq : ⌊(25 / 4 : ℝ) * s⌋ = (i : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hlo'.le, by exact_mod_cast hhi'⟩
    dsimp only [d]
    rw [hq]
    have hmod : ((i : ℤ) % 2 = 0) ↔ (i % 2 = 0) := by omega
    have hτ : s - (4 / 25 : ℝ) * ((i : ℤ) : ℝ) = s - t i := by dsimp [t]; norm_cast
    have hrPos : (if (i : ℤ) % 2 = 0 then 11 / 5 - (5 / 2) * (s - (4 / 25 : ℝ) * ((i : ℤ) : ℝ))
        else 9 / 5 + (5 / 2) * (s - (4 / 25 : ℝ) * ((i : ℤ) : ℝ))) = ρ i s := by
      dsimp [ρ]
      simp only [hτ, hmod]
    rw [hrPos]
  have hx_cont : ∀ i : ℕ, Continuous (x i) := by
    intro i
    have hρ_cont : Continuous (ρ i) := by
      dsimp [ρ]
      split_ifs
      · exact continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))
      · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have hfun : x i = fun s ↦ (ρ i s • e₀, w i • e₀) := by
      ext s <;> simp [hx_eq]
    rw [hfun]
    exact Continuous.prodMk (hρ_cont.smul continuous_const) continuous_const
  have hx_deriv : ∀ i : ℕ, ∀ s ∈ Ioo (t i) (t (i + 1)),
      HasDerivAt (x i) (satelliteFlow 1 (x i s) + d s) s := by
    intro i s hs
    have hρ_pos_s : 0 < ρ i s := hρ_pos i s (Ioo_subset_Icc_self hs)
    have hρ_deriv : HasDerivAt (ρ i) (w i) s := by
      dsimp [ρ, w]
      split_ifs
      · have h1 : HasDerivAt (fun τ ↦ (5 / 2 : ℝ) * (τ - t i)) (5 / 2) s := by
          simpa using ((hasDerivAt_id s).sub_const (t i)).const_mul (5 / 2 : ℝ)
        exact (h1.const_sub (11 / 5 : ℝ)).congr_deriv (by ring)
      · have h1 : HasDerivAt (fun τ ↦ (5 / 2 : ℝ) * (τ - t i)) (5 / 2) s := by
          simpa using ((hasDerivAt_id s).sub_const (t i)).const_mul (5 / 2 : ℝ)
        exact (h1.const_add (9 / 5 : ℝ)).congr_deriv (by ring)
    have hfst : HasDerivAt (fun τ ↦ (x i τ).1) (w i • e₀) s := by
      have hfun : (fun τ ↦ (x i τ).1) = fun τ ↦ ρ i τ • e₀ := by
        ext τ; rw [hx_eq]
      rw [hfun]
      exact hρ_deriv.smul_const e₀
    have hsnd : HasDerivAt (fun τ ↦ (x i τ).2) (0 : EuclideanSpace ℝ (Fin 3)) s := by
      have hfun : (fun τ ↦ (x i τ).2) = fun _ ↦ w i • e₀ := by
        ext τ; rw [hx_eq]
      rw [hfun]
      exact hasDerivAt_const s (w i • e₀)
    have hpair := HasDerivAt.prodMk hfst hsnd
    have hpair_eq : (fun τ ↦ ((x i τ).1, (x i τ).2)) = x i := rfl
    rw [hpair_eq] at hpair
    refine hpair.congr_deriv ?_
    rw [hx_eq, satelliteFlow_apply, hd_Ioo i s hs]
    have hnorm_fst : ‖ρ i s • e₀‖ = ρ i s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos_s, he₀_norm, mul_one]
    rw [hnorm_fst]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_add]
      rw [smul_smul, ← add_smul]
      have hzero : -(1 / ρ i s ^ 3) * ρ i s + 1 / ρ i s ^ 2 = 0 := by
        have hne : ρ i s ≠ 0 := hρ_pos_s.ne'
        field_simp
        ring
      rw [hzero, zero_smul]
  have hjump : ∀ i : ℕ,
      satelliteJump (x i (t (i + 1))) (satelliteRadialController 1 (1 / 2) 2 (x i (t (i + 1)))) =
        x (i + 1) (t (i + 1)) := by
    intro i
    have hpost : ∀ (r v : EuclideanSpace ℝ (Fin 3)),
        satelliteJump (r, v) (satelliteRadialController 1 (1 / 2) 2 (r, v)) =
          (r, (-((25 / 2 : ℝ) * ((‖r‖ - 2) / ‖r‖))) • r) := by
      intro r v
      rw [satelliteJump_apply, satelliteRadialController_apply]
      refine Prod.ext rfl ?_
      dsimp only
      have hadd : v + (-((5 * (1 / 2 + 2) / 1) * ((‖r‖ - 2 * 1) / ‖r‖)) • r - v) =
          (-((5 * (1 / 2 + 2) / 1) * ((‖r‖ - 2 * 1) / ‖r‖))) • r := by abel
      rw [hadd]
      congr 1
      ring
    rw [hx_eq, hx_eq, hpost]
    by_cases heven : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      have hρi : ρ i (t (i + 1)) = 9 / 5 := by
        dsimp [ρ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, hstep i]
        norm_num
      have hρnext : ρ (i + 1) (t (i + 1)) = 9 / 5 := by
        dsimp [ρ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, sub_self]
        norm_num
      have hwnext : w (i + 1) = 5 / 2 := by
        dsimp [w]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hodd
      rw [hρi, hρnext, hwnext]
      have hnorm9 : ‖(9 / 5 : ℝ) • e₀‖ = 9 / 5 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀_norm, mul_one]
      rw [hnorm9, smul_smul]
      have hcoeff : -((25 / 2 : ℝ) * ((9 / 5 - 2) / (9 / 5))) * (9 / 5) = 5 / 2 := by norm_num
      rw [hcoeff]
    · have heven_next : (i + 1) % 2 = 0 := by omega
      have hρi : ρ i (t (i + 1)) = 11 / 5 := by
        dsimp [ρ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, hstep i]
        norm_num
      have hρnext : ρ (i + 1) (t (i + 1)) = 11 / 5 := by
        dsimp [ρ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heven_next h, sub_self]
        norm_num
      have hwnext : w (i + 1) = -5 / 2 := by
        dsimp [w]
        exact ite_eq_left_iff.mpr fun h ↦ absurd heven_next h
      rw [hρi, hρnext, hwnext]
      have hnorm11 : ‖(11 / 5 : ℝ) • e₀‖ = 11 / 5 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀_norm, mul_one]
      rw [hnorm11, smul_smul]
      have hcoeff : -((25 / 2 : ℝ) * ((11 / 5 - 2) / (11 / 5))) * (11 / 5) = -5 / 2 := by norm_num
      rw [hcoeff]
  have hΞ_formula : ∀ i s, s ∈ Icc (t i) (t (i + 1)) →
      greedyTriggerFn (satelliteFlow 1) (satelliteBarrier 1) (1 / 2) (fun u ↦ 10 * u)
        (x i s) =
      -2 * (ρ i s - 2) * w i - |ρ i s - 2| + 8 / 5 - 10 * (ρ i s - 2) ^ 2 := by
    intro i s hs
    have hρ_pos_s : 0 < ρ i s := hρ_pos i s hs
    have hr_ne : (x i s).1 ≠ 0 := by
      rw [hx_eq]
      exact smul_ne_zero hρ_pos_s.ne' he₀_ne
    rw [greedyTriggerFn_apply, lieDeriv_satelliteFlow_satelliteBarrier 1 1 hr_ne,
      opNorm_fderiv_satelliteBarrier 1 hr_ne, hx_eq]
    have hnorm : ‖ρ i s • e₀‖ = ρ i s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos_s, he₀_norm, mul_one]
    have hinner : inner ℝ (ρ i s • e₀) (w i • e₀) = ρ i s * w i := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hbar : satelliteBarrier 1 (ρ i s • e₀, w i • e₀) = 4 / 25 - (ρ i s - 2) ^ 2 := by
      rw [satelliteBarrier_apply, hnorm]
      ring
    dsimp only
    rw [hnorm, hinner, hbar]
    have hρ_ne : ρ i s ≠ 0 := hρ_pos_s.ne'
    field_simp
    ring
  have htrig : ∀ i : ℕ, IsEventTrigger
      (greedyTriggerFn (satelliteFlow 1) (satelliteBarrier 1) (1 / 2) (fun u ↦ 10 * u))
      (x i) (t i) (t (i + 1)) := by
    intro i
    rw [isEventTrigger_iff]
    refine ⟨⟨by linarith [hstep i], ?_⟩, fun s ⟨hs_ge, hs_le⟩ ↦ ?_⟩
    · rw [hΞ_formula i (t (i + 1)) (right_mem_Icc.mpr (by linarith [hstep i]))]
      by_cases heven : i % 2 = 0
      · have hρi : ρ i (t (i + 1)) = 9 / 5 := by
          dsimp [ρ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, hstep i]
          norm_num
        have hwi : w i = -5 / 2 := by
          dsimp [w]
          exact ite_eq_left_iff.mpr fun h ↦ absurd heven h
        rw [hρi, hwi]; norm_num
      · have hρi : ρ i (t (i + 1)) = 11 / 5 := by
          dsimp [ρ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, hstep i]
          norm_num
        have hwi : w i = 5 / 2 := by
          dsimp [w]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h heven
        rw [hρi, hwi]; norm_num
    · by_contra hlt
      push Not at hlt
      have hs_Icc : s ∈ Icc (t i) (t (i + 1)) := ⟨hs_ge, hlt.le⟩
      have hΞs := hΞ_formula i s hs_Icc
      have hs_pos : 0 < greedyTriggerFn (satelliteFlow 1) (satelliteBarrier 1) (1 / 2)
          (fun u ↦ 10 * u) (x i s) := by
        rw [hΞs]
        set δ : ℝ := ρ i s - 2
        by_cases heven : i % 2 = 0
        · have hwi : w i = -5 / 2 := by
            dsimp [w]
            exact ite_eq_left_iff.mpr fun h ↦ absurd heven h
          have hδ_gt : -1 / 5 < δ := by
            dsimp [δ, ρ]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
            linarith [hstep i]
          have hδ_le : δ ≤ 1 / 5 := by
            dsimp [δ, ρ]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
            linarith
          rw [hwi]
          rcases le_total δ 0 with hδ_nonpos | hδ_nonneg
          · rw [abs_of_nonpos hδ_nonpos]
            have hfac : -2 * δ * (-5 / 2) - -δ + 8 / 5 - 10 * δ ^ 2 =
                (2 / 5) * (5 * δ + 1) * (4 - 5 * δ) := by ring
            rw [hfac]
            have h1 : 0 < 5 * δ + 1 := by linarith
            have h2 : 0 < 4 - 5 * δ := by linarith
            positivity
          · rw [abs_of_nonneg hδ_nonneg]
            nlinarith
        · have hwi : w i = 5 / 2 := by
            dsimp [w]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h heven
          have hδ_ge : -1 / 5 ≤ δ := by
            dsimp [δ, ρ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]
            linarith
          have hδ_lt : δ < 1 / 5 := by
            dsimp [δ, ρ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]
            linarith [hstep i]
          rw [hwi]
          rcases le_total δ 0 with hδ_nonpos | hδ_nonneg
          · rw [abs_of_nonpos hδ_nonpos]
            nlinarith
          · rw [abs_of_nonneg hδ_nonneg]
            have hfac : -2 * δ * (5 / 2) - δ + 8 / 5 - 10 * δ ^ 2 =
                (2 / 5) * (1 - 5 * δ) * (4 + 5 * δ) := by ring
            rw [hfac]
            have h1 : 0 < 1 - 5 * δ := by linarith
            have h2 : 0 < 4 + 5 * δ := by linarith
            positivity
      linarith
  have hα_eq : (fun u : ℝ ↦ (4 * (1 / 2 + 2) / 1) * u) = fun u ↦ 10 * u := by
    ext u; norm_num
  have htraj : IsGreedyImpulsiveTrajectory (satelliteFlow 1) satelliteJump
      (satelliteRadialController 1 (1 / 2) 2) (satelliteBarrier 1) (1 / 2)
      (fun u ↦ 10 * u) d ⊤ t x := by
    rw [isGreedyImpulsiveTrajectory_iff]
    refine ⟨⟨fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩, fun i _ ↦ htrig i,
      fun n hn ↦ by simp at hn⟩
    exact ⟨by linarith [hstep i], (hx_cont i).continuousOn, hx_deriv i, (hjump i).symm⟩
  have htraj' : IsGreedyImpulsiveTrajectory (satelliteFlow 1) satelliteJump
      (satelliteRadialController 1 (1 / 2) 2) (satelliteBarrier 1) (1 / 2)
      (fun u ↦ (4 * (1 / 2 + 2) / 1) * u) d ⊤ t x := by
    rwa [hα_eq]
  have hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet (satelliteBarrier 1) := by
    rw [mem_safeSet_satelliteBarrier_iff zero_lt_one, hx_eq]
    have hρ0 : ρ 0 (t 0) = 11 / 5 := by dsimp [ρ]; simp
    rw [hρ0]
    have hnorm : ‖(11 / 5 : ℝ) • e₀‖ = 11 / 5 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀_norm, mul_one]
    rw [hnorm]
    norm_num
  have hx0_buf : (11 / 25 : ℝ) * 1 * (1 / 2 + 2) ≤
      greedyTriggerFn (satelliteFlow 1) (satelliteBarrier 1) (1 / 2)
        (fun u ↦ (4 * (1 / 2 + 2) / 1) * u) (x 0 (t 0)) := by
    have h0_mem : t 0 ∈ Icc (t 0) (t (0 + 1)) :=
      left_mem_Icc.mpr (by dsimp [t]; norm_num)
    rw [hα_eq, hΞ_formula 0 (t 0) h0_mem]
    have hρ0 : ρ 0 (t 0) = 11 / 5 := by dsimp [ρ]; simp
    have hw0 : w 0 = -5 / 2 := by dsimp [w]
    rw [hρ0, hw0]
    norm_num
  have hvel_Icc : ∀ i : ℕ, (i : ℕ∞) < ⊤ → ∀ s ∈ Icc (t i) (t (i + 1)), ‖(x i s).2‖ ≤ (5 : ℝ) := by
    intro i _ s _
    rw [hx_eq]
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    dsimp [w]
    split_ifs <;> norm_num
  obtain ⟨⟨_, _, _, htop⟩, hsafe, _⟩ := satellite_orbital_safety_and_miet
    (μ := 1) (R := 1) (dBar := 1 / 2) (η := 2) (Vmax := 5) zero_lt_one zero_le_one
    (by norm_num) zero_lt_two (by norm_num) hd_bdd htraj' hx0_safe hx0_buf hvel_Icc
  refine ⟨htraj, hd_bdd, hstep, htop rfl, fun i s hs ↦ ?_⟩
  simpa using hsafe i (WithTop.coe_lt_top i) s hs

end SatelliteWitnesses

end Papers.arxiv_2304_08684
