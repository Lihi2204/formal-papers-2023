module

/- Source paper attribution (adapted work): Jack Dalton and Ognian Trifonov,
"Lattice Points Close to a Helix", arXiv:2303.00545 (2023-03-01),
https://arxiv.org/abs/2303.00545. Copyright (c) 2023 Jack Dalton and Ognian Trifonov.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Papers.arxiv_2303_00545.AffineLattice
public import Papers.arxiv_2303_00545.HelixLatticeBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Counterexamples to Literal Theorem 3 and Intended-Domain Non-Vacuity Witnesses

This module formalizes compiling counterexamples to the un-repaired statement of
Theorem `\ref{main}` in `main.tex` (lines 177–182), together with
joint intended-domain non-vacuity witnesses for Theorem `\ref{on}`, Corollary `\ref{cor:1}`, and
repaired Theorem `\ref{main}`.

## Main declarations

- `Papers.arxiv_2303_00545.exists_printed_main_theorem_counterexample_stdIntLattice`: explicit
  counterexample to literal Theorem `\ref{main}` on $\mathbb{Z}^3$ (`D_L = 1`, `A_L = 1 / 2`)
  with $\kappa = 10^{-4}$, $\tau = 1$, $\delta = \kappa / (\kappa^2 + \tau^2)$, and collinear points
  $(0,0,0), (0,0,1), (0,0,2) \in \mathbb{Z}^3$.
- `Papers.arxiv_2303_00545.forall_pos_printed_main_theorem_counterexample_stdIntLattice`: shows
  that for *every* choice of positive lattice constants
  $\mathcal{D}_{\mathcal{L}}, \mathcal{A}_{\mathcal{L}} > 0$, the printed middle $\delta$-bound in
  Theorem `\ref{main}` permits three collinear points in $\mathbb{Z}^3$ violating the theorem's
  conclusion.
- `Papers.arxiv_2303_00545.exists_joint_witness_helix_on_affineLattice`,
  `Papers.arxiv_2303_00545.exists_joint_witness_helix_on_stdIntLattice`,
  `Papers.arxiv_2303_00545.exists_joint_witness_helix_close_affineLattice`: concrete joint
  intended-domain witnesses confirming that all hypotheses of Theorem `\ref{on}`,
  Corollary `\ref{cor:1}`, and repaired Theorem `\ref{main}` (with $\delta > 0$ and strictly
  off-helix lattice points) are simultaneously inhabited.

## Source correspondence

- `main.tex`:
  - Theorem `\ref{main}` (lines 177–182, proof lines 652, 679, and 686):
    `Papers.arxiv_2303_00545.exists_printed_main_theorem_counterexample_stdIntLattice`,
    `Papers.arxiv_2303_00545.forall_pos_printed_main_theorem_counterexample_stdIntLattice`,
    `Papers.arxiv_2303_00545.exists_joint_witness_helix_close_affineLattice`.
  - Theorem `\ref{on}` (lines 488–493):
    `Papers.arxiv_2303_00545.exists_joint_witness_helix_on_affineLattice`.
  - Corollary `\ref{cor:1}` (lines 186–190):
    `Papers.arxiv_2303_00545.exists_joint_witness_helix_on_stdIntLattice`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical details of the Theorem `\ref{main}`
middle $\delta$-bound discrepancy.
-/

public section

namespace Papers.arxiv_2303_00545

open InnerProductGeometry PaperLib Set WithLp
open scoped EuclideanSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma zAxis_infDist_unitSpeedHelix {κ : ℝ} (hκ : 0 < κ) (z : ℝ) :
    Metric.infDist (toLp 2 ![0, 0, z]) (Set.range (unitSpeedHelix κ 1)) ≤ κ / (κ ^ 2 + 1) := by
  let s : ℝ := z * √(κ ^ 2 + 1)
  have hkt : 0 < κ ^ 2 + 1 := by positivity
  have hdist_sq : dist (toLp 2 ![0, 0, z]) (unitSpeedHelix κ 1 s) ^ 2 = (κ / (κ ^ 2 + 1)) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, unitSpeedHelix_apply_zero, unitSpeedHelix_apply_one,
      unitSpeedHelix_apply_two, Real.norm_eq_abs, sq_abs]
    have h2 : 1 / (κ ^ 2 + 1 ^ 2) * (s * √(κ ^ 2 + 1 ^ 2)) = z := by
      dsimp [s]
      have hsq : √(κ ^ 2 + 1) * √(κ ^ 2 + 1) = κ ^ 2 + 1 := Real.mul_self_sqrt hkt.le
      rw [one_pow]
      calc
        1 / (κ ^ 2 + 1) * (z * √(κ ^ 2 + 1) * √(κ ^ 2 + 1))
            = 1 / (κ ^ 2 + 1) * (z * (√(κ ^ 2 + 1) * √(κ ^ 2 + 1))) := by ring
        _ = 1 / (κ ^ 2 + 1) * (z * (κ ^ 2 + 1)) := by rw [hsq]
        _ = z := by field_simp [hkt.ne']
    have htrig := Real.cos_sq_add_sin_sq (s * √(κ ^ 2 + 1 ^ 2))
    rw [h2, sub_self, zero_pow two_ne_zero, add_zero]
    have ha : (0 - κ / (κ ^ 2 + 1 ^ 2) * Real.cos (s * √(κ ^ 2 + 1 ^ 2))) ^ 2 +
        (0 - κ / (κ ^ 2 + 1 ^ 2) * Real.sin (s * √(κ ^ 2 + 1 ^ 2))) ^ 2 =
        (κ / (κ ^ 2 + 1)) ^ 2 *
          (Real.cos (s * √(κ ^ 2 + 1 ^ 2)) ^ 2 + Real.sin (s * √(κ ^ 2 + 1 ^ 2)) ^ 2) := by ring
    rw [ha, htrig, mul_one]
  have hdist : dist (toLp 2 ![0, 0, z]) (unitSpeedHelix κ 1 s) = κ / (κ ^ 2 + 1) :=
    (sq_eq_sq₀ dist_nonneg (by positivity)).mp hdist_sq
  exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self s)).trans_eq hdist

private lemma dist_zAxis (z₁ z₂ : ℝ) :
    dist (toLp 2 ![0, 0, z₁] : ℝ³) (toLp 2 ![0, 0, z₂]) = |z₁ - z₂| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

private lemma ne_of_ofLp_two_ne {u v : ℝ³} (h : u.ofLp 2 ≠ v.ofLp 2) : u ≠ v :=
  fun heq ↦ h (congrArg (fun w : ℝ³ ↦ w.ofLp 2) heq)

private lemma linearIndependent_stdBasisFun :
    LinearIndependent ℝ ![EuclideanSpace.basisFun (Fin 3) ℝ 0,
      EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 2] := by
  have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
  convert hb using 1
  ext i
  fin_cases i <;> rfl

private lemma mem_stdIntLattice_ofLp_int (x y z : ℤ) :
    (toLp 2 ![(x : ℝ), (y : ℝ), (z : ℝ)] : ℝ³) ∈ EuclideanLattice.stdIntLattice 3 := by
  rw [EuclideanLattice.mem_stdIntLattice_iff]
  intro i
  fin_cases i
  · exact ⟨x, rfl⟩
  · exact ⟨y, rfl⟩
  · exact ⟨z, rfl⟩

/-! ### Counterexamples to Literal Theorem `\ref{main}` -/

/-- Explicit counterexample to the printed middle $\delta$-bound on the standard integer lattice
$\mathbb{Z}^3$ ($\mathcal{D}_{\mathbb{Z}^3} = 1$, $\mathcal{A}_{\mathbb{Z}^3} = 1/2$): taking
$\kappa = 10^{-4}$, $\tau = 1$, $\delta = \kappa / (\kappa^2 + \tau^2)$, and the collinear points
$(0,0,0), (0,0,1), (0,0,2) \in \mathbb{Z}^3$, every printed hypothesis holds strictly, yet the
maximal pairwise distance $2$ is strictly less than the stated lower bound. -/
theorem exists_printed_main_theorem_counterexample_stdIntLattice :
    ∃ (v₀ v₁ v₂ v₃ : ℝ³) (γ : ℝ → ℝ³) (κ τ δ : ℝ) (A₀' A₁' A₂' : ℝ³),
      LinearIndependent ℝ ![v₁, v₂, v₃] ∧
        IsUnitSpeedHelix γ κ τ ∧ 0 < τ ∧ 0 ≤ δ ∧
        let D_L := affineLatticeMinDist v₁ v₂ v₃
        let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
        δ ≤ min (D_L / 4)
          (min (D_L ^ 2 / (11 * Real.pi ^ 3) * (κ ^ 2 + τ ^ 2))
            (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))) ∧
        A₀' ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        A₁' ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        A₂' ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        Metric.infDist A₀' (Set.range γ) ≤ δ ∧
        Metric.infDist A₁' (Set.range γ) ≤ δ ∧
        Metric.infDist A₂' (Set.range γ) ≤ δ ∧
        A₀' ≠ A₁' ∧ A₁' ≠ A₂' ∧ A₀' ≠ A₂' ∧
        max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) <
          min ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
            (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ) := by
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let κ : ℝ := 1 / 10000
  let τ : ℝ := 1
  let δ : ℝ := κ / (κ ^ 2 + τ ^ 2)
  let A₀' : ℝ³ := toLp 2 ![0, 0, 0]
  let A₁' : ℝ³ := toLp 2 ![0, 0, 1]
  let A₂' : ℝ³ := toLp 2 ![0, 0, 2]
  have hκ : 0 < κ := by norm_num [κ]
  have hτ : 0 < τ := by norm_num [τ]
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  refine ⟨0, e₀, e₁, e₂, unitSpeedHelix κ τ, κ, τ, δ, A₀', A₁', A₂',
    linearIndependent_stdBasisFun, isUnitSpeedHelix_unitSpeedHelix hκ τ, hτ, hδ0, ?_⟩
  dsimp only
  rw [affineLatticeMinDist_stdIntBasis, affineLatticeCrossMinArea_stdIntBasis,
    affineLattice_stdIntBasis_eq]
  have hδ_le_κ : δ ≤ κ := by
    have hge1 : 1 ≤ κ ^ 2 + τ ^ 2 := by dsimp [κ, τ]; norm_num
    dsimp [δ]
    exact div_le_self hκ.le hge1
  have hδ_b1 : δ ≤ 1 / 4 := by linarith [show κ ≤ 1 / 4 by dsimp [κ]; norm_num]
  have hδ_b2 : δ ≤ 1 ^ 2 / (11 * Real.pi ^ 3) * (κ ^ 2 + τ ^ 2) := by
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hpi3 : Real.pi ^ 3 < 32 := by nlinarith [Real.pi_lt_d2, Real.pi_pos, hpi2]
    have h1 : 1 ^ 2 / (11 * (32 : ℝ)) < 1 ^ 2 / (11 * Real.pi ^ 3) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have h2 : δ ≤ 1 / (11 * 32) := by
      have : κ ≤ 1 / (11 * 32) := by dsimp [κ]; norm_num
      linarith
    have h3 : 1 ≤ κ ^ 2 + τ ^ 2 := by dsimp [κ, τ]; norm_num
    exact (h2.trans (by linarith)).trans (le_mul_of_one_le_right (by positivity) h3)
  have hδ_b3 : δ ≤ 2 * (1 / 2) / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2) := by
    have hpi1 : 11 * Real.pi < 35 := by linarith [Real.pi_lt_d2]
    have h1 : 1 / (35 : ℝ) ≤ 1 / (11 * Real.pi) :=
      one_div_le_one_div_of_le (by positivity) hpi1.le
    have hsqrt : 1 ≤ √(κ ^ 2 + τ ^ 2) :=
      Real.one_le_sqrt.mpr (by dsimp [κ, τ]; norm_num)
    have h2 : δ ≤ 1 / 35 := by linarith [show κ ≤ 1 / 35 by dsimp [κ]; norm_num]
    have heq : 2 * (1 / 2 : ℝ) / (11 * Real.pi) = 1 / (11 * Real.pi) := by ring
    rw [heq]
    exact (h2.trans h1).trans (le_mul_of_one_le_right (by positivity) hsqrt)
  have hd_A0 : Metric.infDist A₀' (Set.range (unitSpeedHelix κ τ)) ≤ δ := by
    simpa [A₀', δ, τ] using zAxis_infDist_unitSpeedHelix hκ 0
  have hd_A1 : Metric.infDist A₁' (Set.range (unitSpeedHelix κ τ)) ≤ δ := by
    simpa [A₁', δ, τ] using zAxis_infDist_unitSpeedHelix hκ 1
  have hd_A2 : Metric.infDist A₂' (Set.range (unitSpeedHelix κ τ)) ≤ δ := by
    simpa [A₂', δ, τ] using zAxis_infDist_unitSpeedHelix hκ 2
  have h01 : A₀' ≠ A₁' := ne_of_ofLp_two_ne (by norm_num [A₀', A₁'])
  have h12 : A₁' ≠ A₂' := ne_of_ofLp_two_ne (by norm_num [A₁', A₂'])
  have h02 : A₀' ≠ A₂' := ne_of_ofLp_two_ne (by norm_num [A₀', A₂'])
  have hd01 : dist A₀' A₁' = 1 := by simp only [A₀', A₁', dist_zAxis]; norm_num
  have hd12 : dist A₁' A₂' = 1 := by simp only [A₁', A₂', dist_zAxis]; norm_num
  have hd02 : dist A₀' A₂' = 2 := by simp only [A₀', A₂', dist_zAxis]; norm_num
  have hmax_eq : max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) = 2 := by
    rw [hd01, hd12, hd02]
    norm_num
  have hκ_rpow : (20 : ℝ) ≤ κ ^ (-(1 : ℝ) / 3) := by
    have hpow : (20 : ℝ) ^ 3 ≤ (κ ^ (-(1 : ℝ) / 3)) ^ 3 := by
      rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]
      have : (-(1 : ℝ) / 3) * (3 : ℕ) = -1 := by norm_num
      rw [this, Real.rpow_neg hκ.le, Real.rpow_one]
      dsimp [κ]
      norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hκ.le _)
      (by norm_num : 3 ≠ 0)).mp hpow
  have hhalf_rpow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow : (1 / 2 : ℝ) ^ 3 ≤ ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : 3 ≠ 0)).mp hpow
  have hlt1 : 2 < (1.2 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ := by
    have hprod : (1 / 2 : ℝ) * 20 ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) :=
      mul_le_mul hhalf_rpow hκ_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    linarith
  have hlt2 : 2 < Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hden : κ ^ 2 + τ ^ 2 ≤ 1.01 := by dsimp [κ, τ]; norm_num
    have hdiv : 3 / 1.01 ≤ Real.pi * τ / (κ ^ 2 + τ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp [τ]
      nlinarith
    linarith
  refine ⟨le_min hδ_b1 (le_min hδ_b2 hδ_b3), ?_, ?_, ?_, hd_A0, hd_A1, hd_A2,
    h01, h12, h02, ?_⟩
  · simpa [A₀'] using mem_stdIntLattice_ofLp_int 0 0 0
  · simpa [A₁'] using mem_stdIntLattice_ofLp_int 0 0 1
  · simpa [A₂'] using mem_stdIntLattice_ofLp_int 0 0 2
  · rw [hmax_eq]
    exact lt_min hlt1 hlt2

/-- Universal counterexample to the printed middle $\delta$-bound on $\mathbb{Z}^3$: for *every*
choice of positive constants $\mathcal{D}_{\mathcal{L}}, \mathcal{A}_{\mathcal{L}} > 0$, taking
$\tau = 1$ and $\kappa > 0$ sufficiently small yields a unit-speed helix $\gamma$,
$\delta = \kappa / (\kappa^2 + 1)$, and three distinct integer lattice points
$(0,0,0), (0,0,1), (0,0,2) \in \mathbb{Z}^3$ satisfying all printed hypotheses while strictly
violating the lower bound. -/
theorem forall_pos_printed_main_theorem_counterexample_stdIntLattice
    {D_L A_L : ℝ} (hD_pos : 0 < D_L) (hA_pos : 0 < A_L) :
    ∃ (γ : ℝ → ℝ³) (κ τ δ : ℝ) (A₀' A₁' A₂' : ℝ³),
      IsUnitSpeedHelix γ κ τ ∧ 0 < τ ∧ 0 ≤ δ ∧
        δ ≤ min (D_L / 4)
          (min (D_L ^ 2 / (11 * Real.pi ^ 3) * (κ ^ 2 + τ ^ 2))
            (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))) ∧
        A₀' ∈ EuclideanLattice.stdIntLattice 3 ∧
        A₁' ∈ EuclideanLattice.stdIntLattice 3 ∧
        A₂' ∈ EuclideanLattice.stdIntLattice 3 ∧
        Metric.infDist A₀' (Set.range γ) ≤ δ ∧
        Metric.infDist A₁' (Set.range γ) ≤ δ ∧
        Metric.infDist A₂' (Set.range γ) ≤ δ ∧
        A₀' ≠ A₁' ∧ A₁' ≠ A₂' ∧ A₀' ≠ A₂' ∧
        max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) <
          min ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
            (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ) := by
  let m : ℝ := min (D_L / 4) (min (D_L ^ 2 / (11 * Real.pi ^ 3)) (2 * A_L / (11 * Real.pi)))
  have hm_pos : 0 < m := by
    dsimp [m]
    exact lt_min (by positivity) (lt_min (div_pos (sq_pos_of_pos hD_pos) (by positivity))
      (div_pos (mul_pos two_pos hA_pos) (by positivity)))
  let κ : ℝ := min (1 / 10 : ℝ) (min m (A_L / 27))
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min hm_pos (div_pos hA_pos (by norm_num)))
  let τ : ℝ := 1
  let δ : ℝ := κ / (κ ^ 2 + τ ^ 2)
  let A₀' : ℝ³ := toLp 2 ![0, 0, 0]
  let A₁' : ℝ³ := toLp 2 ![0, 0, 1]
  let A₂' : ℝ³ := toLp 2 ![0, 0, 2]
  have hτ : 0 < τ := one_pos
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hκ_le_tenth : κ ≤ 1 / 10 := min_le_left _ _
  have hκ_le_m : κ ≤ m := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_le_A : κ ≤ A_L / 27 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_le_κ : δ ≤ κ := by
    have hge1 : 1 ≤ κ ^ 2 + τ ^ 2 := by dsimp [τ]; nlinarith [sq_nonneg κ]
    dsimp [δ]
    exact div_le_self hκ.le hge1
  have hδ_b1 : δ ≤ D_L / 4 := hδ_le_κ.trans (hκ_le_m.trans (min_le_left _ _))
  have hδ_b2 : δ ≤ D_L ^ 2 / (11 * Real.pi ^ 3) * (κ ^ 2 + τ ^ 2) := by
    have hm2 : δ ≤ D_L ^ 2 / (11 * Real.pi ^ 3) :=
      hδ_le_κ.trans (hκ_le_m.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hge1 : 1 ≤ κ ^ 2 + τ ^ 2 := by dsimp [τ]; nlinarith [sq_nonneg κ]
    nlinarith [show 0 ≤ D_L ^ 2 / (11 * Real.pi ^ 3) by positivity]
  have hδ_b3 : δ ≤ 2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2) := by
    have hm3 : δ ≤ 2 * A_L / (11 * Real.pi) :=
      hδ_le_κ.trans (hκ_le_m.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsqrt : 1 ≤ √(κ ^ 2 + τ ^ 2) :=
      Real.one_le_sqrt.mpr (by dsimp [τ]; nlinarith [sq_nonneg κ])
    exact hm3.trans (le_mul_of_one_le_right (by positivity) hsqrt)
  have hcube : (3 : ℝ) ^ 3 ≤ (A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ^ 3 := by
    have hA3 : (A_L ^ ((1 : ℝ) / 3)) ^ 3 = A_L := by
      rw [← Real.rpow_natCast (A_L ^ _), ← Real.rpow_mul hA_pos.le]
      norm_num
    have hκ3 : (κ ^ (-(1 : ℝ) / 3)) ^ 3 = κ⁻¹ := by
      rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]
      norm_num [Real.rpow_neg hκ.le]
    rw [mul_pow, hA3, hκ3, ← div_eq_mul_inv, le_div_iff₀ hκ]
    linarith
  have hrpow_ge : (3 : ℝ) ≤ A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) :=
    (pow_le_pow_iff_left₀ (by norm_num)
      (mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hκ.le _))
      (by norm_num : 3 ≠ 0)).mp hcube
  have hlt1 : 2 < (1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ := by
    have h1 : (1.2 : ℝ) * 3 ≤ (1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)
    linarith
  have hlt2 : 2 < Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hden : κ ^ 2 + τ ^ 2 ≤ 1.01 := by dsimp [τ]; nlinarith
    have hdiv : 3 / 1.01 ≤ Real.pi * τ / (κ ^ 2 + τ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp [τ]
      nlinarith
    linarith
  have hd01 : dist A₀' A₁' = 1 := by simp only [A₀', A₁', dist_zAxis]; norm_num
  have hd12 : dist A₁' A₂' = 1 := by simp only [A₁', A₂', dist_zAxis]; norm_num
  have hd02 : dist A₀' A₂' = 2 := by simp only [A₀', A₂', dist_zAxis]; norm_num
  have hmax_eq : max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) = 2 := by
    rw [hd01, hd12, hd02]
    norm_num
  have h01 : A₀' ≠ A₁' := ne_of_ofLp_two_ne (by norm_num [A₀', A₁'])
  have h12 : A₁' ≠ A₂' := ne_of_ofLp_two_ne (by norm_num [A₁', A₂'])
  have h02 : A₀' ≠ A₂' := ne_of_ofLp_two_ne (by norm_num [A₀', A₂'])
  refine ⟨unitSpeedHelix κ τ, κ, τ, δ, A₀', A₁', A₂',
    isUnitSpeedHelix_unitSpeedHelix hκ τ, hτ, hδ0, le_min hδ_b1 (le_min hδ_b2 hδ_b3), ?_, ?_, ?_,
    ?_, ?_, ?_, h01, h12, h02, ?_⟩
  · simpa [A₀'] using mem_stdIntLattice_ofLp_int 0 0 0
  · simpa [A₁'] using mem_stdIntLattice_ofLp_int 0 0 1
  · simpa [A₂'] using mem_stdIntLattice_ofLp_int 0 0 2
  · simpa [A₀', δ, τ] using zAxis_infDist_unitSpeedHelix hκ 0
  · simpa [A₁', δ, τ] using zAxis_infDist_unitSpeedHelix hκ 1
  · simpa [A₂', δ, τ] using zAxis_infDist_unitSpeedHelix hκ 2
  · rw [hmax_eq]
    exact lt_min hlt1 hlt2

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma four_helix_points {n : ℤ} :
    let r2 : ℝ := 16 + (4 / Real.pi) ^ 2
    let κ : ℝ := 4 / r2
    let τ : ℝ := (4 / Real.pi) / r2
    unitSpeedHelix κ τ ((n : ℝ) * (2 * Real.pi) * √r2) =
      toLp 2 ![4, 0, (8 * n : ℝ)] := by
  dsimp only
  set r2 : ℝ := 16 + (4 / Real.pi) ^ 2
  set κ : ℝ := 4 / r2
  set τ : ℝ := (4 / Real.pi) / r2
  have hr2 : 0 < r2 := by positivity
  have hkt : κ ^ 2 + τ ^ 2 = r2⁻¹ := by
    dsimp [κ, τ, r2]
    field_simp [hr2.ne']
    ring
  have ha : κ / (κ ^ 2 + τ ^ 2) = 4 := by
    rw [hkt]
    dsimp [κ]
    field_simp [hr2.ne']
  have hb : τ / (κ ^ 2 + τ ^ 2) = 4 / Real.pi := by
    rw [hkt]
    dsimp [τ]
    field_simp [hr2.ne']
  have hsqrt : √(κ ^ 2 + τ ^ 2) = (√r2)⁻¹ := by rw [hkt, Real.sqrt_inv]
  have ht : (n : ℝ) * (2 * Real.pi) * √r2 * √(κ ^ 2 + τ ^ 2) = 2 * n * Real.pi := by
    rw [hsqrt]
    field_simp [(Real.sqrt_pos.mpr hr2).ne']
  ext i
  fin_cases i
  · simp [unitSpeedHelix_apply_zero, ha, ht, show 2 * (n : ℝ) * Real.pi = n * (2 * Real.pi) by
      ring, Real.cos_int_mul_two_pi]
  · simp only [Fin.mk_one, Fin.isValue, unitSpeedHelix_apply_one, ha, ht,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show 2 * (n : ℝ) * Real.pi = 0 + n * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue, unitSpeedHelix_apply_two, hb, ht]
    change (4 / Real.pi) * (2 * (n : ℝ) * Real.pi) = 8 * (n : ℝ)
    field_simp [Real.pi_pos.ne']
    ring

/-- Joint intended-domain witness for
`Papers.arxiv_2303_00545.helix_on_affineLattice_lower_bound`: the unit-speed helix with radius
$a = 4$ and pitch $b = 4/\pi$ passes through the three distinct integer lattice points
$(4, 0, 0), (4, 0, 8), (4, 0, 16) \in \mathbb{Z}^3$, simultaneously satisfying every hypothesis
and the conclusion. -/
theorem exists_joint_witness_helix_on_affineLattice :
    ∃ (v₀ v₁ v₂ v₃ : ℝ³) (γ : ℝ → ℝ³) (κ τ s₀ s₁ s₂ : ℝ),
      LinearIndependent ℝ ![v₁, v₂, v₃] ∧
        IsUnitSpeedHelix γ κ τ ∧ 0 < τ ∧ s₀ < s₁ ∧ s₁ < s₂ ∧
        γ s₀ ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        γ s₁ ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        γ s₂ ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
        min (Real.pi * τ / (κ ^ 2 + τ ^ 2))
              ((1.5 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ≤
            dist (γ s₀) (γ s₂) ∧
          min (Real.pi / √(κ ^ 2 + τ ^ 2))
              ((2.4 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) ≤
            s₂ - s₀ := by
  let r2 : ℝ := 16 + (4 / Real.pi) ^ 2
  let κ : ℝ := 4 / r2
  let τ : ℝ := (4 / Real.pi) / r2
  have hκ : 0 < κ := by dsimp [κ, r2]; positivity
  have hτ : 0 < τ := by dsimp [τ, r2]; positivity
  have hr2 : 0 < r2 := by dsimp [r2]; positivity
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let s₀ : ℝ := 0
  let s₁ : ℝ := 2 * Real.pi * √r2
  let s₂ : ℝ := 4 * Real.pi * √r2
  have hs₀₁ : s₀ < s₁ := by dsimp [s₀, s₁]; positivity
  have hs₁₂ : s₁ < s₂ := by
    dsimp [s₁, s₂]
    nlinarith [Real.pi_pos, Real.sqrt_pos.mpr hr2]
  have hγ : IsUnitSpeedHelix (unitSpeedHelix κ τ) κ τ := isUnitSpeedHelix_unitSpeedHelix hκ τ
  have hmem : ∀ n : ℤ,
      unitSpeedHelix κ τ ((n : ℝ) * (2 * Real.pi) * √r2) ∈ affineLattice 0 e₀ e₁ e₂ := by
    intro n
    rw [affineLattice_stdIntBasis_eq, four_helix_points]
    have hm := mem_stdIntLattice_ofLp_int 4 0 (8 * n)
    push_cast at hm
    simpa using hm
  have hA₀ : unitSpeedHelix κ τ s₀ ∈ affineLattice 0 e₀ e₁ e₂ := by
    simpa [s₀] using hmem 0
  have hA₁ : unitSpeedHelix κ τ s₁ ∈ affineLattice 0 e₀ e₁ e₂ := by
    simpa [s₁] using hmem 1
  have hA₂ : unitSpeedHelix κ τ s₂ ∈ affineLattice 0 e₀ e₁ e₂ := by
    simpa [s₂, show (4 : ℝ) * Real.pi * √r2 = ((2 : ℤ) : ℝ) * (2 * Real.pi) * √r2 by
      push_cast; ring] using hmem 2
  obtain ⟨hc, ha⟩ := helix_on_affineLattice_lower_bound linearIndependent_stdBasisFun hγ hτ
    hs₀₁ hs₁₂ hA₀ hA₁ hA₂
  exact ⟨0, e₀, e₁, e₂, unitSpeedHelix κ τ, κ, τ, s₀, s₁, s₂,
    linearIndependent_stdBasisFun, hγ, hτ, hs₀₁, hs₁₂, hA₀, hA₁, hA₂, hc, ha⟩

/-- Joint intended-domain witness for the $\mathbb{Z}^3$ helix lower bound: the helix of radius $4$
and pitch $4/\pi$ satisfies $\tau \kappa^{1/3} \ge 0.4(\kappa^2 + \tau^2)$ and passes through the
three distinct lattice points $(4, 0, 0), (4, 0, 8), (4, 0, 16) \in \mathbb{Z}^3$. -/
theorem exists_joint_witness_helix_on_stdIntLattice :
    ∃ (γ : ℝ → ℝ³) (κ τ : ℝ) (A₀ A₁ A₂ : ℝ³),
      IsUnitSpeedHelix γ κ τ ∧ 0 < τ ∧
        (0.4 : ℝ) * (κ ^ 2 + τ ^ 2) ≤ τ * κ ^ ((1 : ℝ) / 3) ∧
        A₀ ∈ EuclideanLattice.stdIntLattice 3 ∧
        A₁ ∈ EuclideanLattice.stdIntLattice 3 ∧
        A₂ ∈ EuclideanLattice.stdIntLattice 3 ∧
        A₀ ∈ Set.range γ ∧ A₁ ∈ Set.range γ ∧ A₂ ∈ Set.range γ ∧
        A₀ ≠ A₁ ∧ A₁ ≠ A₂ ∧ A₀ ≠ A₂ ∧
        (1.1 : ℝ) * κ ^ (-(1 : ℝ) / 3) ≤
          max (dist A₀ A₁) (max (dist A₁ A₂) (dist A₀ A₂)) := by
  let r2 : ℝ := 16 + (4 / Real.pi) ^ 2
  let κ : ℝ := 4 / r2
  let τ : ℝ := (4 / Real.pi) / r2
  have hκ : 0 < κ := by dsimp [κ, r2]; positivity
  have hτ : 0 < τ := by dsimp [τ, r2]; positivity
  have hr2 : 0 < r2 := by dsimp [r2]; positivity
  have hr2_lt : r2 < 18 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsq : 9 < Real.pi ^ 2 := by nlinarith
    have hdiv : (4 / Real.pi) ^ 2 < 2 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      linarith
    dsimp [r2]
    linarith
  have hcond : (0.4 : ℝ) * (κ ^ 2 + τ ^ 2) ≤ τ * κ ^ ((1 : ℝ) / 3) := by
    have hkt : κ ^ 2 + τ ^ 2 = r2⁻¹ := by
      dsimp [κ, τ, r2]
      field_simp [hr2.ne']
      ring
    have hcube : (0.1 * Real.pi) ^ 3 ≤ (κ ^ ((1 : ℝ) / 3)) ^ 3 := by
      have hpow_eq : (κ ^ ((1 : ℝ) / 3)) ^ 3 = κ := by
        rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]
        norm_num
      rw [hpow_eq]
      have h1pi : (0.1 * Real.pi) ^ 2 < 0.1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have h1 : (0.1 * Real.pi) ^ 3 < 4 / 18 := by
        nlinarith [Real.pi_lt_d2, Real.pi_pos, h1pi]
      have h2 : (4 / 18 : ℝ) < 4 / r2 :=
        div_lt_div_of_pos_left (by norm_num) hr2 hr2_lt
      exact (h1.trans h2).le
    have hcoef : 0.1 * Real.pi ≤ κ ^ ((1 : ℝ) / 3) :=
      (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hκ.le _)
        (by norm_num : 3 ≠ 0)).mp hcube
    have hmul := mul_le_mul_of_nonneg_left hcoef hτ.le
    rw [hkt]
    have hlhs : (0.4 : ℝ) * r2⁻¹ = τ * (0.1 * Real.pi) := by
      dsimp [τ]
      field_simp [hr2.ne', Real.pi_pos.ne']
      ring
    linarith
  let A₀ : ℝ³ := toLp 2 ![4, 0, 0]
  let A₁ : ℝ³ := toLp 2 ![4, 0, 8]
  let A₂ : ℝ³ := toLp 2 ![4, 0, 16]
  have hA₀L : A₀ ∈ EuclideanLattice.stdIntLattice 3 := by
    simpa [A₀] using mem_stdIntLattice_ofLp_int 4 0 0
  have hA₁L : A₁ ∈ EuclideanLattice.stdIntLattice 3 := by
    simpa [A₁] using mem_stdIntLattice_ofLp_int 4 0 8
  have hA₂L : A₂ ∈ EuclideanLattice.stdIntLattice 3 := by
    simpa [A₂] using mem_stdIntLattice_ofLp_int 4 0 16
  have hA₀H : A₀ ∈ Set.range (unitSpeedHelix κ τ) :=
    ⟨0, by simpa [A₀] using four_helix_points (n := 0)⟩
  have hA₁H : A₁ ∈ Set.range (unitSpeedHelix κ τ) :=
    ⟨2 * Real.pi * √r2, by simpa [A₁] using four_helix_points (n := 1)⟩
  have hA₂H : A₂ ∈ Set.range (unitSpeedHelix κ τ) :=
    ⟨4 * Real.pi * √r2, by
      have hp := four_helix_points (n := 2)
      dsimp only at hp
      rw [show (4 : ℝ) * Real.pi * √r2 = ((2 : ℤ) : ℝ) * (2 * Real.pi) * √r2 by
        push_cast; ring]
      rw [hp]
      simp only [A₂]
      norm_num⟩
  have h01 : A₀ ≠ A₁ := ne_of_ofLp_two_ne (by norm_num [A₀, A₁])
  have h12 : A₁ ≠ A₂ := ne_of_ofLp_two_ne (by norm_num [A₁, A₂])
  have h02 : A₀ ≠ A₂ := ne_of_ofLp_two_ne (by norm_num [A₀, A₂])
  have hγ := isUnitSpeedHelix_unitSpeedHelix hκ τ
  have hres := helix_on_stdIntLattice_lower_bound hγ hτ hcond hA₀L hA₁L hA₂L hA₀H hA₁H hA₂H
    h01 h12 h02
  exact ⟨unitSpeedHelix κ τ, κ, τ, A₀, A₁, A₂, hγ, hτ, hcond, hA₀L, hA₁L, hA₂L,
    hA₀H, hA₁H, hA₂H, h01, h12, h02, hres⟩

/-- Joint intended-domain witness for the repaired three-point helix-proximity bound with strictly
positive $\delta = 10^{-3}$ and three distinct affine-lattice points
($A_0' \notin \gamma(\mathbb{R})$ and $\mathrm{infDist}(A_i', \gamma(\mathbb{R})) \le \delta$):
shifted standard lattice $\mathcal{L}((\delta/2, 0, 0), e_0, e_1, e_2)$ and the helix of radius
$4$ and pitch $4/\pi$. -/
theorem exists_joint_witness_helix_close_affineLattice :
    ∃ (v₀ v₁ v₂ v₃ : ℝ³) (γ : ℝ → ℝ³) (κ τ δ : ℝ) (A₀' A₁' A₂' : ℝ³),
      LinearIndependent ℝ ![v₁, v₂, v₃] ∧
        IsUnitSpeedHelix γ κ τ ∧ 0 < τ ∧ 0 < δ ∧
        let D_L := affineLatticeMinDist v₁ v₂ v₃
        let A_L := affineLatticeCrossMinArea v₁ v₂ v₃
        δ ≤ min (D_L / 4)
          (min (4 * D_L ^ 2 * κ ^ 2 / (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
            (2 * A_L / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))) ∧
        A₀' ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        A₁' ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        A₂' ∈ affineLattice v₀ v₁ v₂ v₃ ∧
        A₀' ∉ Set.range γ ∧
        Metric.infDist A₀' (Set.range γ) ≤ δ ∧
        Metric.infDist A₁' (Set.range γ) ≤ δ ∧
        Metric.infDist A₂' (Set.range γ) ≤ δ ∧
        A₀' ≠ A₁' ∧ A₁' ≠ A₂' ∧ A₀' ≠ A₂' ∧
        min ((1.2 : ℝ) * A_L ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) - 2 * δ)
            (Real.pi * τ / (κ ^ 2 + τ ^ 2) - 2 * δ) ≤
          max (dist A₀' A₁') (max (dist A₁' A₂') (dist A₀' A₂')) := by
  let r2 : ℝ := 16 + (4 / Real.pi) ^ 2
  let κ : ℝ := 4 / r2
  let τ : ℝ := (4 / Real.pi) / r2
  let δ : ℝ := 1 / 1000
  let v₀ : ℝ³ := toLp 2 ![δ / 2, 0, 0]
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hκ : 0 < κ := by dsimp [κ, r2]; positivity
  have hτ : 0 < τ := by dsimp [τ, r2]; positivity
  have hδ : 0 < δ := by norm_num [δ]
  have hr2 : 0 < r2 := by dsimp [r2]; positivity
  have hr2_gt : 16 < r2 := by
    dsimp [r2]
    linarith [sq_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)]
  have hr2_lt : r2 < 18 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsq : 9 < Real.pi ^ 2 := by nlinarith
    have hdiv : (4 / Real.pi) ^ 2 < 2 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      linarith
    dsimp [r2]
    linarith
  have hkt : κ ^ 2 + τ ^ 2 = r2⁻¹ := by
    dsimp [κ, τ, r2]
    field_simp [hr2.ne']
    ring
  have hsqrt : √(κ ^ 2 + τ ^ 2) = (√r2)⁻¹ := by rw [hkt, Real.sqrt_inv]
  have hδ_b1 : δ ≤ affineLatticeMinDist e₀ e₁ e₂ / 4 := by
    rw [affineLatticeMinDist_stdIntBasis]
    norm_num [δ]
  have hδ_b2 :
      δ ≤ 4 * affineLatticeMinDist e₀ e₁ e₂ ^ 2 * κ ^ 2 /
        (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)) := by
    rw [affineLatticeMinDist_stdIntBasis]
    have hκ_gt : 2 / 9 < κ := by
      have : (2 / 9 : ℝ) = 4 / 18 := by norm_num
      rw [this]
      exact div_lt_div_of_pos_left (by norm_num) hr2 hr2_lt
    have hsqrt_lt : √(κ ^ 2 + τ ^ 2) < 1 / 4 := by
      rw [hsqrt]
      have h4_lt : 4 < √r2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; exact hr2_gt)
      exact inv_lt_of_inv_lt₀ (by positivity) (by linarith)
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hpi3 : Real.pi ^ 3 < 32 := by nlinarith [Real.pi_lt_d2, Real.pi_pos, hpi2]
    have hden_lt : 11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2) < 88 := by
      nlinarith [Real.sqrt_nonneg (κ ^ 2 + τ ^ 2), pow_pos Real.pi_pos 3]
    have hnum_gt : (16 / 81 : ℝ) < 4 * 1 ^ 2 * κ ^ 2 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hden_lt hδ
    have h11 : δ * 88 < 16 / 81 := by dsimp [δ]; norm_num
    exact ((hmul.trans h11).trans hnum_gt).le
  have hδ_b3 :
      δ ≤ 2 * affineLatticeCrossMinArea e₀ e₁ e₂ / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2) := by
    rw [affineLatticeCrossMinArea_stdIntBasis]
    have hsqrt_gt : 1 / 5 < √(κ ^ 2 + τ ^ 2) := by
      rw [hsqrt]
      have hlt5 : √r2 < 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
        exact Real.sqrt_lt_sqrt hr2.le (by linarith)
      rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr hr2)]
      exact hlt5
    have hpi1 : 11 * Real.pi < 35 := by linarith [Real.pi_lt_d2]
    have h1 : 1 / (35 : ℝ) < 1 / (11 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) hpi1
    have heq : 2 * (1 / 2 : ℝ) / (11 * Real.pi) = 1 / (11 * Real.pi) := by ring
    rw [heq]
    have hprod : (1 / 35 : ℝ) * (1 / 5) ≤ 1 / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2) :=
      mul_le_mul h1.le hsqrt_gt.le (by norm_num) (by positivity)
    linarith [show δ = 1 / 1000 from rfl]
  have hδ_le :
      δ ≤ min (affineLatticeMinDist e₀ e₁ e₂ / 4)
        (min (4 * affineLatticeMinDist e₀ e₁ e₂ ^ 2 * κ ^ 2 /
            (11 * Real.pi ^ 3 * √(κ ^ 2 + τ ^ 2)))
          (2 * affineLatticeCrossMinArea e₀ e₁ e₂ / (11 * Real.pi) * √(κ ^ 2 + τ ^ 2))) :=
    le_min hδ_b1 (le_min hδ_b2 hδ_b3)
  let A₀' : ℝ³ := toLp 2 ![4 + δ / 2, 0, 0]
  let A₁' : ℝ³ := toLp 2 ![4 + δ / 2, 0, 8]
  let A₂' : ℝ³ := toLp 2 ![4 + δ / 2, 0, 16]
  have hmem_shift : ∀ n : ℤ, toLp 2 ![4 + δ / 2, 0, (8 * n : ℝ)] ∈ affineLattice v₀ e₀ e₁ e₂ := by
    intro n
    rw [mem_affineLattice_iff]
    refine ⟨4, 0, 8 * n, ?_⟩
    ext i
    fin_cases i
    · simp [v₀, e₀, e₁, e₂, EuclideanSpace.basisFun_apply]; ring
    · simp [v₀, e₀, e₁, e₂, EuclideanSpace.basisFun_apply]
    · simp [v₀, e₀, e₁, e₂, EuclideanSpace.basisFun_apply]
  have hA₀L : A₀' ∈ affineLattice v₀ e₀ e₁ e₂ := by simpa [A₀'] using hmem_shift 0
  have hA₁L : A₁' ∈ affineLattice v₀ e₀ e₁ e₂ := by simpa [A₁'] using hmem_shift 1
  have hA₂L : A₂' ∈ affineLattice v₀ e₀ e₁ e₂ := by
    have h2 := hmem_shift 2
    rw [show (8 * ((2 : ℤ) : ℝ)) = 16 by norm_num] at h2
    exact h2
  have hdist_shift : ∀ (z : ℝ) (s : ℝ),
      unitSpeedHelix κ τ s = toLp 2 ![4, 0, z] →
      dist (toLp 2 ![4 + δ / 2, 0, z]) (unitSpeedHelix κ τ s) ≤ δ := by
    intro z s hs
    refine (sq_le_sq₀ dist_nonneg hδ.le).mp ?_
    rw [hs, dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    norm_num [δ]
  have hd_A₀ : Metric.infDist A₀' (Set.range (unitSpeedHelix κ τ)) ≤ δ :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self 0)).trans
      (hdist_shift 0 0 (by simpa using four_helix_points (n := 0)))
  have hd_A₁ : Metric.infDist A₁' (Set.range (unitSpeedHelix κ τ)) ≤ δ :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self (2 * Real.pi * √r2))).trans
      (hdist_shift 8 (2 * Real.pi * √r2) (by simpa using four_helix_points (n := 1)))
  have hd_A₂ : Metric.infDist A₂' (Set.range (unitSpeedHelix κ τ)) ≤ δ :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self (4 * Real.pi * √r2))).trans
      (hdist_shift 16 (4 * Real.pi * √r2) (by
        have hp := four_helix_points (n := 2)
        dsimp only at hp
        rw [show (4 : ℝ) * Real.pi * √r2 = ((2 : ℤ) : ℝ) * (2 * Real.pi) * √r2 by
          push_cast; ring, hp]
        norm_num))
  have hnot_mem : A₀' ∉ Set.range (unitSpeedHelix κ τ) := by
    rintro ⟨s, hs⟩
    have ha : κ / (κ ^ 2 + τ ^ 2) = 4 := by
      rw [hkt]; dsimp [κ]; field_simp [hr2.ne']
    have hx := congrArg (fun v : ℝ³ ↦ v.ofLp 0) hs
    have hy := congrArg (fun v : ℝ³ ↦ v.ofLp 1) hs
    simp only [unitSpeedHelix_apply_zero, unitSpeedHelix_apply_one, ha, A₀',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    have hsq : (4 * Real.cos (s * √(κ ^ 2 + τ ^ 2))) ^ 2 +
        (4 * Real.sin (s * √(κ ^ 2 + τ ^ 2))) ^ 2 = (4 + δ / 2) ^ 2 + 0 ^ 2 := by
      rw [hx, hy]
    have hsc : (4 * Real.cos (s * √(κ ^ 2 + τ ^ 2))) ^ 2 +
        (4 * Real.sin (s * √(κ ^ 2 + τ ^ 2))) ^ 2 = 16 := by
      linear_combination 16 * Real.cos_sq_add_sin_sq (s * √(κ ^ 2 + τ ^ 2))
    rw [hsc] at hsq
    norm_num [δ] at hsq
  have h01 : A₀' ≠ A₁' := ne_of_ofLp_two_ne (by norm_num [A₀', A₁'])
  have h12 : A₁' ≠ A₂' := ne_of_ofLp_two_ne (by norm_num [A₁', A₂'])
  have h02 : A₀' ≠ A₂' := ne_of_ofLp_two_ne (by norm_num [A₀', A₂'])
  have hγ := isUnitSpeedHelix_unitSpeedHelix hκ τ
  have hres := helix_close_affineLattice_lower_bound linearIndependent_stdBasisFun hγ hτ hδ.le
    hδ_le hA₀L hA₁L hA₂L hd_A₀ hd_A₁ hd_A₂ h01 h12 h02
  exact ⟨v₀, e₀, e₁, e₂, unitSpeedHelix κ τ, κ, τ, δ, A₀', A₁', A₂',
    linearIndependent_stdBasisFun, hγ, hτ, hδ, hδ_le, hA₀L, hA₁L, hA₂L, hnot_mem,
    hd_A₀, hd_A₁, hd_A₂, h01, h12, h02, hres⟩

end Papers.arxiv_2303_00545
