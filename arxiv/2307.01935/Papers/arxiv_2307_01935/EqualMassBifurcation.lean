module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01935.TwoDumbbells
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
/-!
# Pairwise Equal-Mass Two-Dumbbell Problem: Symmetric Families & Pitchfork IFT Machinery
Chapter 5, Section 5.3.3 of Jodin Morey, *Relative Equilibria of Dumbbells Orbiting in a Planar
Newtonian Gravitational System* (`arXiv:2307.01935v1`, lines 1262–1635), under standard Lean
axioms: (1) `TwoDumbbells.IsPairwiseEqualMass`, symmetric families (including Erratum 7 odd/even
`r = 0, ℓ₁ = 1 / 2` analysis) & `θ₁ = θ₂` reduction; (2) odd pitchfork blow-up IFT
(`exists_pitchfork_bifurcation_branch`, `involutiveOrthMatrix`,
`pitchforkQuadApprox_coeff_and_jet`); (3) `angularGrad_symmetric_odd` and trapezoid
`dist2DB`/`trapezoidAngMomSq` identities. -/
@[expose] public section
namespace Papers.arxiv_2307_01935
open Filter Matrix Polynomial Set
open scoped Topology BigOperators ContDiff
/-! ### 1. Pairwise Equal-Mass Specialization, Symmetric Families & `θ₁ = θ₂` Reduction -/
namespace TwoDumbbells
/-- Pairwise equal-mass condition `x₁₁ = 1 / 2 ∧ x₂₁ = 1 / 2` (Section 5.3.3, line 1270). -/
def IsPairwiseEqualMass (S : TwoDumbbells) : Prop := S.x₁₁ = 1 / 2 ∧ S.x₂₁ = 1 / 2
theorem isPairwiseEqualMass_def (S : TwoDumbbells) :
    S.IsPairwiseEqualMass = (S.x₁₁ = 1 / 2 ∧ S.x₂₁ = 1 / 2) := rfl
@[simp] theorem isPairwiseEqualMass_iff (S : TwoDumbbells) :
    S.IsPairwiseEqualMass ↔ S.x₁₁ = 1 / 2 ∧ S.x₂₁ = 1 / 2 := Iff.rfl
theorem isPairwiseEqualMass_equalMass {M₁ ℓ₁ : ℝ} (hM₁ : 0 < M₁) (hM₁_lt : M₁ < 1)
    (hℓ₁ : 0 < ℓ₁) (hℓ₁_lt : ℓ₁ < 1) :
    (equalMass M₁ ℓ₁ hM₁ hM₁_lt hℓ₁ hℓ₁_lt).IsPairwiseEqualMass := ⟨rfl, rfl⟩
theorem IsPairwiseEqualMass.x₁₂_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass) :
    S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum, hS.1]
theorem IsPairwiseEqualMass.x₂₂_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass) :
    S.x₂₂ = 1 / 2 := by linarith [S.hx₂_sum, hS.2]
theorem IsPairwiseEqualMass.moi₁_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass) :
    S.moi₁ = S.ℓ₁ ^ 2 / (4 * S.M₂) := by rw [S.moi₁_def, hS.1, hS.x₁₂_eq]; ring
theorem IsPairwiseEqualMass.moi₂_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass) :
    S.moi₂ = S.ℓ₂ ^ 2 / (4 * S.M₁) := by rw [S.moi₂_def, hS.2, hS.x₂₂_eq]; ring
theorem IsPairwiseEqualMass.rodOffset₁_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (u : Fin 2) : S.rodOffset₁ u = (-1 : ℝ) ^ (u.val + 1) * (S.ℓ₁ / 2) := by
  fin_cases u <;> simp [hS.1, hS.x₁₂_eq] <;> ring
theorem IsPairwiseEqualMass.rodOffset₂_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (v : Fin 2) : S.rodOffset₂ v = (-1 : ℝ) ^ (v.val + 1) * (S.ℓ₂ / 2) := by
  fin_cases v <;> simp [hS.2, hS.x₂₂_eq] <;> ring
/-- Equal-mass pairwise distance formula `\eqref{eq:EqMass_Distances}` (line 1281). -/
theorem IsPairwiseEqualMass.dist2DB_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (u v : Fin 2) (r θ₁ θ₂ : ℝ) : S.dist2DB u v r θ₁ θ₂ =
      Real.sqrt (r ^ 2 - (-1 : ℝ) ^ (u.val + 1) * S.ℓ₁ * r * Real.cos θ₁ +
        (-1 : ℝ) ^ (v.val + 1) * S.ℓ₂ * r * Real.cos θ₂ -
        (-1 : ℝ) ^ (u.val + v.val) * (1 / 2) * S.ℓ₁ * S.ℓ₂ * Real.cos (θ₁ - θ₂) +
        (1 / 4) * (S.ℓ₁ ^ 2 + S.ℓ₂ ^ 2)) := by
  rw [dist2DB_def]; congr 1
  fin_cases u <;> fin_cases v <;> simp [hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq] <;> ring
/-- First equal-mass angular requirement `\eqref{eq:EqMass_Angular_Requirements}` (line 1273). -/
theorem IsPairwiseEqualMass.angularReq₁_iff {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (L : ℝ) {r θ₁ θ₂ : ℝ} (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    deriv (fun θ₁' ↦ S.amendedPotential2DB L r θ₁' θ₂) θ₁ = 0 ↔
      (S.ℓ₂ * Real.sin (θ₁ - θ₂) - 2 * r * Real.sin θ₁) *
          (1 / (S.dist2DB 0 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 1 0 r θ₁ θ₂) ^ 3) +
        (S.ℓ₂ * Real.sin (θ₁ - θ₂) + 2 * r * Real.sin θ₁) *
          (1 / (S.dist2DB 1 1 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 0 1 r θ₁ θ₂) ^ 3) = 0 := by
  rw [S.angularReq₁_eq_zero_iff L hd, hS.2, hS.x₂₂_eq]; constructor <;> intro h <;> linarith
/-- Second equal-mass angular requirement `\eqref{eq:EqMass_Angular_Requirements}` (line 1274). -/
theorem IsPairwiseEqualMass.angularReq₂_iff {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (L : ℝ) {r θ₁ θ₂ : ℝ} (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    deriv (fun θ₂' ↦ S.amendedPotential2DB L r θ₁ θ₂') θ₂ = 0 ↔
      (S.ℓ₁ * Real.sin (θ₁ - θ₂) - 2 * r * Real.sin θ₂) *
          (1 / (S.dist2DB 0 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 0 1 r θ₁ θ₂) ^ 3) -
        (S.ℓ₁ * Real.sin (θ₁ - θ₂) + 2 * r * Real.sin θ₂) *
          (1 / (S.dist2DB 1 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 1 1 r θ₁ θ₂) ^ 3) = 0 := by
  rw [S.angularReq₂_eq_zero_iff L hd, hS.1, hS.x₁₂_eq]; constructor <;> intro h <;> linarith
/-- Equal-mass radial `L²` equation `\eqref{eq:EqMass_LS}` (lines 1285–1288). -/
theorem IsPairwiseEqualMass.angMomSq2DB_eq {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (r θ₁ θ₂ : ℝ) : S.angMomSq2DB r θ₁ θ₂ = (r ^ 2 + S.moiSum) ^ 2 / (8 * r) *
      ((2 * r + S.ℓ₁ * Real.cos θ₁ - S.ℓ₂ * Real.cos θ₂) / (S.dist2DB 0 0 r θ₁ θ₂) ^ 3 +
        (2 * r + S.ℓ₁ * Real.cos θ₁ + S.ℓ₂ * Real.cos θ₂) / (S.dist2DB 0 1 r θ₁ θ₂) ^ 3 +
        (2 * r - S.ℓ₁ * Real.cos θ₁ - S.ℓ₂ * Real.cos θ₂) / (S.dist2DB 1 0 r θ₁ θ₂) ^ 3 +
        (2 * r - S.ℓ₁ * Real.cos θ₁ + S.ℓ₂ * Real.cos θ₂) / (S.dist2DB 1 1 r θ₁ θ₂) ^ 3) := by
  rw [S.angMomSq2DB_expand, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq]; ring
/-- Collinear family `ℛ_C` (`(θ₁, θ₂) = (0, 0)`, line 1419): both angular partials vanish. -/
theorem IsPairwiseEqualMass.collinear_angular_eq_zero {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (L r : ℝ) (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r 0 0) :
    deriv (fun θ₁' ↦ S.amendedPotential2DB L r θ₁' 0) 0 = 0 ∧
      deriv (fun θ₂' ↦ S.amendedPotential2DB L r 0 θ₂') 0 = 0 := by
  rw [hS.angularReq₁_iff L hd, hS.angularReq₂_iff L hd]; simp
/-- First perpendicular family `ℛ_{P₁}` (`(θ₁, θ₂) = (π / 2, 0)`, line 1419). -/
theorem IsPairwiseEqualMass.perp₁_angular_eq_zero {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (L r : ℝ)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r (Real.pi / 2) 0) :
    deriv (fun θ₁' ↦ S.amendedPotential2DB L r θ₁' 0) (Real.pi / 2) = 0 ∧
      deriv (fun θ₂' ↦ S.amendedPotential2DB L r (Real.pi / 2) θ₂') 0 = 0 := by
  rw [hS.angularReq₁_iff L hd, hS.angularReq₂_iff L hd]; simp [dist2DB_def, hS.1, hS.x₁₂_eq]
/-- Second perpendicular family `ℛ_{P₂}` (`(θ₁, θ₂) = (0, π / 2)`, line 1419). -/
theorem IsPairwiseEqualMass.perp₂_angular_eq_zero {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (L r : ℝ)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r 0 (Real.pi / 2)) :
    deriv (fun θ₁' ↦ S.amendedPotential2DB L r θ₁' (Real.pi / 2)) 0 = 0 ∧
      deriv (fun θ₂' ↦ S.amendedPotential2DB L r 0 θ₂') (Real.pi / 2) = 0 := by
  rw [hS.angularReq₁_iff L hd, hS.angularReq₂_iff L hd]; simp [dist2DB_def, hS.2, hS.x₂₂_eq]; ring
/-- Trapezoid family `ℛ_T` (`(θ₁, θ₂) = (π / 2, π / 2)`, lines 1265–1270 & 1419). -/
theorem IsPairwiseEqualMass.trapezoid_angular_eq_zero {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (L r : ℝ)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r (Real.pi / 2) (Real.pi / 2)) :
    deriv (fun θ₁' ↦ S.amendedPotential2DB L r θ₁' (Real.pi / 2)) (Real.pi / 2) = 0 ∧
      deriv (fun θ₂' ↦ S.amendedPotential2DB L r (Real.pi / 2) θ₂') (Real.pi / 2) = 0 := by
  rw [hS.angularReq₁_iff L hd, hS.angularReq₂_iff L hd]
  simp [dist2DB_def, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq]; ring
/-- **Erratum 7 Repair** (Section 5.3.3, line 1496): for `ℓ₁ = 1 / 2`, `r = 0`, and odd `n`,
`(θ₂ + n * (π / 2), θ₂)` is collision-free with all distances `√(1 / 8)` and `V_{θᵢ} = 0`. -/
theorem IsPairwiseEqualMass.zeroRadius_family_angular_eq_zero {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (hℓ : S.ℓ₁ = 1 / 2) (L θ₂ : ℝ) {n : ℤ} (hn : Odd n) :
    (∀ u v : Fin 2, S.dist2DB u v 0 (θ₂ + n * (Real.pi / 2)) θ₂ = Real.sqrt (1 / 8)) ∧
      (∀ u v : Fin 2, 0 < S.dist2DB u v 0 (θ₂ + n * (Real.pi / 2)) θ₂) ∧
      deriv (fun θ₁' ↦ S.amendedPotential2DB L 0 θ₁' θ₂) (θ₂ + n * (Real.pi / 2)) = 0 ∧
      deriv (fun θ₂' ↦ S.amendedPotential2DB L 0 (θ₂ + n * (Real.pi / 2)) θ₂') θ₂ = 0 := by
  obtain ⟨k, rfl⟩ := hn
  have hℓ₂ : S.ℓ₂ = 1 / 2 := by linarith [S.hℓ_sum, hℓ]
  have hcos : Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / 2)) = 0 := by
    rw [show (2 * (k : ℝ) + 1) * (Real.pi / 2) = k * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, neg_eq_zero]; exact Real.sin_int_mul_pi k
  have hd_all (u v : Fin 2) :
      S.dist2DB u v 0 (θ₂ + (2 * (k : ℝ) + 1) * (Real.pi / 2)) θ₂ = Real.sqrt (1 / 8) := by
    rw [dist2DB_def]; congr 1; fin_cases u <;> fin_cases v <;>
      simp [hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq, hℓ, hℓ₂, add_sub_cancel_left, hcos] <;> norm_num
  have hd : ∀ u v : Fin 2,
      0 < S.dist2DB u v 0 (θ₂ + (2 * (k : ℝ) + 1) * (Real.pi / 2)) θ₂ :=
    fun u v ↦ (hd_all u v).symm ▸ Real.sqrt_pos.mpr (by norm_num)
  push_cast
  refine ⟨hd_all, hd, ?_⟩
  rw [hS.angularReq₁_iff L hd, hS.angularReq₂_iff L hd, hd_all 0 0, hd_all 1 0, hd_all 1 1,
    hd_all 0 1]
  simp
/-- **Erratum 7 Collision** (Section 5.3.3, line 1496): for `ℓ₁ = 1 / 2`, `r = 0`, and any even
`n`, `(θ₂ + n * (π / 2), θ₂)` places two dumbbell endpoints in exact collision (`dist2DB = 0`). -/
theorem IsPairwiseEqualMass.zeroRadius_family_even_collision {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (hℓ : S.ℓ₁ = 1 / 2) (θ₂ : ℝ) {n : ℤ} (hn : Even n) :
    ∃ u v : Fin 2, S.dist2DB u v 0 (θ₂ + n * (Real.pi / 2)) θ₂ = 0 := by
  obtain ⟨k, rfl⟩ := hn
  have hℓ₂ : S.ℓ₂ = 1 / 2 := by linarith [S.hℓ_sum, hℓ]
  have hcos : Real.cos (((k + k : ℤ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ k := by
    push_cast; rw [show ((k : ℝ) + k) * (Real.pi / 2) = k * Real.pi by ring, Real.cos_int_mul_pi]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨0, 0, ?_⟩
    simp only [dist2DB_def, distSq2DB_00, hS.x₁₂_eq, hS.x₂₂_eq, hℓ, hℓ₂, add_sub_cancel_left]
    rw [hcos, show (-1 : ℝ) ^ (m + m : ℤ) = 1 by
      rw [show (m + m : ℤ) = 2 * m by ring, _root_.zpow_mul]; norm_num]
    norm_num
  · refine ⟨0, 1, ?_⟩
    simp only [dist2DB_def, distSq2DB_01, hS.x₁₂_eq, hS.2, hℓ, hℓ₂, add_sub_cancel_left]
    rw [hcos, show (-1 : ℝ) ^ (2 * m + 1 : ℤ) = -1 by
      rw [zpow_add₀ (by norm_num), _root_.zpow_mul]; norm_num]
    norm_num
/-- Equal-angle (`θ₁ = θ₂`) distance formulas in Section 5.3.3 (lines 1296–1297). -/
theorem IsPairwiseEqualMass.dist2DB_same_angle {S : TwoDumbbells} (hS : S.IsPairwiseEqualMass)
    (r θ₁ : ℝ) :
    S.dist2DB 0 0 r θ₁ θ₁ =
        Real.sqrt (r ^ 2 + (S.ℓ₁ - S.ℓ₂) * r * Real.cos θ₁ + (1 / 4) * (S.ℓ₁ - S.ℓ₂) ^ 2) ∧
      S.dist2DB 0 1 r θ₁ θ₁ = Real.sqrt (r ^ 2 + r * Real.cos θ₁ + 1 / 4) ∧
      S.dist2DB 1 0 r θ₁ θ₁ = Real.sqrt (r ^ 2 - r * Real.cos θ₁ + 1 / 4) ∧
      S.dist2DB 1 1 r θ₁ θ₁ =
        Real.sqrt (r ^ 2 - (S.ℓ₁ - S.ℓ₂) * r * Real.cos θ₁ + (1 / 4) * (S.ℓ₁ - S.ℓ₂) ^ 2) := by
  have h2 : S.ℓ₁ ^ 2 + S.ℓ₂ ^ 2 + 2 * S.ℓ₁ * S.ℓ₂ = 1 := by
    linear_combination (S.ℓ₁ + S.ℓ₂ + 1) * S.hℓ_sum
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dist2DB_def] <;> congr 1
  · simp [hS.x₁₂_eq, hS.x₂₂_eq]; ring
  · simp [hS.2, hS.x₁₂_eq]; linear_combination (r * Real.cos θ₁) * S.hℓ_sum + (1 / 4 : ℝ) * h2
  · simp [hS.1, hS.x₂₂_eq]; linear_combination (-r * Real.cos θ₁) * S.hℓ_sum + (1 / 4 : ℝ) * h2
  · simp [hS.1, hS.2]; ring
/-- For `r > 0` and `θ₁ = θ₂`, `d₀₀ = d₁₁ ∧ d₀₁ = d₁₀` iff `cos θ₁ = 0` (line 1302). -/
theorem IsPairwiseEqualMass.same_angle_trapezoid_pairing_iff {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) {r θ₁ : ℝ} (hr : 0 < r) :
    (S.dist2DB 0 0 r θ₁ θ₁ = S.dist2DB 1 1 r θ₁ θ₁ ∧
      S.dist2DB 0 1 r θ₁ θ₁ = S.dist2DB 1 0 r θ₁ θ₁) ↔ Real.cos θ₁ = 0 := by
  obtain ⟨hd00, hd01, hd10, hd11⟩ := hS.dist2DB_same_angle r θ₁
  refine ⟨fun ⟨_, h01⟩ ↦ ?_, fun hcos ↦ by rw [hd00, hd01, hd10, hd11, hcos]; simp⟩
  have hsq := congr_arg (· ^ 2) h01
  simp only [S.dist2DB_sq, distSq2DB_01, distSq2DB_10, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq, sub_self,
    Real.cos_zero] at hsq
  have hlin : 2 * (S.ℓ₁ + S.ℓ₂) * r * Real.cos θ₁ = 0 := by linarith
  rw [S.hℓ_sum] at hlin
  exact mul_eq_zero.mp (by linarith : r * Real.cos θ₁ = 0) |>.resolve_left hr.ne'
/-- Impossibility of the alternative isosceles pairings at `θ₁ = θ₂` (line 1309). -/
theorem IsPairwiseEqualMass.same_angle_isosceles_pairings_false {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (r θ₁ : ℝ) :
    ¬ (S.dist2DB 1 1 r θ₁ θ₁ = S.dist2DB 0 1 r θ₁ θ₁ ∧
        S.dist2DB 0 0 r θ₁ θ₁ = S.dist2DB 1 0 r θ₁ θ₁) ∧
      ¬ (S.dist2DB 1 1 r θ₁ θ₁ = S.dist2DB 1 0 r θ₁ θ₁ ∧
        S.dist2DB 0 0 r θ₁ θ₁ = S.dist2DB 0 1 r θ₁ θ₁) := by
  have key (v : Fin 2) (h1 : S.dist2DB 1 1 r θ₁ θ₁ = S.dist2DB (1 - v) v r θ₁ θ₁)
      (h2 : S.dist2DB 0 0 r θ₁ θ₁ = S.dist2DB v (1 - v) r θ₁ θ₁) : False := by
    have hs1 := congr_arg (· ^ 2) h1; have hs2 := congr_arg (· ^ 2) h2
    have hsum : (S.ℓ₁ + S.ℓ₂) ^ 2 - (S.ℓ₁ - S.ℓ₂) ^ 2 = 0 := by
      fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, sub_zero, sub_self, S.dist2DB_sq,
        distSq2DB_00, distSq2DB_01, distSq2DB_10, distSq2DB_11, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq,
        Real.cos_zero] at hs1 hs2 <;> linarith
    rw [S.hℓ_sum] at hsum; nlinarith [S.hℓ₁, S.hℓ₂, S.hℓ_sum]
  exact ⟨fun ⟨h1, h2⟩ ↦ key 1 h1 h2, fun ⟨h1, h2⟩ ↦ key 0 h1 h2⟩
end TwoDumbbells
/-- **Erratum 7 Counterexample** (Section 5.3.3, line 1496): at `S = equalMass (1 / 2) (1 / 2)`
and `r = 0`, `θ₁ = θ₂ + n * (π / 2)` collides whenever `Even n` (e.g. `n = 0` or `n = 2`),
falsifying the `ℛ₀` RE claim across even `n ∈ ℤ`. -/
theorem zeroRadius_family_even_collision_counterexample :
    let S := TwoDumbbells.equalMass (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    S.IsPairwiseEqualMass ∧ S.ℓ₁ = 1 / 2 ∧
      S.dist2DB 0 0 0 (0 + ((0 : ℤ) : ℝ) * (Real.pi / 2)) 0 = 0 ∧
      S.dist2DB 0 1 0 (0 + ((2 : ℤ) : ℝ) * (Real.pi / 2)) 0 = 0 ∧
      (∀ (θ₂ : ℝ) (n : ℤ), Even n →
        ∃ u v : Fin 2, S.dist2DB u v 0 (θ₂ + n * (Real.pi / 2)) θ₂ = 0 ∧
          ¬ (∀ u' v' : Fin 2, 0 < S.dist2DB u' v' 0 (θ₂ + n * (Real.pi / 2)) θ₂)) := by
  intro S
  have hS := TwoDumbbells.isPairwiseEqualMass_equalMass (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hℓ : S.ℓ₁ = 1 / 2 := rfl
  have h00 : S.dist2DB 0 0 0 (0 + ((0 : ℤ) : ℝ) * (Real.pi / 2)) 0 = 0 := by
    simp [TwoDumbbells.dist2DB_def, S]; norm_num
  have h01 : S.dist2DB 0 1 0 (0 + ((2 : ℤ) : ℝ) * (Real.pi / 2)) 0 = 0 := by
    rw [TwoDumbbells.dist2DB_def]
    simp only [TwoDumbbells.distSq2DB_01, TwoDumbbells.equalMass_x₁₂,
      TwoDumbbells.equalMass_x₂₁, TwoDumbbells.equalMass_ℓ₁, TwoDumbbells.equalMass_ℓ₂, S]
    rw [show (0 + ((2 : ℤ) : ℝ) * (Real.pi / 2)) = Real.pi by push_cast; ring, sub_zero,
      Real.cos_pi]
    norm_num
  refine ⟨hS, hℓ, h00, h01, fun θ₂ n hn ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := hS.zeroRadius_family_even_collision hℓ θ₂ hn
  exact ⟨u, v, huv, fun hpos ↦ by linarith [hpos u v]⟩
/-! ### 2. Codimension-1 Odd Pitchfork Bifurcation via Blow-Up & Implicit Function Theorem -/
private lemma cd2_ev_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E} (h : ContDiffAt ℝ 2 φ x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
  (h.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
private lemma cd2_diff_deriv {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (deriv φ) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
private lemma hasDerivAt_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F}
    {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (f t, g t)) (f', g') x := hasDerivAt_iff_hasFDerivAt.mpr
    ((hf.hasFDerivAt.prodMk hg.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp))
private lemma hasDerivAt_fin2 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' x : ℝ} (h₀ : HasDerivAt f₀ f₀' x)
    (h₁ : HasDerivAt f₁ f₁' x) : HasDerivAt (fun t ↦ (![f₀ t, f₁ t] : Fin 2 → ℝ)) ![f₀', f₁'] x :=
  hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h₀; exact h₁]
private lemma fin2_zero_eq : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
private lemma hasDerivAt_deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {c c' : ℝ → E} {c'' : E} (hF : ContDiffAt ℝ 2 F (c 0))
    (hc_cont : ContinuousAt c 0) (hc : ∀ᶠ t in 𝓝 0, HasDerivAt c (c' t) t)
    (hc' : HasDerivAt c' c'' 0) : HasDerivAt (deriv (fun t ↦ F (c t)))
      (fderiv ℝ (fderiv ℝ F) (c 0) (c' 0) (c' 0) + fderiv ℝ F (c 0) c'') 0 := by
  refine ((((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hc.self_of_nhds).clm_apply
      hc').congr_of_eventuallyEq ?_
  filter_upwards [hc, hc_cont.eventually (cd2_ev_diff hF)] with t hct hFt
  exact (hFt.hasFDerivAt.comp_hasDerivAt t hct).deriv
private lemma deriv_deriv_mul_of_zero {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    deriv (deriv (fun t ↦ f t * g t)) 0 = 2 * deriv f 0 * deriv g 0 := by
  have hev : deriv (fun t ↦ f t * g t) =ᶠ[𝓝 0] fun t ↦ deriv f t * g t + f t * deriv g t := by
    filter_upwards [cd2_ev_diff hf, cd2_ev_diff hg] with t hft hgt
    exact (hft.hasDerivAt.fun_mul hgt.hasDerivAt).deriv
  rw [hev.deriv_eq, (((cd2_diff_deriv hf).hasDerivAt.fun_mul (hg.differentiableAt
    (by norm_num)).hasDerivAt).fun_add ((hf.differentiableAt (by norm_num)).hasDerivAt.fun_mul
    (cd2_diff_deriv hg).hasDerivAt)).deriv, hf0, hg0]; ring
/-- An even function `φ : ℝ → ℝ` (`φ (-t) = φ t`) has vanishing derivative at `0`. -/
theorem deriv_zero_of_even {φ : ℝ → ℝ} (heven : ∀ t, φ (-t) = φ t) : deriv φ 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ φ 0
  · linarith [((by simpa using hd.hasDerivAt : HasDerivAt φ (deriv φ 0) (-0)).comp (0 : ℝ)
      (hasDerivAt_id' (0 : ℝ)).neg).deriv.symm.trans
      (congr_arg (fun g ↦ deriv g 0) (funext heven))]
  · exact deriv_zero_of_not_differentiableAt hd
/-- Even planar `h : (Fin 2 → ℝ) → ℝ` has zero partials and `fderiv` at `0` (line 1342). -/
theorem even_fin2_partials_zero {h : (Fin 2 → ℝ) → ℝ} (heven : ∀ u, h (-u) = h u) :
    deriv (fun t ↦ h ![t, 0]) 0 = 0 ∧ deriv (fun t ↦ h ![0, t]) 0 = 0 ∧ fderiv ℝ h 0 = 0 := by
  have h0 : deriv (fun t ↦ h ![t, 0]) 0 = 0 := deriv_zero_of_even fun t ↦ by
    rw [← heven ![t, 0]]; congr 1; ext i; fin_cases i <;> simp
  have h1 : deriv (fun t ↦ h ![0, t]) 0 = 0 := deriv_zero_of_even fun t ↦ by
    rw [← heven ![0, t]]; congr 1; ext i; fin_cases i <;> simp
  refine ⟨h0, h1, ?_⟩; by_cases hd : DifferentiableAt ℝ h 0
  · ext v
    have hc : HasFDerivAt h (fderiv ℝ h 0) ![0, 0] := by simpa [fin2_zero_eq] using hd.hasFDerivAt
    have hd0 :=
      (hc.comp_hasDerivAt 0 (hasDerivAt_fin2 (hasDerivAt_id' 0) (hasDerivAt_const 0 0))).deriv
    have hd1 :=
      (hc.comp_hasDerivAt 0 (hasDerivAt_fin2 (hasDerivAt_const 0 0) (hasDerivAt_id' 0))).deriv
    rw [show v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • (![0, 1] : Fin 2 → ℝ) by
        ext i; fin_cases i <;> simp, map_add, map_smul, map_smul,
      show fderiv ℝ h 0 ![1, 0] = 0 by simpa [Function.comp_def, h0] using hd0.symm,
      show fderiv ℝ h 0 ![0, 1] = 0 by simpa [Function.comp_def, h1] using hd1.symm]; simp
  · exact fderiv_zero_of_not_differentiableAt hd
private lemma pitchfork_planar_odd_and_zero {f₁ f₂ g₁ g₂ : (Fin 2 → ℝ) → ℝ → ℝ}
    (hf₁ : ∀ u r, f₁ (-u) r = f₁ u r) (hf₂ : ∀ u r, f₂ (-u) r = f₂ u r)
    (hg₁ : ∀ u r, g₁ (-u) r = g₁ u r) (hg₂ : ∀ u r, g₂ (-u) r = g₂ u r) (u : Fin 2 → ℝ) (r : ℝ) :
    ((-u) 0 * f₁ (-u) r + (-u) 1 * f₂ (-u) r = -(u 0 * f₁ u r + u 1 * f₂ u r) ∧
      (-u) 0 * g₁ (-u) r + (-u) 1 * g₂ (-u) r = -(u 0 * g₁ u r + u 1 * g₂ u r)) ∧
      ((0 : Fin 2 → ℝ) 0 * f₁ 0 r + (0 : Fin 2 → ℝ) 1 * f₂ 0 r = 0 ∧
        (0 : Fin 2 → ℝ) 0 * g₁ 0 r + (0 : Fin 2 → ℝ) 1 * g₂ 0 r = 0) := by
  simp only [Pi.neg_apply, Pi.zero_apply, hf₁, hf₂, hg₁, hg₂]; exact ⟨⟨by ring, by ring⟩, by simp⟩
/-- Pitchfork blow-up map (`\label{eq:Pitchfork_COV}`, `u₂ = u₁ z`, lines 1347–1353). -/
def pitchforkBlowup (f₁ f₂ g₁ g₂ : (Fin 2 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (zr : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![f₁ ![u₀, u₀ * zr 0] (zr 1) + zr 0 * f₂ ![u₀, u₀ * zr 0] (zr 1),
    g₁ ![u₀, u₀ * zr 0] (zr 1) + zr 0 * g₂ ![u₀, u₀ * zr 0] (zr 1)]
theorem pitchforkBlowup_def (f₁ f₂ g₁ g₂ : (Fin 2 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (zr : Fin 2 → ℝ) :
    pitchforkBlowup f₁ f₂ g₁ g₂ u₀ zr =
      ![f₁ ![u₀, u₀ * zr 0] (zr 1) + zr 0 * f₂ ![u₀, u₀ * zr 0] (zr 1),
        g₁ ![u₀, u₀ * zr 0] (zr 1) + zr 0 * g₂ ![u₀, u₀ * zr 0] (zr 1)] := rfl
/-- Multiplying `pitchforkBlowup` by `u₀` recovers the planar equations (`f = u₀ F`, `g = u₀ G`). -/
theorem mul_pitchforkBlowup_eq (f₁ f₂ g₁ g₂ : (Fin 2 → ℝ) → ℝ → ℝ) (u₀ z r : ℝ) :
    u₀ * pitchforkBlowup f₁ f₂ g₁ g₂ u₀ ![z, r] 0 =
        u₀ * f₁ ![u₀, u₀ * z] r + (u₀ * z) * f₂ ![u₀, u₀ * z] r ∧
      u₀ * pitchforkBlowup f₁ f₂ g₁ g₂ u₀ ![z, r] 1 =
        u₀ * g₁ ![u₀, u₀ * z] r + (u₀ * z) * g₂ ![u₀, u₀ * z] r := by
  simp only [pitchforkBlowup, Matrix.cons_val_zero, Matrix.cons_val_one]; exact ⟨by ring, by ring⟩
/-- Partial Jacobian matrix of `pitchforkBlowup` wrt `(z, r)` at `(0, 0)` (line 1359). -/
def pitchforkBlowupJacobian (k μ g₁r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![0, k], ![μ, g₁r]]
theorem det_pitchforkBlowupJacobian (k μ g₁r : ℝ) :
    (pitchforkBlowupJacobian k μ g₁r).det = -k * μ := by
  rw [show pitchforkBlowupJacobian k μ g₁r = Matrix.of ![![0, k], ![μ, g₁r]] from rfl,
    Matrix.det_fin_two]; simp
theorem det_pitchforkBlowupJacobian_ne_zero {k μ : ℝ} (hk : k ≠ 0) (hμ : μ ≠ 0) (g₁r : ℝ) :
    (pitchforkBlowupJacobian k μ g₁r).det ≠ 0 := by
  rw [det_pitchforkBlowupJacobian]; exact mul_ne_zero (neg_ne_zero.mpr hk) hμ
private lemma contDiff_blowupCoord :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × (Fin 2 → ℝ) ↦ (![p.1, p.1 * p.2 0], p.2 1)) := by
  refine (contDiff_pi.mpr fun i ↦ ?_).prodMk
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd); fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd)
private lemma hasFDerivAt_even_at_zero {h : (Fin 2 → ℝ) → ℝ → ℝ}
    (hcd : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × ℝ ↦ h q.1 q.2) (0, 0))
    (heven : ∀ u, h (-u) 0 = h u 0) : HasFDerivAt (fun q : (Fin 2 → ℝ) × ℝ ↦ h q.1 q.2)
      ((deriv (h 0) 0) • ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ) (0, 0) := by
  refine hcd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨du, dr⟩ ↦ ?_)
  have hf0 := (even_fin2_partials_zero (h := fun u ↦ h u 0) heven).2.2
  rw [← (show (fun q : (Fin 2 → ℝ) × ℝ ↦ h q.1 q.2) ∘ ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ =
    fun u ↦ h u 0 from rfl), (hcd.hasFDerivAt.comp (0 : Fin 2 → ℝ)
      (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ).hasFDerivAt).fderiv] at hf0
  have hu0 : fderiv ℝ (fun q : (Fin 2 → ℝ) × ℝ ↦ h q.1 q.2) (0, 0) (du, 0) = 0 := by
    simpa using DFunLike.congr_fun hf0 du
  have hdrv : fderiv ℝ (fun q : (Fin 2 → ℝ) × ℝ ↦ h q.1 q.2) (0, 0) (0, (1 : ℝ)) = deriv (h 0) 0 :=
    by simpa [Function.comp_def] using (hcd.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_prod (hasDerivAt_const 0 0) (hasDerivAt_id' 0))).deriv.symm
  rw [show (du, dr) = (du, (0 : ℝ)) + dr • ((0 : Fin 2 → ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, hu0, hdrv]; simp [mul_comm]
private lemma hasFDerivAt_blowupComp {Ω : Set ((Fin 2 → ℝ) × ℝ)} (hmem : Ω ∈ 𝓝 ((0 : Fin 2 → ℝ), 0))
    {h₁ h₂ : (Fin 2 → ℝ) → ℝ → ℝ} (heven : ∀ u, h₁ (-u) 0 = h₁ u 0)
    (h₁cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ h₁ q.1 q.2) Ω)
    (h₂cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ h₂ q.1 q.2) Ω) :
    HasFDerivAt (fun p : ℝ × (Fin 2 → ℝ) ↦
        h₁ ![p.1, p.1 * p.2 0] (p.2 1) + p.2 0 * h₂ ![p.1, p.1 * p.2 0] (p.2 1))
      ((deriv (h₁ 0) 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) +
        h₂ 0 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) ∘L
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))) (0, 0) := by
  let bc : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ := fun p ↦ (![p.1, p.1 * p.2 0], p.2 1)
  let pz := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  have hbc0 : bc (0, 0) = ((0 : Fin 2 → ℝ), (0 : ℝ)) := by
    ext i <;> [fin_cases i <;> simp [bc]; simp [bc]]
  have hbc := (contDiff_blowupCoord.contDiffAt (x := (0, 0))).differentiableAt (by simp)
  have hbc_snd (v : ℝ × (Fin 2 → ℝ)) : (fderiv ℝ bc (0, 0) v).2 = v.2 1 :=
    DFunLike.congr_fun (((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).hasFDerivAt.comp (0, 0)
      hbc.hasFDerivAt).unique ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).hasFDerivAt) v
  have hc1 : HasFDerivAt (fun q : (Fin 2 → ℝ) × ℝ ↦ h₁ q.1 q.2)
      ((deriv (h₁ 0) 0) • ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ) (bc (0, 0)) := by
    rw [hbc0]; exact hasFDerivAt_even_at_zero
      ((h₁cd.contDiffAt hmem).differentiableAt (by norm_num)) heven
  have hc2 : HasFDerivAt (fun q : (Fin 2 → ℝ) × ℝ ↦ h₂ q.1 q.2)
      (fderiv ℝ (fun q : (Fin 2 → ℝ) × ℝ ↦ h₂ q.1 q.2) (0, 0)) (bc (0, 0)) := by
    rw [hbc0]; exact ((h₂cd.contDiffAt hmem).differentiableAt (by norm_num)).hasFDerivAt
  refine ((hc1.comp (0, 0) hbc.hasFDerivAt).add ((pz.hasFDerivAt (x := (0, 0))).mul
    (hc2.comp (0, 0) hbc.hasFDerivAt))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [pz, bc, hbc_snd, fin2_zero_eq]
/-- Fréchet derivative of `pitchforkBlowup` at `(0, 0)` (lines 1355–1361 & 1384). -/
theorem hasFDerivAt_pitchforkBlowup_zero {f₁ f₂ g₁ g₂ : (Fin 2 → ℝ) → ℝ → ℝ}
    {Ω : Set ((Fin 2 → ℝ) × ℝ)} (hΩ : IsOpen Ω) (h0Ω : ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ Ω)
    (hf₁_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₁ q.1 q.2) Ω)
    (hf₂_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₂ q.1 q.2) Ω)
    (hg₁_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ g₁ q.1 q.2) Ω)
    (hg₂_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ g₂ q.1 q.2) Ω)
    (hf₁_even : ∀ u, f₁ (-u) 0 = f₁ u 0) (hg₁_even : ∀ u, g₁ (-u) 0 = g₁ u 0)
    (hf₂0 : f₂ 0 0 = 0) {μ k : ℝ} (hg₂0 : g₂ 0 0 = μ) (hk_eq : deriv (f₁ 0) 0 = k) :
    HasFDerivAt (fun p : ℝ × (Fin 2 → ℝ) ↦ pitchforkBlowup f₁ f₂ g₁ g₂ p.1 p.2)
      ((ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then k • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))
        else μ • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) +
          (deriv (g₁ 0) 0) • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))) (0, 0) := by
  have hmem := hΩ.mem_nhds h0Ω; have h0 := hasFDerivAt_blowupComp hmem hf₁_even hf₁_cd hf₂_cd
  have h1 := hasFDerivAt_blowupComp hmem hg₁_even hg₁_cd hg₂_cd
  let L0 := (deriv (f₁ 0) 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
    (1 : Fin 2) + f₂ 0 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
    (0 : Fin 2)) ∘L (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  let L1 := (deriv (g₁ 0) 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
    (1 : Fin 2) + g₂ 0 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
    (0 : Fin 2)) ∘L (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  have hpi : HasFDerivAt (fun p : ℝ × (Fin 2 → ℝ) ↦ pitchforkBlowup f₁ f₂ g₁ g₂ p.1 p.2)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L0 else L1) (0, 0) :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1]
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    ext i; (fin_cases i <;> simp [L0, L1, hf₂0, hg₂0, hk_eq]); ring)
/-- **Odd Pitchfork Bifurcation Theorem** (`u₁ = u₀ z`, IFT, lines 1313–1398). -/
theorem exists_pitchfork_bifurcation_branch {f₁ f₂ g₁ g₂ : (Fin 2 → ℝ) → ℝ → ℝ}
    {Ω : Set ((Fin 2 → ℝ) × ℝ)} (hΩ : IsOpen Ω) (h0Ω : ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ Ω)
    (hf₁_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₁ q.1 q.2) Ω)
    (hf₂_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₂ q.1 q.2) Ω)
    (hg₁_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ g₁ q.1 q.2) Ω)
    (hg₂_cd : ContDiffOn ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ g₂ q.1 q.2) Ω)
    (hf₁_even : ∀ u, f₁ (-u) 0 = f₁ u 0) (hg₁_even : ∀ u, g₁ (-u) 0 = g₁ u 0)
    (hf₁0 : f₁ 0 0 = 0) (hf₂0 : f₂ 0 0 = 0) (hg₁0 : g₁ 0 0 = 0)
    {μ k l : ℝ} (hg₂0 : g₂ 0 0 = μ) (hμ : μ ≠ 0)
    (hk_eq : deriv (f₁ 0) 0 = k) (hk : k ≠ 0)
    (hl_eq : deriv (deriv (fun s ↦ f₁ ![s, 0] 0)) 0 = l) (hl : l ≠ 0) :
    ∃ (U : Set ℝ) (γ β : ℝ → ℝ),
      let α : ℝ → ℝ := fun u₀ ↦ u₀ * γ u₀
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContDiffOn ℝ 2 γ U ∧ ContDiffOn ℝ 2 β U ∧ ContDiffOn ℝ 2 α U ∧
      (∀ u₀ ∈ U, (![u₀, α u₀], β u₀) ∈ Ω) ∧
      (∀ u₀ ∈ U, pitchforkBlowup f₁ f₂ g₁ g₂ u₀ ![γ u₀, β u₀] = 0) ∧
      (∀ u₀ ∈ U, u₀ * f₁ ![u₀, α u₀] (β u₀) + α u₀ * f₂ ![u₀, α u₀] (β u₀) = 0 ∧
        u₀ * g₁ ![u₀, α u₀] (β u₀) + α u₀ * g₂ ![u₀, α u₀] (β u₀) = 0) ∧
      (∀ u₀ : ℝ, u₀ ≠ 0 → (![u₀, α u₀] : Fin 2 → ℝ) ≠ 0) ∧
      γ 0 = 0 ∧ α 0 = 0 ∧ β 0 = 0 ∧ deriv γ 0 = 0 ∧ deriv α 0 = 0 ∧ deriv β 0 = 0 ∧
      deriv (deriv α) 0 = 0 ∧ deriv (deriv β) 0 = -l / k ∧ deriv (deriv β) 0 ≠ 0 := by
  let bc : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ := fun p ↦ (![p.1, p.1 * p.2 0], p.2 1)
  let s : Set (ℝ × (Fin 2 → ℝ)) := bc ⁻¹' Ω
  have hbc0 : bc (0, 0) = (0, 0) := by ext i <;> [fin_cases i <;> simp [bc]; simp [bc]]
  have hbc_cd : ContDiffOn ℝ 2 bc s := (contDiff_blowupCoord.of_le (by simp)).contDiffOn
  have hz_cd : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) s :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).contDiffOn
  let Φ : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ := fun p ↦ pitchforkBlowup f₁ f₂ g₁ g₂ p.1 p.2
  have hΦ : ContDiffOn ℝ 2 Φ s := by
    refine contDiffOn_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (hf₁_cd.comp hbc_cd fun _ h ↦ h).add (hz_cd.mul (hf₂_cd.comp hbc_cd fun _ h ↦ h))
    · exact (hg₁_cd.comp hbc_cd fun _ h ↦ h).add (hz_cd.mul (hg₂_cd.comp hbc_cd fun _ h ↦ h))
  have hΦ0 : Φ (0, 0) = 0 := by
    ext i; fin_cases i <;> simp [Φ, pitchforkBlowup, fin2_zero_eq, hf₁0, hg₁0]
  have hdΦ := hasFDerivAt_pitchforkBlowup_zero hΩ h0Ω hf₁_cd hf₂_cd hg₁_cd hg₂_cd
    hf₁_even hg₁_even hf₂0 hg₂0 hk_eq; set g₁r := deriv (g₁ 0) 0
  let eLin : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun z ↦ ![k * z 1, μ * z 0 + g₁r * z 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun w ↦ ![(w 1 - g₁r * (w 0 / k)) / μ, w 0 / k]
      left_inv := fun z ↦ by ext i; fin_cases i <;> (simp; field_simp [hk, hμ]); ring
      right_inv := fun w ↦ by ext i; fin_cases i <;> (simp; field_simp [hk, hμ]); ring }
  have hi : (fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).IsInvertible :=
    ⟨eLin.toContinuousLinearEquiv, by rw [hdΦ.fderiv]; ext z i; fin_cases i <;> simp [eLin]⟩
  have hs : IsOpen s := hΩ.preimage contDiff_blowupCoord.continuous
  have hu : ((0 : ℝ), (0 : Fin 2 → ℝ)) ∈ s := by change bc (0, 0) ∈ Ω; rwa [hbc0]
  obtain ⟨U₁, hU₁, h0U₁, hψ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hΦ hs hu (by norm_num) hi
  let hΦAt := hΦ.contDiffAt (hs.mem_nhds hu)
  let ψ : ℝ → Fin 2 → ℝ := hΦAt.implicitFunction (by norm_num) hi
  have hψ0 : ψ 0 = 0 := hΦAt.implicitFunction_apply_self (by norm_num) hi
  have hψ_fderiv : HasStrictFDerivAt ψ (0 : ℝ →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have hinl : fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ (Fin 2 → ℝ) = 0 := by
      rw [hdΦ.fderiv]; ext x; simp
    simpa [hinl] using hΦAt.hasStrictFDerivAt_implicitFunction (by norm_num) hi
  obtain ⟨U₂, hU₂_sub, hU₂_open, h0U₂⟩ := mem_nhds_iff.mp <|
    (hΦAt.eventually_apply_implicitFunction (by norm_num) hi).and
    ((continuousAt_id.prodMk (hΦAt.contDiffAt_implicitFunction
      (by norm_num) hi).continuousAt).tendsto (hs.mem_nhds (show ((0 : ℝ), ψ 0) ∈ s from by
        rwa [hψ0])))
  let U := U₁ ∩ U₂; have hU : IsOpen U := hU₁.inter hU₂_open; have h0U : (0 : ℝ) ∈ U := ⟨h0U₁, h0U₂⟩
  let γ := fun u₀ ↦ ψ u₀ 0; let β := fun u₀ ↦ ψ u₀ 1; let α := fun u₀ ↦ u₀ * γ u₀
  have hγ_cd : ContDiffOn ℝ 2 γ U := (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn.comp
    (hψ_cd.mono inter_subset_left) (mapsTo_univ _ _)
  have hβ_cd : ContDiffOn ℝ 2 β U := (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn.comp
    (hψ_cd.mono inter_subset_left) (mapsTo_univ _ _)
  have hα_cd : ContDiffOn ℝ 2 α U := contDiffOn_id.mul hγ_cd
  have hγ0 : γ 0 = 0 := by simp [γ, hψ0]
  have hβ0 : β 0 = 0 := by simp [β, hψ0]
  have hdγ0 : deriv γ 0 = 0 := by simpa [Function.comp_def, γ] using
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hψ_fderiv.hasFDerivAt.hasDerivAt).deriv
  have hdβ0 : deriv β 0 = 0 := by simpa [Function.comp_def, β] using
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hψ_fderiv.hasFDerivAt.hasDerivAt).deriv
  have hγAt := hγ_cd.contDiffAt (hU.mem_nhds h0U); have hβAt := hβ_cd.contDiffAt (hU.mem_nhds h0U)
  have hαAt := hα_cd.contDiffAt (hU.mem_nhds h0U)
  have hev_dα : deriv α =ᶠ[𝓝 0] fun u₀ ↦ γ u₀ + u₀ * deriv γ u₀ := by
    filter_upwards [cd2_ev_diff hγAt] with u₀ hγu
    exact (((hasDerivAt_id' u₀).fun_mul hγu.hasDerivAt).congr_deriv (by ring)).deriv
  have hdα0 : deriv α 0 = 0 := by rw [hev_dα.self_of_nhds]; dsimp; rw [hγ0, zero_mul, add_zero]
  have hddα0 : deriv (deriv α) 0 = 0 := by
    rw [hev_dα.deriv_eq, (((hγAt.differentiableAt (by norm_num)).hasDerivAt).fun_add
      ((hasDerivAt_id' 0).fun_mul (cd2_diff_deriv hγAt).hasDerivAt)).deriv]; simp [hdγ0]
  have hblow_zero : ∀ u₀ ∈ U, pitchforkBlowup f₁ f₂ g₁ g₂ u₀ ![γ u₀, β u₀] = 0 := fun u₀ hu₀ ↦ by
    rw [show ![γ u₀, β u₀] = ψ u₀ by ext i; fin_cases i <;> rfl]; exact (hU₂_sub hu₀.2).1.trans hΦ0
  have hddβ0 : deriv (deriv β) 0 = -l / k := by
    let H₁ := fun u₀ ↦ f₁ ![u₀, α u₀] (β u₀); let H₂ := fun u₀ ↦ γ u₀ * f₂ ![u₀, α u₀] (β u₀)
    have hc_cd : ContDiffAt ℝ 2 (fun u₀ : ℝ ↦ (![u₀, α u₀], β u₀)) 0 := by
      refine (contDiffAt_pi.mpr fun i ↦ ?_).prodMk hβAt
      fin_cases i <;> [exact contDiffAt_id; exact hαAt]
    have hc0 : (![(0 : ℝ), α 0], β 0) = ((0 : Fin 2 → ℝ), (0 : ℝ)) := by
      ext i <;> [fin_cases i <;> simp [α]; simp [hβ0]]
    have hF₁At := hf₁_cd.contDiffAt (hΩ.mem_nhds h0Ω); have hH₁At : ContDiffAt ℝ 2 H₁ 0 :=
      (hc0.symm ▸ hF₁At : ContDiffAt ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₁ q.1 q.2) _).comp 0 hc_cd
    have hφ₂At : ContDiffAt ℝ 2 (fun u₀ ↦ f₂ ![u₀, α u₀] (β u₀)) 0 :=
      (hc0.symm ▸ hf₂_cd.contDiffAt (hΩ.mem_nhds h0Ω) :
        ContDiffAt ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ f₂ q.1 q.2) _).comp 0 hc_cd
    have h1 := (hasDerivAt_deriv_comp (hc0.symm ▸ hF₁At) hc_cd.continuousAt
      (by filter_upwards [cd2_ev_diff hαAt, cd2_ev_diff hβAt] with u₀ hαu hβu
          exact hasDerivAt_prod (hasDerivAt_fin2 (hasDerivAt_id' u₀) hαu.hasDerivAt) hβu.hasDerivAt)
      (fin2_zero_eq ▸ hasDerivAt_prod (hasDerivAt_fin2 (hasDerivAt_const 0 1)
        ((cd2_diff_deriv hαAt).hasDerivAt.congr_deriv hddα0))
        (cd2_diff_deriv hβAt).hasDerivAt)).deriv
    have h2 := (hasDerivAt_deriv_comp (fin2_zero_eq.symm ▸ hF₁At) (by fun_prop)
      (Eventually.of_forall fun s ↦ hasDerivAt_prod (hasDerivAt_fin2 (hasDerivAt_id' s)
        (hasDerivAt_const s 0)) (hasDerivAt_const s 0))
      (hasDerivAt_const 0 ((![1, 0] : Fin 2 → ℝ), (0 : ℝ)))).deriv
    change deriv (deriv (fun s ↦ f₁ ![s, 0] 0)) 0 = _ at h2
    rw [show (![(0 : ℝ), 0], (0 : ℝ)) = (0, 0) by rw [fin2_zero_eq], map_zero, add_zero] at h2
    have hdrv : fderiv ℝ (fun q : (Fin 2 → ℝ) × ℝ ↦ f₁ q.1 q.2) (0, 0) (0, (1 : ℝ)) = k := by
      simpa [Function.comp_def, hk_eq] using
        ((hF₁At.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_prod (hasDerivAt_const 0 0) (hasDerivAt_id' 0))).deriv.symm
    have hddH₁ : deriv (deriv H₁) 0 = l + k * deriv (deriv β) 0 := by
      rw [hc0, hdα0, hdβ0] at h1
      rw [show H₁ = fun u₀ ↦ f₁ (![u₀, α u₀], β u₀).1 (![u₀, α u₀], β u₀).2 from rfl, h1, ← h2,
        hl_eq, show ((0 : Fin 2 → ℝ), deriv (deriv β) 0) = deriv (deriv β) 0 •
          ((0 : Fin 2 → ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul, mul_comm, hdrv]
    have hddH₂ : deriv (deriv H₂) 0 = 0 := by
      rw [show H₂ = fun u₀ ↦ γ u₀ * f₂ ![u₀, α u₀] (β u₀) from rfl, deriv_deriv_mul_of_zero hγAt
        hφ₂At hγ0 (by simpa [α, hβ0, fin2_zero_eq] using hf₂0), hdγ0, mul_zero, zero_mul]
    have hev_H0 : (fun u₀ ↦ H₁ u₀ + H₂ u₀) =ᶠ[𝓝 0] 0 := Filter.eventually_of_mem (hU.mem_nhds h0U)
      fun u₀ hu₀ ↦ by simpa [H₁, H₂, α, pitchforkBlowup] using congr_fun (hblow_zero u₀ hu₀) 0
    have hev_add : deriv (fun u₀ ↦ H₁ u₀ + H₂ u₀) =ᶠ[𝓝 0] fun u₀ ↦ deriv H₁ u₀ + deriv H₂ u₀ := by
      filter_upwards [cd2_ev_diff hH₁At, cd2_ev_diff (hγAt.mul hφ₂At)] with _ h1 h2
      exact (h1.hasDerivAt.fun_add h2.hasDerivAt).deriv
    have hzero_dd : deriv (deriv H₁) 0 + deriv (deriv H₂) 0 = 0 := by
      rw [← ((cd2_diff_deriv hH₁At).hasDerivAt.fun_add
        (cd2_diff_deriv (hγAt.mul hφ₂At)).hasDerivAt).deriv, ← hev_add.deriv_eq,
        hev_H0.deriv.deriv_eq]; simp
    rw [hddH₁, hddH₂, add_zero] at hzero_dd; exact (eq_div_iff hk).mpr (by linarith)
  refine ⟨U, γ, β, hU, h0U, hγ_cd, hβ_cd, hα_cd, fun u₀ hu₀ ↦ (hU₂_sub hu₀.2).2,
    hblow_zero, fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ hzero ↦ hu₀ (by simpa using congr_fun hzero 0),
    hγ0, by simp, hβ0, hdγ0, hdα0, hdβ0, hddα0, hddβ0, hddβ0 ▸ div_ne_zero (neg_ne_zero.mpr hl) hk⟩
  obtain ⟨hm0, hm1⟩ := mul_pitchforkBlowup_eq f₁ f₂ g₁ g₂ u₀ (γ u₀) (β u₀)
  rw [hblow_zero u₀ hu₀] at hm0 hm1
  exact ⟨by simpa [α] using hm0.symm, by simpa [α] using hm1.symm⟩
/-- Symmetric involutive orthogonal matrix `P` (lines 1405–1406 & 1566–1573). -/
def involutiveOrthMatrix (P₁₁ P₁₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![P₁₁, P₁₂], ![P₁₂, -P₁₁]]
theorem involutiveOrthMatrix_def (P₁₁ P₁₂ : ℝ) :
    involutiveOrthMatrix P₁₁ P₁₂ = ![![P₁₁, P₁₂], ![P₁₂, -P₁₁]] := rfl
theorem involutiveOrthMatrix_mul_self {P₁₁ P₁₂ : ℝ} (hP : P₁₁ ^ 2 + P₁₂ ^ 2 = 1) :
    involutiveOrthMatrix P₁₁ P₁₂ * involutiveOrthMatrix P₁₁ P₁₂ = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  dsimp [involutiveOrthMatrix]; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne] <;> first | linear_combination hP | ring
theorem det_involutiveOrthMatrix {P₁₁ P₁₂ : ℝ} (hP : P₁₁ ^ 2 + P₁₂ ^ 2 = 1) :
    (involutiveOrthMatrix P₁₁ P₁₂).det = -1 := by
  rw [show involutiveOrthMatrix P₁₁ P₁₂ = Matrix.of ![![P₁₁, P₁₂], ![P₁₂, -P₁₁]] from rfl,
    Matrix.det_fin_two]; simp; linarith [hP]
/-- Conjugating an odd map by `involutiveOrthMatrix` preserves oddness (lines 1401–1409). -/
theorem involutiveOrthMatrix_transform_decomp (P₁₁ P₁₂ : ℝ)
    (ft₁ ft₂ gt₁ gt₂ : (Fin 2 → ℝ) → ℝ → ℝ) (u : Fin 2 → ℝ) (r : ℝ) :
    let P := involutiveOrthMatrix P₁₁ P₁₂; let z := P *ᵥ u
    (∀ F : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ, (∀ v, F (-v) r = -F v r) →
      P *ᵥ F (P *ᵥ (-u)) r = -(P *ᵥ F (P *ᵥ u) r)) ∧
    (P *ᵥ ![z 0 * ft₁ z r + z 1 * ft₂ z r, z 0 * gt₁ z r + z 1 * gt₂ z r]) 0 =
      u 0 * (P₁₁ * (P₁₁ * ft₁ z r + P₁₂ * ft₂ z r) + P₁₂ * (P₁₁ * gt₁ z r + P₁₂ * gt₂ z r)) +
        u 1 * (P₁₁ * (P₁₂ * ft₁ z r - P₁₁ * ft₂ z r) + P₁₂ * (P₁₂ * gt₁ z r - P₁₁ * gt₂ z r)) := by
  refine ⟨fun F hF ↦ by rw [Matrix.mulVec_neg, hF, Matrix.mulVec_neg], ?_⟩
  simp only [involutiveOrthMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- Third-derivative identity `f_{u₁ u₁ u₁}(0; 0) = 3 f_{1 u₁ u₁}(0; 0) = 3 l` (lines 1411–1413). -/
theorem deriv_three_mul_self_eq_three_mul_deriv_two {h : ℝ → ℝ} (hh : ContDiffAt ℝ 3 h 0) :
    deriv (deriv (deriv (fun u₀ ↦ u₀ * h u₀))) 0 = 3 * deriv (deriv h) 0 := by
  have hh2 : ContDiffAt ℝ 2 h 0 := hh.of_le (by norm_num)
  have hdh2 : ContDiffAt ℝ 2 (deriv h) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hh.fderiv_right (m := 2) (by norm_num))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hev1 : deriv (fun u₀ ↦ u₀ * h u₀) =ᶠ[𝓝 0] fun u₀ ↦ h u₀ + u₀ * deriv h u₀ := by
    filter_upwards [cd2_ev_diff hh2] with u₀ hxu
    exact (((hasDerivAt_id' u₀).fun_mul hxu.hasDerivAt).congr_deriv (by ring)).deriv
  have hev2 : deriv (deriv (fun u₀ ↦ u₀ * h u₀)) =ᶠ[𝓝 0]
      fun u₀ ↦ 2 * deriv h u₀ + u₀ * deriv (deriv h) u₀ := by
    filter_upwards [hev1.eventuallyEq_nhds, cd2_ev_diff hh2, cd2_ev_diff hdh2] with u₀ hu1 hxu hdxu
    exact hu1.deriv_eq.trans
      ((hxu.hasDerivAt.fun_add ((hasDerivAt_id' u₀).fun_mul hdxu.hasDerivAt)).congr_deriv
        (by ring)).deriv
  rw [hev2.deriv_eq, (((hdh2.differentiableAt (by norm_num)).hasDerivAt.const_mul 2).fun_add
    ((hasDerivAt_id' 0).fun_mul (cd2_diff_deriv hdh2).hasDerivAt)).deriv]; ring
/-- Transformed third partial at `u = 0` equals `3 * f_{1 u₁ u₁}(0; 0)` (line 1413). -/
theorem involutiveOrthMatrix_deriv_three_eq (P₁₁ P₁₂ : ℝ)
    {ft₁ ft₂ gt₁ gt₂ : (Fin 2 → ℝ) → ℝ → ℝ}
    (hcd : ContDiffAt ℝ 3 (fun u₀ ↦
      let z := involutiveOrthMatrix P₁₁ P₁₂ *ᵥ ![u₀, 0]
      P₁₁ * (P₁₁ * ft₁ z 0 + P₁₂ * ft₂ z 0) + P₁₂ * (P₁₁ * gt₁ z 0 + P₁₂ * gt₂ z 0)) 0) :
    deriv (deriv (deriv (fun u₀ ↦
      let P := involutiveOrthMatrix P₁₁ P₁₂; let z := P *ᵥ ![u₀, 0]
      (P *ᵥ ![z 0 * ft₁ z 0 + z 1 * ft₂ z 0, z 0 * gt₁ z 0 + z 1 * gt₂ z 0]) 0))) 0 =
      3 * deriv (deriv (fun u₀ ↦
        let z := involutiveOrthMatrix P₁₁ P₁₂ *ᵥ ![u₀, 0]
        P₁₁ * (P₁₁ * ft₁ z 0 + P₁₂ * ft₂ z 0) + P₁₂ * (P₁₁ * gt₁ z 0 + P₁₂ * gt₂ z 0))) 0 := by
  have heq : (fun u₀ : ℝ ↦
      let P := involutiveOrthMatrix P₁₁ P₁₂; let z := P *ᵥ ![u₀, 0]
      (P *ᵥ ![z 0 * ft₁ z 0 + z 1 * ft₂ z 0, z 0 * gt₁ z 0 + z 1 * gt₂ z 0]) 0) =
      fun u₀ ↦ u₀ * (let z := involutiveOrthMatrix P₁₁ P₁₂ *ᵥ ![u₀, 0]
        P₁₁ * (P₁₁ * ft₁ z 0 + P₁₂ * ft₂ z 0) + P₁₂ * (P₁₁ * gt₁ z 0 + P₁₂ * gt₂ z 0)) := by
    ext u₀; simpa using
      (involutiveOrthMatrix_transform_decomp P₁₁ P₁₂ ft₁ ft₂ gt₁ gt₂ ![u₀, 0] 0).2
  rw [heq]; exact deriv_three_mul_self_eq_three_mul_deriv_two hcd
/-- Inverse coordinate quadratic approximation `G(θ₁)` in `(θ₁, θ₂, r)` coordinates (line 1630). -/
noncomputable def pitchforkQuadApprox (θ₁Star θ₂Star rStar P₁₁ P₁₂ l k θ₁ : ℝ) : ℝ × ℝ × ℝ :=
  (θ₁, θ₂Star + (P₁₂ / P₁₁) * (θ₁ - θ₁Star),
    rStar - (l / (2 * k)) * (P₁₁ + P₁₂ ^ 2 / P₁₁) ^ 2 * (θ₁ - θ₁Star) ^ 2)
/-- Identity `(P₁₁ + P₁₂² / P₁₁)² = 1 / P₁₁²` and second-order jet agreement (lines 1615–1630). -/
theorem pitchforkQuadApprox_coeff_and_jet {P₁₁ P₁₂ : ℝ} (hP : P₁₁ ^ 2 + P₁₂ ^ 2 = 1)
    (hP₁₁ : P₁₁ ≠ 0) (θ₁Star θ₂Star rStar l k : ℝ) (hk : k ≠ 0) {α β : ℝ → ℝ}
    (hα : ContDiffAt ℝ 2 α 0) (hβ : ContDiffAt ℝ 2 β 0)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (hdα0 : deriv α 0 = 0) (hdβ0 : deriv β 0 = 0)
    (hddα0 : deriv (deriv α) 0 = 0) (hddβ0 : deriv (deriv β) 0 = -l / k) :
    (P₁₁ + P₁₂ ^ 2 / P₁₁) ^ 2 = 1 / P₁₁ ^ 2 ∧
      (θ₁Star + P₁₁ * 0 + P₁₂ * α 0, θ₂Star + P₁₂ * 0 - P₁₁ * α 0, rStar + β 0) =
        pitchforkQuadApprox θ₁Star θ₂Star rStar P₁₁ P₁₂ l k θ₁Star ∧
      deriv (fun u₀ ↦ θ₁Star + P₁₁ * u₀ + P₁₂ * α u₀) 0 = P₁₁ ∧
      deriv (fun u₀ ↦ θ₂Star + P₁₂ * u₀ - P₁₁ * α u₀) 0 = P₁₂ ∧
      deriv (fun u₀ ↦ rStar + β u₀) 0 = 0 ∧
      deriv (deriv (fun u₀ ↦ (θ₂Star + P₁₂ * u₀ - P₁₁ * α u₀) -
        (pitchforkQuadApprox θ₁Star θ₂Star rStar P₁₁ P₁₂ l k
          (θ₁Star + P₁₁ * u₀ + P₁₂ * α u₀)).2.1)) 0 = 0 ∧
      deriv (deriv (fun u₀ ↦ (rStar + β u₀) -
        (pitchforkQuadApprox θ₁Star θ₂Star rStar P₁₁ P₁₂ l k
          (θ₁Star + P₁₁ * u₀ + P₁₂ * α u₀)).2.2)) 0 = 0 := by
  have hsq : (P₁₁ + P₁₂ ^ 2 / P₁₁) ^ 2 = 1 / P₁₁ ^ 2 := by
    field_simp [hP₁₁]; linear_combination (P₁₁ ^ 2 + P₁₂ ^ 2 + 1) * hP
  have hα_d := hα.differentiableAt (by norm_num); have hβ_d := hβ.differentiableAt (by norm_num)
  have hdα_d := cd2_diff_deriv hα; have hdβ_d := cd2_diff_deriv hβ
  refine ⟨hsq, by simp [pitchforkQuadApprox, hα0, hβ0],
    by rw [(((hasDerivAt_const 0 θ₁Star).fun_add ((hasDerivAt_id' 0).const_mul P₁₁)).fun_add
      (hα_d.hasDerivAt.const_mul P₁₂)).deriv, hdα0]; ring,
    by rw [(((hasDerivAt_const 0 θ₂Star).fun_add ((hasDerivAt_id' 0).const_mul P₁₂)).fun_sub
      (hα_d.hasDerivAt.const_mul P₁₁)).deriv, hdα0]; ring,
    by rw [((hasDerivAt_const 0 rStar).fun_add hβ_d.hasDerivAt).deriv, hdβ0, add_zero], ?_, ?_⟩
  · have hev : deriv (fun u₀ ↦ -(P₁₁ + P₁₂ ^ 2 / P₁₁) * α u₀) =ᶠ[𝓝 0]
        fun u₀ ↦ -(P₁₁ + P₁₂ ^ 2 / P₁₁) * deriv α u₀ := by
      filter_upwards [cd2_ev_diff hα] with u₀ hxu; exact (hxu.hasDerivAt.const_mul _).deriv
    rw [show (fun u₀ ↦ (θ₂Star + P₁₂ * u₀ - P₁₁ * α u₀) - (pitchforkQuadApprox θ₁Star θ₂Star rStar
        P₁₁ P₁₂ l k (θ₁Star + P₁₁ * u₀ + P₁₂ * α u₀)).2.1) =
        fun u₀ ↦ -(P₁₁ + P₁₂ ^ 2 / P₁₁) * α u₀ by
      ext u₀; simp only [pitchforkQuadApprox]; field_simp [hP₁₁]; ring,
      hev.deriv_eq, (hdα_d.hasDerivAt.const_mul _).deriv, hddα0, mul_zero]
  · set c := (l / (2 * k)) * (1 / P₁₁ ^ 2); let q : ℝ → ℝ := fun u₀ ↦ P₁₁ * u₀ + P₁₂ * α u₀
    have hqAt : ContDiffAt ℝ 2 q 0 :=
      (contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul hα)
    have hcqAt : ContDiffAt ℝ 2 (fun t ↦ c * q t) 0 := contDiffAt_const.mul hqAt
    have hev : deriv (fun t ↦ β t + (c * q t) * q t) =ᶠ[𝓝 0]
        fun t ↦ deriv β t + deriv (fun s ↦ (c * q s) * q s) t := by
      filter_upwards [cd2_ev_diff hβ, cd2_ev_diff (hcqAt.mul hqAt)] with t hbt hqt
      exact (hbt.hasDerivAt.fun_add hqt.hasDerivAt).deriv
    rw [show (fun u₀ ↦ (rStar + β u₀) - (pitchforkQuadApprox θ₁Star θ₂Star rStar P₁₁ P₁₂ l k
        (θ₁Star + P₁₁ * u₀ + P₁₂ * α u₀)).2.2) = fun t ↦ β t + (c * q t) * q t by
      ext t; simp only [pitchforkQuadApprox, hsq, c, q]; ring, hev.deriv_eq,
      (hdβ_d.hasDerivAt.fun_add (cd2_diff_deriv (hcqAt.mul hqAt)).hasDerivAt).deriv,
      deriv_deriv_mul_of_zero hcqAt hqAt (by simp [q, hα0]) (by simp [q, hα0]),
      ((hqAt.differentiableAt (by norm_num)).hasDerivAt.const_mul c).deriv,
      show deriv q 0 = P₁₁ by rw [(((hasDerivAt_id' 0).const_mul P₁₁).fun_add
        (hα_d.hasDerivAt.const_mul P₁₂)).deriv, hdα0]; ring, hddβ0]
    simp only [c]; field_simp [hk, hP₁₁]; ring
/-! ### 3. Symmetry / Oddness & Trapezoid `L²(r)`, Hessian, and Bifurcation Radius -/
/-- Evenness of `amendedPotential2DB` around the four symmetric equilibria (line 1551). -/
theorem TwoDumbbells.IsPairwiseEqualMass.amendedPotential2DB_symmetric_even {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) {θ₁Star θ₂Star : ℝ}
    (hStar : (θ₁Star, θ₂Star) ∈ ({((0 : ℝ), (0 : ℝ)), (0, Real.pi / 2), (Real.pi / 2, 0),
      (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ))) (L r δ₁ δ₂ : ℝ) :
    S.amendedPotential2DB L r (θ₁Star - δ₁) (θ₂Star - δ₂) =
      S.amendedPotential2DB L r (θ₁Star + δ₁) (θ₂Star + δ₂) := by
  have hd (u₁ v₁ u₂ v₂ : Fin 2) (α₁ β₁ α₂ β₂ : ℝ)
      (hsq : S.distSq2DB u₁ v₁ r α₁ β₁ = S.distSq2DB u₂ v₂ r α₂ β₂) :
      S.dist2DB u₁ v₁ r α₁ β₁ = S.dist2DB u₂ v₂ r α₂ β₂ := by
    rw [TwoDumbbells.dist2DB_def, TwoDumbbells.dist2DB_def, hsq]
  simp only [TwoDumbbells.amendedPotential2DB_def, TwoDumbbells.potential2DB_def, Fin.sum_univ_two,
    TwoDumbbells.massRatio₁_zero, TwoDumbbells.massRatio₁_one, TwoDumbbells.massRatio₂_zero,
    TwoDumbbells.massRatio₂_one, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hStar
  rcases hStar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h (u v : Fin 2) := hd u v u v (0 - δ₁) (0 - δ₂) (0 + δ₁) (0 + δ₂) (by
      fin_cases u <;> fin_cases v <;> simp [hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq,
        Real.cos_sub, Real.cos_add]); rw [h 0 0, h 0 1, h 1 0, h 1 1]
  · have h (u v : Fin 2) := hd u v u (1 - v) (0 - δ₁) (Real.pi / 2 - δ₂) (0 + δ₁)
        (Real.pi / 2 + δ₂) (by
      rw [TwoDumbbells.distSq2DB_def, TwoDumbbells.distSq2DB_def]; fin_cases u <;> fin_cases v <;>
        simp [hS.rodOffset₁_eq, hS.rodOffset₂_eq, Real.cos_sub, Real.cos_add, Real.sin_sub,
          Real.sin_add] <;> ring)
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
    simp only [Fin.reduceSub, zero_sub, zero_add] at h00 h01 h10 h11 ⊢
    rw [h00, h01, h10, h11]; ring
  · have h (u v : Fin 2) := hd u v (1 - u) v (Real.pi / 2 - δ₁) (0 - δ₂) (Real.pi / 2 + δ₁)
        (0 + δ₂) (by
      rw [TwoDumbbells.distSq2DB_def, TwoDumbbells.distSq2DB_def]; fin_cases u <;> fin_cases v <;>
        simp [hS.rodOffset₁_eq, hS.rodOffset₂_eq, Real.cos_sub, Real.cos_add, Real.sin_sub,
          Real.sin_add] <;> ring)
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
    simp only [Fin.reduceSub, zero_sub, zero_add] at h00 h01 h10 h11 ⊢
    rw [h00, h01, h10, h11]; ring
  · have h (u v : Fin 2) := hd u v (1 - u) (1 - v) (Real.pi / 2 - δ₁) (Real.pi / 2 - δ₂)
        (Real.pi / 2 + δ₁) (Real.pi / 2 + δ₂) (by
      rw [TwoDumbbells.distSq2DB_def, TwoDumbbells.distSq2DB_def,
        show Real.pi / 2 - δ₁ - (Real.pi / 2 - δ₂) = δ₂ - δ₁ by ring,
        show Real.pi / 2 + δ₁ - (Real.pi / 2 + δ₂) = -(δ₂ - δ₁) by ring, Real.cos_neg]
      fin_cases u <;> fin_cases v <;> simp [hS.rodOffset₁_eq, hS.rodOffset₂_eq,
        Real.cos_sub, Real.cos_add])
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
    simp only [Fin.reduceSub] at h00 h01 h10 h11; rw [h00, h01, h10, h11]; ring
/-- **Oddness of Shifted Equal-Mass Angular Gradient** around symmetric equilibria (line 1551). -/
theorem TwoDumbbells.IsPairwiseEqualMass.angularGrad_symmetric_odd {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) {θ₁Star θ₂Star : ℝ}
    (hStar : (θ₁Star, θ₂Star) ∈ ({((0 : ℝ), (0 : ℝ)), (0, Real.pi / 2), (Real.pi / 2, 0),
      (Real.pi / 2, Real.pi / 2)} : Set (ℝ × ℝ))) (L r δ₁ δ₂ : ℝ) :
    deriv (fun t ↦ S.amendedPotential2DB L r t (θ₂Star - δ₂)) (θ₁Star - δ₁) =
        -deriv (fun t ↦ S.amendedPotential2DB L r t (θ₂Star + δ₂)) (θ₁Star + δ₁) ∧
      deriv (fun t ↦ S.amendedPotential2DB L r (θ₁Star - δ₁) t) (θ₂Star - δ₂) =
        -deriv (fun t ↦ S.amendedPotential2DB L r (θ₁Star + δ₁) t) (θ₂Star + δ₂) := by
  have h1 := congr_arg (fun h ↦ deriv h δ₁)
    (funext fun s ↦ hS.amendedPotential2DB_symmetric_even hStar L r s δ₂)
  have h2 := congr_arg (fun h ↦ deriv h δ₂)
    (funext fun s ↦ hS.amendedPotential2DB_symmetric_even hStar L r δ₁ s)
  rw [deriv_comp_const_sub (fun t ↦ S.amendedPotential2DB L r t (θ₂Star - δ₂)),
    deriv_comp_const_add (fun t ↦ S.amendedPotential2DB L r t (θ₂Star + δ₂))] at h1
  rw [deriv_comp_const_sub (fun t ↦ S.amendedPotential2DB L r (θ₁Star - δ₁) t),
    deriv_comp_const_add (fun t ↦ S.amendedPotential2DB L r (θ₁Star + δ₁) t)] at h2
  exact ⟨by linarith, by linarith⟩
/-- Same-side trapezoid distance `d₀₀ = d₁₁ = √(r² + (2 ℓ₁ - 1)² / 4)` (lines 1296 & 1743). -/
noncomputable def trapezoidDistSame (ℓ₁ r : ℝ) : ℝ := Real.sqrt (r ^ 2 + (2 * ℓ₁ - 1) ^ 2 / 4)
theorem trapezoidDistSame_def (ℓ₁ r : ℝ) :
    trapezoidDistSame ℓ₁ r = Real.sqrt (r ^ 2 + (2 * ℓ₁ - 1) ^ 2 / 4) := rfl
/-- Opposite-side trapezoid distance `d₀₁ = d₁₀ = √(r² + 1 / 4)` (lines 1296 & 1743). -/
noncomputable def trapezoidDistOpp (r : ℝ) : ℝ := Real.sqrt (r ^ 2 + 1 / 4)
theorem trapezoidDistOpp_def (r : ℝ) :
    trapezoidDistOpp r = Real.sqrt (r ^ 2 + 1 / 4) := rfl
theorem trapezoidDistOpp_pos (r : ℝ) : 0 < trapezoidDistOpp r := Real.sqrt_pos.mpr (by positivity)
theorem trapezoidDistSame_pos_of_pos {ℓ₁ r : ℝ} (hr : 0 < r) : 0 < trapezoidDistSame ℓ₁ r :=
  Real.sqrt_pos.mpr (by positivity)
theorem trapezoidDistSame_pos_of_ne_half {ℓ₁ : ℝ} (hℓ : ℓ₁ ≠ 1 / 2) (r : ℝ) :
    0 < trapezoidDistSame ℓ₁ r := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg r)
  (div_pos (sq_pos_of_ne_zero fun h ↦ hℓ (by linarith)) four_pos))
theorem TwoDumbbells.IsPairwiseEqualMass.dist2DB_trapezoid {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (r : ℝ) :
    S.dist2DB 0 0 r (Real.pi / 2) (Real.pi / 2) = trapezoidDistSame S.ℓ₁ r ∧
      S.dist2DB 0 1 r (Real.pi / 2) (Real.pi / 2) = trapezoidDistOpp r ∧
      S.dist2DB 1 0 r (Real.pi / 2) (Real.pi / 2) = trapezoidDistOpp r ∧
      S.dist2DB 1 1 r (Real.pi / 2) (Real.pi / 2) = trapezoidDistSame S.ℓ₁ r := by
  obtain ⟨h00, h01, h10, h11⟩ := hS.dist2DB_same_angle r (Real.pi / 2)
  rw [h00, h01, h10, h11, Real.cos_pi_div_two,
    show S.ℓ₁ - S.ℓ₂ = 2 * S.ℓ₁ - 1 by linarith [S.hℓ_sum]]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [unfold trapezoidDistSame; unfold trapezoidDistOpp;
    unfold trapezoidDistOpp; unfold trapezoidDistSame] <;> ring_nf
theorem TwoDumbbells.IsPairwiseEqualMass.trapezoid_mem_collisionFreeSet2DB {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) {r : ℝ} (hr : 0 < r) :
    (![r, Real.pi / 2, Real.pi / 2] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB := by
  obtain ⟨h00, h01, h10, h11⟩ := hS.dist2DB_trapezoid r; refine ⟨hr, fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v <;>
    simp [h00, h01, h10, h11, trapezoidDistSame_pos_of_pos hr, trapezoidDistOpp_pos]
/-- Smooth trapezoid squared angular momentum `L²(r)` (Section 5.3.3, line 1743). -/
noncomputable def TwoDumbbells.trapezoidAngMomSq (S : TwoDumbbells) (r : ℝ) : ℝ :=
  (r ^ 2 + S.moiSum) ^ 2 / 2 * (1 / (trapezoidDistSame S.ℓ₁ r) ^ 3 + 1 / (trapezoidDistOpp r) ^ 3)
theorem TwoDumbbells.trapezoidAngMomSq_def (S : TwoDumbbells) (r : ℝ) : S.trapezoidAngMomSq r =
    (r ^ 2 + S.moiSum) ^ 2 / 2 * (1 / (trapezoidDistSame S.ℓ₁ r) ^ 3 +
      1 / (trapezoidDistOpp r) ^ 3) := rfl
/-- Agreement of `angMomSq2DB r (π / 2) (π / 2)` with `trapezoidAngMomSq` (line 1743). -/
theorem TwoDumbbells.IsPairwiseEqualMass.angMomSq2DB_trapezoid_eq {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) {r : ℝ} (hr : r ≠ 0) :
    S.angMomSq2DB r (Real.pi / 2) (Real.pi / 2) = S.trapezoidAngMomSq r := by
  obtain ⟨h00, h01, h10, h11⟩ := hS.dist2DB_trapezoid r; rw [hS.angMomSq2DB_eq,
    Real.cos_pi_div_two, h00, h01, h10, h11, TwoDumbbells.trapezoidAngMomSq]; field_simp [hr]; ring

end Papers.arxiv_2307_01935
