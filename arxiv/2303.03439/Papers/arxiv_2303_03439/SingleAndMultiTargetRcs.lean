module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka, "Synthetic
   aperture imaging of dispersive targets", arXiv:2303.03439 (v1),
   https://arxiv.org/abs/2303.03439v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2303_03439.Defs
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Single- and Multi-Target Radar Cross-Section Recovery

Formalization of Subsection 4.2 and Section 5 of Kim and Tsogka (2023), covering:
1. Exact substitution of single-target SAR measurements into the phase-compensated
   backpropagated frequency response `φ_m(ŷ₀)`.
2. Far-field (`L → ∞`) asymptotic phase-shifted recovery of `ϱ₀(ω_m)`, phase-ambiguity
   obstruction from unknown range shift `Δy`, and `O(L⁻¹)` convergence of the single-target
   radar cross-section (RCS) estimator `σ̂_RCS(ω_m) = 4π |φ_m|^2`.
3. Cross-target phase-mixing decomposition of the Kirchhoff migration imaging function
   `I^KM(y_p)` for `Q` independently scattering targets.
4. Exact linear system `φ_m(ŷ_p) = ∑_q a_{pq}(ω_m) ϱ_q(ω_m)` and far-field `O(L⁻¹)` relation
   between the exact coupling matrix `a_{pq}(ω)` and approximate coupling matrix `ã_{pq}(ω)`.
5. Far-field `O(L⁻¹)` recovery of individual target radar cross-sections `4π |ϱ̃_q(ω_m)|^2`
   from solutions of the approximate linear system.

## Main declarations

- `Papers.arxiv_2303_03439.backpropagatedResponse_singleTarget_eq`: exact single-target
  substitution for `φ_m(ŷ₀)`.
- `Papers.arxiv_2303_03439.backpropagatedResponse_farField_isBigO`: far-field `O(L⁻¹)`
  asymptotic for `φ_m(ŷ₀)`.
- `Papers.arxiv_2303_03439.normSq_backpropagatedResponse_farField_isBigO`: far-field `O(L⁻¹)`
  convergence of `|φ_m(ŷ₀)|^2` to `|ϱ₀(ω_m)|^2`.
- `Papers.arxiv_2303_03439.estimatedRcs_farField_isBigO`: far-field `O(L⁻¹)` convergence of
  `estimatedRcs` to `radarCrossSection`.
- `Papers.arxiv_2303_03439.phase_ambiguity_obstruction`: unknown range shift preserves
  `Complex.normSq` and `radarCrossSection` while changing the complex reflectivity.
- `Papers.arxiv_2303_03439.kirchhoffMigration_multiTarget_at_target`: multi-target KM
  decomposition at an exact target position `y_p` with corrected `(4π ‖x_n - y_q‖)^2` denominator.
- `Papers.arxiv_2303_03439.backpropagatedResponse_multiTarget_eq`: exact multi-target linear
  system `φ_m(ŷ_p) = ∑_q a_{pq}(ω_m) ϱ_q(ω_m)`.
- `Papers.arxiv_2303_03439.multiTargetCouplingMatrix_farField_isBigO`: far-field `O(L⁻¹)`
  phase relation between `a_{pq}(ω)` and `ã_{pq}(ω)`.
- `Papers.arxiv_2303_03439.multiTargetEstimatedRcs_farField_isBigO`: conditional far-field
  `O(L⁻¹)` recovery of multi-target RCS from shifted predicted locations `yHat` and
  `ã(ω_m) ϱ̃ = φ_m` under `(hfar, hcoupling, hsol, hinv)` (fails along fixed-`a`
  `flightPathPos a L θ N` for `Q ≥ 2` by `erratum_multitarget_fixed_aperture_rank_one`;
  witnessed for `a(L) = 2 L, N = 2, Δx = 0` in `MultiTargetWitness.lean`).
- `Papers.arxiv_2303_03439.approxMultiTargetCouplingMatrix_twoTargets_bounded_inv`:
  uniform invertibility witness (`hinv`) for `ã(L)` on `Q = 2` unshifted targets with `a = 2 L`
  and `θ = 0` (see `MultiTargetWitness.lean` for the joint shifted witness).

## Source correspondence

- `KimTsogka-2303.03439.tex` Subsection 4.2, Equations (22)–(26).
- `KimTsogka-2303.03439.tex` Section 5, Equations (27)–(35).

## Formalization Notes

- In Equation (28) of `KimTsogka-2303.03439.tex`, the cross-target summands of `I^KM(y_1)` omit
  the factor `1 / (4π ‖x_n - y_1‖)^2` (writing `‖x_n - y_1‖^2 / ‖x_n - y_q‖^2` instead of
  `1 / (4π ‖x_n - y_q‖)^2`). Theorem `kirchhoffMigration_multiTarget_at_target` states the
  exact algebraic identity with denominator `(4π ‖x_n - y_q‖)^2`.
- In Equation (34) of `KimTsogka-2303.03439.tex`, the heuristic single-term relation for
  `ϱ̃_q(ω_m)` retains sensor index `n` and row index `p` without summing over `n` and `p`,
  reverses the phase sign, and omits a factor of `2`; in Equation (35), the `L → ∞` recovery
  claim relies on inverting `ã(ω_m)`, which collapses to rank at most `1` (`det(ã(L)) → 0`) for
  every `Q ≥ 2` along the fixed-aperture trajectory `flightPathPos a L θ N`
  (`erratum_multitarget_fixed_aperture_rank_one` in `SourceErrata.lean`). Theorem
  `multiTargetEstimatedRcs_farField_isBigO` proves Equation (35) conditionally on `(hfar,
  hcoupling, hsol, hinv)`, which is witnessed in the modified scaled-aperture regime `a(L) = 2 L,
  N = 2, Δx = 0` (`MultiTargetWitness.lean`).
-/

public section

namespace Papers.arxiv_2303_03439

open Asymptotics Complex Filter Real
open scoped Matrix

/-! ### Private algebraic and far-field Euclidean helpers -/

private lemma exp_I_mul_sub_exp_I_mul (α β : ℝ) :
    Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_exp_I_mul_sub_exp_I_mul_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) *
        (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hsin
  linarith

private lemma normSq_mul_exp_I_mul (z : ℂ) (α : ℝ) :
    Complex.normSq (z * Complex.exp (Complex.I * (α : ℂ))) = Complex.normSq z := by
  rw [map_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_I_mul_ofReal, one_pow, mul_one]

private lemma isBigO_normSq_sub_of_isBigO_sub {f : ℝ → ℂ} {w : ℂ}
    (hf : (fun L ↦ f L - w) =O[atTop] (fun L ↦ L⁻¹)) :
    (fun L ↦ Complex.normSq (f L) - Complex.normSq w) =O[atTop] (fun L ↦ L⁻¹) := by
  obtain ⟨C, hC⟩ := hf.bound
  have hC0 : 0 ≤ C := by
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hC
    have h1 := hL₀ (max L₀ 1) (le_max_left _ _)
    have hpos : 0 < ‖(max L₀ 1)⁻¹‖ := by
      rw [Real.norm_eq_abs, abs_pos]
      exact inv_ne_zero (by positivity)
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h1) hpos
  refine IsBigO.of_bound (C * (C + 2 * ‖w‖)) ?_
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hLpos : 0 < L := by linarith
  have hinv_le : ‖L⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos)]
    exact inv_le_one_of_one_le₀ hL1
  have hf_bound : ‖f L‖ ≤ C + ‖w‖ := by
    calc ‖f L‖ = ‖(f L - w) + w‖ := by ring_nf
      _ ≤ ‖f L - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ C * ‖L⁻¹‖ + ‖w‖ := by linarith
      _ ≤ C * 1 + ‖w‖ := by nlinarith
      _ = C + ‖w‖ := by ring
  rw [Real.norm_eq_abs, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hsq : ‖f L‖ ^ 2 - ‖w‖ ^ 2 = (‖f L‖ - ‖w‖) * (‖f L‖ + ‖w‖) := by ring
  rw [hsq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f L‖ + ‖w‖)]
  have habs_diff : |‖f L‖ - ‖w‖| ≤ ‖f L - w‖ := abs_norm_sub_norm_le _ _
  have hsum_bound : ‖f L‖ + ‖w‖ ≤ C + 2 * ‖w‖ := by linarith
  calc |‖f L‖ - ‖w‖| * (‖f L‖ + ‖w‖)
      ≤ ‖f L - w‖ * (C + 2 * ‖w‖) :=
        mul_le_mul habs_diff hsum_bound (by positivity) (norm_nonneg _)
    _ ≤ (C * ‖L⁻¹‖) * (C + 2 * ‖w‖) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = C * (C + 2 * ‖w‖) * ‖L⁻¹‖ := by ring

private noncomputable def crossRangeCoord (a : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  -a / 2 + a * (n : ℝ) / ((N : ℝ) - 1)

private lemma norm_sq_flightPathPos_sub (a L θ : ℝ) (N : ℕ) (n : Fin N) (u₀ u₁ : ℝ) :
    ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 =
      L ^ 2 - 2 * u₁ * Real.sin θ * L + ((crossRangeCoord a N n - u₀) ^ 2 + u₁ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, flightPathPos_zero, flightPathPos_one, flightPathPos_two,
    Real.norm_eq_abs, sq_abs, sub_zero]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  dsimp [crossRangeCoord]
  linear_combination L ^ 2 * hsc

private lemma eventually_norm_flightPathPos_sub_ge_half (a θ : ℝ) (N : ℕ) (n : Fin N)
    (u₀ u₁ : ℝ) :
    ∀ᶠ L in atTop,
      (1 / 2 : ℝ) * L ≤ ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ∧
      0 < ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ := by
  set B := 4 * |u₁ * Real.sin θ| + 1
  filter_upwards [eventually_ge_atTop (max 1 B)] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLB : B ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hsq := norm_sq_flightPathPos_sub a L θ N n u₀ u₁
  have hc0 : 0 ≤ (crossRangeCoord a N n - u₀) ^ 2 + u₁ ^ 2 := by positivity
  have hlin : 2 * u₁ * Real.sin θ * L ≤ (1 / 2 : ℝ) * L ^ 2 := by
    have habs : u₁ * Real.sin θ * L ≤ |u₁ * Real.sin θ| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hLpos)
    have h4 : 4 * |u₁ * Real.sin θ| ≤ L := by dsimp [B] at hLB; linarith
    nlinarith
  have hRsq : ((1 / 2 : ℝ) * L) ^ 2 ≤ ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 := by
    nlinarith
  have hhalf : (1 / 2 : ℝ) * L ≤ ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ := by
    nlinarith [norm_nonneg (flightPathPos a L θ N n - !₂[u₀, u₁, 0])]
  exact ⟨hhalf, by linarith⟩

private lemma isBigO_norm_sq_ratio_sub_one (a θ : ℝ) (N : ℕ) (n : Fin N) (u₀ u₁ v₀ v₁ : ℝ) :
    (fun L ↦ ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 /
        ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 - 1) =O[atTop] (fun L ↦ L⁻¹) := by
  set c₀ := (crossRangeCoord a N n - u₀) ^ 2 + u₁ ^ 2
  set c₁ := (crossRangeCoord a N n - v₀) ^ 2 + v₁ ^ 2
  set K := 2 * |(u₁ - v₁) * Real.sin θ| + |c₁ - c₀|
  refine IsBigO.of_bound (4 * K) ?_
  filter_upwards [eventually_norm_flightPathPos_sub_ge_half a θ N n u₀ u₁,
    eventually_ge_atTop (1 : ℝ)] with L ⟨hR₀, hR₀pos⟩ hL1
  have hLpos : 0 < L := by linarith
  have hR₀sq_pos : 0 < ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 := sq_pos_of_pos hR₀pos
  have hR₀sq_ge : (1 / 4 : ℝ) * L ^ 2 ≤ ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 := by
    nlinarith
  have hnum_eq :
      ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 -
        ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 =
      2 * (u₁ - v₁) * Real.sin θ * L + (c₁ - c₀) := by
    rw [norm_sq_flightPathPos_sub a L θ N n v₀ v₁, norm_sq_flightPathPos_sub a L θ N n u₀ u₁]
    dsimp [c₀, c₁]
    ring
  have hnum_abs :
      |‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 -
        ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2| ≤ K * L := by
    rw [hnum_eq]
    calc |2 * (u₁ - v₁) * Real.sin θ * L + (c₁ - c₀)|
        ≤ |2 * (u₁ - v₁) * Real.sin θ * L| + |c₁ - c₀| := abs_add_le _ _
      _ = 2 * |(u₁ - v₁) * Real.sin θ| * L + |c₁ - c₀| := by
          have : 2 * (u₁ - v₁) * Real.sin θ * L = 2 * ((u₁ - v₁) * Real.sin θ) * L := by ring
          rw [this, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos hLpos]
      _ ≤ 2 * |(u₁ - v₁) * Real.sin θ| * L + |c₁ - c₀| * L := by nlinarith [abs_nonneg (c₁ - c₀)]
      _ = K * L := by dsimp [K]; ring
  have hdiv :
      ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 /
        ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 - 1 =
      (‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 -
        ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2) /
      ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 := by
    rw [div_sub_one (ne_of_gt hR₀sq_pos)]
  rw [Real.norm_eq_abs, hdiv, abs_div, abs_of_pos hR₀sq_pos, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hLpos), div_le_iff₀ hR₀sq_pos]
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  calc |‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 -
          ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2|
      ≤ K * L := hnum_abs
    _ = 4 * K * L⁻¹ * ((1 / 4 : ℝ) * L ^ 2) := by field_simp
    _ ≤ 4 * K * L⁻¹ * ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hR₀sq_ge (by positivity)

private lemma abs_sub_norm_flightPathPos_le (a L θ : ℝ) (N : ℕ) (n : Fin N) (u₀ u₁ : ℝ)
    (hL1 : 1 ≤ L) :
    |L - ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖| ≤
      2 * |u₁ * Real.sin θ| + ((crossRangeCoord a N n - u₀) ^ 2 + u₁ ^ 2) := by
  set R := ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖
  set c₀ := (crossRangeCoord a N n - u₀) ^ 2 + u₁ ^ 2
  have hLpos : 0 < L := by linarith
  have hR0 : 0 ≤ R := norm_nonneg _
  have hLR_pos : 0 < L + R := by linarith
  have hdiff : L - R = (2 * u₁ * Real.sin θ * L - c₀) / (L + R) := by
    rw [eq_div_iff (ne_of_gt hLR_pos)]
    have hsq := norm_sq_flightPathPos_sub a L θ N n u₀ u₁
    dsimp [R, c₀] at hsq ⊢
    linear_combination -hsq
  rw [hdiff, abs_div, abs_of_pos hLR_pos, div_le_iff₀ hLR_pos]
  have hc0 : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hcoeff0 : 0 ≤ 2 * |u₁ * Real.sin θ| + c₀ := by positivity
  calc |2 * u₁ * Real.sin θ * L - c₀|
      ≤ |2 * u₁ * Real.sin θ * L| + |c₀| := abs_sub _ _
    _ = 2 * |u₁ * Real.sin θ| * L + c₀ := by
        have : 2 * u₁ * Real.sin θ * L = 2 * (u₁ * Real.sin θ) * L := by ring
        rw [this, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos hLpos, abs_of_nonneg hc0]
    _ ≤ (2 * |u₁ * Real.sin θ| + c₀) * L := by nlinarith
    _ ≤ (2 * |u₁ * Real.sin θ| + c₀) * (L + R) := by nlinarith

private lemma isBigO_norm_sub_norm_sub_shift (a θ : ℝ) (N : ℕ) (n : Fin N) (u₀ u₁ v₀ v₁ : ℝ) :
    (fun L ↦ (‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ -
        ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖) - (v₁ - u₁) * Real.sin θ)
      =O[atTop] (fun L ↦ L⁻¹) := by
  set c₀ := (crossRangeCoord a N n - u₀) ^ 2 + u₁ ^ 2
  set c₁ := (crossRangeCoord a N n - v₀) ^ 2 + v₁ ^ 2
  set M₀ := 2 * |u₁ * Real.sin θ| + c₀
  set M₁ := 2 * |v₁ * Real.sin θ| + c₁
  set C := |(v₁ - u₁) * Real.sin θ| * (M₀ + M₁) + |c₀ - c₁|
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_norm_flightPathPos_sub_ge_half a θ N n u₀ u₁,
    eventually_norm_flightPathPos_sub_ge_half a θ N n v₀ v₁,
    eventually_ge_atTop (1 : ℝ)] with L ⟨hR₀, _⟩ ⟨hR₁, _⟩ hL1
  have hLpos : 0 < L := by linarith
  set R₀ := ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖
  set R₁ := ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖
  have hsum_ge : L ≤ R₀ + R₁ := by linarith
  have hsum_pos : 0 < R₀ + R₁ := by linarith
  have hsq_diff : R₀ ^ 2 - R₁ ^ 2 = 2 * (v₁ - u₁) * Real.sin θ * L + (c₀ - c₁) := by
    dsimp [R₀, R₁, c₀, c₁]
    rw [norm_sq_flightPathPos_sub a L θ N n u₀ u₁, norm_sq_flightPathPos_sub a L θ N n v₀ v₁]
    ring
  have hident : (R₀ - R₁) - (v₁ - u₁) * Real.sin θ =
      ((v₁ - u₁) * Real.sin θ * ((L - R₀) + (L - R₁)) + (c₀ - c₁)) / (R₀ + R₁) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    linear_combination hsq_diff
  have hLR₀ : |L - R₀| ≤ M₀ := abs_sub_norm_flightPathPos_le a L θ N n u₀ u₁ hL1
  have hLR₁ : |L - R₁| ≤ M₁ := abs_sub_norm_flightPathPos_le a L θ N n v₀ v₁ hL1
  rw [Real.norm_eq_abs, hident, abs_div, abs_of_pos hsum_pos, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hLpos), div_le_iff₀ hsum_pos]
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  calc |(v₁ - u₁) * Real.sin θ * ((L - R₀) + (L - R₁)) + (c₀ - c₁)|
      ≤ |(v₁ - u₁) * Real.sin θ * ((L - R₀) + (L - R₁))| + |c₀ - c₁| := abs_add_le _ _
    _ = |(v₁ - u₁) * Real.sin θ| * |(L - R₀) + (L - R₁)| + |c₀ - c₁| := by rw [abs_mul]
    _ ≤ |(v₁ - u₁) * Real.sin θ| * (|L - R₀| + |L - R₁|) + |c₀ - c₁| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ |(v₁ - u₁) * Real.sin θ| * (M₀ + M₁) + |c₀ - c₁| := by gcongr
    _ = C * L⁻¹ * L := by dsimp [C]; field_simp
    _ ≤ C * L⁻¹ * (R₀ + R₁) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

private lemma isBigO_pair_coupling_term (a θ ω c : ℝ) (N : ℕ) (n : Fin N) (u₀ u₁ v₀ v₁ : ℝ)
    (hc : c ≠ 0) :
    (fun L ↦
        (((‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 /
            ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ -
              ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖) / c)) -
        Complex.exp (Complex.I * (2 * ω * (v₁ - u₁) * Real.sin θ / c)))
      =O[atTop] (fun L ↦ L⁻¹) := by
  have h1 := isBigO_norm_sq_ratio_sub_one a θ N n u₀ u₁ v₀ v₁
  have h2 := isBigO_norm_sub_norm_sub_shift a θ N n u₀ u₁ v₀ v₁
  obtain ⟨C₁, hC₁⟩ := h1.bound
  obtain ⟨C₂, hC₂⟩ := h2.bound
  refine IsBigO.of_bound (C₁ + (2 * |ω| / |c|) * C₂) ?_
  filter_upwards [hC₁, hC₂] with L hL₁ hL₂
  set r := ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖ ^ 2 /
    ‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ ^ 2
  set α := 2 * ω *
    (‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ -
      ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖) / c
  set β := 2 * ω * (v₁ - u₁) * Real.sin θ / c
  have hdecomp : (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      (((r - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) +
        (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))) := by
    push_cast
    ring
  have hterm1 : ‖(((r - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * (α : ℂ))‖ ≤ C₁ * ‖L⁻¹‖ := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
    exact hL₁
  have hαβ : α - β = (2 * ω / c) *
      ((‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ -
        ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖) - (v₁ - u₁) * Real.sin θ) := by
    dsimp [α, β]
    field_simp
  have hterm2 :
      ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤
        (2 * |ω| / |c|) * C₂ * ‖L⁻¹‖ := by
    calc ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖
        ≤ |α - β| := norm_exp_I_mul_sub_exp_I_mul_le α β
      _ = (2 * |ω| / |c|) *
            |(‖flightPathPos a L θ N n - !₂[u₀, u₁, 0]‖ -
              ‖flightPathPos a L θ N n - !₂[v₀, v₁, 0]‖) - (v₁ - u₁) * Real.sin θ| := by
          rw [hαβ, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      _ ≤ (2 * |ω| / |c|) * (C₂ * ‖L⁻¹‖) :=
          mul_le_mul_of_nonneg_left hL₂ (by positivity)
      _ = (2 * |ω| / |c|) * C₂ * ‖L⁻¹‖ := by ring
  simpa only [r, α, β, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_ofNat] using
    (calc ‖(r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖
        = ‖(((r - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) +
            (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)))‖ :=
          congrArg norm hdecomp
      _ ≤ ‖(((r - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * (α : ℂ))‖ +
            ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ C₁ * ‖L⁻¹‖ + (2 * |ω| / |c|) * C₂ * ‖L⁻¹‖ := add_le_add hterm1 hterm2
      _ = (C₁ + (2 * |ω| / |c|) * C₂) * ‖L⁻¹‖ := by ring)

/-! ### Subsection 4.2: Single-target backpropagated response and RCS recovery -/

/-- Substitution of the single-target SAR measurement model into the
phase-compensated backpropagated frequency response yields
`φ_m(ŷ₀) = ϱ₀(ω_m) (1 / N) ∑_n (‖x_n - ŷ₀‖^2 / ‖x_n - y₀‖^2) exp(i 2 ω_m Δτ_n)`
with `Δτ_n = (‖x_n - y₀‖ - ‖x_n - ŷ₀‖) / c`. -/
theorem backpropagatedResponse_singleTarget_eq {M N : ℕ} (ϱ₀ : ℝ → ℂ) (y₀ yHat : Space3)
    (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) (hx : ∀ n : Fin N, x n ≠ y₀) (m : Fin M) :
    backpropagatedResponse (sarMeasurementMatrix ϱ₀ y₀ x ω c) x ω c yHat m =
      ϱ₀ (ω m) * ((1 / (N : ℂ)) * ∑ n : Fin N,
        (((‖x n - yHat‖ ^ 2 / ‖x n - y₀‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω m * ((‖x n - y₀‖ - ‖x n - yHat‖) / c)))) := by
  rw [backpropagatedResponse_def, mul_left_comm (ϱ₀ (ω m))]
  apply congrArg ((1 / (N : ℂ)) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sarMeasurementMatrix_apply, sarMeasurementEntry_def]
  have hnorm_ne : ‖x n - y₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n))
  have hexp := exp_I_mul_sub_exp_I_mul (2 * ω m * ‖x n - y₀‖ / c) (2 * ω m * ‖x n - yHat‖ / c)
  have hphase :
      2 * ω m * ‖x n - y₀‖ / c - 2 * ω m * ‖x n - yHat‖ / c =
        2 * ω m * ((‖x n - y₀‖ - ‖x n - yHat‖) / c) := by ring
  rw [hphase] at hexp
  push_cast at hexp
  have hratio :
      (((4 * Real.pi * ‖x n - yHat‖) ^ 2 : ℝ) : ℂ) /
        (((4 * Real.pi * ‖x n - y₀‖) ^ 2 : ℝ) : ℂ) =
      (((‖x n - yHat‖ ^ 2 / ‖x n - y₀‖ ^ 2 : ℝ)) : ℂ) := by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn : (‖x n - y₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
    field_simp
  calc (ϱ₀ (ω m) * Complex.exp (Complex.I * (2 * ω m * ‖x n - y₀‖ / c)) /
          (((4 * Real.pi * ‖x n - y₀‖) ^ 2 : ℝ) : ℂ)) *
        (((4 * Real.pi * ‖x n - yHat‖) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * ω m * ‖x n - yHat‖ / c))
      = ϱ₀ (ω m) *
          ((((4 * Real.pi * ‖x n - yHat‖) ^ 2 : ℝ) : ℂ) /
            (((4 * Real.pi * ‖x n - y₀‖) ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (2 * ω m * ‖x n - y₀‖ / c)) *
            Complex.exp (-Complex.I * (2 * ω m * ‖x n - yHat‖ / c))) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc]
        ring
    _ = ϱ₀ (ω m) *
          ((((‖x n - yHat‖ ^ 2 / ‖x n - y₀‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω m * ((‖x n - y₀‖ - ‖x n - yHat‖) / c)))) := by
        rw [hratio, hexp, mul_assoc]

/-- In the far-field limit `L → ∞`, the single-target backpropagated frequency response at
predicted location `ŷ₀ = (x₀, y₀c + Δy, 0)` satisfies
`φ_m(ŷ₀) = ϱ₀(ω_m) exp(i 2 ω_m Δy sin θ / c) + O(L⁻¹)`. -/
theorem backpropagatedResponse_farField_isBigO {M N : ℕ} (ϱ₀ : ℝ → ℂ)
    (a θ c x₀ y₀c Δy : ℝ) (ω : Fin M → ℝ) (hN : 2 ≤ N) (hc : c ≠ 0) (m : Fin M) :
    (fun L ↦ backpropagatedResponse
        (sarMeasurementMatrix ϱ₀ !₂[x₀, y₀c, 0] (flightPathPos a L θ N) ω c)
        (flightPathPos a L θ N) ω c !₂[x₀, y₀c + Δy, 0] m -
      ϱ₀ (ω m) * Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c)))
      =O[atTop] (fun L ↦ L⁻¹) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ n : Fin N,
      (fun L ↦
          (((‖flightPathPos a L θ N n - !₂[x₀, y₀c + Δy, 0]‖ ^ 2 /
              ‖flightPathPos a L θ N n - !₂[x₀, y₀c, 0]‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω m *
              ((‖flightPathPos a L θ N n - !₂[x₀, y₀c, 0]‖ -
                ‖flightPathPos a L θ N n - !₂[x₀, y₀c + Δy, 0]‖) / c))) -
          Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c)))
        =O[atTop] (fun L ↦ L⁻¹) := by
    intro n
    have h0 := isBigO_pair_coupling_term a θ (ω m) c N n x₀ y₀c x₀ (y₀c + Δy) hc
    have hphase_c :
        (2 * ((ω m : ℂ)) * (((y₀c + Δy : ℝ) : ℂ) - (y₀c : ℂ)) * ((Real.sin θ : ℝ) : ℂ) /
          (c : ℂ)) =
        2 * ((ω m : ℂ)) * (Δy : ℂ) * ((Real.sin θ : ℝ) : ℂ) / (c : ℂ) := by
      push_cast
      ring
    have hexp_c : ∀ L : ℝ,
        (2 * ((ω m : ℂ)) *
          (((‖flightPathPos a L θ N n - !₂[x₀, y₀c, 0]‖ : ℝ) : ℂ) -
            ((‖flightPathPos a L θ N n - !₂[x₀, y₀c + Δy, 0]‖ : ℝ) : ℂ)) / (c : ℂ)) =
        2 * ((ω m : ℂ)) *
          ((((‖flightPathPos a L θ N n - !₂[x₀, y₀c, 0]‖ : ℝ) : ℂ) -
            ((‖flightPathPos a L θ N n - !₂[x₀, y₀c + Δy, 0]‖ : ℝ) : ℂ)) / (c : ℂ)) :=
      fun _ ↦ mul_div_assoc _ _ _
    simpa only [hphase_c, hexp_c] using h0
  have hsum :
      (∑ n ∈ (Finset.univ : Finset (Fin N)), fun L ↦
          (((‖flightPathPos a L θ N n - !₂[x₀, y₀c + Δy, 0]‖ ^ 2 /
              ‖flightPathPos a L θ N n - !₂[x₀, y₀c, 0]‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω m *
              ((‖flightPathPos a L θ N n - !₂[x₀, y₀c, 0]‖ -
                ‖flightPathPos a L θ N n - !₂[x₀, y₀c + Δy, 0]‖) / c))) -
          Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c)))
        =O[atTop] (fun L ↦ L⁻¹) :=
    IsBigO.sum fun n _ ↦ hterm n
  have hscaled := (hsum.const_mul_left (1 / (N : ℂ))).const_mul_left (ϱ₀ (ω m))
  have hev_ne : ∀ᶠ L in atTop, ∀ n : Fin N, flightPathPos a L θ N n ≠ !₂[x₀, y₀c, 0] := by
    rw [eventually_all]
    intro n
    filter_upwards [eventually_norm_flightPathPos_sub_ge_half a θ N n x₀ y₀c] with L ⟨_, hpos⟩
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt hpos))
  refine hscaled.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_ne] with L hL
  rw [Finset.sum_apply, backpropagatedResponse_singleTarget_eq ϱ₀ !₂[x₀, y₀c, 0]
    !₂[x₀, y₀c + Δy, 0] (flightPathPos a L θ N) ω c hL m]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have havg : (1 / (N : ℂ)) * ((N : ℂ) *
      Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c))) =
      Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c)) := by
    field_simp
  rw [mul_sub, havg, mul_sub]

/-- Taking the squared modulus eliminates the unknown range-shift phase factor, yielding
`|φ_m(ŷ₀)|^2 = |ϱ₀(ω_m)|^2 + O(L⁻¹)` as `L → ∞`. -/
theorem normSq_backpropagatedResponse_farField_isBigO {M N : ℕ} (ϱ₀ : ℝ → ℂ)
    (a θ c x₀ y₀c Δy : ℝ) (ω : Fin M → ℝ) (hN : 2 ≤ N) (hc : c ≠ 0) (m : Fin M) :
    (fun L ↦ Complex.normSq (backpropagatedResponse
        (sarMeasurementMatrix ϱ₀ !₂[x₀, y₀c, 0] (flightPathPos a L θ N) ω c)
        (flightPathPos a L θ N) ω c !₂[x₀, y₀c + Δy, 0] m) -
      Complex.normSq (ϱ₀ (ω m))) =O[atTop] (fun L ↦ L⁻¹) := by
  have h := isBigO_normSq_sub_of_isBigO_sub
    (backpropagatedResponse_farField_isBigO ϱ₀ a θ c x₀ y₀c Δy ω hN hc m)
  have hnsq : Complex.normSq
      (ϱ₀ (ω m) * Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c))) =
      Complex.normSq (ϱ₀ (ω m)) := by
    have h0 := normSq_mul_exp_I_mul (ϱ₀ (ω m)) (2 * ω m * Δy * Real.sin θ / c)
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using h0
  simpa only [hnsq] using h

/-- The single-target RCS estimator `σ̂_RCS(ω_m) = 4π |φ_m|^2` converges to the true radar
cross-section `σ_RCS(ω_m) = 4π |ϱ₀(ω_m)|^2` at rate `O(L⁻¹)` as `L → ∞`. -/
theorem estimatedRcs_farField_isBigO {M N : ℕ} (ϱ₀ : ℝ → ℂ)
    (a θ c x₀ y₀c Δy : ℝ) (ω : Fin M → ℝ) (hN : 2 ≤ N) (hc : c ≠ 0) (m : Fin M) :
    (fun L ↦ estimatedRcs (backpropagatedResponse
        (sarMeasurementMatrix ϱ₀ !₂[x₀, y₀c, 0] (flightPathPos a L θ N) ω c)
        (flightPathPos a L θ N) ω c !₂[x₀, y₀c + Δy, 0]) m -
      radarCrossSection ϱ₀ (ω m)) =O[atTop] (fun L ↦ L⁻¹) := by
  have h := (normSq_backpropagatedResponse_farField_isBigO
    ϱ₀ a θ c x₀ y₀c Δy ω hN hc m).const_mul_left (4 * Real.pi)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards with L
  rw [estimatedRcs_def, radarCrossSection_def]
  ring

/-- Unknown range shift `Δy` leaves a phase factor `exp(i 2 ω_m Δy sin θ / c)` that preserves
the squared modulus and radar cross-section `4π |ϱ₀(ω_m)|^2` while altering the complex
reflectivity `ϱ₀(ω_m)` whenever `ϱ₀(ω_m) ≠ 0` and `2 ω_m Δy sin θ / c` is not an integer
multiple of `2π`. -/
theorem phase_ambiguity_obstruction {M : ℕ} (ϱ₀ : ℝ → ℂ) (ω : Fin M → ℝ) (Δy θ c : ℝ)
    (m : Fin M) (hϱ : ϱ₀ (ω m) ≠ 0)
    (hphase : ∀ k : ℤ, 2 * ω m * Δy * Real.sin θ / c ≠ (k : ℝ) * (2 * Real.pi)) :
    Complex.normSq (ϱ₀ (ω m) * Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c))) =
      Complex.normSq (ϱ₀ (ω m)) ∧
    radarCrossSection
      (fun ω' ↦ ϱ₀ ω' * Complex.exp (Complex.I * (2 * ω' * Δy * Real.sin θ / c))) (ω m) =
      radarCrossSection ϱ₀ (ω m) ∧
    ϱ₀ (ω m) * Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c)) ≠ ϱ₀ (ω m) := by
  have hnsq : ∀ ω' : ℝ,
      Complex.normSq (ϱ₀ ω' * Complex.exp (Complex.I * (2 * ω' * Δy * Real.sin θ / c))) =
        Complex.normSq (ϱ₀ ω') := by
    intro ω'
    have h0 := normSq_mul_exp_I_mul (ϱ₀ ω') (2 * ω' * Δy * Real.sin θ / c)
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using h0
  refine ⟨hnsq (ω m), ?_, ?_⟩
  · rw [radarCrossSection_def, radarCrossSection_def, hnsq (ω m)]
  · intro heq
    have hexp1 : Complex.exp (Complex.I * (2 * ω m * Δy * Real.sin θ / c)) = 1 :=
      mul_left_cancel₀ hϱ (by simpa only [mul_one] using heq)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hk' : ((2 * ω m * Δy * Real.sin θ / c : ℝ) : ℂ) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      have hmul : Complex.I * (Complex.I * (2 * ω m * Δy * Real.sin θ / c)) =
          Complex.I * ((k : ℂ) * (2 * Real.pi * Complex.I)) := congrArg (Complex.I * ·) hk
      have hleft : Complex.I * (Complex.I * (2 * ω m * Δy * Real.sin θ / c)) =
          -((2 * ω m * Δy * Real.sin θ / c : ℝ) : ℂ) := by
        rw [← mul_assoc, Complex.I_mul_I]
        push_cast
        ring
      have hright : Complex.I * ((k : ℂ) * (2 * Real.pi * Complex.I)) =
          -(((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        have h1 : Complex.I * ((k : ℂ) * (2 * Real.pi * Complex.I)) =
            (Complex.I * Complex.I) * ((k : ℂ) * (2 * Real.pi)) := by ring
        rw [h1, Complex.I_mul_I]
        push_cast
        ring
      rw [hleft, hright, neg_inj] at hmul
      exact hmul
    exact hphase k (Complex.ofReal_inj.mp hk')

/-! ### Section 5: Multi-target KM interference, linear system, and RCS recovery -/

/-- Evaluation of the Kirchhoff migration imaging function on the multi-target
data matrix at exact target position `y_p` decomposes into the
direct target contribution `ϱ_p(ω_m) / (4π ‖x_n - y_p‖)^2` plus phase-mixed cross-target terms
`(ϱ_q(ω_m) / (4π ‖x_n - y_q‖)^2) exp(i 2 ω_m Δτ_{pq}^n)` for `q ≠ p` (correcting the missing
denominator ratio in the source equation). -/
theorem kirchhoffMigration_multiTarget_at_target {M N Q : ℕ} (ϱ : Fin Q → ℝ → ℂ)
    (y : Fin Q → Space3) (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) (p : Fin Q) :
    kirchhoffMigration (multiTargetMeasurementMatrix ϱ y x ω c) x ω c (y p) =
      ∑ m : Fin M, ∑ n : Fin N,
        (ϱ p (ω m) / (((4 * Real.pi * ‖x n - y p‖) ^ 2 : ℝ) : ℂ) +
          ∑ q ∈ Finset.univ.erase p,
            (ϱ q (ω m) / (((4 * Real.pi * ‖x n - y q‖) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (2 * ω m * ((‖x n - y q‖ - ‖x n - y p‖) / c)))) := by
  rw [kirchhoffMigration_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [multiTargetMeasurementMatrix_apply, Finset.sum_mul]
  have hterm : ∀ q : Fin Q,
      sarMeasurementEntry (ϱ q) (y q) (x n) (ω m) c *
        Complex.exp (-Complex.I * (2 * ω m * ‖x n - y p‖ / c)) =
      (ϱ q (ω m) / (((4 * Real.pi * ‖x n - y q‖) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (2 * ω m * ((‖x n - y q‖ - ‖x n - y p‖) / c))) := by
    intro q
    rw [sarMeasurementEntry_def]
    have hexp := exp_I_mul_sub_exp_I_mul (2 * ω m * ‖x n - y q‖ / c) (2 * ω m * ‖x n - y p‖ / c)
    have hphase :
        2 * ω m * ‖x n - y q‖ / c - 2 * ω m * ‖x n - y p‖ / c =
          2 * ω m * ((‖x n - y q‖ - ‖x n - y p‖) / c) := by ring
    rw [hphase] at hexp
    push_cast at hexp ⊢
    rw [div_mul_eq_mul_div, mul_assoc, div_mul_eq_mul_div, hexp, mul_div_right_comm]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  congr 1
  simp

/-- Evaluating the backpropagated frequency response `φ_m(ŷ_p)` on multi-target SAR measurements
yields the exact linear system `φ_m(ŷ_p) = ∑_q a_{pq}(ω_m) ϱ_q(ω_m)`
in terms of the exact coupling matrix `multiTargetCouplingMatrix`. -/
theorem backpropagatedResponse_multiTarget_eq {M N Q : ℕ} (ϱ : Fin Q → ℝ → ℂ)
    (y yHat : Fin Q → Space3) (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ)
    (hx : ∀ n : Fin N, ∀ q : Fin Q, x n ≠ y q) (p : Fin Q) (m : Fin M) :
    backpropagatedResponse (multiTargetMeasurementMatrix ϱ y x ω c) x ω c (yHat p) m =
      ∑ q : Fin Q, multiTargetCouplingMatrix y yHat x (ω m) c p q * ϱ q (ω m) := by
  rw [backpropagatedResponse_def]
  simp_rw [multiTargetMeasurementMatrix_apply, Finset.sum_mul, multiTargetCouplingMatrix_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sarMeasurementEntry_def]
  have hnorm_ne : ‖x n - y q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n q))
  have hexp := exp_I_mul_sub_exp_I_mul (2 * ω m * ‖x n - y q‖ / c) (2 * ω m * ‖x n - yHat p‖ / c)
  have hphase :
      2 * ω m * ‖x n - y q‖ / c - 2 * ω m * ‖x n - yHat p‖ / c =
        2 * ω m * (‖x n - y q‖ - ‖x n - yHat p‖) / c := by ring
  rw [hphase] at hexp
  push_cast at hexp
  have hratio :
      (((4 * Real.pi * ‖x n - yHat p‖) ^ 2 : ℝ) : ℂ) /
        (((4 * Real.pi * ‖x n - y q‖) ^ 2 : ℝ) : ℂ) =
      (((‖x n - yHat p‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) := by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn : (‖x n - y q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
    field_simp
  calc (ϱ q (ω m) * Complex.exp (Complex.I * (2 * ω m * ‖x n - y q‖ / c)) /
          (((4 * Real.pi * ‖x n - y q‖) ^ 2 : ℝ) : ℂ)) *
        (((4 * Real.pi * ‖x n - yHat p‖) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * ω m * ‖x n - yHat p‖ / c))
      = ((((4 * Real.pi * ‖x n - yHat p‖) ^ 2 : ℝ) : ℂ) /
            (((4 * Real.pi * ‖x n - y q‖) ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (2 * ω m * ‖x n - y q‖ / c)) *
            Complex.exp (-Complex.I * (2 * ω m * ‖x n - yHat p‖ / c))) *
          ϱ q (ω m) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc]
        ring
    _ = (((‖x n - yHat p‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω m * (‖x n - y q‖ - ‖x n - yHat p‖) / c)) *
          ϱ q (ω m) := by
        rw [hratio, hexp]

/-- In the far-field limit `L → ∞`, the exact and approximate multi-target coupling matrices
satisfy `a_{pq}(ω) = ã_{pq}(ω) exp(i 2 ω Δy_q sin θ / c) + O(L⁻¹)`, where `Δy_q` is the range
shift of target `q`. -/
theorem multiTargetCouplingMatrix_farField_isBigO {N Q : ℕ}
    (y yHat : Fin Q → Space3) (xq yq Δxq Δyq : Fin Q → ℝ) (a θ ω c : ℝ)
    (hy : ∀ q : Fin Q, y q = !₂[xq q, yq q, 0])
    (hyHat : ∀ q : Fin Q, yHat q = !₂[xq q + Δxq q, yq q + Δyq q, 0])
    (hN : 2 ≤ N) (hc : c ≠ 0) (p q : Fin Q) :
    (fun L ↦ multiTargetCouplingMatrix y yHat (flightPathPos a L θ N) ω c p q -
      approxMultiTargetCouplingMatrix yHat (flightPathPos a L θ N) ω c p q *
        Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / c)))
      =O[atTop] (fun L ↦ L⁻¹) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ n : Fin N,
      (fun L ↦
          (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
              ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) -
          (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
              ‖flightPathPos a L θ N n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) *
            Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / c)))
        =O[atTop] (fun L ↦ L⁻¹) := by
    intro n
    have hB0 := isBigO_pair_coupling_term a θ ω c N n
      (xq q) (yq q) (xq q + Δxq q) (yq q + Δyq q) hc
    have hphase_c :
        (2 * (ω : ℂ) * (((yq q + Δyq q : ℝ) : ℂ) - (yq q : ℂ)) * ((Real.sin θ : ℝ) : ℂ) /
          (c : ℂ)) =
        2 * (ω : ℂ) * (Δyq q : ℂ) * ((Real.sin θ : ℝ) : ℂ) / (c : ℂ) := by
      push_cast
      ring
    have hB :
        (fun L ↦
            (((‖flightPathPos a L θ N n - yHat q‖ ^ 2 /
                ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) *
              Complex.exp (Complex.I * (2 * ω *
                (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat q‖) / c)) -
            Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / c)))
          =O[atTop] (fun L ↦ L⁻¹) := by
      simpa only [hy, hyHat, hphase_c] using hB0
    have hA_ratio := isBigO_norm_sq_ratio_sub_one a θ N n
      (xq q + Δxq q) (yq q + Δyq q) (xq p + Δxq p) (yq p + Δyq p)
    obtain ⟨CB, hCB⟩ := hB.bound
    obtain ⟨CA, hCA⟩ := hA_ratio.bound
    have hCB0 : 0 ≤ CB := by
      obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hCB
      have h1 := hL₀ (max L₀ 1) (le_max_left _ _)
      have hpos : 0 < ‖(max L₀ 1)⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_pos]
        exact inv_ne_zero (by positivity)
      exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h1) hpos
    refine IsBigO.of_bound (2 * CB) ?_
    filter_upwards [hCB, hCA,
      eventually_norm_flightPathPos_sub_ge_half a θ N n (xq q + Δxq q) (yq q + Δyq q),
      eventually_ge_atTop (max 1 CA)] with L hLB hLA ⟨_, hRhat_pos⟩ hLmax
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLmax
    have hLCA : CA ≤ L := le_trans (le_max_right _ _) hLmax
    have hLpos : 0 < L := by linarith
    have hinv_pos : 0 < ‖L⁻¹‖ := by
      rw [Real.norm_eq_abs, abs_pos]
      exact inv_ne_zero (ne_of_gt hLpos)
    have hRhat_ne : ‖flightPathPos a L θ N n - yHat q‖ ≠ 0 := by
      rw [hyHat q]
      exact ne_of_gt hRhat_pos
    set A : ℂ :=
      (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
          ‖flightPathPos a L θ N n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (2 * ω *
          (‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c))
    set B : ℂ :=
      (((‖flightPathPos a L θ N n - yHat q‖ ^ 2 /
          ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (2 * ω *
          (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat q‖) / c))
    set E : ℂ := Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / c))
    have hAB :
        (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
            ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) =
        A * B := by
      dsimp [A, B]
      have hrat :
          (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
              ‖flightPathPos a L θ N n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
          (((‖flightPathPos a L θ N n - yHat q‖ ^ 2 /
              ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) =
          (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
              ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) := by
        push_cast
        have hn : (‖flightPathPos a L θ N n - yHat q‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hRhat_ne
        field_simp
      have hexp :
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) *
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat q‖) / c)) =
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
              ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c))
          = ((((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
                ‖flightPathPos a L θ N n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
            (((‖flightPathPos a L θ N n - yHat q‖ ^ 2 /
                ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ)) *
            (Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat q‖) / c))) := by
            rw [hrat, hexp]
        _ = A * B := by dsimp [A, B]; ring
    have hA_norm : ‖A‖ ≤ 2 := by
      dsimp [A]
      have hexp1 : ‖Complex.exp (Complex.I * (2 * ω *
          (‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c))‖ = 1 := by
        have h0 := Complex.norm_exp_I_mul_ofReal (2 * ω *
          (‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)
        simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_ofNat] using h0
      rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      rw [hyHat p, hyHat q]
      rw [Real.norm_eq_abs] at hLA
      have hle :
          ‖flightPathPos a L θ N n - !₂[xq p + Δxq p, yq p + Δyq p, 0]‖ ^ 2 /
            ‖flightPathPos a L θ N n - !₂[xq q + Δxq q, yq q + Δyq q, 0]‖ ^ 2 - 1 ≤
          CA * ‖L⁻¹‖ := le_trans (le_abs_self _) hLA
      have hCA_le1 : CA * ‖L⁻¹‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos), ← div_eq_mul_inv]
        exact div_le_one_of_le₀ hLCA (le_of_lt hLpos)
      linarith
    have hBE : ‖B - E‖ ≤ CB * ‖L⁻¹‖ := hLB
    rw [hAB]
    calc ‖A * B - A * E‖ = ‖A * (B - E)‖ := by rw [mul_sub]
      _ = ‖A‖ * ‖B - E‖ := norm_mul _ _
      _ ≤ 2 * (CB * ‖L⁻¹‖) := mul_le_mul hA_norm hBE (norm_nonneg _) (by positivity)
      _ = 2 * CB * ‖L⁻¹‖ := by ring
  have hsum :
      (∑ n ∈ (Finset.univ : Finset (Fin N)), fun L ↦
          (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
              ‖flightPathPos a L θ N n - y q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos a L θ N n - y q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) -
          (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
              ‖flightPathPos a L θ N n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖) / c)) *
            Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / c)))
        =O[atTop] (fun L ↦ L⁻¹) :=
    IsBigO.sum fun n _ ↦ hterm n
  have hscaled := hsum.const_mul_left (1 / (N : ℂ))
  refine hscaled.congr' ?_ EventuallyEq.rfl
  filter_upwards with L
  rw [Finset.sum_apply, multiTargetCouplingMatrix_apply, approxMultiTargetCouplingMatrix_def,
    multiTargetCouplingMatrix_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]
  ring

/-- Conditional asymptotic multi-target RCS recovery: given
target locations `y` and predicted target locations `yHat` along a far-field sensor trajectory
`x(L)` satisfying `(hfar, hcoupling, hsol, hinv)`, `ϱ̃_q(L) = exp(i φ_q) ϱ_q(ω_m) + O(L⁻¹)` and
the estimated RCS `4π |ϱ̃_q(L)|^2` converges to `4π |ϱ_q(ω_m)|^2` at rate `O(L⁻¹)`. Note that
along the paper's fixed-aperture trajectory `flightPathPos a L θ N`, `ã(L)` collapses to rank at
most `1` (`det(ã(L)) → 0`) for every `Q ≥ 2`, so `hinv` fails
(`erratum_multitarget_fixed_aperture_rank_one` in `SourceErrata.lean`); all four hypotheses hold
jointly in the modified scaled-aperture two-sensor regime `a(L) = 2 L, N = 2, Δx = 0`
(`multiTargetEstimatedRcs_twoTargets_joint_witness` in `MultiTargetWitness.lean`). -/
theorem multiTargetEstimatedRcs_farField_isBigO {M N Q : ℕ} (ϱ : Fin Q → ℝ → ℂ)
    (y yHat : Fin Q → Space3) (x : ℝ → Fin N → Space3) (φ : Fin Q → ℝ) (c : ℝ)
    (ωGrid : Fin M → ℝ) (m : Fin M) (ϱTilde : ℝ → Fin Q → ℂ)
    (hfar : ∀ᶠ L in atTop, ∀ n : Fin N, ∀ q : Fin Q, x L n ≠ y q)
    (hcoupling : ∀ p q : Fin Q,
      (fun L ↦
          multiTargetCouplingMatrix y yHat (x L) (ωGrid m) c p q -
          approxMultiTargetCouplingMatrix yHat (x L) (ωGrid m) c p q *
            Complex.exp (Complex.I * (φ q : ℂ)))
        =O[atTop] (fun L ↦ L⁻¹))
    (hsol : ∀ᶠ L in atTop,
      approxMultiTargetCouplingMatrix yHat (x L) (ωGrid m) c *ᵥ ϱTilde L =
        fun p ↦ backpropagatedResponse
          (multiTargetMeasurementMatrix ϱ y (x L) ωGrid c)
          (x L) ωGrid c (yHat p) m)
    (hinv : ∃ C : ℝ, ∀ᶠ L in atTop,
      IsUnit (approxMultiTargetCouplingMatrix yHat (x L) (ωGrid m) c).det ∧
      ∀ p q : Fin Q,
        ‖(approxMultiTargetCouplingMatrix yHat (x L) (ωGrid m) c)⁻¹ p q‖ ≤ C)
    (q : Fin Q) :
    (fun L ↦ multiTargetEstimatedRcs (ϱTilde L) q - radarCrossSection (ϱ q) (ωGrid m))
      =O[atTop] (fun L ↦ L⁻¹) := by
  obtain ⟨Cinv, hinv⟩ := hinv
  have hCinv0 : 0 ≤ Cinv := by
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hinv
    exact le_trans (norm_nonneg _) ((hL₀ L₀ le_rfl).2 q q)
  set shiftPhase : Fin Q → ℂ := fun r ↦ Complex.exp (Complex.I * (φ r : ℂ))
  set ϱShifted : Fin Q → ℂ := fun r ↦ shiftPhase r * ϱ r (ωGrid m)
  have hdouble :
      (∑ p ∈ (Finset.univ : Finset (Fin Q)), ∑ r ∈ (Finset.univ : Finset (Fin Q)), fun L ↦
          (Cinv * ‖ϱ r (ωGrid m)‖) *
            ‖multiTargetCouplingMatrix y yHat (x L) (ωGrid m) c p r -
              approxMultiTargetCouplingMatrix yHat (x L) (ωGrid m) c p r *
                shiftPhase r‖)
        =O[atTop] (fun L ↦ L⁻¹) := by
    refine IsBigO.sum fun p _ ↦ IsBigO.sum fun r _ ↦ ?_
    exact (hcoupling p r).norm_left.const_mul_left (Cinv * ‖ϱ r (ωGrid m)‖)
  obtain ⟨Ctot, hCtot⟩ := hdouble.bound
  have hvec : (fun L ↦ ϱTilde L q - ϱShifted q) =O[atTop] (fun L ↦ L⁻¹) := by
    refine IsBigO.of_bound Ctot ?_
    filter_upwards [hsol, hinv, hfar, hCtot] with L hL_sol ⟨hL_det, hL_inv⟩ hL_ne hL_bound
    set A : Matrix (Fin Q) (Fin Q) ℂ :=
      multiTargetCouplingMatrix y yHat (x L) (ωGrid m) c
    set Atilde : Matrix (Fin Q) (Fin Q) ℂ :=
      approxMultiTargetCouplingMatrix yHat (x L) (ωGrid m) c
    have hmul_eq : Atilde *ᵥ (ϱTilde L - ϱShifted) =
        fun p ↦ ∑ r : Fin Q, (A p r - Atilde p r * shiftPhase r) * ϱ r (ωGrid m) := by
      ext p
      rw [Matrix.mulVec_sub, Pi.sub_apply, congrFun hL_sol p,
        backpropagatedResponse_multiTarget_eq ϱ y yHat (x L) ωGrid c hL_ne p m]
      simp only [Matrix.mulVec, dotProduct, ϱShifted]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have hdiff_vec : ϱTilde L - ϱShifted = Atilde⁻¹ *ᵥ (Atilde *ᵥ (ϱTilde L - ϱShifted)) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL_det, Matrix.one_mulVec]
    have hq_eq : ϱTilde L q - ϱShifted q =
        ∑ p : Fin Q, Atilde⁻¹ q p *
          (∑ r : Fin Q, (A p r - Atilde p r * shiftPhase r) * ϱ r (ωGrid m)) := by
      have h0 := congrFun hdiff_vec q
      rw [Pi.sub_apply, hmul_eq] at h0
      exact h0
    have hnorm_le : ‖ϱTilde L q - ϱShifted q‖ ≤
        ∑ p : Fin Q, ∑ r : Fin Q,
          (Cinv * ‖ϱ r (ωGrid m)‖) * ‖A p r - Atilde p r * shiftPhase r‖ := by
      rw [hq_eq]
      calc ‖∑ p : Fin Q, Atilde⁻¹ q p *
              (∑ r : Fin Q, (A p r - Atilde p r * shiftPhase r) * ϱ r (ωGrid m))‖
          ≤ ∑ p : Fin Q, ‖Atilde⁻¹ q p *
              (∑ r : Fin Q, (A p r - Atilde p r * shiftPhase r) * ϱ r (ωGrid m))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ p : Fin Q, ∑ r : Fin Q,
              (Cinv * ‖ϱ r (ωGrid m)‖) * ‖A p r - Atilde p r * shiftPhase r‖ := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [norm_mul]
            calc ‖Atilde⁻¹ q p‖ *
                    ‖∑ r : Fin Q, (A p r - Atilde p r * shiftPhase r) * ϱ r (ωGrid m)‖
                ≤ Cinv *
                    (∑ r : Fin Q, ‖(A p r - Atilde p r * shiftPhase r) * ϱ r (ωGrid m)‖) :=
                  mul_le_mul (hL_inv q p) (norm_sum_le _ _) (norm_nonneg _) hCinv0
              _ = ∑ r : Fin Q,
                    Cinv * (‖A p r - Atilde p r * shiftPhase r‖ * ‖ϱ r (ωGrid m)‖) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  rw [norm_mul]
              _ = ∑ r : Fin Q,
                    (Cinv * ‖ϱ r (ωGrid m)‖) * ‖A p r - Atilde p r * shiftPhase r‖ := by
                  refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hrhs_eq :
        (∑ p : Fin Q, ∑ r : Fin Q,
          (Cinv * ‖ϱ r (ωGrid m)‖) * ‖A p r - Atilde p r * shiftPhase r‖) =
        ‖(∑ p ∈ (Finset.univ : Finset (Fin Q)), ∑ r ∈ (Finset.univ : Finset (Fin Q)), fun L' ↦
          (Cinv * ‖ϱ r (ωGrid m)‖) *
            ‖multiTargetCouplingMatrix y yHat (x L') (ωGrid m) c p r -
              approxMultiTargetCouplingMatrix yHat (x L') (ωGrid m) c p r *
                shiftPhase r‖) L‖ := by
      simp only [Finset.sum_apply, Real.norm_eq_abs]
      symm
      exact abs_of_nonneg (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun r _ ↦
        mul_nonneg (mul_nonneg hCinv0 (norm_nonneg _)) (norm_nonneg _))
    exact le_trans hnorm_le (hrhs_eq ▸ hL_bound)
  have hnsq := isBigO_normSq_sub_of_isBigO_sub hvec
  have hnsq_shift : Complex.normSq (ϱShifted q) = Complex.normSq (ϱ q (ωGrid m)) := by
    dsimp [ϱShifted, shiftPhase]
    rw [mul_comm]
    exact normSq_mul_exp_I_mul _ _
  rw [hnsq_shift] at hnsq
  have hrcs := hnsq.const_mul_left (4 * Real.pi)
  refine hrcs.congr' ?_ EventuallyEq.rfl
  filter_upwards with L
  rw [multiTargetEstimatedRcs_def, radarCrossSection_def]
  ring

private lemma norm_twoTargets_00 (L : ℝ) (hL : 0 ≤ L) :
    ‖flightPathPos (2 * L) L 0 2 0 - !₂[0, 0, 0]‖ = Real.sqrt 2 * L := by
  have hsq : ‖flightPathPos (2 * L) L 0 2 0 - !₂[0, 0, 0]‖ ^ 2 = (Real.sqrt 2 * L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, flightPathPos_zero, flightPathPos_one, flightPathPos_two,
      Real.sin_zero, Real.cos_zero, Real.norm_eq_abs, sq_abs, sub_zero, Fin.val_zero,
      Nat.cast_zero, Nat.cast_ofNat]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc (-(2 * L) / 2 + 2 * L * 0 / (2 - 1)) ^ 2 + (L * 0) ^ 2 + (L * 1) ^ 2
        = 2 * L ^ 2 := by ring
      _ = (Real.sqrt 2) ^ 2 * L ^ 2 := by rw [h2]
      _ = (Real.sqrt 2 * L) ^ 2 := by ring
  have hnonneg : 0 ≤ Real.sqrt 2 * L := by positivity
  nlinarith [norm_nonneg (flightPathPos (2 * L) L 0 2 0 - !₂[0, 0, 0])]

private lemma norm_twoTargets_10 (L : ℝ) (hL : 0 ≤ L) :
    ‖flightPathPos (2 * L) L 0 2 1 - !₂[0, 0, 0]‖ = Real.sqrt 2 * L := by
  have hsq : ‖flightPathPos (2 * L) L 0 2 1 - !₂[0, 0, 0]‖ ^ 2 = (Real.sqrt 2 * L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, flightPathPos_zero, flightPathPos_one, flightPathPos_two,
      Real.sin_zero, Real.cos_zero, Real.norm_eq_abs, sq_abs, sub_zero, Fin.val_one,
      Nat.cast_one, Nat.cast_ofNat]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc (-(2 * L) / 2 + 2 * L * 1 / (2 - 1)) ^ 2 + (L * 0) ^ 2 + (L * 1) ^ 2
        = 2 * L ^ 2 := by ring
      _ = (Real.sqrt 2) ^ 2 * L ^ 2 := by rw [h2]
      _ = (Real.sqrt 2 * L) ^ 2 := by ring
  have hnonneg : 0 ≤ Real.sqrt 2 * L := by positivity
  nlinarith [norm_nonneg (flightPathPos (2 * L) L 0 2 1 - !₂[0, 0, 0])]

private lemma norm_twoTargets_01 (L : ℝ) :
    ‖flightPathPos (2 * L) L 0 2 0 - !₂[1, 0, 0]‖ = Real.sqrt (2 * L ^ 2 + 2 * L + 1) := by
  have hnonneg : 0 ≤ 2 * L ^ 2 + 2 * L + 1 := by nlinarith [sq_nonneg (L + 1)]
  have hsq :
      ‖flightPathPos (2 * L) L 0 2 0 - !₂[1, 0, 0]‖ ^ 2 =
        (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt hnonneg]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, flightPathPos_zero, flightPathPos_one, flightPathPos_two,
      Real.sin_zero, Real.cos_zero, Real.norm_eq_abs, sq_abs, sub_zero, Fin.val_zero,
      Nat.cast_zero, Nat.cast_ofNat]
    ring
  nlinarith [norm_nonneg (flightPathPos (2 * L) L 0 2 0 - !₂[1, 0, 0]),
    Real.sqrt_nonneg (2 * L ^ 2 + 2 * L + 1)]

private lemma norm_twoTargets_11 (L : ℝ) :
    ‖flightPathPos (2 * L) L 0 2 1 - !₂[1, 0, 0]‖ = Real.sqrt (2 * L ^ 2 - 2 * L + 1) := by
  have hnonneg : 0 ≤ 2 * L ^ 2 - 2 * L + 1 := by nlinarith [sq_nonneg (L - 1)]
  have hsq :
      ‖flightPathPos (2 * L) L 0 2 1 - !₂[1, 0, 0]‖ ^ 2 =
        (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt hnonneg]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, flightPathPos_zero, flightPathPos_one, flightPathPos_two,
      Real.sin_zero, Real.cos_zero, Real.norm_eq_abs, sq_abs, sub_zero, Fin.val_one,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  nlinarith [norm_nonneg (flightPathPos (2 * L) L 0 2 1 - !₂[1, 0, 0]),
    Real.sqrt_nonneg (2 * L ^ 2 - 2 * L + 1)]

private lemma tendsto_sqrt_plus_sub :
    Tendsto (fun L : ℝ ↦ Real.sqrt (2 * L ^ 2 + 2 * L + 1) - Real.sqrt 2 * L)
      atTop (nhds (1 / Real.sqrt 2)) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have h0 : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hrat :
      Tendsto (fun L : ℝ ↦ Real.sqrt (2 + 2 * L⁻¹ + L⁻¹ ^ 2)) atTop (nhds (Real.sqrt 2)) := by
    have hinner : Tendsto (fun L : ℝ ↦ 2 + 2 * L⁻¹ + L⁻¹ ^ 2) atTop (nhds 2) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul h0)).add (h0.pow 2)
    have hcomp := (Real.continuous_sqrt.tendsto 2).comp hinner
    simpa [Function.comp_def] using hcomp
  have hquot :
      Tendsto (fun L : ℝ ↦ (2 + L⁻¹) / (Real.sqrt (2 + 2 * L⁻¹ + L⁻¹ ^ 2) + Real.sqrt 2))
        atTop (nhds ((2 + 0) / (Real.sqrt 2 + Real.sqrt 2))) :=
    (tendsto_const_nhds.add h0).div (hrat.add tendsto_const_nhds) (by positivity)
  have hlim : (2 + 0) / (Real.sqrt 2 + Real.sqrt 2) = 1 / Real.sqrt 2 := by
    field_simp [ne_of_gt hsq2_pos]; ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hnonneg : 0 ≤ 2 * L ^ 2 + 2 * L + 1 := by positivity
  have hsqrt_div :
      Real.sqrt (2 * L ^ 2 + 2 * L + 1) / L = Real.sqrt (2 + 2 * L⁻¹ + L⁻¹ ^ 2) := by
    have h1 : 2 + 2 * L⁻¹ + L⁻¹ ^ 2 = (2 * L ^ 2 + 2 * L + 1) / L ^ 2 := by field_simp [hLne]
    rw [h1, Real.sqrt_div hnonneg, Real.sqrt_sq (le_of_lt hLpos)]
  have hsum_pos : 0 < Real.sqrt (2 * L ^ 2 + 2 * L + 1) + Real.sqrt 2 * L := by positivity
  have hdiff :
      Real.sqrt (2 * L ^ 2 + 2 * L + 1) - Real.sqrt 2 * L =
        (2 * L + 1) / (Real.sqrt (2 * L ^ 2 + 2 * L + 1) + Real.sqrt 2 * L) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    have h1 : (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 = 2 * L ^ 2 + 2 * L + 1 :=
      Real.sq_sqrt hnonneg
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc (Real.sqrt (2 * L ^ 2 + 2 * L + 1) - Real.sqrt 2 * L) *
            (Real.sqrt (2 * L ^ 2 + 2 * L + 1) + Real.sqrt 2 * L)
        = (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 - (Real.sqrt 2) ^ 2 * L ^ 2 := by ring
      _ = 2 * L + 1 := by rw [h1, h2]; ring
  rw [hdiff, ← hsqrt_div]
  have hden_ne : Real.sqrt (2 * L ^ 2 + 2 * L + 1) / L + Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hLne, hden_ne]

private lemma tendsto_sqrt_minus_sub :
    Tendsto (fun L : ℝ ↦ Real.sqrt (2 * L ^ 2 - 2 * L + 1) - Real.sqrt 2 * L)
      atTop (nhds (-1 / Real.sqrt 2)) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have h0 : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hrat :
      Tendsto (fun L : ℝ ↦ Real.sqrt (2 - 2 * L⁻¹ + L⁻¹ ^ 2)) atTop (nhds (Real.sqrt 2)) := by
    have hinner : Tendsto (fun L : ℝ ↦ 2 - 2 * L⁻¹ + L⁻¹ ^ 2) atTop (nhds 2) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)).add (h0.pow 2)
    have hcomp := (Real.continuous_sqrt.tendsto 2).comp hinner
    simpa [Function.comp_def] using hcomp
  have hquot :
      Tendsto (fun L : ℝ ↦ (-2 + L⁻¹) / (Real.sqrt (2 - 2 * L⁻¹ + L⁻¹ ^ 2) + Real.sqrt 2))
        atTop (nhds ((-2 + 0) / (Real.sqrt 2 + Real.sqrt 2))) :=
    (tendsto_const_nhds.add h0).div (hrat.add tendsto_const_nhds) (by positivity)
  have hlim : (-2 + 0) / (Real.sqrt 2 + Real.sqrt 2) = -1 / Real.sqrt 2 := by
    field_simp [ne_of_gt hsq2_pos]; ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hnonneg : 0 ≤ 2 * L ^ 2 - 2 * L + 1 := by nlinarith [sq_nonneg (L - 1)]
  have hsqrt_div :
      Real.sqrt (2 * L ^ 2 - 2 * L + 1) / L = Real.sqrt (2 - 2 * L⁻¹ + L⁻¹ ^ 2) := by
    have h1 : 2 - 2 * L⁻¹ + L⁻¹ ^ 2 = (2 * L ^ 2 - 2 * L + 1) / L ^ 2 := by field_simp [hLne]
    rw [h1, Real.sqrt_div hnonneg, Real.sqrt_sq (le_of_lt hLpos)]
  have hsum_pos : 0 < Real.sqrt (2 * L ^ 2 - 2 * L + 1) + Real.sqrt 2 * L := by positivity
  have hdiff :
      Real.sqrt (2 * L ^ 2 - 2 * L + 1) - Real.sqrt 2 * L =
        (-2 * L + 1) / (Real.sqrt (2 * L ^ 2 - 2 * L + 1) + Real.sqrt 2 * L) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    have h1 : (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 = 2 * L ^ 2 - 2 * L + 1 :=
      Real.sq_sqrt hnonneg
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc (Real.sqrt (2 * L ^ 2 - 2 * L + 1) - Real.sqrt 2 * L) *
            (Real.sqrt (2 * L ^ 2 - 2 * L + 1) + Real.sqrt 2 * L)
        = (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 - (Real.sqrt 2) ^ 2 * L ^ 2 := by ring
      _ = -2 * L + 1 := by rw [h1, h2]; ring
  rw [hdiff, ← hsqrt_div]
  have hden_ne : Real.sqrt (2 * L ^ 2 - 2 * L + 1) / L + Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hLne, hden_ne]

/-- Uniform invertibility witness (`hinv` component of `multiTargetEstimatedRcs_farField_isBigO`)
for `Q = 2` distinct unshifted targets: for `y 0 = (0, 0, 0)` and `y 1 = (1, 0, 0)`, `N = 2`,
scaled aperture `a = 2 L`, `θ = 0`, `ω = π / 2`, and `c = 1`, the approximate coupling matrix
`ã(L)` converges to the non-singular symmetric matrix with off-diagonal entries `cos(π / √2)` and
determinant `sin(π / √2)^2 > 0`, so `ã(L)` is invertible with uniformly bounded inverse entries as
`L → ∞`. For fixed aperture `a`, `ã(L)` collapses to rank at most `1` (`det(ã(L)) → 0`)
when `Q ≥ 2` (`erratum_multitarget_fixed_aperture_rank_one` in `SourceErrata.lean`); see
`multiTargetEstimatedRcs_twoTargets_joint_witness` in `MultiTargetWitness.lean` for a joint
witness of all four hypotheses (`hfar`, `hcoupling`, `hsol`, `hinv`) with nonzero range shifts
`Δy = (1, 2)` and `θ = π / 6`. -/
theorem approxMultiTargetCouplingMatrix_twoTargets_bounded_inv :
    let y : Fin 2 → Space3 := ![ !₂[0, 0, 0], !₂[1, 0, 0] ]
    ∃ C : ℝ, ∀ᶠ L in atTop,
      IsUnit
        (approxMultiTargetCouplingMatrix y (flightPathPos (2 * L) L 0 2) (Real.pi / 2) 1).det ∧
      ∀ p q : Fin 2,
        ‖(approxMultiTargetCouplingMatrix y (flightPathPos (2 * L) L 0 2) (Real.pi / 2) 1)⁻¹
          p q‖ ≤ C := by
  intro y
  set M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun L ↦
    approxMultiTargetCouplingMatrix y (flightPathPos (2 * L) L 0 2) (Real.pi / 2) 1
  have h00 : ∀ᶠ L in atTop, M L 0 0 = 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hLpos : 0 < L := by linarith
    dsimp [M]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_zero, norm_twoTargets_00 L (le_of_lt hLpos),
      norm_twoTargets_10 L (le_of_lt hLpos), sub_self, mul_zero, zero_div, Complex.exp_zero,
      mul_one, Nat.cast_ofNat]
    have hne : ((Real.sqrt 2 * L) ^ 2 : ℂ) ≠ 0 := by
      have : (Real.sqrt 2 * L) ^ 2 ≠ 0 := by positivity
      exact_mod_cast this
    field_simp [hne]; norm_num
  have h11 : ∀ᶠ L in atTop, M L 1 1 = 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    dsimp [M]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_twoTargets_01 L,
      norm_twoTargets_11 L, sub_self, mul_zero, zero_div, Complex.exp_zero, mul_one,
      Nat.cast_ofNat]
    have hne1 : (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 ≠ 0 := by positivity
    have hne2 : (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 ≠ 0 :=
      ne_of_gt (sq_pos_of_pos (Real.sqrt_pos.mpr (by nlinarith)))
    rw [div_self hne1, div_self hne2]
    norm_num
  have hr_plus_inv :
      Tendsto (fun L : ℝ ↦ (2 * L ^ 2) / (2 * L ^ 2 + 2 * L + 1)) atTop (nhds 1) := by
    have h0 : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hden : Tendsto (fun L : ℝ ↦ 2 + 2 * L⁻¹ + L⁻¹ ^ 2) atTop (nhds 2) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul h0)).add (h0.pow 2)
    have hq : Tendsto (fun L : ℝ ↦ 2 / (2 + 2 * L⁻¹ + L⁻¹ ^ 2)) atTop (nhds (2 / 2)) :=
      tendsto_const_nhds.div hden (by norm_num)
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hLne : L ≠ 0 := by linarith
    have hdne : 2 * L ^ 2 + 2 * L + 1 ≠ 0 := by positivity
    field_simp [hLne, hdne]
  have hr_minus_inv :
      Tendsto (fun L : ℝ ↦ (2 * L ^ 2) / (2 * L ^ 2 - 2 * L + 1)) atTop (nhds 1) := by
    have h0 : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hden : Tendsto (fun L : ℝ ↦ 2 - 2 * L⁻¹ + L⁻¹ ^ 2) atTop (nhds 2) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)).add (h0.pow 2)
    have hq : Tendsto (fun L : ℝ ↦ 2 / (2 - 2 * L⁻¹ + L⁻¹ ^ 2)) atTop (nhds (2 / 2)) :=
      tendsto_const_nhds.div hden (by norm_num)
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    have hLne : L ≠ 0 := by linarith
    have hdne : 2 * L ^ 2 - 2 * L + 1 ≠ 0 := by nlinarith
    field_simp [hLne, hdne]
  have hr_plus_dir :
      Tendsto (fun L : ℝ ↦ (2 * L ^ 2 + 2 * L + 1) / (2 * L ^ 2)) atTop (nhds 1) := by
    simpa using hr_plus_inv.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hr_minus_dir :
      Tendsto (fun L : ℝ ↦ (2 * L ^ 2 - 2 * L + 1) / (2 * L ^ 2)) atTop (nhds 1) := by
    simpa using hr_minus_inv.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  set μ : ℂ :=
    ((1 / 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((Real.pi * (1 / Real.sqrt 2) : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((Real.pi * (-1 / Real.sqrt 2) : ℝ) : ℂ)))
  have h01 : Tendsto (fun L ↦ M L 0 1) atTop (nhds μ) := by
    have ht1 :
        Tendsto (fun L : ℝ ↦
            (((2 * L ^ 2) / (2 * L ^ 2 + 2 * L + 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((Real.pi * (Real.sqrt (2 * L ^ 2 + 2 * L + 1) - Real.sqrt 2 * L) : ℝ) : ℂ)))
          atTop
          (nhds (((1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (1 / Real.sqrt 2) : ℝ) : ℂ)))) := by
      refine (Complex.continuous_ofReal.tendsto 1 |>.comp hr_plus_inv).mul ?_
      refine Complex.continuous_exp.tendsto _ |>.comp ?_
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp ?_)
      exact tendsto_const_nhds.mul tendsto_sqrt_plus_sub
    have ht2 :
        Tendsto (fun L : ℝ ↦
            (((2 * L ^ 2) / (2 * L ^ 2 - 2 * L + 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((Real.pi * (Real.sqrt (2 * L ^ 2 - 2 * L + 1) - Real.sqrt 2 * L) : ℝ) : ℂ)))
          atTop
          (nhds (((1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (-1 / Real.sqrt 2) : ℝ) : ℂ)))) := by
      refine (Complex.continuous_ofReal.tendsto 1 |>.comp hr_minus_inv).mul ?_
      refine Complex.continuous_exp.tendsto _ |>.comp ?_
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp ?_)
      exact tendsto_const_nhds.mul tendsto_sqrt_minus_sub
    have hsum := (ht1.add ht2).const_mul ((1 / 2 : ℝ) : ℂ)
    have hlim_eq :
        ((1 / 2 : ℝ) : ℂ) *
          (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi * (1 / Real.sqrt 2) : ℝ) : ℂ)) +
            ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi * (-1 / Real.sqrt 2) : ℝ) : ℂ))) =
        μ := by simp [μ]
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    have hLpos : 0 < L := by linarith
    dsimp [M]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_twoTargets_00 L (le_of_lt hLpos), norm_twoTargets_10 L (le_of_lt hLpos),
      norm_twoTargets_01 L, norm_twoTargets_11 L, Nat.cast_ofNat]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hp : (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 = 2 * L ^ 2 + 2 * L + 1 :=
      Real.sq_sqrt (by positivity)
    have hm : (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 = 2 * L ^ 2 - 2 * L + 1 :=
      Real.sq_sqrt (by nlinarith)
    have hrat1 : (Real.sqrt 2 * L) ^ 2 / (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 =
        (2 * L ^ 2) / (2 * L ^ 2 + 2 * L + 1) := by
      rw [hp]; have : (Real.sqrt 2 * L) ^ 2 = 2 * L ^ 2 := by linear_combination L ^ 2 * h2
      rw [this]
    have hrat2 : (Real.sqrt 2 * L) ^ 2 / (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 =
        (2 * L ^ 2) / (2 * L ^ 2 - 2 * L + 1) := by
      rw [hm]; have : (Real.sqrt 2 * L) ^ 2 = 2 * L ^ 2 := by linear_combination L ^ 2 * h2
      rw [this]
    rw [hrat1, hrat2]
    push_cast; field_simp
  have h10 : Tendsto (fun L ↦ M L 1 0) atTop (nhds μ) := by
    have ht1 :
        Tendsto (fun L : ℝ ↦
            (((2 * L ^ 2 + 2 * L + 1) / (2 * L ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((Real.pi * (-(Real.sqrt (2 * L ^ 2 + 2 * L + 1) - Real.sqrt 2 * L)) : ℝ) : ℂ)))
          atTop
          (nhds (((1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (-1 / Real.sqrt 2) : ℝ) : ℂ)))) := by
      refine (Complex.continuous_ofReal.tendsto 1 |>.comp hr_plus_dir).mul ?_
      refine Complex.continuous_exp.tendsto _ |>.comp ?_
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp ?_)
      have hneg := tendsto_sqrt_plus_sub.neg
      have hneg_eq : -(1 / Real.sqrt 2) = -1 / Real.sqrt 2 := by ring
      rw [hneg_eq] at hneg
      exact tendsto_const_nhds.mul hneg
    have ht2 :
        Tendsto (fun L : ℝ ↦
            (((2 * L ^ 2 - 2 * L + 1) / (2 * L ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((Real.pi * (-(Real.sqrt (2 * L ^ 2 - 2 * L + 1) - Real.sqrt 2 * L)) : ℝ) : ℂ)))
          atTop
          (nhds (((1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (1 / Real.sqrt 2) : ℝ) : ℂ)))) := by
      refine (Complex.continuous_ofReal.tendsto 1 |>.comp hr_minus_dir).mul ?_
      refine Complex.continuous_exp.tendsto _ |>.comp ?_
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp ?_)
      have hneg := tendsto_sqrt_minus_sub.neg
      have hneg_eq : -(-1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by ring
      rw [hneg_eq] at hneg
      exact tendsto_const_nhds.mul hneg
    have hsum := (ht1.add ht2).const_mul ((1 / 2 : ℝ) : ℂ)
    have hlim_eq :
        ((1 / 2 : ℝ) : ℂ) *
          (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi * (-1 / Real.sqrt 2) : ℝ) : ℂ)) +
            ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi * (1 / Real.sqrt 2) : ℝ) : ℂ))) =
        μ := by simp only [μ, Complex.ofReal_one, one_mul, add_comm]
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    have hLpos : 0 < L := by linarith
    dsimp [M]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_twoTargets_00 L (le_of_lt hLpos), norm_twoTargets_10 L (le_of_lt hLpos),
      norm_twoTargets_01 L, norm_twoTargets_11 L, Nat.cast_ofNat]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hp : (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 = 2 * L ^ 2 + 2 * L + 1 :=
      Real.sq_sqrt (by positivity)
    have hm : (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 = 2 * L ^ 2 - 2 * L + 1 :=
      Real.sq_sqrt (by nlinarith)
    have hrat1 : (Real.sqrt (2 * L ^ 2 + 2 * L + 1)) ^ 2 / (Real.sqrt 2 * L) ^ 2 =
        (2 * L ^ 2 + 2 * L + 1) / (2 * L ^ 2) := by
      rw [hp]; have : (Real.sqrt 2 * L) ^ 2 = 2 * L ^ 2 := by linear_combination L ^ 2 * h2
      rw [this]
    have hrat2 : (Real.sqrt (2 * L ^ 2 - 2 * L + 1)) ^ 2 / (Real.sqrt 2 * L) ^ 2 =
        (2 * L ^ 2 - 2 * L + 1) / (2 * L ^ 2) := by
      rw [hm]; have : (Real.sqrt 2 * L) ^ 2 = 2 * L ^ 2 := by linear_combination L ^ 2 * h2
      rw [this]
    rw [hrat1, hrat2]
    push_cast; field_simp
    congr 1; congr 1 <;> (congr 1; congr 1; ring)
  have hμ_cos : μ = ((Real.cos (Real.pi / Real.sqrt 2) : ℝ) : ℂ) := by
    dsimp [μ]
    have h1 : (Real.pi * (1 / Real.sqrt 2) : ℝ) = Real.pi / Real.sqrt 2 := by ring
    have h2 : (Real.pi * (-1 / Real.sqrt 2) : ℝ) = -(Real.pi / Real.sqrt 2) := by ring
    rw [h1, h2, mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    push_cast; ring
  have hdet_tendsto :
      Tendsto (fun L ↦ (M L).det) atTop
        (nhds (((Real.sin (Real.pi / Real.sqrt 2)) ^ 2 : ℝ) : ℂ)) := by
    have h00_t : Tendsto (fun L ↦ M L 0 0) atTop (nhds 1) :=
      tendsto_const_nhds.congr' (h00.mono fun _ h ↦ h.symm)
    have h11_t : Tendsto (fun L ↦ M L 1 1) atTop (nhds 1) :=
      tendsto_const_nhds.congr' (h11.mono fun _ h ↦ h.symm)
    have hd := (h00_t.mul h11_t).sub (h01.mul h10)
    have hlim_sin :
        (1 : ℂ) * 1 - μ * μ = (((Real.sin (Real.pi / Real.sqrt 2)) ^ 2 : ℝ) : ℂ) := by
      rw [hμ_cos]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / Real.sqrt 2)
      have hreal : 1 * 1 - Real.cos (Real.pi / Real.sqrt 2) * Real.cos (Real.pi / Real.sqrt 2) =
          Real.sin (Real.pi / Real.sqrt 2) ^ 2 := by linear_combination -hsc
      exact_mod_cast hreal
    rw [hlim_sin] at hd
    refine hd.congr fun L ↦ ?_
    rw [Matrix.det_fin_two]
  set δ : ℝ := (Real.sin (Real.pi / Real.sqrt 2)) ^ 2
  have hδ_pos : 0 < δ := by
    have hsq2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hpos_arg : 0 < Real.pi / Real.sqrt 2 := by positivity
    have hlt_pi : Real.pi / Real.sqrt 2 < Real.pi :=
      div_lt_self Real.pi_pos hsq2_gt1
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi)
  refine ⟨4 / δ, ?_⟩
  have hdet_ball := Metric.tendsto_nhds.mp hdet_tendsto (δ / 2) (by positivity)
  have h01_ball := Metric.tendsto_nhds.mp h01 1 (by positivity)
  have h10_ball := Metric.tendsto_nhds.mp h10 1 (by positivity)
  filter_upwards [h00, h11, hdet_ball, h01_ball, h10_ball] with L hL00 hL11 hLdet hL01 hL10
  rw [dist_eq_norm] at hLdet hL01 hL10
  have hdet_lower : δ / 2 ≤ ‖(M L).det‖ := by
    have h1 : ‖((δ : ℝ) : ℂ)‖ - ‖(M L).det‖ ≤ ‖(M L).det - ((δ : ℝ) : ℂ)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos] at h1
    linarith
  have hdet_ne : (M L).det ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨isUnit_iff_ne_zero.mpr hdet_ne, ?_⟩
  have hμ_le : ‖μ‖ ≤ 1 := by
    rw [hμ_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have h01_le : ‖M L 0 1‖ ≤ 2 := by
    calc ‖M L 0 1‖ = ‖(M L 0 1 - μ) + μ‖ := by ring_nf
      _ ≤ ‖M L 0 1 - μ‖ + ‖μ‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have h10_le : ‖M L 1 0‖ ≤ 2 := by
    calc ‖M L 1 0‖ = ‖(M L 1 0 - μ) + μ‖ := by ring_nf
      _ ≤ ‖M L 1 0 - μ‖ + ‖μ‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hdet_inv_le : ‖(M L).det⁻¹‖ ≤ 2 / δ := by
    rw [norm_inv, le_div_iff₀ hδ_pos]
    have hmul := mul_le_mul_of_nonneg_left hdet_lower (by positivity : (0 : ℝ) ≤ 2)
    have hne : ‖(M L).det‖ ≠ 0 := norm_ne_zero_iff.mpr hdet_ne
    calc ‖(M L).det‖⁻¹ * δ = (2 * (δ / 2)) * ‖(M L).det‖⁻¹ := by ring
      _ ≤ (2 * ‖(M L).det‖) * ‖(M L).det‖⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (norm_nonneg _))
      _ = 2 := by field_simp [hne]
  intro p q
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul]
  have hadj_le : ‖(M L).adjugate p q‖ ≤ 2 := by
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.adjugate_fin_two, hL00, hL11, h01_le, h10_le]
  calc ‖(M L).det⁻¹‖ * ‖(M L).adjugate p q‖
      ≤ (2 / δ) * 2 := mul_le_mul hdet_inv_le hadj_le (norm_nonneg _) (by positivity)
    _ = 4 / δ := by ring

end Papers.arxiv_2303_03439

end
