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
public import Papers.arxiv_2303_03439.SingleAndMultiTargetRcs
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scaled-Aperture Multi-Target Coupling and Joint Non-Vacuity Witness

Complements `SingleAndMultiTargetRcs.lean` by analyzing a modified two-sensor linearly growing
aperture regime `a(L) = 2 L` (`flightPathPos (2 * L) L θ 2`), where all four hypotheses (`hfar`,
`hcoupling`, `hsol`, `hinv`) of `multiTargetEstimatedRcs_farField_isBigO` hold jointly on `Q = 2`
distinct shifted targets with nonzero range shifts `Δy = (1, 2)` and look angle `θ = π / 6`.
Along the paper's fixed-aperture trajectory `flightPathPos a L θ N` (`a` independent of `L`),
`erratum_multitarget_fixed_aperture_rank_one` in `SourceErrata.lean` proves that `det(ã(L)) → 0`
and `hinv` fails for every `Q ≥ 2`; scaling `a(L) = 2 L` restores uniform invertibility while
changing the asymptotic phase shift to `2 ω Δy_q sin θ / (√2 c)`.

## Main declarations

- `Papers.arxiv_2303_03439.multiTargetCouplingMatrix_farField_scaled2_isBigO`: far-field
  `O(L⁻¹)` coupling matrix phase relation `a_{pq}(L) = ã_{pq}(L) exp(i 2 ω Δy_q sin θ / (√2 c))`
  for `N = 2`, scaled aperture `a(L) = 2 L`, and purely range-shifted targets (`Δx = 0`).
- `Papers.arxiv_2303_03439.multiTargetEstimatedRcs_twoTargets_joint_witness`: joint non-vacuity
  witness simultaneously establishing `hfar`, `hcoupling`, `hsol`, `hinv`, and `O(L⁻¹)` multi-target
  RCS recovery for `Q = 2` distinct nonzero shifted targets in this scaled-aperture regime.

## Source correspondence

- `KimTsogka-2023-arXiv.tex` Section 5, Equations (30)–(35), realized in a growing-aperture
  `a(L) = 2 L` regime where
  uniform invertibility holds.
-/

public section

namespace Papers.arxiv_2303_03439

open Asymptotics Complex Filter Real
open scoped Matrix

private def scaled2Sign (n : Fin 2) : ℝ :=
  if n = 0 then -1 else 1

private lemma scaled2Sign_sq (n : Fin 2) : scaled2Sign n ^ 2 = 1 := by
  fin_cases n <;> simp [scaled2Sign]

private lemma flightPathPos_scaled2_zero (L θ : ℝ) (n : Fin 2) :
    flightPathPos (2 * L) L θ 2 n 0 = scaled2Sign n * L := by
  fin_cases n <;> simp [flightPathPos_zero, scaled2Sign] <;> ring

private lemma norm_sq_flightPathPos_scaled2_sub (L θ u₀ u₁ : ℝ) (n : Fin 2) :
    ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 =
      2 * L ^ 2 - 2 * (scaled2Sign n * u₀ + u₁ * Real.sin θ) * L + (u₀ ^ 2 + u₁ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, flightPathPos_scaled2_zero, flightPathPos_one,
    flightPathPos_two, Real.norm_eq_abs, sq_abs, sub_zero]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hs2 := scaled2Sign_sq n
  linear_combination L ^ 2 * hsc + L ^ 2 * hs2

private lemma eventually_norm_flightPathPos_scaled2_ge (θ u₀ u₁ : ℝ) (n : Fin 2) :
    ∀ᶠ L in atTop,
      L ≤ ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ∧
      0 < ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ := by
  set B := 2 * |scaled2Sign n * u₀ + u₁ * Real.sin θ| + 1
  filter_upwards [eventually_ge_atTop (max 1 B)] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLB : B ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hsq := norm_sq_flightPathPos_scaled2_sub L θ u₀ u₁ n
  have hc0 : 0 ≤ u₀ ^ 2 + u₁ ^ 2 := by positivity
  have hlin : 2 * (scaled2Sign n * u₀ + u₁ * Real.sin θ) * L ≤ L ^ 2 := by
    have habs : (scaled2Sign n * u₀ + u₁ * Real.sin θ) * L ≤
        |scaled2Sign n * u₀ + u₁ * Real.sin θ| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hLpos)
    have h2 : 2 * |scaled2Sign n * u₀ + u₁ * Real.sin θ| ≤ L := by dsimp [B] at hLB; linarith
    nlinarith
  have hRsq : L ^ 2 ≤ ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 := by nlinarith
  have hle : L ≤ ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ := by
    nlinarith [norm_nonneg (flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0])]
  exact ⟨hle, by linarith⟩

private lemma abs_sqrt2L_sub_norm_scaled2_le (L θ u₀ u₁ : ℝ) (n : Fin 2) (hL : 1 ≤ L) :
    |Real.sqrt 2 * L - ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖| ≤
      2 * |scaled2Sign n * u₀ + u₁ * Real.sin θ| + (u₀ ^ 2 + u₁ ^ 2) := by
  set R := ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖
  set A := scaled2Sign n * u₀ + u₁ * Real.sin θ
  set c₀ := u₀ ^ 2 + u₁ ^ 2
  have hLpos : 0 < L := by linarith
  have hR0 : 0 ≤ R := norm_nonneg _
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsum_ge : L ≤ Real.sqrt 2 * L + R := by nlinarith
  have hsum_pos : 0 < Real.sqrt 2 * L + R := by linarith
  have hdiff : Real.sqrt 2 * L - R = (2 * A * L - c₀) / (Real.sqrt 2 * L + R) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    have hsq := norm_sq_flightPathPos_scaled2_sub L θ u₀ u₁ n
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    dsimp [R, A, c₀] at hsq ⊢
    linear_combination -hsq + L ^ 2 * h2
  rw [hdiff, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
  have hc0 : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hcoeff0 : 0 ≤ 2 * |A| + c₀ := by positivity
  calc |2 * A * L - c₀|
      ≤ |2 * A * L| + |c₀| := abs_sub _ _
    _ = 2 * |A| * L + c₀ := by
        have : 2 * A * L = 2 * A * L := rfl
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos hLpos, abs_of_nonneg hc0]
    _ ≤ (2 * |A| + c₀) * L := by nlinarith
    _ ≤ (2 * |A| + c₀) * (Real.sqrt 2 * L + R) := mul_le_mul_of_nonneg_left hsum_ge hcoeff0

private lemma isBigO_norm_scaled2_sub_diff (θ u₀ u₁ v₀ v₁ : ℝ) (n : Fin 2) :
    (fun L ↦ (‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ -
        ‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖) -
      (scaled2Sign n * (v₀ - u₀) + (v₁ - u₁) * Real.sin θ) / Real.sqrt 2)
      =O[atTop] (fun L ↦ L⁻¹) := by
  set A₀ := scaled2Sign n * u₀ + u₁ * Real.sin θ
  set A₁ := scaled2Sign n * v₀ + v₁ * Real.sin θ
  set A := scaled2Sign n * (v₀ - u₀) + (v₁ - u₁) * Real.sin θ
  set c₀ := u₀ ^ 2 + u₁ ^ 2
  set c₁ := v₀ ^ 2 + v₁ ^ 2
  set M₀ := 2 * |A₀| + c₀
  set M₁ := 2 * |A₁| + c₁
  set C := (|A| * (M₀ + M₁) + Real.sqrt 2 * |c₀ - c₁|) / (2 * Real.sqrt 2)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_norm_flightPathPos_scaled2_ge θ u₀ u₁ n,
    eventually_norm_flightPathPos_scaled2_ge θ v₀ v₁ n,
    eventually_ge_atTop (1 : ℝ)] with L ⟨hR₀, _⟩ ⟨hR₁, _⟩ hL1
  have hLpos : 0 < L := by linarith
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  set R₀ := ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖
  set R₁ := ‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖
  have hsum_ge : 2 * L ≤ R₀ + R₁ := by linarith
  have hsum_pos : 0 < R₀ + R₁ := by linarith
  have hden_pos : 0 < Real.sqrt 2 * (R₀ + R₁) := by positivity
  have hsq_diff : R₀ ^ 2 - R₁ ^ 2 = 2 * A * L + (c₀ - c₁) := by
    dsimp [R₀, R₁, A, c₀, c₁]
    rw [norm_sq_flightPathPos_scaled2_sub L θ u₀ u₁ n,
      norm_sq_flightPathPos_scaled2_sub L θ v₀ v₁ n]
    ring
  have hident : (R₀ - R₁) - A / Real.sqrt 2 =
      (A * ((Real.sqrt 2 * L - R₀) + (Real.sqrt 2 * L - R₁)) + Real.sqrt 2 * (c₀ - c₁)) /
        (Real.sqrt 2 * (R₀ + R₁)) := by
    rw [eq_div_iff (ne_of_gt hden_pos)]
    calc ((R₀ - R₁) - A / Real.sqrt 2) * (Real.sqrt 2 * (R₀ + R₁))
        = Real.sqrt 2 * (R₀ ^ 2 - R₁ ^ 2) - A * (R₀ + R₁) := by field_simp; ring
      _ = Real.sqrt 2 * (2 * A * L + (c₀ - c₁)) - A * (R₀ + R₁) := by rw [hsq_diff]
      _ = A * ((Real.sqrt 2 * L - R₀) + (Real.sqrt 2 * L - R₁)) + Real.sqrt 2 * (c₀ - c₁) := by
          ring
  have hLR₀ : |Real.sqrt 2 * L - R₀| ≤ M₀ := abs_sqrt2L_sub_norm_scaled2_le L θ u₀ u₁ n hL1
  have hLR₁ : |Real.sqrt 2 * L - R₁| ≤ M₁ := abs_sqrt2L_sub_norm_scaled2_le L θ v₀ v₁ n hL1
  rw [Real.norm_eq_abs, hident, abs_div, abs_of_pos hden_pos, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hLpos), div_le_iff₀ hden_pos]
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  calc |A * ((Real.sqrt 2 * L - R₀) + (Real.sqrt 2 * L - R₁)) + Real.sqrt 2 * (c₀ - c₁)|
      ≤ |A * ((Real.sqrt 2 * L - R₀) + (Real.sqrt 2 * L - R₁))| + |Real.sqrt 2 * (c₀ - c₁)| :=
        abs_add_le _ _
    _ = |A| * |(Real.sqrt 2 * L - R₀) + (Real.sqrt 2 * L - R₁)| + Real.sqrt 2 * |c₀ - c₁| := by
        rw [abs_mul, abs_mul, abs_of_pos hsq2_pos]
    _ ≤ |A| * (|Real.sqrt 2 * L - R₀| + |Real.sqrt 2 * L - R₁|) + Real.sqrt 2 * |c₀ - c₁| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |A| * (M₀ + M₁) + Real.sqrt 2 * |c₀ - c₁| := by gcongr
    _ = C * L⁻¹ * (Real.sqrt 2 * (2 * L)) := by dsimp [C]; field_simp
    _ ≤ C * L⁻¹ * (Real.sqrt 2 * (R₀ + R₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hsq2_pos))
          (by positivity)

private lemma isBigO_norm_sq_ratio_scaled2_sub_one (θ u₀ u₁ v₀ v₁ : ℝ) (n : Fin 2) :
    (fun L ↦ ‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖ ^ 2 /
        ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 - 1) =O[atTop] (fun L ↦ L⁻¹) := by
  set A₀ := scaled2Sign n * u₀ + u₁ * Real.sin θ
  set A₁ := scaled2Sign n * v₀ + v₁ * Real.sin θ
  set c₀ := u₀ ^ 2 + u₁ ^ 2
  set c₁ := v₀ ^ 2 + v₁ ^ 2
  set K := 2 * |A₀ - A₁| + |c₁ - c₀|
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_norm_flightPathPos_scaled2_ge θ u₀ u₁ n,
    eventually_ge_atTop (1 : ℝ)] with L ⟨hR₀, hR₀pos⟩ hL1
  have hLpos : 0 < L := by linarith
  have hR₀sq_pos : 0 < ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 := sq_pos_of_pos hR₀pos
  have hR₀sq_ge : L ^ 2 ≤ ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 := by nlinarith
  have hnum_eq :
      ‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖ ^ 2 -
        ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 =
      2 * (A₀ - A₁) * L + (c₁ - c₀) := by
    rw [norm_sq_flightPathPos_scaled2_sub L θ v₀ v₁ n,
      norm_sq_flightPathPos_scaled2_sub L θ u₀ u₁ n]
    dsimp [A₀, A₁, c₀, c₁]
    ring
  have hnum_abs :
      |‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖ ^ 2 -
        ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2| ≤ K * L := by
    rw [hnum_eq]
    calc |2 * (A₀ - A₁) * L + (c₁ - c₀)|
        ≤ |2 * (A₀ - A₁) * L| + |c₁ - c₀| := abs_add_le _ _
      _ = 2 * |A₀ - A₁| * L + |c₁ - c₀| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hLpos]
      _ ≤ 2 * |A₀ - A₁| * L + |c₁ - c₀| * L := by nlinarith [abs_nonneg (c₁ - c₀)]
      _ = K * L := by dsimp [K]; ring
  have hdiv :
      ‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖ ^ 2 /
        ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 - 1 =
      (‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖ ^ 2 -
        ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2) /
      ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 :=
    div_sub_one (ne_of_gt hR₀sq_pos)
  rw [Real.norm_eq_abs, hdiv, abs_div, abs_of_pos hR₀sq_pos, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hLpos), div_le_iff₀ hR₀sq_pos]
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  calc |‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖ ^ 2 -
          ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2|
      ≤ K * L := hnum_abs
    _ = K * L⁻¹ * L ^ 2 := by field_simp
    _ ≤ K * L⁻¹ * ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hR₀sq_ge (by positivity)

private lemma norm_exp_I_mul_sub_exp_I_mul_le' (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) *
        (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hsin
  linarith

private lemma isBigO_pair_coupling_scaled2 (θ ω c : ℝ) (n : Fin 2) (u₀ u₁ v₁ : ℝ)
    (hc : c ≠ 0) :
    (fun L ↦
        (((‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, v₁, 0]‖ ^ 2 /
            ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ -
              ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, v₁, 0]‖) / c)) -
        Complex.exp (Complex.I * (2 * ω * (v₁ - u₁) * Real.sin θ / (Real.sqrt 2 * c))))
      =O[atTop] (fun L ↦ L⁻¹) := by
  have h1 := isBigO_norm_sq_ratio_scaled2_sub_one θ u₀ u₁ u₀ v₁ n
  have h2 := isBigO_norm_scaled2_sub_diff θ u₀ u₁ u₀ v₁ n
  have hshift : (scaled2Sign n * (u₀ - u₀) + (v₁ - u₁) * Real.sin θ) / Real.sqrt 2 =
      (v₁ - u₁) * Real.sin θ / Real.sqrt 2 := by ring
  rw [hshift] at h2
  obtain ⟨C₁, hC₁⟩ := h1.bound
  obtain ⟨C₂, hC₂⟩ := h2.bound
  refine IsBigO.of_bound (C₁ + (2 * |ω| / |c|) * C₂) ?_
  filter_upwards [hC₁, hC₂] with L hL₁ hL₂
  set r := ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, v₁, 0]‖ ^ 2 /
    ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2
  set α := 2 * ω *
    (‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ -
      ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, v₁, 0]‖) / c
  set β := 2 * ω * (v₁ - u₁) * Real.sin θ / (Real.sqrt 2 * c)
  have hdecomp : (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      (((r - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) +
        (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))) := by
    push_cast; ring
  have hterm1 : ‖(((r - 1 : ℝ) : ℂ)) * Complex.exp (Complex.I * (α : ℂ))‖ ≤ C₁ * ‖L⁻¹‖ := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
    exact hL₁
  have hαβ : α - β = (2 * ω / c) *
      ((‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ -
        ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, v₁, 0]‖) -
        (v₁ - u₁) * Real.sin θ / Real.sqrt 2) := by
    dsimp [α, β]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hc, hsq2_ne]
  have hterm2 :
      ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤
        (2 * |ω| / |c|) * C₂ * ‖L⁻¹‖ := by
    calc ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖
        ≤ |α - β| := norm_exp_I_mul_sub_exp_I_mul_le' α β
      _ = (2 * |ω| / |c|) *
            |(‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ -
              ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, v₁, 0]‖) -
              (v₁ - u₁) * Real.sin θ / Real.sqrt 2| := by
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

/-- For `N = 2` sensors on the scaled linear aperture `a(L) = 2 L` (`flightPathPos (2 * L) L θ 2`)
and purely range-shifted predicted target positions `ŷ_q = (x_q, y_q + Δy_q, 0)`, the exact and
approximate coupling matrices satisfy
`a_{pq}(L) = ã_{pq}(L) exp(i 2 ω Δy_q sin θ / (√2 c)) + O(L⁻¹)`. -/
theorem multiTargetCouplingMatrix_farField_scaled2_isBigO {Q : ℕ}
    (y yHat : Fin Q → Space3) (xq yq Δyq : Fin Q → ℝ) (θ ω c : ℝ)
    (hy : ∀ q : Fin Q, y q = !₂[xq q, yq q, 0])
    (hyHat : ∀ q : Fin Q, yHat q = !₂[xq q, yq q + Δyq q, 0])
    (hc : c ≠ 0) (p q : Fin Q) :
    (fun L ↦ multiTargetCouplingMatrix y yHat (flightPathPos (2 * L) L θ 2) ω c p q -
      approxMultiTargetCouplingMatrix yHat (flightPathPos (2 * L) L θ 2) ω c p q *
        Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / (Real.sqrt 2 * c))))
      =O[atTop] (fun L ↦ L⁻¹) := by
  have hterm : ∀ n : Fin 2,
      (fun L ↦
          (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
                ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) -
          (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ -
                ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) *
            Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / (Real.sqrt 2 * c))))
        =O[atTop] (fun L ↦ L⁻¹) := by
    intro n
    have hB0 := isBigO_pair_coupling_scaled2 θ ω c n (xq q) (yq q) (yq q + Δyq q) hc
    have hphase_c :
        (2 * (ω : ℂ) * (((yq q + Δyq q : ℝ) : ℂ) - (yq q : ℂ)) * ((Real.sin θ : ℝ) : ℂ) /
          (((Real.sqrt 2 : ℝ) : ℂ) * (c : ℂ))) =
        2 * (ω : ℂ) * (Δyq q : ℂ) * ((Real.sin θ : ℝ) : ℂ) /
          (((Real.sqrt 2 : ℝ) : ℂ) * (c : ℂ)) := by
      push_cast; ring
    have hB :
        (fun L ↦
            (((‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 /
                ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) *
              Complex.exp (Complex.I * (2 * ω *
                (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
                  ‖flightPathPos (2 * L) L θ 2 n - yHat q‖) / c)) -
            Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / (Real.sqrt 2 * c))))
          =O[atTop] (fun L ↦ L⁻¹) := by
      simpa only [hy, hyHat, hphase_c] using hB0
    have hA_ratio := isBigO_norm_sq_ratio_scaled2_sub_one θ
      (xq q) (yq q + Δyq q) (xq p) (yq p + Δyq p) n
    obtain ⟨CB, hCB⟩ := hB.bound
    obtain ⟨CA, hCA⟩ := hA_ratio.bound
    have hCB0 : 0 ≤ CB := by
      obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hCB
      have h1 := hL₀ (max L₀ 1) (le_max_left _ _)
      have hpos : 0 < ‖(max L₀ 1)⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_pos]; exact inv_ne_zero (by positivity)
      exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h1) hpos
    refine IsBigO.of_bound (2 * CB) ?_
    filter_upwards [hCB, hCA,
      eventually_norm_flightPathPos_scaled2_ge θ (xq q) (yq q + Δyq q) n,
      eventually_ge_atTop (max 1 CA)] with L hLB hLA ⟨_, hRhat_pos⟩ hLmax
    have hLpos : 0 < L := by linarith [le_max_left (1 : ℝ) CA]
    have hLCA : CA ≤ L := le_trans (le_max_right _ _) hLmax
    have hRhat_ne : ‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ≠ 0 := by
      rw [hyHat q]; exact ne_of_gt hRhat_pos
    set A : ℂ :=
      (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
          ‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (2 * ω *
          (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ -
            ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c))
    set B : ℂ :=
      (((‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 /
          ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (2 * ω *
          (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
            ‖flightPathPos (2 * L) L θ 2 n - yHat q‖) / c))
    set E : ℂ := Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / (Real.sqrt 2 * c)))
    have hAB :
        (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
            ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
              ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) = A * B := by
      dsimp [A, B]
      have hrat :
          (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
          (((‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) =
          (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) := by
        push_cast
        have hn : (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hRhat_ne
        field_simp [hn]
      have hexp :
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ -
              ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) *
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
              ‖flightPathPos (2 * L) L θ 2 n - yHat q‖) / c)) =
          Complex.exp (Complex.I * (2 * ω *
            (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
              ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
                ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c))
          = ((((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
                ‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
            (((‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 /
                ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ)) *
            (Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ -
                ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
                ‖flightPathPos (2 * L) L θ 2 n - yHat q‖) / c))) := by rw [hrat, hexp]
        _ = A * B := by dsimp [A, B]; ring
    have hA_norm : ‖A‖ ≤ 2 := by
      dsimp [A]
      have hexp1 : ‖Complex.exp (Complex.I * (2 * ω *
          (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ -
            ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c))‖ = 1 := by
        have h0 := Complex.norm_exp_I_mul_ofReal (2 * ω *
          (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ -
            ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)
        simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_ofNat] using h0
      rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      rw [hyHat p, hyHat q]
      rw [Real.norm_eq_abs] at hLA
      have hle :
          ‖flightPathPos (2 * L) L θ 2 n - !₂[xq p, yq p + Δyq p, 0]‖ ^ 2 /
            ‖flightPathPos (2 * L) L θ 2 n - !₂[xq q, yq q + Δyq q, 0]‖ ^ 2 - 1 ≤
          CA * ‖L⁻¹‖ := le_trans (le_abs_self _) hLA
      have hCA_le1 : CA * ‖L⁻¹‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos), ← div_eq_mul_inv]
        exact div_le_one_of_le₀ hLCA (le_of_lt hLpos)
      linarith
    rw [hAB]
    calc ‖A * B - A * E‖ = ‖A * (B - E)‖ := by rw [mul_sub]
      _ = ‖A‖ * ‖B - E‖ := norm_mul _ _
      _ ≤ 2 * (CB * ‖L⁻¹‖) := mul_le_mul hA_norm hLB (norm_nonneg _) (by positivity)
      _ = 2 * CB * ‖L⁻¹‖ := by ring
  have hsum :
      (∑ n ∈ (Finset.univ : Finset (Fin 2)), fun L ↦
          (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - y q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos (2 * L) L θ 2 n - y q‖ -
                ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) -
          (((‖flightPathPos (2 * L) L θ 2 n - yHat p‖ ^ 2 /
              ‖flightPathPos (2 * L) L θ 2 n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (2 * ω *
              (‖flightPathPos (2 * L) L θ 2 n - yHat q‖ -
                ‖flightPathPos (2 * L) L θ 2 n - yHat p‖) / c)) *
            Complex.exp (Complex.I * (2 * ω * Δyq q * Real.sin θ / (Real.sqrt 2 * c))))
        =O[atTop] (fun L ↦ L⁻¹) :=
    IsBigO.sum fun n _ ↦ hterm n
  have hscaled := hsum.const_mul_left (1 / (2 : ℂ))
  refine hscaled.congr' ?_ EventuallyEq.rfl
  filter_upwards with L
  rw [Finset.sum_apply, multiTargetCouplingMatrix_apply, approxMultiTargetCouplingMatrix_def,
    multiTargetCouplingMatrix_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]
  simp [Nat.cast_ofNat]; ring

private lemma tendsto_norm_scaled2_sub_sqrt2L (θ u₀ u₁ : ℝ) (n : Fin 2) :
    Tendsto (fun L ↦ ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ - Real.sqrt 2 * L)
      atTop (nhds (-(scaled2Sign n * u₀ + u₁ * Real.sin θ) / Real.sqrt 2)) := by
  set A := scaled2Sign n * u₀ + u₁ * Real.sin θ
  set c₀ := u₀ ^ 2 + u₁ ^ 2
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have h0 : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hrat :
      Tendsto (fun L : ℝ ↦ Real.sqrt (2 - 2 * A * L⁻¹ + c₀ * L⁻¹ ^ 2))
        atTop (nhds (Real.sqrt 2)) := by
    have hinner : Tendsto (fun L : ℝ ↦ 2 - 2 * A * L⁻¹ + c₀ * L⁻¹ ^ 2) atTop (nhds 2) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)).add
        (tendsto_const_nhds.mul (h0.pow 2))
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 2).comp hinner
  have hquot :
      Tendsto (fun L : ℝ ↦
          (-2 * A + c₀ * L⁻¹) / (Real.sqrt (2 - 2 * A * L⁻¹ + c₀ * L⁻¹ ^ 2) + Real.sqrt 2))
        atTop (nhds ((-2 * A + c₀ * 0) / (Real.sqrt 2 + Real.sqrt 2))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul h0)).div (hrat.add tendsto_const_nhds)
      (by positivity)
  have hlim : (-2 * A + c₀ * 0) / (Real.sqrt 2 + Real.sqrt 2) = -A / Real.sqrt 2 := by
    field_simp [ne_of_gt hsq2_pos]; ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_norm_flightPathPos_scaled2_ge θ u₀ u₁ n,
    eventually_ge_atTop (1 : ℝ)] with L ⟨hRL, hRpos⟩ hL1
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  set R := ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  have hsq := norm_sq_flightPathPos_scaled2_sub L θ u₀ u₁ n
  have hR_div : R / L = Real.sqrt (2 - 2 * A * L⁻¹ + c₀ * L⁻¹ ^ 2) := by
    have h1 : 2 - 2 * A * L⁻¹ + c₀ * L⁻¹ ^ 2 = R ^ 2 / L ^ 2 := by
      dsimp [R, A, c₀]; rw [hsq]; field_simp [hLne]
    rw [h1, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR_nonneg, Real.sqrt_sq (le_of_lt hLpos)]
  have hsum_pos : 0 < R + Real.sqrt 2 * L := by positivity
  have hdiff : R - Real.sqrt 2 * L = (-2 * A * L + c₀) / (R + Real.sqrt 2 * L) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    dsimp [R, A, c₀] at hsq ⊢
    linear_combination hsq - L ^ 2 * h2
  rw [hdiff, ← hR_div]
  have hden_ne : R / L + Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hLne, hden_ne]

private lemma tendsto_norm_sq_ratio_scaled2 (θ u₀ u₁ v₀ v₁ : ℝ) (n : Fin 2) :
    Tendsto (fun L ↦ ‖flightPathPos (2 * L) L θ 2 n - !₂[v₀, v₁, 0]‖ ^ 2 /
        ‖flightPathPos (2 * L) L θ 2 n - !₂[u₀, u₁, 0]‖ ^ 2)
      atTop (nhds 1) := by
  have h := (isBigO_norm_sq_ratio_scaled2_sub_one θ u₀ u₁ v₀ v₁ n).trans_tendsto
    tendsto_inv_atTop_zero
  simpa using h.const_add 1

/-- Joint non-vacuity witness for `multiTargetEstimatedRcs_farField_isBigO` with `Q = 2` distinct
targets: on scaled aperture `a(L) = 2 L`, `N = 2`, look angle `θ = π / 6`, `c = 1`, `ω₀ = π / 2`,
nonzero reflectivities `ϱ = ![1, 2]`, true positions `y = ![(0, 0, 0), (1, 0, 0)]`, and shifted
predicted positions `ŷ = ![(0, 1, 0), (1, 2, 0)]` (`Δy = (1, 2)`), all four hypotheses (`hfar`,
`hcoupling`, `hsol`, `hinv`) and the `O(L⁻¹)` RCS recovery conclusion hold simultaneously. -/
theorem multiTargetEstimatedRcs_twoTargets_joint_witness :
    let ϱ : Fin 2 → ℝ → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]
    let y : Fin 2 → Space3 := ![!₂[0, 0, 0], !₂[1, 0, 0]]
    let yHat : Fin 2 → Space3 := ![!₂[0, 1, 0], !₂[1, 2, 0]]
    let x : ℝ → Fin 2 → Space3 := fun L ↦ flightPathPos (2 * L) L (Real.pi / 6) 2
    let ωGrid : Fin 1 → ℝ := ![Real.pi / 2]
    let φ : Fin 2 → ℝ := fun q ↦
      2 * (Real.pi / 2) * (![1, 2] q) * Real.sin (Real.pi / 6) / Real.sqrt 2
    let ϱTilde : ℝ → Fin 2 → ℂ := fun L ↦
      (approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1)⁻¹ *ᵥ
        (fun p ↦ backpropagatedResponse
          (multiTargetMeasurementMatrix ϱ y (x L) ωGrid 1) (x L) ωGrid 1 (yHat p) 0)
    (∀ᶠ L in atTop, ∀ n : Fin 2, ∀ q : Fin 2, x L n ≠ y q) ∧
    (∀ p q : Fin 2,
      (fun L ↦
          multiTargetCouplingMatrix y yHat (x L) (ωGrid 0) 1 p q -
          approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1 p q *
            Complex.exp (Complex.I * (φ q : ℂ)))
        =O[atTop] (fun L ↦ L⁻¹)) ∧
    (∀ᶠ L in atTop,
      approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1 *ᵥ ϱTilde L =
        fun p ↦ backpropagatedResponse
          (multiTargetMeasurementMatrix ϱ y (x L) ωGrid 1) (x L) ωGrid 1 (yHat p) 0) ∧
    (∃ C : ℝ, ∀ᶠ L in atTop,
      IsUnit (approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1).det ∧
      ∀ p q : Fin 2,
        ‖(approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1)⁻¹ p q‖ ≤ C) ∧
    (∀ q : Fin 2,
      (fun L ↦ multiTargetEstimatedRcs (ϱTilde L) q - radarCrossSection (ϱ q) (ωGrid 0))
        =O[atTop] (fun L ↦ L⁻¹)) := by
  intro ϱ y yHat x ωGrid φ ϱTilde
  have hfar : ∀ᶠ L in atTop, ∀ n : Fin 2, ∀ q : Fin 2, x L n ≠ y q := by
    rw [eventually_all]
    intro n
    rw [eventually_all]
    intro q
    fin_cases q
    · filter_upwards [eventually_norm_flightPathPos_scaled2_ge (Real.pi / 6) 0 0 n] with L hL
      exact sub_ne_zero.mp (norm_ne_zero_iff.mp hL.2.ne')
    · filter_upwards [eventually_norm_flightPathPos_scaled2_ge (Real.pi / 6) 1 0 n] with L hL
      exact sub_ne_zero.mp (norm_ne_zero_iff.mp hL.2.ne')
  have hcoupling : ∀ p q : Fin 2,
      (fun L ↦
          multiTargetCouplingMatrix y yHat (x L) (ωGrid 0) 1 p q -
          approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1 p q *
            Complex.exp (Complex.I * (φ q : ℂ)))
        =O[atTop] (fun L ↦ L⁻¹) := by
    intro p q
    have hy : ∀ q' : Fin 2, y q' = !₂[![0, 1] q', ![0, 0] q', 0] := by
      intro q'; fin_cases q' <;> simp [y]
    have hyHat : ∀ q' : Fin 2, yHat q' = !₂[![0, 1] q', ![0, 0] q' + ![1, 2] q', 0] := by
      intro q'; fin_cases q' <;> simp [yHat]
    have h := multiTargetCouplingMatrix_farField_scaled2_isBigO
      y yHat ![0, 1] ![0, 0] ![1, 2] (Real.pi / 6) (Real.pi / 2) 1 hy hyHat one_ne_zero p q
    simpa only [ωGrid, φ, Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, mul_one] using h
  set M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun L ↦
    approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1
  have h00 : ∀ᶠ L in atTop, M L 0 0 = 1 := by
    have hne : ∀ᶠ L in atTop, ∀ n : Fin 2, ‖x L n - !₂[0, 1, 0]‖ ≠ 0 := by
      rw [eventually_all]
      intro n
      filter_upwards [eventually_norm_flightPathPos_scaled2_ge (Real.pi / 6) 0 1 n] with L hL
      exact hL.2.ne'
    filter_upwards [hne] with L hL
    dsimp [M]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [yHat, Matrix.cons_val_zero, sub_self, mul_zero, zero_div, Complex.exp_zero,
      mul_one, Nat.cast_ofNat]
    rw [div_self (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (hL 0).symm)).ne',
      div_self (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (hL 1).symm)).ne']
    norm_num
  have h11 : ∀ᶠ L in atTop, M L 1 1 = 1 := by
    have hne : ∀ᶠ L in atTop, ∀ n : Fin 2, ‖x L n - !₂[1, 2, 0]‖ ≠ 0 := by
      rw [eventually_all]
      intro n
      filter_upwards [eventually_norm_flightPathPos_scaled2_ge (Real.pi / 6) 1 2 n] with L hL
      exact hL.2.ne'
    filter_upwards [hne] with L hL
    dsimp [M]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [yHat, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, mul_zero, zero_div,
      Complex.exp_zero, mul_one, Nat.cast_ofNat]
    rw [div_self (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (hL 0).symm)).ne',
      div_self (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (hL 1).symm)).ne']
    norm_num
  have ht01_0 :
      Tendsto (fun L ↦
          (((‖x L 0 - !₂[0, 1, 0]‖ ^ 2 / ‖x L 0 - !₂[1, 2, 0]‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi *
              (‖x L 0 - !₂[1, 2, 0]‖ - ‖x L 0 - !₂[0, 1, 0]‖) : ℝ) : ℂ)))
        atTop (nhds (Complex.exp (Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)))) := by
    have hr := Complex.continuous_ofReal.tendsto 1 |>.comp
      (tendsto_norm_sq_ratio_scaled2 (Real.pi / 6) 1 2 0 1 0)
    have hd1 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 1 2 0
    have hd0 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 0 1 0
    have hd := hd1.sub hd0
    have hlim_d : -(scaled2Sign 0 * 1 + 2 * Real.sin (Real.pi / 6)) / Real.sqrt 2 -
        -(scaled2Sign 0 * 0 + 1 * Real.sin (Real.pi / 6)) / Real.sqrt 2 =
        1 / (2 * Real.sqrt 2) := by
      simp only [scaled2Sign, ↓reduceIte, Real.sin_pi_div_six]; ring
    rw [hlim_d] at hd
    have he :
        Tendsto (fun L ↦ Complex.exp (Complex.I * ((Real.pi *
            ((‖x L 0 - !₂[1, 2, 0]‖ - Real.sqrt 2 * L) -
              (‖x L 0 - !₂[0, 1, 0]‖ - Real.sqrt 2 * L)) : ℝ) : ℂ)))
          atTop (nhds (Complex.exp (Complex.I * ((Real.pi * (1 / (2 * Real.sqrt 2)) : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds (x := Complex.I)).mul
          ((Complex.continuous_ofReal.tendsto _).comp
            ((tendsto_const_nhds (x := Real.pi)).mul hd)))
    have hprod := hr.mul he
    have hlim_eq : ((1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * (1 / (2 * Real.sqrt 2)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_one, one_mul]; congr 2; push_cast; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards with L
    dsimp only [Function.comp_def, x]
    congr 3
    push_cast
    ring
  have ht01_1 :
      Tendsto (fun L ↦
          (((‖x L 1 - !₂[0, 1, 0]‖ ^ 2 / ‖x L 1 - !₂[1, 2, 0]‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi *
              (‖x L 1 - !₂[1, 2, 0]‖ - ‖x L 1 - !₂[0, 1, 0]‖) : ℝ) : ℂ)))
        atTop (nhds (Complex.exp (Complex.I * ((-3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)))) := by
    have hr := Complex.continuous_ofReal.tendsto 1 |>.comp
      (tendsto_norm_sq_ratio_scaled2 (Real.pi / 6) 1 2 0 1 1)
    have hd1 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 1 2 1
    have hd0 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 0 1 1
    have hd := hd1.sub hd0
    have hlim_d : -(scaled2Sign 1 * 1 + 2 * Real.sin (Real.pi / 6)) / Real.sqrt 2 -
        -(scaled2Sign 1 * 0 + 1 * Real.sin (Real.pi / 6)) / Real.sqrt 2 =
        -3 / (2 * Real.sqrt 2) := by
      simp only [scaled2Sign, one_ne_zero, ↓reduceIte, Real.sin_pi_div_six]; ring
    rw [hlim_d] at hd
    have he :
        Tendsto (fun L ↦ Complex.exp (Complex.I * ((Real.pi *
            ((‖x L 1 - !₂[1, 2, 0]‖ - Real.sqrt 2 * L) -
              (‖x L 1 - !₂[0, 1, 0]‖ - Real.sqrt 2 * L)) : ℝ) : ℂ)))
          atTop
          (nhds (Complex.exp (Complex.I * ((Real.pi * (-3 / (2 * Real.sqrt 2)) : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds (x := Complex.I)).mul
          ((Complex.continuous_ofReal.tendsto _).comp
            ((tendsto_const_nhds (x := Real.pi)).mul hd)))
    have hprod := hr.mul he
    have hlim_eq : ((1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * (-3 / (2 * Real.sqrt 2)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_one, one_mul]; congr 2; push_cast; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards with L
    dsimp only [Function.comp_def, x]
    congr 3
    push_cast
    ring
  have ht10_0 :
      Tendsto (fun L ↦
          (((‖x L 0 - !₂[1, 2, 0]‖ ^ 2 / ‖x L 0 - !₂[0, 1, 0]‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi *
              (‖x L 0 - !₂[0, 1, 0]‖ - ‖x L 0 - !₂[1, 2, 0]‖) : ℝ) : ℂ)))
        atTop (nhds (Complex.exp (Complex.I * ((-Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)))) := by
    have hr := Complex.continuous_ofReal.tendsto 1 |>.comp
      (tendsto_norm_sq_ratio_scaled2 (Real.pi / 6) 0 1 1 2 0)
    have hd0 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 0 1 0
    have hd1 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 1 2 0
    have hd := hd0.sub hd1
    have hlim_d : -(scaled2Sign 0 * 0 + 1 * Real.sin (Real.pi / 6)) / Real.sqrt 2 -
        -(scaled2Sign 0 * 1 + 2 * Real.sin (Real.pi / 6)) / Real.sqrt 2 =
        -1 / (2 * Real.sqrt 2) := by
      simp only [scaled2Sign, ↓reduceIte, Real.sin_pi_div_six]; ring
    rw [hlim_d] at hd
    have he :
        Tendsto (fun L ↦ Complex.exp (Complex.I * ((Real.pi *
            ((‖x L 0 - !₂[0, 1, 0]‖ - Real.sqrt 2 * L) -
              (‖x L 0 - !₂[1, 2, 0]‖ - Real.sqrt 2 * L)) : ℝ) : ℂ)))
          atTop
          (nhds (Complex.exp (Complex.I * ((Real.pi * (-1 / (2 * Real.sqrt 2)) : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds (x := Complex.I)).mul
          ((Complex.continuous_ofReal.tendsto _).comp
            ((tendsto_const_nhds (x := Real.pi)).mul hd)))
    have hprod := hr.mul he
    have hlim_eq : ((1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * (-1 / (2 * Real.sqrt 2)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_one, one_mul]; congr 2; push_cast; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards with L
    dsimp only [Function.comp_def, x]
    congr 3
    push_cast
    ring
  have ht10_1 :
      Tendsto (fun L ↦
          (((‖x L 1 - !₂[1, 2, 0]‖ ^ 2 / ‖x L 1 - !₂[0, 1, 0]‖ ^ 2 : ℝ)) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi *
              (‖x L 1 - !₂[0, 1, 0]‖ - ‖x L 1 - !₂[1, 2, 0]‖) : ℝ) : ℂ)))
        atTop (nhds (Complex.exp (Complex.I * ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)))) := by
    have hr := Complex.continuous_ofReal.tendsto 1 |>.comp
      (tendsto_norm_sq_ratio_scaled2 (Real.pi / 6) 0 1 1 2 1)
    have hd0 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 0 1 1
    have hd1 := tendsto_norm_scaled2_sub_sqrt2L (Real.pi / 6) 1 2 1
    have hd := hd0.sub hd1
    have hlim_d : -(scaled2Sign 1 * 0 + 1 * Real.sin (Real.pi / 6)) / Real.sqrt 2 -
        -(scaled2Sign 1 * 1 + 2 * Real.sin (Real.pi / 6)) / Real.sqrt 2 =
        3 / (2 * Real.sqrt 2) := by
      simp only [scaled2Sign, one_ne_zero, ↓reduceIte, Real.sin_pi_div_six]; ring
    rw [hlim_d] at hd
    have he :
        Tendsto (fun L ↦ Complex.exp (Complex.I * ((Real.pi *
            ((‖x L 1 - !₂[0, 1, 0]‖ - Real.sqrt 2 * L) -
              (‖x L 1 - !₂[1, 2, 0]‖ - Real.sqrt 2 * L)) : ℝ) : ℂ)))
          atTop
          (nhds (Complex.exp (Complex.I * ((Real.pi * (3 / (2 * Real.sqrt 2)) : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds (x := Complex.I)).mul
          ((Complex.continuous_ofReal.tendsto _).comp
            ((tendsto_const_nhds (x := Real.pi)).mul hd)))
    have hprod := hr.mul he
    have hlim_eq : ((1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * (3 / (2 * Real.sqrt 2)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_one, one_mul]; congr 2; push_cast; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards with L
    dsimp only [Function.comp_def, x]
    congr 3
    push_cast
    ring
  set α := Real.pi / (2 * Real.sqrt 2)
  set μ₀₁ : ℂ :=
    Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) * ((Real.cos (Real.pi / Real.sqrt 2) : ℝ) : ℂ)
  set μ₁₀ : ℂ :=
    Complex.exp (Complex.I * ((α : ℝ) : ℂ)) * ((Real.cos (Real.pi / Real.sqrt 2) : ℝ) : ℂ)
  have hcos_eq :
      ((1 / 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((-3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ))) = μ₀₁ := by
    have h1 : Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) =
        Complex.I * ((-α : ℝ) : ℂ) + Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    have h2 : Complex.I * ((-3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) =
        Complex.I * ((-α : ℝ) : ℂ) + Complex.I * ((-(Real.pi / Real.sqrt 2) : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_add, mul_left_comm]
    congr 1
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    push_cast; ring
  have hcos_eq' :
      ((1 / 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((-Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ))) = μ₁₀ := by
    have h1 : Complex.I * ((-Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) =
        Complex.I * ((α : ℝ) : ℂ) + Complex.I * ((-(Real.pi / Real.sqrt 2) : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    have h2 : Complex.I * ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) =
        Complex.I * ((α : ℝ) : ℂ) + Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) := by
      dsimp [α]; push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_add, mul_left_comm]
    congr 1
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    push_cast; ring
  have h01 : Tendsto (fun L ↦ M L 0 1) atTop (nhds μ₀₁) := by
    have hs := (ht01_0.add ht01_1).const_mul ((1 / 2 : ℝ) : ℂ)
    rw [hcos_eq] at hs
    refine hs.congr' ?_
    filter_upwards with L
    dsimp [M, ωGrid, x]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [yHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_ofNat]
    push_cast
    congr 1; congr 1
    · congr 1; congr 1; congr 1; ring
    · congr 1; congr 1; congr 1; ring
  have h10 : Tendsto (fun L ↦ M L 1 0) atTop (nhds μ₁₀) := by
    have hs := (ht10_0.add ht10_1).const_mul ((1 / 2 : ℝ) : ℂ)
    rw [hcos_eq'] at hs
    refine hs.congr' ?_
    filter_upwards with L
    dsimp [M, ωGrid, x]
    rw [approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply, Fin.sum_univ_two]
    simp only [yHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_ofNat]
    push_cast
    congr 1; congr 1
    · congr 1; congr 1; congr 1; ring
    · congr 1; congr 1; congr 1; ring
  have hdet_tendsto :
      Tendsto (fun L ↦ (M L).det) atTop
        (nhds (((Real.sin (Real.pi / Real.sqrt 2)) ^ 2 : ℝ) : ℂ)) := by
    have h00_t : Tendsto (fun L ↦ M L 0 0) atTop (nhds 1) :=
      tendsto_const_nhds.congr' (h00.mono fun _ h ↦ h.symm)
    have h11_t : Tendsto (fun L ↦ M L 1 1) atTop (nhds 1) :=
      tendsto_const_nhds.congr' (h11.mono fun _ h ↦ h.symm)
    have hd := (h00_t.mul h11_t).sub (h01.mul h10)
    have hlim_sin :
        (1 : ℂ) * 1 - μ₀₁ * μ₁₀ = (((Real.sin (Real.pi / Real.sqrt 2)) ^ 2 : ℝ) : ℂ) := by
      dsimp [μ₀₁, μ₁₀]
      have hexp :
          Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((α : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hmul :
          (Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) *
              ((Real.cos (Real.pi / Real.sqrt 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((α : ℝ) : ℂ)) *
              ((Real.cos (Real.pi / Real.sqrt 2) : ℝ) : ℂ)) =
            (((Real.cos (Real.pi / Real.sqrt 2) : ℝ) ^ 2 : ℝ) : ℂ) := by
        calc _ = (Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((α : ℝ) : ℂ))) *
                (((Real.cos (Real.pi / Real.sqrt 2) : ℝ) : ℂ) *
                  ((Real.cos (Real.pi / Real.sqrt 2) : ℝ) : ℂ)) := by ring
          _ = (((Real.cos (Real.pi / Real.sqrt 2) : ℝ) ^ 2 : ℝ) : ℂ) := by
              rw [hexp, one_mul]; push_cast; ring
      rw [hmul]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / Real.sqrt 2)
      have hreal : 1 - Real.cos (Real.pi / Real.sqrt 2) ^ 2 =
          Real.sin (Real.pi / Real.sqrt 2) ^ 2 := by linear_combination -hsc
      rw [one_mul]
      exact_mod_cast hreal
    rw [hlim_sin] at hd
    refine hd.congr fun L ↦ ?_
    rw [Matrix.det_fin_two]
  set δ : ℝ := (Real.sin (Real.pi / Real.sqrt 2)) ^ 2
  have hδ_pos : 0 < δ := by
    have hsq2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos hsq2_gt1))
  have hinv : ∃ C : ℝ, ∀ᶠ L in atTop,
      IsUnit (approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1).det ∧
      ∀ p q : Fin 2,
        ‖(approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1)⁻¹ p q‖ ≤ C := by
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
    have hμ01_le : ‖μ₀₁‖ ≤ 1 := by
      dsimp [μ₀₁]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have hμ10_le : ‖μ₁₀‖ ≤ 1 := by
      dsimp [μ₁₀]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have h01_le : ‖M L 0 1‖ ≤ 2 := by
      calc ‖M L 0 1‖ = ‖(M L 0 1 - μ₀₁) + μ₀₁‖ := by ring_nf
        _ ≤ ‖M L 0 1 - μ₀₁‖ + ‖μ₀₁‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    have h10_le : ‖M L 1 0‖ ≤ 2 := by
      calc ‖M L 1 0‖ = ‖(M L 1 0 - μ₁₀) + μ₁₀‖ := by ring_nf
        _ ≤ ‖M L 1 0 - μ₁₀‖ + ‖μ₁₀‖ := norm_add_le _ _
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
  obtain ⟨Cinv, hinv_ev⟩ := hinv
  have hsol : ∀ᶠ L in atTop,
      approxMultiTargetCouplingMatrix yHat (x L) (ωGrid 0) 1 *ᵥ ϱTilde L =
        fun p ↦ backpropagatedResponse
          (multiTargetMeasurementMatrix ϱ y (x L) ωGrid 1) (x L) ωGrid 1 (yHat p) 0 := by
    filter_upwards [hinv_ev] with L ⟨hL_det, _⟩
    dsimp [ϱTilde]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL_det, Matrix.one_mulVec]
  refine ⟨hfar, hcoupling, hsol, ⟨Cinv, hinv_ev⟩, ?_⟩
  intro q
  exact multiTargetEstimatedRcs_farField_isBigO
    ϱ y yHat x φ 1 ωGrid 0 ϱTilde hfar hcoupling hsol ⟨Cinv, hinv_ev⟩ q

end Papers.arxiv_2303_03439

end
