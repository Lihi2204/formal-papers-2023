module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2309_14890.LinearBeam
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.ZetaValues

/-!
# Explicit Linear Beam Profiles, Classical Series, and Initial-Data Remarks (Section 2)

Formalizes the remaining mathematical results of Section 2 in `arXiv:2309.14890`
(`fkoqy.tex:436-515, 554-556, 636-645`):

* **Case 1 ($q = 2$, $t_k^0 = \pi(2k - 1)/2$ for $k \ge 1$)**: exact coefficients `(2.16)`
  (`stepSinEvenCoeff_case_one`), piecewise quadratic primitive `(2.17)` (`beamH_case_one`),
  endpoint vanishing `beamII_at_two_pi`, evaluation of `beamSlopeC` and the odd-square series
  $\sum_{n=0}^\infty (2n+1)^{-2} = \pi^2 / 8$ `(2.18)` (`beamSlopeC_case_one`,
  `hasSum_one_div_odd_sq`), the $C^1$ solution formula `(2.19)` (`beam_case_one_eq`,
  `contDiffOn_one_beam_case_one`), and Euler's identity $\zeta(2) = \pi^2 / 6$ `(2.20)`–`(2.21)`
  derived via the even/odd split (`hasSum_inv_sq_eq_pi_sq_div_six`,
  `riemannZeta_two_eq_pi_sq_div_six`).
* **Case 2 ($t^* = \pi / 3$)**: exact box coefficients `stepCosCoeff_pi_div_three` and
  `stepSinEvenCoeff_pi_div_three`, slope and series `(2.22)` (`beamSlopeC_pi_div_three`), and the
  6-branch piecewise parabolic solution `(2.23)` (`beam_case_two_eq`).
* **Remark 2.8 & unequal initial data**: adjacent-subinterval constancy for even $q$
  (`remark_beam_even_q_adjacent`, `remark_beam_even_q_constant_on_halves`), vanishing at
  $t_k^0$ for $(f, g) = (\sigma, 0)$ (`beam_solution_vanishes_f_step_g_zero`), global $C^1$
  profile for $(f, g) = (0, \sigma)$ (`beam_solution_f_zero_g_step_contDiff`), and rational
  revival dichotomy for $(f, g) = (\tilde{\sigma}, \sigma)$ (`beam_unequal_unitStep_step_rational`,
  `beam_unequal_unitStep_step_case_one`).

## Source correspondence

* Case 1 (`fkoqy.tex:436-475`): `(2.16)`–`(2.21)` (`\label{b-2-pi2}`, `\label{Hx-ex1}`,
  `\label{C-pi2}`, `\label{sol-pi2}`, `\label{zeta-2}`, `\label{zeta}`).
* Case 2 (`fkoqy.tex:481-510`): `(2.22)`–`(2.23)` (`\label{R-series}`, `\label{sol-pi3-1}`).
* Remark 2.8 (`\label{beam}`, `fkoqy.tex:554`) and unequal initial data (`fkoqy.tex:636-645`).

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology
open scoped Real

/-! ### 1. Case 1: $q = 2$, $t_k^0 = \pi (2k - 1)/2$ ($k \ge 1$), and $\zeta(2) = \pi^2 / 6$ -/

private lemma sin_pi_div_two_add_nat_mul_pi (m : ℕ) :
    Real.sin (Real.pi / 2 + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih, pow_succ]
      ring

private lemma cos_pi_div_two_add_nat_mul_pi (m : ℕ) :
    Real.cos (Real.pi / 2 + (m : ℝ) * Real.pi) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih, neg_zero]

private lemma cexp_I_pi_mul_div_two (m : ℕ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2) = Complex.I ^ m := by
  rw [show Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2 =
      (m : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_mul_I]
  simp

/-- Exact even-order sine box coefficients $b_{j_0}((2m+1)/2)$ for $N = 2, q = 2$ and odd
numerator $p = 2m + 1$. -/
theorem stepSinEvenCoeff_two_odd (m j₀ : ℕ) (hj₀ : j₀ < 4) :
    stepSinEvenCoeff 2 (2 * m + 1) 2 j₀ =
      if j₀ ≤ 1 then (-1 : ℝ) ^ (m + 1) else (-1 : ℝ) ^ m := by
  have hsin1 :
      Real.sin ((1 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) = (-1 : ℝ) ^ m := by
    rw [show (1 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) =
      Real.pi / 2 + (m : ℝ) * Real.pi by push_cast; ring]
    exact sin_pi_div_two_add_nat_mul_pi m
  have hsin2 : Real.sin ((2 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) = 0 := by
    rw [show (2 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) =
      ((2 * (2 * m + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hsin3 :
      Real.sin ((3 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) = (-1 : ℝ) ^ m := by
    rw [show (3 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) =
      (Real.pi / 2 + (m : ℝ) * Real.pi) + ((2 * (2 * m + 1) : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_nat_mul_two_pi]
    exact sin_pi_div_two_add_nat_mul_pi m
  have hinner (j : ℕ) :
      ((2 * (2 : ℂ))⁻¹ *
          ∑ r ∈ Finset.range (2 * 2),
            (Real.sin ((r : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / 2)) =
        (((-1 : ℝ) ^ m : ℝ) : ℂ) * (4 : ℂ)⁻¹ * (Complex.I ^ j + Complex.I ^ (3 * j)) := by
    rw [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, Real.sin_zero,
      Complex.ofReal_zero, Nat.cast_one, hsin1, Nat.cast_ofNat, hsin2, hsin3]
    rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 1 / 2 =
        Complex.I * (Real.pi : ℂ) * (j : ℂ) / 2 by ring, cexp_I_pi_mul_div_two j,
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 3 / 2 =
        Complex.I * (Real.pi : ℂ) * ((3 * j : ℕ) : ℂ) / 2 by push_cast; ring,
      cexp_I_pi_mul_div_two (3 * j)]
    push_cast; ring
  rw [stepSinEvenCoeff_apply]
  simp only [Nat.cast_ofNat]
  simp_rw [hinner]
  rw [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 by omega with rfl | rfl | rfl | rfl <;>
    · norm_num [pow_succ, Complex.I_sq, ← Complex.ofReal_pow]; ring

/-- For $k \ge 1$ and $t_k^0 = \pi (2k - 1)/2$ ($N = 2, q = 2$), the even-order sine box
coefficients satisfy $b_0 = b_1 = (-1)^k$ and $b_2 = b_3 = (-1)^{k-1}$. -/
theorem stepSinEvenCoeff_case_one {k : ℕ} (hk : 1 ≤ k) :
    stepSinEvenCoeff 2 (2 * k - 1) 2 0 = (-1 : ℝ) ^ k ∧
    stepSinEvenCoeff 2 (2 * k - 1) 2 1 = (-1 : ℝ) ^ k ∧
    stepSinEvenCoeff 2 (2 * k - 1) 2 2 = (-1 : ℝ) ^ (k - 1) ∧
    stepSinEvenCoeff 2 (2 * k - 1) 2 3 = (-1 : ℝ) ^ (k - 1) := by
  have hk_eq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have h1 : k - 1 + 1 = k := by omega
  rw [hk_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [h1] using stepSinEvenCoeff_two_odd (k - 1) 0 (by decide)
  · simpa [h1] using stepSinEvenCoeff_two_odd (k - 1) 1 (by decide)
  · simpa using stepSinEvenCoeff_two_odd (k - 1) 2 (by decide)
  · simpa using stepSinEvenCoeff_two_odd (k - 1) 3 (by decide)

/-- At $t_m^0 = \pi (2m + 1) / 2$, all cosine box coefficients $a_{j_0}$ ($j_0 < 4$) vanish. -/
theorem stepCosCoeff_two_odd (m j₀ : ℕ) (hj₀ : j₀ < 4) :
    stepCosCoeff 2 (2 * m + 1) 2 j₀ = 0 := by
  have hcos1 : Real.cos ((1 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) = 0 := by
    rw [show (1 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) =
      Real.pi / 2 + (m : ℝ) * Real.pi by push_cast; ring]
    exact cos_pi_div_two_add_nat_mul_pi m
  have hcos2 : Real.cos ((2 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) = 1 := by
    rw [show (2 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) =
      0 + ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hcos3 : Real.cos ((3 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) = 0 := by
    rw [show (3 : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) =
      (Real.pi / 2 + (m : ℝ) * Real.pi) + ((2 * (2 * m + 1) : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi]
    exact cos_pi_div_two_add_nat_mul_pi m
  have hinner (j : ℕ) :
      ((2 * (2 : ℂ))⁻¹ *
          ∑ r ∈ Finset.range (2 * 2),
            (Real.cos ((r : ℝ) ^ 2 * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / 2)) =
        (4 : ℂ)⁻¹ * (1 + (-1 : ℂ) ^ j) := by
    rw [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, Real.cos_zero,
      Complex.ofReal_one, Nat.cast_one, hcos1, Nat.cast_ofNat, hcos2, hcos3, Complex.ofReal_zero]
    rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 2 / 2 =
        (j : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    norm_num
  rw [stepCosCoeff_apply]
  simp only [Nat.cast_ofNat]
  simp_rw [hinner]
  rw [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 by omega with rfl | rfl | rfl | rfl <;>
    norm_num

/-- Explicit two-branch quadratic formula for `beamH 2 (stepSinEvenCoeff 2 (2 * k - 1) 2)` on
$[0, 2\pi]$ at $t_k^0 = \pi (2k - 1)/2$ ($k \ge 1$). -/
theorem beamH_case_one (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    beamH 2 (stepSinEvenCoeff 2 (2 * k - 1) 2) x =
      (-1 : ℝ) ^ (k - 1) *
        (if x ≤ Real.pi then -(1 / 2 : ℝ) * x ^ 2
        else (1 / 2 : ℝ) * x ^ 2 - 2 * Real.pi * x + Real.pi ^ 2) := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := stepSinEvenCoeff_case_one hk
  let s : ℝ := (-1 : ℝ) ^ (k - 1)
  have hs_k : (-1 : ℝ) ^ k = -s := by
    rw [show k = k - 1 + 1 by omega, pow_succ]; dsimp [s]; ring
  rw [hs_k] at hb0 hb1
  change beamH 2 (stepSinEvenCoeff 2 (2 * k - 1) 2) x =
    s * (if x ≤ Real.pi then -(1 / 2 : ℝ) * x ^ 2
      else (1 / 2 : ℝ) * x ^ 2 - 2 * Real.pi * x + Real.pi ^ 2)
  rcases lt_or_ge x (Real.pi / 2) with hx0 | hx0_ge
  · have hidx : beamBranchIndex 2 x = 0 :=
      beamBranchIndex_of_mem_Ico (by decide : 0 < 2 * 2) ⟨by linarith [hx.1], by linarith⟩
    rw [beamH_apply, hidx, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hb0,
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [Real.pi_pos] : x ≤ Real.pi) h]
    ring
  · rcases lt_or_ge x Real.pi with hx1 | hx1_ge
    · have hidx : beamBranchIndex 2 x = 1 :=
        beamBranchIndex_of_mem_Ico (by decide : 1 < 2 * 2) ⟨by linarith, by linarith⟩
      rw [beamH_apply, hidx, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        beamHLinearCoeff_apply, beamHConstCoeff_apply, Finset.range_one, Finset.sum_singleton,
        Finset.Ico_self, Finset.sum_empty, hb0, hb1,
        ite_eq_left_iff.mpr fun h ↦ absurd hx1.le h]
      norm_num; ring
    · rcases eq_or_lt_of_le hx1_ge with rfl | hx1_gt
      · have hidx : beamBranchIndex 2 Real.pi = 2 :=
          beamBranchIndex_of_mem_Ico (by decide : 2 < 2 * 2)
            ⟨by linarith, by linarith [Real.pi_pos]⟩
        rw [beamH_apply, hidx, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          beamHLinearCoeff_apply, beamHConstCoeff_apply, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
          Finset.range_one, Finset.sum_singleton, hb0, hb1, hb2, ite_eq_left_iff.mpr (by simp)]
        norm_num; ring
      · have hnot : ¬ x ≤ Real.pi := not_le.mpr hx1_gt
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        rcases lt_or_ge x (3 * Real.pi / 2) with hx2 | hx2_ge
        · have hidx : beamBranchIndex 2 x = 2 :=
            beamBranchIndex_of_mem_Ico (by decide : 2 < 2 * 2) ⟨by linarith, by linarith⟩
          rw [beamH_apply, hidx, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
            beamHLinearCoeff_apply, beamHConstCoeff_apply, Finset.sum_range_succ, Finset.range_one,
            Finset.sum_singleton, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
            Finset.range_one, Finset.sum_singleton, hb0, hb1, hb2]
          norm_num; ring
        · have hidx : beamBranchIndex 2 x = 3 := by
            rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
            · exact beamBranchIndex_two_pi (by decide : 0 < 2)
            · exact beamBranchIndex_of_mem_Ico (by decide : 3 < 2 * 2)
                ⟨by linarith, by linarith⟩
          rw [beamH_apply, hidx, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
            beamHLinearCoeff_apply, beamHConstCoeff_apply, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
            show Finset.Ico 1 3 = {1, 2} by decide,
            Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
            hb0, hb1, hb2, hb3]
          norm_num; ring

/-- At the periodic endpoint $x = 2\pi$, `beamII t (2 * Real.pi) = 0` for all $t \in \mathbb{R}$.
-/
theorem beamII_at_two_pi (t : ℝ) : beamII t (2 * Real.pi) = 0 := by
  rw [beamII_apply, show (fun n : ℕ ↦ beamTermII t (2 * Real.pi) n) = fun _ ↦ 0 from
    funext fun n ↦ by
      rw [beamTermII_apply, show (2 * (n : ℝ) + 1) * (2 * Real.pi) =
        ((2 * (2 * n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
      simp]
  simp

private lemma summable_one_div_odd_sq :
    Summable (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℝ) ^ 2)) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun n ↦ one_div_le_one_div_of_le (by positivity) ?_
  push_cast
  gcongr
  linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]

/-- Evaluating `beamII_eq_sub_beamHIntegral_add_slope` at $x = 2\pi$ yields `beamSlopeC` at
$t_k^0 = \pi (2k - 1)/2$ and the odd-square series $\sum_{n=0}^\infty (2n + 1)^{-2} = \pi^2 / 8$. -/
theorem beamSlopeC_case_one {k : ℕ} (hk : 1 ≤ k) :
    beamSlopeC (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) =
      (-1 : ℝ) ^ k * 4 / Real.pi * (Real.pi ^ 2 / 8) ∧
    HasSum (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 8) := by
  have hx_mem : (2 * Real.pi : ℝ) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by positivity, le_rfl⟩
  have hII := beamII_eq_sub_beamHIntegral_add_slope (2 * k - 1) (by decide : 0 < 2) hx_mem
  rw [beamII_at_two_pi, beamHIntegral_eq_beamH (by decide : 0 < 2) _ hx_mem,
    beamH_case_one k hk hx_mem,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos])] at hII
  have hH_val : (-1 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) * (2 * Real.pi) ^ 2 -
      2 * Real.pi * (2 * Real.pi) + Real.pi ^ 2) = (-1 : ℝ) ^ k * Real.pi ^ 2 := by
    conv_rhs => rw [show k = k - 1 + 1 by omega, pow_succ]
    ring
  rw [hH_val] at hII
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hC : beamSlopeC (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) =
      (-1 : ℝ) ^ k * 4 / Real.pi * (Real.pi ^ 2 / 8) := by
    have hmul : beamSlopeC (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) * (2 * Real.pi) =
        (-1 : ℝ) ^ k * Real.pi ^ 2 := by linarith
    have hdiv := congr_arg (· / (2 * Real.pi)) hmul
    rw [mul_div_cancel_right₀ _ h2pi_ne] at hdiv
    rw [hdiv]; field_simp [Real.pi_pos.ne']; ring
  have hsin_val (n : ℕ) :
      Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2)) =
        (-1 : ℝ) ^ (k - 1) := by
    have hk_eq : ((2 * k - 1 : ℕ) : ℝ) = 2 * ((k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * k - 1 = 2 * (k - 1) + 1)
    rw [hk_eq, show ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * (2 * ((k - 1 : ℕ) : ℝ) + 1) / 2) =
      (Real.pi / 2 + ((k - 1 : ℕ) : ℝ) * Real.pi) +
        (((n ^ 2 + n) * (2 * k - 1) : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]; ring,
      Real.sin_add_nat_mul_two_pi]
    exact sin_pi_div_two_add_nat_mul_pi (k - 1)
  have hC_series : beamSlopeC (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) =
      ((-1 : ℝ) ^ k * (4 / Real.pi)) * ∑' n : ℕ, 1 / ((2 * n + 1 : ℝ) ^ 2) := by
    rw [beamSlopeC_apply]
    simp_rw [hsin_val, show ∀ n : ℕ, ((2 * n + 1 : ℕ) : ℝ) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 by
      intro n; push_cast; ring, div_eq_mul_inv, mul_comm ((-1 : ℝ) ^ (k - 1))]
    have hk_pow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    rw [tsum_mul_right, tsum_mul_left, hk_pow, ← div_eq_mul_inv]
    ring
  have hfac_ne : ((-1 : ℝ) ^ k * (4 / Real.pi)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (div_ne_zero (by norm_num) Real.pi_pos.ne')
  have htsum : ∑' n : ℕ, 1 / ((2 * n + 1 : ℝ) ^ 2) = Real.pi ^ 2 / 8 := by
    rw [hC_series] at hC
    have hmul : ((-1 : ℝ) ^ k * (4 / Real.pi)) * ∑' n : ℕ, 1 / ((2 * n + 1 : ℝ) ^ 2) =
        ((-1 : ℝ) ^ k * (4 / Real.pi)) * (Real.pi ^ 2 / 8) := by
      rw [hC]; ring
    exact mul_left_cancel₀ hfac_ne hmul
  exact ⟨hC, htsum ▸ summable_one_div_odd_sq.hasSum⟩

/-- Standalone odd-square series $\sum_{n=0}^\infty (2n + 1)^{-2} = \pi^2 / 8$. -/
theorem hasSum_one_div_odd_sq :
    HasSum (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 8) :=
  (beamSlopeC_case_one le_rfl).2

/-- At $t_k^0 = \pi (2k - 1)/2$ ($k \ge 1$), the linear beam series converges on $[0, 2\pi]$ to the
explicit $C^1$ piecewise quadratic profile. -/
theorem beam_case_one_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    HasOneSidedSum
      (fun n : ℕ ↦
        beamTermI (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x n +
          beamTermII (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x n)
      ((-1 : ℝ) ^ (k - 1) *
        (if x ≤ Real.pi then (1 / 2 : ℝ) * (x ^ 2 - Real.pi * x)
        else -(1 / 2 : ℝ) * (x ^ 2 - 3 * Real.pi * x + 2 * Real.pi ^ 2))) := by
  have hI (n : ℕ) : beamTermI (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x n = 0 := by
    rw [show ((2 * k - 1 : ℕ) : ℝ) = ((2 * (k - 1) + 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : 2 * k - 1 = 2 * (k - 1) + 1)]
    exact beamTermI_pi_mul_odd_div_two (k - 1) x n
  have hII_eq := beamII_eq_sub_beamHIntegral_add_slope (2 * k - 1) (by decide : 0 < 2) hx
  rw [beamHIntegral_eq_beamH (by decide : 0 < 2) _ hx, beamH_case_one k hk hx,
    show ((2 : ℕ) : ℝ) = 2 from rfl, (beamSlopeC_case_one hk).1] at hII_eq
  have hprof :
      -((-1 : ℝ) ^ (k - 1) *
          (if x ≤ Real.pi then -(1 / 2 : ℝ) * x ^ 2
          else (1 / 2 : ℝ) * x ^ 2 - 2 * Real.pi * x + Real.pi ^ 2)) +
        ((-1 : ℝ) ^ k * 4 / Real.pi * (Real.pi ^ 2 / 8)) * x =
        (-1 : ℝ) ^ (k - 1) *
          (if x ≤ Real.pi then (1 / 2 : ℝ) * (x ^ 2 - Real.pi * x)
          else -(1 / 2 : ℝ) * (x ^ 2 - 3 * Real.pi * x + 2 * Real.pi ^ 2)) := by
    have hk_pow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    rw [hk_pow]
    split_ifs <;> · field_simp [Real.pi_pos.ne']; ring
  rw [hprof] at hII_eq
  have hsum : HasOneSidedSum (beamTermII (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x)
      (beamII (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x) := by
    rw [beamII_apply]
    exact HasSum.hasOneSidedSum (summable_beamTermII _ x).hasSum
  simpa only [hI, zero_add, hII_eq] using hsum

/-- On $[0, 2\pi]$, the explicit piecewise quadratic profile at $t_k^0 = \pi (2k - 1)/2$ agrees
with `beamII` and is $C^1$. -/
theorem contDiffOn_one_beam_case_one (k : ℕ) (hk : 1 ≤ k) :
    ContDiffOn ℝ 1
      (fun x : ℝ ↦ (-1 : ℝ) ^ (k - 1) *
        (if x ≤ Real.pi then (1 / 2 : ℝ) * (x ^ 2 - Real.pi * x)
        else -(1 / 2 : ℝ) * (x ^ 2 - 3 * Real.pi * x + 2 * Real.pi ^ 2)))
      (Set.Icc 0 (2 * Real.pi)) := by
  refine (contDiff_one_beamII (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2)).contDiffOn.congr
    fun x hx ↦ ?_
  have h1 := beam_case_one_eq hk hx
  have h2 : HasOneSidedSum
      (fun n : ℕ ↦
        beamTermI (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x n +
          beamTermII (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x n)
      (beamII (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x) := by
    have hI (n : ℕ) : beamTermI (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x n = 0 := by
      rw [show ((2 * k - 1 : ℕ) : ℝ) = ((2 * (k - 1) + 1 : ℕ) : ℝ) by
        exact_mod_cast (by omega : 2 * k - 1 = 2 * (k - 1) + 1)]
      exact beamTermI_pi_mul_odd_div_two (k - 1) x n
    simpa [hI, beamII_apply] using
      HasSum.hasOneSidedSum (summable_beamTermII (Real.pi * ((2 * k - 1 : ℕ) : ℝ) / 2) x).hasSum
  exact h1.unique h2

/-- In Lean's totalized real division, `1 / (0 : ℝ) ^ s = 0` for $s \ne 0$, so summing over all
$n \in \mathbb{N}$ automatically drops the $n = 0$ term. -/
theorem inv_zero_sq_totalized :
    (1 : ℝ) / (0 : ℝ) ^ 2 = 0 ∧
    (∀ n : ℕ, (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) ^ 2) ∧
    (∀ s : ℝ, s ≠ 0 → (1 : ℝ) / (0 : ℝ) ^ s = 0) := by
  refine ⟨by norm_num, fun n ↦ ?_, fun s hs ↦ by rw [Real.zero_rpow hs, div_zero]⟩
  by_cases hn : n = 0 <;> simp [hn]

private lemma sum_range_two_mul_even_add_odd (a : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), a n =
      (∑ k ∈ Finset.range M, a (2 * k)) + ∑ k ∈ Finset.range M, a (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- Splitting into even and odd positive integers derives $\sum_{n=1}^\infty n^{-2} = \pi^2 / 6$
directly from `hasSum_one_div_odd_sq` without invoking `hasSum_zeta_two`. -/
theorem hasSum_inv_sq_eq_pi_sq_div_six :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2
  have ha_eq : a = fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := funext fun n ↦ inv_zero_sq_totalized.2.1 n
  have ha_sum : Summable a := by
    rw [ha_eq]; exact Real.summable_one_div_nat_pow.mpr one_lt_two
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hLHS : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * M), a n) atTop (𝓝 (∑' n : ℕ, a n)) :=
    ha_sum.hasSum.tendsto_sum_nat.comp htwo
  have hev_fn (k : ℕ) : a (2 * k) = (1 / 4 : ℝ) * a k := by
    by_cases hk : k = 0
    · simp [a, hk]
    · have h2k : 2 * k ≠ 0 := by omega
      simp only [a, hk, h2k, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hodd_fn (k : ℕ) : a (2 * k + 1) = 1 / ((2 * k + 1 : ℝ) ^ 2) := by
    have h2k : 2 * k + 1 ≠ 0 := by omega
    simp only [a, h2k, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hRHS : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * M), a n) atTop
      (𝓝 ((1 / 4 : ℝ) * (∑' n : ℕ, a n) + Real.pi ^ 2 / 8)) := by
    simp_rw [sum_range_two_mul_even_add_odd, hev_fn, ← Finset.mul_sum, hodd_fn]
    exact (ha_sum.hasSum.tendsto_sum_nat.const_mul (1 / 4 : ℝ)).add
      hasSum_one_div_odd_sq.tendsto_sum_nat
  have htsum_eq : ∑' n : ℕ, a n = (1 / 4 : ℝ) * (∑' n : ℕ, a n) + Real.pi ^ 2 / 8 :=
    tendsto_nhds_unique hLHS hRHS
  have htsum_val : ∑' n : ℕ, a n = Real.pi ^ 2 / 6 := by linarith
  exact htsum_val ▸ ha_sum.hasSum

/-- Positive-integer `ℕ+` form of the Basel sum: $\sum_{n \in \mathbb{N}^+} n^{-2} = \pi^2 / 6$.
-/
theorem hasSum_pnat_inv_sq : HasSum (fun n : ℕ+ ↦ 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h0 : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_inv_sq_eq_pi_sq_div_six
    simpa [Finset.sum_range_one] using h.congr_fun fun n ↦ by simp
  rw [← Equiv.hasSum_iff Equiv.pnatEquivNat.symm]
  simpa [Function.comp_def] using h0

/-- Evaluation $\zeta(2) = \pi^2 / 6$ deduced directly from `hasSum_inv_sq_eq_pi_sq_div_six` and
`zeta_nat_eq_tsum_of_gt_one`. -/
theorem riemannZeta_two_eq_pi_sq_div_six :
    riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 ∧ (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have hR : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
    hasSum_inv_sq_eq_pi_sq_div_six.congr_fun fun n ↦ (inv_zero_sq_totalized.2.1 n).symm
  have hC : HasSum (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2) (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    simpa using (Complex.ofRealCLM.hasSum hR)
  have hzeta : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    have hz := zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 2)
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, hz, hC.tsum_eq]
    push_cast; rfl
  exact ⟨hzeta, by rw [hzeta]; norm_cast⟩

/-! ### 2. Case 2: $t^* = \pi / 3$, `(2.22)`–`(2.23)` -/

private def zeta6 : ℂ :=
  (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma zeta6_pow_eq :
    zeta6 ^ 2 = zeta6 - 1 ∧ zeta6 ^ 3 = -1 ∧ zeta6 ^ 4 = -zeta6 ∧
      zeta6 ^ 5 = 1 - zeta6 ∧ zeta6 ^ 6 = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : zeta6 ^ 2 = zeta6 - 1 := by
    rw [zeta6]
    calc
      ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2
        = 1 / 4 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I +
            (1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by
          push_cast; ring
      _ = 1 / 4 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I + (1 / 4 : ℂ) * 3 * (-1) := by
          rw [hsq3, Complex.I_sq]
      _ = ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) - 1 := by ring
  have h3 : zeta6 ^ 3 = -1 := by
    calc
      zeta6 ^ 3 = zeta6 ^ 2 * zeta6 := by ring
      _ = (zeta6 - 1) * zeta6 := by rw [h2]
      _ = zeta6 ^ 2 - zeta6 := by ring
      _ = (zeta6 - 1) - zeta6 := by rw [h2]
      _ = -1 := by ring
  have h4 : zeta6 ^ 4 = -zeta6 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3]; ring
  have h5 : zeta6 ^ 5 = 1 - zeta6 := by
    calc
      zeta6 ^ 5 = zeta6 ^ 4 * zeta6 := by ring
      _ = -zeta6 * zeta6 := by rw [h4]
      _ = -(zeta6 ^ 2) := by ring
      _ = -(zeta6 - 1) := by rw [h2]
      _ = 1 - zeta6 := by ring
  have h6 : zeta6 ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3]; norm_num
  exact ⟨h2, h3, h4, h5, h6⟩

private lemma cexp_I_pi_mul_div_three (m : ℕ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 3) = zeta6 ^ (m % 6) := by
  have hζ1 : Complex.exp (Complex.I * (Real.pi : ℂ) / 3) = zeta6 := by
    rw [show Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three, zeta6]
    push_cast; ring
  have hζ6 : zeta6 ^ 6 = 1 := zeta6_pow_eq.2.2.2.2
  rw [show Complex.I * (Real.pi : ℂ) * (m : ℂ) / 3 =
      (m : ℂ) * (Complex.I * (Real.pi : ℂ) / 3) by ring,
    Complex.exp_nat_mul, hζ1]
  conv_lhs => rw [← Nat.div_add_mod m 6]
  rw [pow_add, pow_mul, hζ6, one_pow, one_mul]

private lemma cos_sq_pi_div_three (r : ℕ) (hr : r < 6) :
    Real.cos ((r : ℝ) ^ 2 * (Real.pi / 3)) =
      if r = 0 then 1 else if r = 3 then -1 else if r = 1 ∨ r = 5 then 1 / 2 else -(1 / 2) := by
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp [Real.cos_pi_div_three]
  · push_cast
    rw [show (2 : ℝ) ^ 2 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · push_cast
    rw [show (3 : ℝ) ^ 2 * (Real.pi / 3) = Real.pi + (1 : ℕ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_nat_mul_two_pi]; norm_num
  · push_cast
    rw [show (4 : ℝ) ^ 2 * (Real.pi / 3) =
      (Real.pi / 3 + Real.pi) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · push_cast
    rw [show (5 : ℝ) ^ 2 * (Real.pi / 3) =
      Real.pi / 3 + (4 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_three]; norm_num

private lemma sin_sq_pi_div_three (r : ℕ) (hr : r < 6) :
    Real.sin ((r : ℝ) ^ 2 * (Real.pi / 3)) =
      if r = 0 ∨ r = 3 then 0 else if r = 1 ∨ r = 5 then Real.sqrt 3 / 2
      else -(Real.sqrt 3 / 2) := by
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp [Real.sin_pi_div_three]
  · push_cast
    rw [show (2 : ℝ) ^ 2 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]; norm_num
  · push_cast
    rw [show (3 : ℝ) ^ 2 * (Real.pi / 3) = (3 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]; norm_num
  · push_cast
    rw [show (4 : ℝ) ^ 2 * (Real.pi / 3) =
      (Real.pi / 3 + Real.pi) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]; norm_num
  · push_cast
    rw [show (5 : ℝ) ^ 2 * (Real.pi / 3) =
      Real.pi / 3 + (4 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three]; norm_num

private lemma revCos_one_three (j : ℕ) (hj : j < 6) :
    ((2 * (3 : ℂ))⁻¹ *
        ∑ r ∈ Finset.range (2 * 3),
          (Real.cos ((r : ℝ) ^ 2 * (Real.pi * (1 : ℝ) / 3)) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / 3)) =
      if j = 1 ∨ j = 5 then (1 / 2 : ℂ) else 0 := by
  rw [show 2 * 3 = 6 by rfl]
  simp only [mul_one]
  have hr_sum :
      ∑ r ∈ Finset.range 6,
          (Real.cos ((r : ℝ) ^ 2 * (Real.pi / 3)) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / 3) =
        1 + (1 / 2 : ℂ) * zeta6 ^ (j % 6) - (1 / 2 : ℂ) * zeta6 ^ (2 * j % 6) -
          zeta6 ^ (3 * j % 6) - (1 / 2 : ℂ) * zeta6 ^ (4 * j % 6) +
          (1 / 2 : ℂ) * zeta6 ^ (5 * j % 6) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    rw [cos_sq_pi_div_three 0 (by decide), cos_sq_pi_div_three 1 (by decide),
      cos_sq_pi_div_three 2 (by decide), cos_sq_pi_div_three 3 (by decide),
      cos_sq_pi_div_three 4 (by decide), cos_sq_pi_div_three 5 (by decide)]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceEqDiff, ↓reduceIte,
      or_self, or_true, true_or]
    rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 0 / 3 = 0 by ring, Complex.exp_zero,
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 1 / 3 =
        Complex.I * (Real.pi : ℂ) * (j : ℂ) / 3 by ring, cexp_I_pi_mul_div_three j,
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 2 / 3 =
        Complex.I * (Real.pi : ℂ) * ((2 * j : ℕ) : ℂ) / 3 by push_cast; ring,
      cexp_I_pi_mul_div_three (2 * j),
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 3 / 3 =
        Complex.I * (Real.pi : ℂ) * ((3 * j : ℕ) : ℂ) / 3 by push_cast; ring,
      cexp_I_pi_mul_div_three (3 * j),
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 4 / 3 =
        Complex.I * (Real.pi : ℂ) * ((4 * j : ℕ) : ℂ) / 3 by push_cast; ring,
      cexp_I_pi_mul_div_three (4 * j),
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 5 / 3 =
        Complex.I * (Real.pi : ℂ) * ((5 * j : ℕ) : ℂ) / 3 by push_cast; ring,
      cexp_I_pi_mul_div_three (5 * j)]
    push_cast; ring
  rw [hr_sum]
  obtain ⟨h2, h3, h4, h5, _⟩ := zeta6_pow_eq
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Nat.reduceMod, Nat.reduceEqDiff, or_self, or_true, true_or, ↓reduceIte,
        pow_zero, pow_one, h2, h3, h4, h5]
      ring

private lemma revSin_one_three (j : ℕ) (hj : j < 6) :
    ((2 * (3 : ℂ))⁻¹ *
        ∑ r ∈ Finset.range (2 * 3),
          (Real.sin ((r : ℝ) ^ 2 * (Real.pi * (1 : ℝ) / 3)) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / 3)) =
      if j = 1 ∨ j = 5 then ((Real.sqrt 3 / 6 : ℝ) : ℂ)
      else if j = 3 then -((Real.sqrt 3 / 3 : ℝ) : ℂ) else 0 := by
  rw [show 2 * 3 = 6 by rfl]
  simp only [mul_one]
  have hr_sum :
      ∑ r ∈ Finset.range 6,
          (Real.sin ((r : ℝ) ^ 2 * (Real.pi / 3)) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / 3) =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
          (zeta6 ^ (j % 6) - zeta6 ^ (2 * j % 6) - zeta6 ^ (4 * j % 6) +
            zeta6 ^ (5 * j % 6)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    rw [sin_sq_pi_div_three 0 (by decide), sin_sq_pi_div_three 1 (by decide),
      sin_sq_pi_div_three 2 (by decide), sin_sq_pi_div_three 3 (by decide),
      sin_sq_pi_div_three 4 (by decide), sin_sq_pi_div_three 5 (by decide)]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceEqDiff, ↓reduceIte,
      or_self, or_true, true_or, Complex.ofReal_zero, zero_mul]
    rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 1 / 3 =
        Complex.I * (Real.pi : ℂ) * (j : ℂ) / 3 by ring, cexp_I_pi_mul_div_three j,
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 2 / 3 =
        Complex.I * (Real.pi : ℂ) * ((2 * j : ℕ) : ℂ) / 3 by push_cast; ring,
      cexp_I_pi_mul_div_three (2 * j),
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 4 / 3 =
        Complex.I * (Real.pi : ℂ) * ((4 * j : ℕ) : ℂ) / 3 by push_cast; ring,
      cexp_I_pi_mul_div_three (4 * j),
      show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 5 / 3 =
        Complex.I * (Real.pi : ℂ) * ((5 * j : ℕ) : ℂ) / 3 by push_cast; ring,
      cexp_I_pi_mul_div_three (5 * j)]
    push_cast; ring
  rw [hr_sum]
  obtain ⟨h2, h3, h4, h5, _⟩ := zeta6_pow_eq
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Nat.reduceMod, Nat.reduceEqDiff, or_self, or_true, true_or, ↓reduceIte,
        pow_zero, pow_one, h2, h3, h4, h5]
      push_cast; ring

/-- Exact cosine box coefficients $a_{j_0}(1/3)$ for $t^* = \pi / 3$:
$(0, -1, 0, 0, 1, 0)$. -/
theorem stepCosCoeff_pi_div_three (j₀ : ℕ) (hj₀ : j₀ < 6) :
    stepCosCoeff 2 1 3 j₀ = if j₀ = 1 then -1 else if j₀ = 4 then 1 else 0 := by
  have hrew : ∀ j : ℕ, j < 6 →
      cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) (1 : ℤ) 3 j =
        if j = 1 ∨ j = 5 then (1 / 2 : ℂ) else 0 := fun j hj ↦ by
    rw [cosRevivalCoeff_apply]
    simpa using revCos_one_three j hj
  rw [stepCosCoeff_def]
  dsimp only
  rw [show 2 * 3 = 6 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_one]
  simp_rw [hrew 0 (by decide), hrew 1 (by decide), hrew 2 (by decide),
    hrew 3 (by decide), hrew 4 (by decide), hrew 5 (by decide)]
  rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 ∨ j₀ = 4 ∨ j₀ = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Exact even-order sine box coefficients $b_{j_0}(1/3)$ for $t^* = \pi / 3$:
$(-\sqrt{3}/3, -2\sqrt{3}/3, -\sqrt{3}/3, \sqrt{3}/3, 2\sqrt{3}/3, \sqrt{3}/3)$. -/
theorem stepSinEvenCoeff_pi_div_three (j₀ : ℕ) (hj₀ : j₀ < 6) :
    stepSinEvenCoeff 2 1 3 j₀ =
      if j₀ = 1 then -(2 * Real.sqrt 3 / 3)
      else if j₀ = 4 then 2 * Real.sqrt 3 / 3
      else if j₀ ≤ 2 then -(Real.sqrt 3 / 3)
      else Real.sqrt 3 / 3 := by
  have hrew : ∀ j : ℕ, j < 6 →
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) (1 : ℤ) 3 j =
        if j = 1 ∨ j = 5 then ((Real.sqrt 3 / 6 : ℝ) : ℂ)
        else if j = 3 then -((Real.sqrt 3 / 3 : ℝ) : ℂ) else 0 := fun j hj ↦ by
    rw [sinRevivalCoeff_apply]
    simpa using revSin_one_three j hj
  rw [stepSinEvenCoeff_def]
  dsimp only
  rw [show 2 * 3 = 6 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_one]
  simp_rw [hrew 0 (by decide), hrew 1 (by decide), hrew 2 (by decide),
    hrew 3 (by decide), hrew 4 (by decide), hrew 5 (by decide)]
  have hle : (3 ≤ 5) ∧ (3 ≤ 4) ∧ (3 ≤ 3) ∧ ¬(3 ≤ 2) ∧ ¬(3 ≤ 1) ∧ ¬(3 ≤ 0) := by decide
  rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 ∨ j₀ = 4 ∨ j₀ = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [hle.1, hle.2.1, hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2.1, hle.2.2.2.2.2,
        Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, or_true, true_or, ↓reduceIte]
      norm_num
      ring

private lemma beamHIntegral_pi_div_three {j₀ : ℕ} (hj₀ : j₀ < 6) {x : ℝ}
    (hx : x ∈ Set.Icc (Real.pi * (j₀ : ℝ) / 3) (Real.pi * ((j₀ : ℝ) + 1) / 3)) :
    beamHIntegral 3 (stepSinEvenCoeff 2 1 3) x =
      if j₀ = 0 then -(Real.sqrt 3 / 6) * x ^ 2
      else if j₀ = 1 then -(Real.sqrt 3 / 3) * (x ^ 2 - (Real.pi / 3) * x + Real.pi ^ 2 / 18)
      else if j₀ = 2 then -(Real.sqrt 3 / 6) * (x ^ 2 + (2 * Real.pi / 3) * x - Real.pi ^ 2 / 3)
      else if j₀ = 3 then (Real.sqrt 3 / 6) * (x ^ 2 - (14 * Real.pi / 3) * x + 7 * Real.pi ^ 2 / 3)
      else if j₀ = 4 then
        (Real.sqrt 3 / 3) * (x ^ 2 - (11 * Real.pi / 3) * x + 37 * Real.pi ^ 2 / 18)
      else (Real.sqrt 3 / 6) * (x ^ 2 - 4 * Real.pi * x + 4 * Real.pi ^ 2 / 3) := by
  have hb0 := stepSinEvenCoeff_pi_div_three 0 (by decide)
  have hb1 := stepSinEvenCoeff_pi_div_three 1 (by decide)
  have hb2 := stepSinEvenCoeff_pi_div_three 2 (by decide)
  have hb3 := stepSinEvenCoeff_pi_div_three 3 (by decide)
  have hb4 := stepSinEvenCoeff_pi_div_three 4 (by decide)
  have hb5 := stepSinEvenCoeff_pi_div_three 5 (by decide)
  simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at hb0 hb1 hb2 hb3 hb4 hb5
  rw [beamHIntegral_eq_branch (by decide : 0 < 3) (by omega : j₀ < 2 * 3) _
    (by simpa [Nat.cast_ofNat] using hx)]
  rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 ∨ j₀ = 4 ∨ j₀ = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, hb0]; ring
  · simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, beamHLinearCoeff_apply, beamHConstCoeff_apply,
      Finset.range_one, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, hb0, hb1]
    norm_num; ring
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, beamHLinearCoeff_apply, beamHConstCoeff_apply,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      show Finset.Ico 1 2 = {1} by decide, hb0, hb1, hb2]
    norm_num; ring
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, beamHLinearCoeff_apply, beamHConstCoeff_apply,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      show Finset.Ico 1 3 = {1, 2} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), hb0, hb1, hb2, hb3]
    norm_num; ring
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, beamHLinearCoeff_apply, beamHConstCoeff_apply,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      show Finset.Ico 1 4 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), hb0, hb1, hb2, hb3, hb4]
    norm_num; ring
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, beamHLinearCoeff_apply, beamHConstCoeff_apply,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      show Finset.Ico 1 5 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), hb0, hb1, hb2, hb3, hb4, hb5]
    norm_num; ring

/-- Exact slope $C(\pi/3)$ and odd-square Riemann-type exponential sum
$\sum_{n=0}^\infty \frac{\sin((2n+1)^2 \pi/3)}{(2n+1)^2} = \frac{\sqrt{3} \pi^2}{18}$. -/
theorem beamSlopeC_pi_div_three :
    beamSlopeC (Real.pi / 3) = -(2 * Real.sqrt 3 * Real.pi / 9) ∧
    HasSum
      (fun n : ℕ ↦
        Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 3)) / ((2 * n + 1 : ℕ) : ℝ) ^ 2)
      (Real.sqrt 3 * Real.pi ^ 2 / 18) := by
  have hx2pi : (2 * Real.pi : ℝ) ∈ Set.Icc (Real.pi * ((5 : ℕ) : ℝ) / 3)
      (Real.pi * (((5 : ℕ) : ℝ) + 1) / 3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx_mem : (2 * Real.pi : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  have hII := beamII_eq_sub_beamHIntegral_add_slope 1 (by decide : 0 < 3) hx_mem
  rw [Nat.cast_one, Nat.cast_ofNat, show Real.pi * 1 / 3 = Real.pi / 3 by ring, beamII_at_two_pi,
    beamHIntegral_pi_div_three (by decide : 5 < 6) hx2pi] at hII
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hII
  have hC : beamSlopeC (Real.pi / 3) = -(2 * Real.sqrt 3 * Real.pi / 9) := by
    have hmul : beamSlopeC (Real.pi / 3) * (2 * Real.pi) =
        -(4 * Real.sqrt 3 * Real.pi ^ 2 / 9) := by linarith
    have hdiv := congr_arg (· / (2 * Real.pi)) hmul
    rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] at hdiv
    rw [hdiv]; field_simp [Real.pi_pos.ne']; ring
  have htsum :
      ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 3)) /
          ((2 * n + 1 : ℕ) : ℝ) ^ 2 =
        Real.sqrt 3 * Real.pi ^ 2 / 18 := by
    have hC' := hC
    rw [beamSlopeC_apply] at hC'
    have h4pi : -(4 / Real.pi) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (by norm_num) Real.pi_pos.ne')
    refine mul_left_cancel₀ h4pi ?_
    rw [hC']; field_simp [Real.pi_pos.ne']; ring
  exact ⟨hC, htsum ▸ (summable_beamSlopeC_term (Real.pi / 3)).hasSum⟩

private lemma hasOneSidedSum_congr_right {a : ℕ → ℝ} {S₁ S₂ : ℝ} (h : HasOneSidedSum a S₁)
    (heq : S₁ = S₂) : HasOneSidedSum a S₂ :=
  heq ▸ h

/-- Explicit 6-branch piecewise parabolic solution profile at $t^* = \pi / 3$ on each open
subinterval $(\pi j_0 / 3, \pi (j_0 + 1) / 3)$ ($0 \le j_0 < 6$). -/
theorem beam_case_two_eq {j₀ : ℕ} (hj₀ : j₀ < 6) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / 3) (Real.pi * ((j₀ : ℝ) + 1) / 3)) :
    HasOneSidedSum
      (fun n : ℕ ↦ beamTermI (Real.pi / 3) x n + beamTermII (Real.pi / 3) x n)
      (if j₀ = 0 then (Real.sqrt 3 / 6) * (x ^ 2 - (4 * Real.pi / 3) * x)
      else if j₀ = 1 then (Real.sqrt 3 / 3) * (x ^ 2 - Real.pi * x + Real.pi ^ 2 / 18) - 1
      else if j₀ = 2 then (Real.sqrt 3 / 6) * (x ^ 2 - (2 * Real.pi / 3) * x - Real.pi ^ 2 / 3)
      else if j₀ = 3 then
        -(Real.sqrt 3 / 6) * (x ^ 2 - (10 * Real.pi / 3) * x + 7 * Real.pi ^ 2 / 3)
      else if j₀ = 4 then
        -(Real.sqrt 3 / 3) * (x ^ 2 - 3 * Real.pi * x + 37 * Real.pi ^ 2 / 18) + 1
      else -(Real.sqrt 3 / 6) * (x ^ 2 - (8 * Real.pi / 3) * x + 4 * Real.pi ^ 2 / 3)) := by
  have hx_Icc : x ∈ Set.Icc 0 (2 * Real.pi) := by
    have hj6 : (j₀ : ℝ) + 1 ≤ 6 := by exact_mod_cast (by omega : j₀ + 1 ≤ 6)
    have hle : Real.pi * ((j₀ : ℝ) + 1) / 3 ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
    exact ⟨le_trans (by positivity) hx.1.le, hx.2.le.trans hle⟩
  have hthm := thm_beam 1 (by decide : 0 < 3) (by omega : j₀ < 2 * 3)
    (by simpa [Nat.cast_ofNat] using hx)
  rw [Nat.cast_one, Nat.cast_ofNat, show Real.pi * 1 / 3 = Real.pi / 3 by ring] at hthm
  rw [sum_mul_boxFun_eq (by omega : j₀ < 2 * 3) _ ⟨hx.1.le, hx.2⟩,
    ← beamHIntegral_eq_beamH (by decide : 0 < 3) _ hx_Icc,
    beamHIntegral_pi_div_three hj₀ ⟨hx.1.le, hx.2.le⟩,
    stepCosCoeff_pi_div_three j₀ hj₀, beamSlopeC_pi_div_three.1] at hthm
  rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 ∨ j₀ = 4 ∨ j₀ = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hthm ⊢
    exact hasOneSidedSum_congr_right hthm (by ring)

/-! ### 3. Remark 2.8 (`\label{beam}`) and Unequal Initial Data (`fkoqy.tex:636-645`) -/

/-- For even $q = 2$ at $p = 1$, the box coefficients satisfy $b_0 = b_1$ and $b_2 = b_3$,
producing larger regions of constancy across adjacent subintervals. -/
theorem remark_beam_even_q_adjacent :
    stepSinEvenCoeff 2 1 2 0 = stepSinEvenCoeff 2 1 2 1 ∧
    stepSinEvenCoeff 2 1 2 2 = stepSinEvenCoeff 2 1 2 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := stepSinEvenCoeff_case_one (k := 1) le_rfl
  simp only [Nat.sub_self, pow_one, pow_zero] at h0 h1 h2 h3
  exact ⟨by rw [h0, h1], by rw [h2, h3]⟩

/-- At $t^* = \pi/2$ ($q = 2$), the even-sine series equals $-1$ on both $(0, \pi/2)$ and
$(\pi/2, \pi)$, and $+1$ on both $(\pi, 3\pi/2)$ and $(3\pi/2, 2\pi)$. -/
theorem remark_beam_even_q_constant_on_halves :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi,
      HasOneSidedSum (fun n : ℕ ↦ -(4 / Real.pi) *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 2)) / (2 * n + 1 : ℝ)) *
        Real.sin ((2 * n + 1 : ℝ) * x)) (-1)) ∧
    (∀ x ∈ Set.Ioo Real.pi (3 * Real.pi / 2) ∪ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      HasOneSidedSum (fun n : ℕ ↦ -(4 / Real.pi) *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 2)) / (2 * n + 1 : ℝ)) *
        Real.sin ((2 * n + 1 : ℝ) * x)) 1) := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := stepSinEvenCoeff_case_one (k := 1) le_rfl
  simp only [Nat.sub_self, pow_one, pow_zero] at hb0 hb1 hb2 hb3
  have hpi2 : Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi / 2 := by
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  have hpi1 : Real.pi * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by
    simp only [Nat.cast_ofNat]; ring
  have hpi32 : Real.pi * ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 3 * Real.pi / 2 := by
    simp only [Nat.cast_ofNat]; ring
  have hpi2p : Real.pi * ((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 2 * Real.pi := by
    simp only [Nat.cast_ofNat]; ring
  constructor
  · intro x hx
    rcases hx with hx | hx
    · have hxIoo : x ∈ Set.Ioo (Real.pi * ((0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
          (Real.pi * (((0 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
        simpa using hx
      have h := beam_le1_sin_even (N := 2) (by decide) even_two 1 (by decide : 0 < 2)
        (by decide : 0 < 2 * 2) hxIoo
      rw [sum_mul_boxFun_eq (by decide : 0 < 2 * 2) _ ⟨hxIoo.1.le, hxIoo.2⟩, hb0] at h
      simpa using h
    · have hxIoo : x ∈ Set.Ioo (Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
          (Real.pi * (((1 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
        rw [show (((1 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, hpi2, hpi1]
        exact hx
      have h := beam_le1_sin_even (N := 2) (by decide) even_two 1 (by decide : 0 < 2)
        (by decide : 1 < 2 * 2) hxIoo
      rw [sum_mul_boxFun_eq (by decide : 1 < 2 * 2) _ ⟨hxIoo.1.le, hxIoo.2⟩, hb1] at h
      simpa using h
  · intro x hx
    rcases hx with hx | hx
    · have hxIoo : x ∈ Set.Ioo (Real.pi * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
          (Real.pi * (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
        rw [show (((2 : ℕ) : ℝ) + 1) = ((3 : ℕ) : ℝ) by norm_num, hpi1, hpi32]
        exact hx
      have h := beam_le1_sin_even (N := 2) (by decide) even_two 1 (by decide : 0 < 2)
        (by decide : 2 < 2 * 2) hxIoo
      rw [sum_mul_boxFun_eq (by decide : 2 < 2 * 2) _ ⟨hxIoo.1.le, hxIoo.2⟩, hb2] at h
      simpa using h
    · have hxIoo : x ∈ Set.Ioo (Real.pi * ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
          (Real.pi * (((3 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
        rw [show (((3 : ℕ) : ℝ) + 1) = ((4 : ℕ) : ℝ) by norm_num, hpi32, hpi2p]
        exact hx
      have h := beam_le1_sin_even (N := 2) (by decide) even_two 1 (by decide : 0 < 2)
        (by decide : 3 < 2 * 2) hxIoo
      rw [sum_mul_boxFun_eq (by decide : 3 < 2 * 2) _ ⟨hxIoo.1.le, hxIoo.2⟩, hb3] at h
      simpa using h

private lemma symmFourierPartialSum_stepDatum_cos_eq (t : ℝ) (M : ℕ) (x : ℝ) :
    symmFourierPartialSum
        (fun k : ℤ ↦ periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
          (Real.cos ((k : ℝ) ^ 2 * t) : ℂ)) (2 * M) x =
      ((∑ n ∈ Finset.range M, beamTermI t x n : ℝ) : ℂ) := by
  have hev (m : ℤ) : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) (2 * m) = 0 := by
    rw [periodicFourierCoeff_stepDatum]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, by omega⟩ h
  have hodd (m : ℤ) : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) (2 * m + 1) =
      2 * Complex.I / (Real.pi * ((2 * m + 1 : ℤ) : ℂ)) := by
    rw [periodicFourierCoeff_stepDatum]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨m, rfl⟩)
  induction M with
  | zero => simp [symmFourierPartialSum_apply, periodicFourierCoeff_stepDatum]
  | succ M ih =>
      rw [Finset.sum_range_succ, Complex.ofReal_add, ← ih]; simp only [symmFourierPartialSum_apply]
      have hset : Finset.Icc (-((2 * (M + 1) : ℕ) : ℤ)) ((2 * (M + 1) : ℕ) : ℤ) =
          insert (2 * (M + 1 : ℤ)) (insert (2 * (-(M + 1 : ℤ))) (insert (2 * (M : ℤ) + 1)
            (insert (-(2 * (M : ℤ) + 1))
              (Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ))))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset]
      repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
      rw [hev, hev, hodd, show -(2 * (M : ℤ) + 1) = 2 * (-(M : ℤ) - 1) + 1 by ring, hodd]
      simp only [zero_mul, zero_add]
      let mC : ℂ := 2 * (M : ℂ) + 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hmC : mC ≠ 0 := by dsimp [mC]; exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
      rw [show ((2 * (M : ℤ) + 1 : ℤ) : ℂ) = mC by dsimp [mC]; push_cast; rfl,
        show ((2 * (-(M : ℤ) - 1) + 1 : ℤ) : ℂ) = -mC by dsimp [mC]; push_cast; ring]
      have hcos_neg : Real.cos (((2 * (-(M : ℤ) - 1) + 1 : ℤ) : ℝ) ^ 2 * t) =
          Real.cos (((2 * M + 1 : ℕ) : ℝ) ^ 2 * t) := by
        rw [show ((2 * (-(M : ℤ) - 1) + 1 : ℤ) : ℝ) = -((2 * M + 1 : ℕ) : ℝ) by
          push_cast; ring, neg_sq]
      have hcos_pos : Real.cos (((2 * (M : ℤ) + 1 : ℤ) : ℝ) ^ 2 * t) =
          Real.cos (((2 * M + 1 : ℕ) : ℝ) ^ 2 * t) := by push_cast; rfl
      have hdiff : (2 * Complex.I / (Real.pi * mC) *
            (Real.cos (((2 * M + 1 : ℕ) : ℝ) ^ 2 * t) : ℂ)) *
            Complex.exp (Complex.I * mC * (x : ℂ)) +
          (2 * Complex.I / (Real.pi * -mC) *
            (Real.cos (((2 * M + 1 : ℕ) : ℝ) ^ 2 * t) : ℂ)) *
            Complex.exp (Complex.I * -mC * (x : ℂ)) = (beamTermI t x M : ℂ) := by
        have hexp : Complex.exp (Complex.I * mC * (x : ℂ)) -
            Complex.exp (Complex.I * (-mC) * (x : ℂ)) =
            2 * Complex.I * (Real.sin (((2 * M + 1 : ℕ) : ℝ) * x) : ℂ) := by
          rw [show Complex.I * mC * (x : ℂ) =
                ((((2 * M + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by
                dsimp [mC]; push_cast; ring,
            show Complex.I * (-mC) * (x : ℂ) =
                ((-(((2 * M + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I by
                dsimp [mC]; push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        have hcomb : (2 * Complex.I / (Real.pi * mC) *
              (Real.cos (((2 * M + 1 : ℕ) : ℝ) ^ 2 * t) : ℂ)) *
              Complex.exp (Complex.I * mC * (x : ℂ)) +
            (2 * Complex.I / (Real.pi * -mC) *
              (Real.cos (((2 * M + 1 : ℕ) : ℝ) ^ 2 * t) : ℂ)) *
              Complex.exp (Complex.I * -mC * (x : ℂ)) =
            (2 * Complex.I / (Real.pi * mC) *
              (Real.cos (((2 * M + 1 : ℕ) : ℝ) ^ 2 * t) : ℂ)) *
              (Complex.exp (Complex.I * mC * (x : ℂ)) -
                Complex.exp (Complex.I * (-mC) * (x : ℂ))) := by ring
        rw [hcomb, hexp, beamTermI_apply,
          show (2 * (M : ℝ) + 1) = ((2 * M + 1 : ℕ) : ℝ) by push_cast; rfl]
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
        rw [show (((2 * M + 1 : ℕ) : ℝ) : ℂ) = mC by dsimp [mC]; push_cast; rfl]
        field_simp [hpi, hmC]
        rw [Complex.I_sq]; ring
      rw [hcos_neg, hcos_pos]
      linear_combination hdiff

/-- When $f = \sigma, g = 0$, the solution is $\mathrm{I}(t, x)$, which retains dispersive
quantization at generic rational times and vanishes identically at $t_k^0 = \pi(2k + 1)/2$
(in particular at $t = \pi / 2$). -/
theorem beam_solution_vanishes_f_step_g_zero (k : ℕ) (x : ℝ) :
    (∀ n : ℕ, beamTermI (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2) x n = 0) ∧
    HasOneSidedSum (fun n : ℕ ↦ beamTermI (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2) x n) 0 ∧
    HasOneSidedSum (fun n : ℕ ↦ beamTermI (Real.pi / 2) x n) 0 := by
  have hk0 (n : ℕ) := beamTermI_pi_mul_odd_div_two k x n
  have hpi2 (n : ℕ) : beamTermI (Real.pi / 2) x n = 0 := by
    simpa using beamTermI_pi_mul_odd_div_two 0 x n
  refine ⟨hk0, (hasOneSidedSum_iff _ _).mpr ?_, (hasOneSidedSum_iff _ _).mpr ?_⟩
  · have hk_all : ∀ n : ℕ, beamTermI (Real.pi * (2 * (k : ℝ) + 1) / 2) x n = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hk0
    simp [hk_all]
  · simp [hpi2]

/-- When $f = 0, g = \sigma$, the solution reduces to `beamII t`, retaining a $C^1$ spatial
profile for every $t \in \mathbb{R}$. -/
theorem beam_solution_f_zero_g_step_contDiff (t : ℝ) :
    ContDiff ℝ 1 (beamII t) ∧ ∀ x : ℝ, HasOneSidedSum (beamTermII t x) (beamII t x) :=
  ⟨contDiff_one_beamII t, fun x ↦ by
    rw [beamII_apply]; exact HasSum.hasOneSidedSum (summable_beamTermII t x).hasSum⟩

private lemma hasSymmFourierSum_unitStep_cos_eq (t : ℝ) (M : ℕ) (x : ℝ) :
    symmFourierPartialSum
        (fun k : ℤ ↦ periodicFourierCoeff (fun y ↦ (unitStepDatum y : ℂ)) k *
          (Real.cos ((k : ℝ) ^ 2 * t) : ℂ)) (2 * M) x =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * ((∑ n ∈ Finset.range M, beamTermI t x n : ℝ) : ℂ) := by
  have hrel (k : ℤ) : periodicFourierCoeff (fun y ↦ (unitStepDatum y : ℂ)) k *
      (Real.cos ((k : ℝ) ^ 2 * t) : ℂ) =
        (if k = 0 then (1 / 2 : ℂ) else 0) +
          (1 / 2 : ℂ) * (periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
            (Real.cos ((k : ℝ) ^ 2 * t) : ℂ)) := by
    rw [periodicFourierCoeff_unitStepDatum, periodicFourierCoeff_stepDatum]
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hev : Even k
      · simp [hk0, hev]
      · simp [hk0, hev]; ring
  rw [symmFourierPartialSum_apply]
  simp_rw [hrel, add_mul, Finset.sum_add_distrib]
  have h0 : ∑ k ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      (if k = 0 then (1 / 2 : ℂ) else 0) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      (1 / 2 : ℂ) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0
  rw [h0]
  have hstep : ∑ k ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      ((1 / 2 : ℂ) * (periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
        (Real.cos ((k : ℝ) ^ 2 * t) : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      (1 / 2 : ℂ) * symmFourierPartialSum (fun k : ℤ ↦
        periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
          (Real.cos ((k : ℝ) ^ 2 * t) : ℂ)) (2 * M) x := by
    rw [symmFourierPartialSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hstep, ← symmFourierPartialSum_stepDatum_cos_eq t M x]

private lemma hasSymmFourierSum_beamII (t x : ℝ) :
    HasSymmFourierSum
      (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
        periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
          (Real.sin ((k : ℝ) ^ 2 * t) : ℂ) / (k : ℂ) ^ 2)
      x (beamII t x : ℂ) := by
  have hpart (M : ℕ) :
      symmFourierPartialSum
          (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
            periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
              (Real.sin ((k : ℝ) ^ 2 * t) : ℂ) / (k : ℂ) ^ 2) M x =
        ((∑ n ∈ Finset.range ((M + 1) / 2), beamTermII t x n : ℝ) : ℂ) := by
    induction M with
    | zero => simp [symmFourierPartialSum_apply]
    | succ M ih =>
        have hIcc : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
            insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ))
              (Finset.Icc (-((M : ℕ) : ℤ)) ((M : ℕ) : ℤ))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [symmFourierPartialSum_apply, hIcc,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← symmFourierPartialSum_apply,
          ih]
        rcases Nat.even_or_odd (M + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hev1 : Even ((M + 1 : ℕ) : ℤ) := ⟨m, by omega⟩
          have hev2 : Even (-((M + 1 : ℕ) : ℤ)) := ⟨-m, by omega⟩
          have hdiv : (M + 1 + 1) / 2 = (M + 1) / 2 := by omega
          rw [hdiv]
          simp only [show ((M + 1 : ℕ) : ℤ) ≠ 0 by omega,
            show -((M + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte,
            periodicFourierCoeff_stepDatum, hev1, hev2, zero_mul, zero_div, zero_add]
        · have hdiv : (M + 1 + 1) / 2 = (M + 1) / 2 + 1 := by omega
          have hm_eq : (M + 1) / 2 = m := by omega
          rw [hdiv, hm_eq, Finset.sum_range_succ, Complex.ofReal_add]
          have hodd1 : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) ((M + 1 : ℕ) : ℤ) =
              2 * Complex.I / (Real.pi * ((2 * m + 1 : ℕ) : ℂ)) := by
            rw [periodicFourierCoeff_stepDatum, ite_eq_right_iff.mpr (by
              intro h; exact absurd h (Int.not_even_iff_odd.mpr ⟨m, by omega⟩)), Int.cast_natCast,
              show ((M + 1 : ℕ) : ℂ) = ((2 * m + 1 : ℕ) : ℂ) by exact_mod_cast hm]
          have hodd2 : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) (-((M + 1 : ℕ) : ℤ)) =
              -(2 * Complex.I / (Real.pi * ((2 * m + 1 : ℕ) : ℂ))) := by
            rw [periodicFourierCoeff_stepDatum, ite_eq_right_iff.mpr (by
              intro h; exact absurd h (Int.not_even_iff_odd.mpr ⟨-(m : ℤ) - 1, by omega⟩)),
              Int.cast_neg, Int.cast_natCast]
            rw [show ((M + 1 : ℕ) : ℂ) = ((2 * m + 1 : ℕ) : ℂ) by exact_mod_cast hm,
              mul_neg, div_neg]
          let mR : ℝ := (2 * m + 1 : ℕ)
          let mC : ℂ := (mR : ℂ)
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
          have hmC : mC ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [mR]; positivity)
          have hcast : ((M + 1 : ℕ) : ℝ) = mR := by dsimp [mR]; exact_mod_cast hm
          have hcastC : ((M + 1 : ℕ) : ℂ) = mC := by dsimp [mC, mR]; exact_mod_cast hm
          simp only [show ((M + 1 : ℕ) : ℤ) ≠ 0 by omega,
            show -((M + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
            hodd1, hodd2, hcast, hcastC, neg_sq]
          have hexp : Complex.exp (Complex.I * mC * (x : ℂ)) -
              Complex.exp (Complex.I * (-mC) * (x : ℂ)) =
              2 * Complex.I * (Real.sin (mR * x) : ℂ) := by
            rw [show Complex.I * mC * (x : ℂ) = ((mR * x : ℝ) : ℂ) * Complex.I by simp [mC]; ring,
              show Complex.I * (-mC) * (x : ℂ) = ((-(mR * x) : ℝ) : ℂ) * Complex.I by
                simp [mC]; ring,
              Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
            push_cast; ring
          have hpair : 2 * Complex.I / (Real.pi * mC) *
                (Real.sin (mR ^ 2 * t) : ℂ) / mC ^ 2 *
                Complex.exp (Complex.I * mC * (x : ℂ)) +
              -(2 * Complex.I / (Real.pi * mC)) *
                (Real.sin (mR ^ 2 * t) : ℂ) / (-mC) ^ 2 *
                Complex.exp (Complex.I * (-mC) * (x : ℂ)) = (beamTermII t x m : ℂ) := by
            rw [show -(2 * Complex.I / (Real.pi * mC)) * (Real.sin (mR ^ 2 * t) : ℂ) / (-mC) ^ 2 =
                -(2 * Complex.I / (Real.pi * mC) * (Real.sin (mR ^ 2 * t) : ℂ) / mC ^ 2) by
              rw [neg_sq]; ring]
            have hcomb : 2 * Complex.I / (Real.pi * mC) * (Real.sin (mR ^ 2 * t) : ℂ) / mC ^ 2 *
                  Complex.exp (Complex.I * mC * (x : ℂ)) +
                -(2 * Complex.I / (Real.pi * mC) * (Real.sin (mR ^ 2 * t) : ℂ) / mC ^ 2) *
                  Complex.exp (Complex.I * (-mC) * (x : ℂ)) =
                (2 * Complex.I / (Real.pi * mC) * (Real.sin (mR ^ 2 * t) : ℂ) / mC ^ 2) *
                  (Complex.exp (Complex.I * mC * (x : ℂ)) -
                    Complex.exp (Complex.I * (-mC) * (x : ℂ))) := by ring
            rw [hcomb, hexp, beamTermII_apply]
            have hmR : (2 * (m : ℝ) + 1) = mR := by dsimp [mR]; push_cast; ring
            simp only [hmR, show ((2 * m + 1 : ℕ) : ℝ) = mR from rfl,
              Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
              Complex.ofReal_pow]
            rw [show ((mR : ℝ) : ℂ) = mC from rfl]
            field_simp [hpi, hmC]
            rw [Complex.I_sq]; ring
          linear_combination hpair
  rw [hasSymmFourierSum_iff]
  simp_rw [hpart]
  have hdiv : Tendsto (fun M : ℕ ↦ (M + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  rw [beamII_apply]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((summable_beamTermII t x).hasSum.tendsto_sum_nat)).comp hdiv

/-- For unequal step initial data $(f, g) = (\tilde{\sigma}, \sigma)$ at rational times
$t^* = \pi p / q$ ($0 < q$) and on every open subinterval $(\pi j_0 / q, \pi (j_0 + 1) / q)$
($j_0 < 2q$), the solution decomposes via `lemma_revival_representations_cos` + `beamII` and
evaluates explicitly to the quantized piecewise parabolic profile. -/
theorem beam_unequal_unitStep_step_rational (p : ℕ) {q j₀ : ℕ} (hq : 0 < q) (hj₀ : j₀ < 2 * q)
    {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ))) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff (fun y ↦ (unitStepDatum y : ℂ)) k *
            (Real.cos ((k : ℝ) ^ 2 * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) +
          (if k = 0 then (0 : ℂ) else
            periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
              (Real.sin ((k : ℝ) ^ 2 * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) / (k : ℂ) ^ 2))
      x
      ((∑ j ∈ Finset.range (2 * q),
          cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) (p : ℤ) q j *
            dirichletMidpoint (fun y ↦ (unitStepDatum y : ℂ))
              (x - Real.pi * (j : ℝ) / (q : ℝ))) +
        (beamII (Real.pi * (p : ℝ) / (q : ℝ)) x : ℂ)) ∧
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff (fun y ↦ (unitStepDatum y : ℂ)) k *
            (Real.cos ((k : ℝ) ^ 2 * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) +
          (if k = 0 then (0 : ℂ) else
            periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k *
              (Real.sin ((k : ℝ) ^ 2 * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) / (k : ℂ) ^ 2))
      x
      (((1 / 2 + (1 / 2) * stepCosCoeff 2 p q j₀ -
        beamH q (stepSinEvenCoeff 2 p q) x +
        beamSlopeC (Real.pi * (p : ℝ) / (q : ℝ)) * x : ℝ) : ℂ)) := by
  let t : ℝ := Real.pi * (p : ℝ) / (q : ℝ)
  have hper_u : Function.Periodic (fun y : ℝ ↦ (unitStepDatum y : ℂ)) (2 * Real.pi) :=
    fun y ↦ by simp [periodic_unitStepDatum y]
  have hcos := lemma_revival_representations_cos (isIntegralPolynomial_X_pow 2) (p : ℤ) hq hper_u
    boundedVariationOn_complex_unitStepDatum x
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Int.cast_natCast] at hcos
  have hfull := hcos.add (hasSymmFourierSum_beamII t x)
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hI_lim : Tendsto (fun M : ℕ ↦ ((1 / 2 + (1 / 2) * ∑ n ∈ Finset.range M,
        beamTermI t x n : ℝ) : ℂ)) atTop
      (𝓝 (((1 / 2 + (1 / 2) * stepCosCoeff 2 p q j₀ : ℝ) : ℂ))) := by
    have h1 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, beamTermI t x n) atTop
        (𝓝 (stepCosCoeff 2 p q j₀)) := by
      have hb := beam_le1_cos (N := 2) (by decide) p hq hj₀ hx
      rw [sum_mul_boxFun_eq hj₀ _ ⟨hx.1.le, hx.2⟩, hasOneSidedSum_iff] at hb
      simpa only [beamTermI_apply] using hb
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.add (h1.const_mul (1 / 2 : ℝ))))
  have hcos_val :
      (∑ j ∈ Finset.range (2 * q),
          cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) (p : ℤ) q j *
            dirichletMidpoint (fun y ↦ (unitStepDatum y : ℂ))
              (x - Real.pi * (j : ℝ) / (q : ℝ))) =
        (((1 / 2 + (1 / 2) * stepCosCoeff 2 p q j₀ : ℝ) : ℂ)) := by
    refine tendsto_nhds_unique ((hasSymmFourierSum_iff _ _ _).mp hcos |>.comp htwo) ?_
    exact hI_lim.congr fun M ↦ by
      simp only [Function.comp_def, t]
      rw [hasSymmFourierSum_unitStep_cos_eq]; push_cast; rfl
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx_Icc : x ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨le_trans (by positivity) hx.1.le, le_trans hx.2.le ((div_le_iff₀ hqR).mpr (by
      have : ((j₀ : ℝ) + 1) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j₀ + 1 ≤ 2 * q)
      nlinarith [Real.pi_pos]))⟩
  have hII_eq := beamII_eq_sub_beamHIntegral_add_slope p hq hx_Icc
  rw [beamHIntegral_eq_beamH hq _ hx_Icc] at hII_eq
  refine ⟨hfull, ?_⟩
  rw [hcos_val, hII_eq, ← Complex.ofReal_add] at hfull
  simpa only [sub_eq_add_neg, add_assoc] using hfull

/-- At $t_k^0 = \pi (2k + 1) / 2$, the $(f, g) = (\tilde{\sigma}, \sigma)$ solution reduces to
$\frac{1}{2} + \mathrm{II}(t_k^0, x)$, which is globally $C^1$ on $\mathbb{R}$. -/
theorem beam_unequal_unitStep_step_case_one (k : ℕ) (x : ℝ) :
    HasSymmFourierSum
      (fun k' : ℤ ↦
        periodicFourierCoeff (fun y ↦ (unitStepDatum y : ℂ)) k' *
            (Real.cos ((k' : ℝ) ^ 2 * (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2)) : ℂ) +
          (if k' = 0 then (0 : ℂ) else
            periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k' *
              (Real.sin ((k' : ℝ) ^ 2 * (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2)) : ℂ) /
                (k' : ℂ) ^ 2))
      x (((1 / 2 : ℝ) + beamII (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2) x : ℝ) : ℂ) ∧
    ContDiff ℝ 1 (fun y : ℝ ↦ (1 / 2 : ℝ) + beamII (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2) y) := by
  let t : ℝ := Real.pi * ((2 * k + 1 : ℕ) : ℝ) / 2
  have hper_u : Function.Periodic (fun y : ℝ ↦ (unitStepDatum y : ℂ)) (2 * Real.pi) :=
    fun y ↦ by simp [periodic_unitStepDatum y]
  have hcos := lemma_revival_representations_cos (isIntegralPolynomial_X_pow 2)
    ((2 * k + 1 : ℕ) : ℤ) (by decide : 0 < 2) hper_u boundedVariationOn_complex_unitStepDatum x
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Int.cast_natCast, Nat.cast_ofNat] at hcos
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hI_val :
      (∑ j ∈ Finset.range (2 * 2),
          cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) ((2 * k + 1 : ℕ) : ℤ) 2 j *
            dirichletMidpoint (fun y ↦ (unitStepDatum y : ℂ))
              (x - Real.pi * (j : ℝ) / (2 : ℝ))) = (1 / 2 : ℂ) := by
    refine tendsto_nhds_unique ((hasSymmFourierSum_iff _ _ _).mp hcos |>.comp htwo) ?_
    have hconst (M : ℕ) :
        symmFourierPartialSum
            (fun k' : ℤ ↦ periodicFourierCoeff (fun y ↦ (unitStepDatum y : ℂ)) k' *
              (Real.cos ((k' : ℝ) ^ 2 * t) : ℂ)) (2 * M) x = (1 / 2 : ℂ) := by
      rw [hasSymmFourierSum_unitStep_cos_eq]
      simp only [t, beamTermI_pi_mul_odd_div_two, Finset.sum_const_zero, Complex.ofReal_zero,
        mul_zero, add_zero]
    exact tendsto_const_nhds.congr fun M ↦ (hconst M).symm
  rw [hI_val] at hcos
  have hfull := hcos.add (hasSymmFourierSum_beamII t x)
  rw [show (1 : ℂ) / 2 + (beamII t x : ℂ) = (((1 / 2 : ℝ) + beamII t x : ℝ) : ℂ) by
    push_cast; rfl] at hfull
  exact ⟨hfull, contDiff_const.add (contDiff_one_beamII t)⟩

end

end Papers.arxiv_2309_14890
