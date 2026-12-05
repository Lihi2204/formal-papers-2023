module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.BridgeLocalBounds
public import Papers.arxiv_2310_16657.BridgeThetaKernel
public import Papers.arxiv_2310_16657.TwoBarrierReflection

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Grid Truncation and Tail Bounds for the Asymptotic Bridge Limit

This module establishes the discrete-to-Gaussian grid truncation, tail, and outside-region error
bounds supporting `Papers.arxiv_2310_16657.tendsto_mul_prob_eventC1` for Section 3.1, equation
`(3.1)` of Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The asymptotic
behavior of rarely visited edges of the simple random walk*
(`Rarely-visited-edges_2026-1-19.tex`, `arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.zOfGrid`, `Papers.arxiv_2310_16657.yOfGrid`,
  `Papers.arxiv_2310_16657.termLGrid`, `Papers.arxiv_2310_16657.termGGrid`: lattice offset,
  scaled Gaussian coordinate, and discrete/Gaussian grid summands.
- `Papers.arxiv_2310_16657.theta_tail_trunc_bound`: tail truncation bound for the odd-square
  theta derivative series.
- `Papers.arxiv_2310_16657.near_pairs_err_bound`: summed local Gaussian approximation error over
  near-grid pairs.
- `Papers.arxiv_2310_16657.low_pairs_err_bound`,
  `Papers.arxiv_2310_16657.far_pairs_err_bound`,
  `Papers.arxiv_2310_16657.gout_pairs_err_bound`: lattice and Gaussian tail bounds outside the
  near-grid region.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, equation `(3.1)`: grid truncation and tail estimates.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Grid coordinates and truncation error bounds -/

section BridgeGridBounds

private lemma add_one_pow32_le_four_mul {w : ℕ} (hmw : 32 ≤ w) :
    ((w : ℝ) + 1) ^ 32 ≤ 4 * (w : ℝ) ^ 32 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ge32 : (32 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hmw
  have h1 : ((w : ℝ) + 1) / (w : ℝ) ≤ Real.exp (1 / 32 : ℝ) := by
    rw [show ((w : ℝ) + 1) / (w : ℝ) = 1 + 1 / (w : ℝ) by field_simp [hw_pos.ne']]
    linarith [Real.add_one_le_exp (1 / 32 : ℝ),
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) hw_ge32]
  have hpow := pow_le_pow_left₀ (by positivity) h1 32
  rw [div_pow, ← Real.exp_nat_mul, show (32 : ℕ) * (1 / 32 : ℝ) = 1 by norm_num,
    div_le_iff₀ (by positivity)] at hpow
  have he1 : Real.exp 1 ≤ 4 := by
    have h0 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (1 / 2 : ℝ)).le
      rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at h; linarith
    calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; congr 1; norm_num
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  exact hpow.trans (mul_le_mul_of_nonneg_right he1 (by positivity))

private lemma card_grid_le (m : ℕ) :
    (((Finset.Iic (m / 2)) ×ˢ (Finset.range (m + 2))).card : ℝ) ≤
      ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
  rw [Finset.card_product, Nat.card_Iic, Finset.card_range, Nat.cast_mul]
  have h1 : ((m / 2 + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (by omega : m / 2 + 1 ≤ m + 1)
  rw [show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring]; gcongr

private lemma theta_term_summable_norm {x : ℝ} (hx_pos : 0 < x) :
    Summable fun j : ℕ ↦
      ‖(((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)‖ := by
  have hg0 : Summable fun j : ℕ ↦ (Real.exp (-x ^ 2 / 8)) ^ j :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hx_pos]))
  have hgeom : Summable fun j : ℕ ↦ 8 * (Real.exp (-x ^ 2 / 8)) ^ (j + 1) :=
    (hg0.comp_injective (add_left_injective 1)).mul_left 8
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  set y := (2 * (j : ℝ) + 1) * x
  have habs_y : |y ^ 2 - 1| ≤ y ^ 2 + 2 := by rw [abs_le]; constructor <;> nlinarith
  calc |y ^ 2 - 1| * Real.exp (-y ^ 2 / 2)
      ≤ (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4) := by
        refine mul_le_mul habs_y (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        linarith only [sq_nonneg y]
    _ ≤ 8 * Real.exp (-y ^ 2 / 8) := quad_exp_quarter_le y
    _ ≤ 8 * (Real.exp (-x ^ 2 / 8)) ^ (j + 1) := by
        rw [← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hj_sq : (j : ℝ) + 1 ≤ (2 * (j : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        dsimp only [y]; push_cast; nlinarith

private lemma theta_tail_term_le {m r w d : ℕ} (hmw : 32 ≤ w) (hw_pow32 : w ^ 32 ≤ m) :
    let x : ℝ := ((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)
    let u : ℝ := 1 / (2 * Real.sqrt (m : ℝ))
    ‖(((2 * (((d + (m + 2) : ℕ) : ℝ)) + 1) * x) ^ 2 - 1) *
        Real.exp (-((2 * (((d + (m + 2) : ℕ) : ℝ)) + 1) * x) ^ 2 / 2)‖ ≤
      (8 * Real.exp (-((w : ℝ) ^ 2) / 32)) * (Real.exp (-u)) ^ (d + 1) := by
  intro x u
  have hm16 : 16 ≤ m := by have : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hw_ge32 : (32 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hmw
  have hw_pow32_le : (w : ℝ) ^ 32 ≤ (m : ℝ) := by exact_mod_cast hw_pow32
  have hx_ge : 2 / Real.sqrt (m : ℝ) ≤ x := by
    dsimp only [x]; gcongr; exact_mod_cast (by omega : 2 ≤ m - 2 * r + 2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  set y := (2 * (((d + (m + 2) : ℕ) : ℝ)) + 1) * x
  have hy_nn : 0 ≤ y := by dsimp only [y, x]; positivity
  have habs_y : |y ^ 2 - 1| ≤ y ^ 2 + 2 := by rw [abs_le]; constructor <;> nlinarith
  have hm_ge_w2 : (w : ℝ) ^ 2 ≤ (m : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by decide)) hw_pow32_le
  have hy_ge1 : (w : ℝ) ≤ y := by
    have hm_le_sq : (w : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hw_s : (w : ℝ) ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hm_ge_w2
      nlinarith only [hw_s, hs_sq, hs_pos]
    calc (w : ℝ) ≤ (m : ℝ) / Real.sqrt (m : ℝ) := by rw [le_div_iff₀ hs_pos]; exact hm_le_sq
      _ ≤ (2 * (((d + (m + 2) : ℕ) : ℝ)) + 1) * (2 / Real.sqrt (m : ℝ)) := by
          push_cast; rw [mul_div_assoc', div_le_div_iff_of_pos_right hs_pos]
          linarith only [Nat.cast_nonneg (α := ℝ) d, hm_pos]
      _ ≤ y := by dsimp only [y]; gcongr
  have hy_ge2 : 2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ) ≤ y := by
    have hdn : (d : ℝ) + 1 ≤ 2 * (((d + (m + 2) : ℕ) : ℝ)) + 1 := by
      push_cast; linarith only [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) m]
    rw [show 2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ) = ((d : ℝ) + 1) * (2 / Real.sqrt (m : ℝ)) by
      ring]
    exact mul_le_mul hdn hx_ge (by positivity) (by positivity)
  have hy_sq : ((w : ℝ) ^ 2) / 32 + u * ((d : ℝ) + 1) ≤ y ^ 2 / 8 := by
    have hw2_le : ((w : ℝ) ^ 2) / 32 ≤ y ^ 2 / 16 := by
      have hsq_le : (w : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg w) hy_ge1 2
      linarith only [hsq_le, sq_nonneg (w : ℝ)]
    have hprod : 32 * (2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ)) ≤ y ^ 2 := by
      calc 32 * (2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ))
          ≤ (w : ℝ) * (2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ)) := by gcongr
        _ ≤ y * y := mul_le_mul hy_ge1 hy_ge2 (by positivity) hy_nn
        _ = y ^ 2 := (sq y).symm
    have hu_eq : 128 * (u * ((d : ℝ) + 1)) = 32 * (2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ)) := by
      dsimp only [u]; field_simp [hs_pos.ne']; norm_num
    have hud_nn : 0 ≤ u * ((d : ℝ) + 1) := by positivity
    linarith only [hw2_le, hprod, hu_eq, hud_nn]
  have hpow_exp : (Real.exp (-u)) ^ (d + 1) = Real.exp (-u * ((d : ℝ) + 1)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc |y ^ 2 - 1| * Real.exp (-y ^ 2 / 2)
      ≤ (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4) := by
        refine mul_le_mul habs_y (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        linarith only [sq_nonneg y]
    _ ≤ 8 * Real.exp (-y ^ 2 / 8) := quad_exp_quarter_le y
    _ ≤ 8 * Real.exp (-(((w : ℝ) ^ 2) / 32 + u * ((d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hy_sq])) (by norm_num)
    _ = (8 * Real.exp (-((w : ℝ) ^ 2) / 32)) * (Real.exp (-u)) ^ (d + 1) := by
        rw [hpow_exp, neg_add, Real.exp_add]; ring_nf

private lemma tsum_exp_neg_succ_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∑' d : ℕ, (Real.exp (-u)) ^ (d + 1) ≤ 2 / u := by
  have hq_le : Real.exp (-u) ≤ 1 - u / 2 := by
    have he2 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have hu_sq : u ^ 2 ≤ u := by nlinarith only [hu0, hu1]
    have h1m : 1 ≤ (1 - u / 2) * Real.exp u := by
      have hnn : 0 ≤ 1 - u / 2 := by linarith only [hu1]
      nlinarith only [he2, hu_sq, hnn]
    calc Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
      _ = (Real.exp u)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (Real.exp u)⁻¹ * ((1 - u / 2) * Real.exp u) :=
          mul_le_mul_of_nonneg_left h1m (inv_nonneg.mpr (Real.exp_pos u).le)
      _ = 1 - u / 2 := by
          rw [← mul_assoc, mul_comm (Real.exp u)⁻¹, mul_assoc,
            inv_mul_cancel₀ (Real.exp_pos u).ne', mul_one]
  have hgeom2 : Summable fun d : ℕ ↦ (Real.exp (-u)) ^ d :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith only [hq_le, hu0])
  have hgeom1 : Summable fun d : ℕ ↦ (Real.exp (-u)) ^ (d + 1) :=
    hgeom2.comp_injective (add_left_injective 1)
  calc ∑' d : ℕ, (Real.exp (-u)) ^ (d + 1)
      ≤ ∑' d : ℕ, (Real.exp (-u)) ^ d :=
        hgeom1.tsum_le_tsum
          (fun d ↦ pow_le_pow_of_le_one (Real.exp_pos _).le
            (by linarith only [hq_le, hu0]) (by omega)) hgeom2
    _ = (1 - Real.exp (-u))⁻¹ :=
        tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith only [hq_le, hu0])
    _ ≤ (u / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith only [hq_le])
    _ = 2 / u := by rw [inv_div]

/-- Tail truncation bound for the odd-square theta derivative series. -/
theorem theta_tail_trunc_bound {m r w : ℕ} (hmw : 32 ≤ w) (hw_pow32 : w ^ 32 ≤ m) :
    |thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
        (2 / Real.sqrt (m : ℝ)) -
      (∑ j ∈ Finset.range (m + 2),
        (((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 - 1) *
          Real.exp (-((2 * (j : ℝ) + 1) *
            (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 2)) *
        (2 / Real.sqrt (m : ℝ))| ≤
      64 * Real.exp (-((w : ℝ) ^ 2) / 32) := by
  have hm16 : 16 ≤ m := by have : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_ge4 : 4 ≤ Real.sqrt (m : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hm16)
  set x : ℝ := ((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) hs_pos
  let f : ℕ → ℝ := fun j ↦
    (((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)
  have hsumm_norm : Summable fun j : ℕ ↦ ‖f j‖ := theta_term_summable_norm hx_pos
  have hsumm : Summable f := hsumm_norm.of_norm
  rw [thetaOddNegDeriv_def, ← sub_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / Real.sqrt (m : ℝ)),
    ← hsumm.sum_add_tsum_nat_add (m + 2), add_sub_cancel_left]
  set u : ℝ := 1 / (2 * Real.sqrt (m : ℝ))
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; linarith
  have hq : Summable fun d : ℕ ↦ (Real.exp (-u)) ^ d :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hdom : Summable fun d : ℕ ↦
      (8 * Real.exp (-((w : ℝ) ^ 2) / 32)) * (Real.exp (-u)) ^ (d + 1) :=
    (hq.comp_injective (add_left_injective 1)).mul_left _
  have hfn_norm : Summable fun d : ℕ ↦ ‖f (d + (m + 2))‖ :=
    hsumm_norm.comp_injective (add_left_injective (m + 2))
  have htail_bound : |∑' d : ℕ, f (d + (m + 2))| ≤
      32 * Real.sqrt (m : ℝ) * Real.exp (-((w : ℝ) ^ 2) / 32) := by
    calc |∑' d : ℕ, f (d + (m + 2))|
        ≤ ∑' d : ℕ, ‖f (d + (m + 2))‖ := norm_tsum_le_tsum_norm hfn_norm
      _ ≤ ∑' d : ℕ, (8 * Real.exp (-((w : ℝ) ^ 2) / 32)) * (Real.exp (-u)) ^ (d + 1) :=
          hfn_norm.tsum_le_tsum (fun d ↦ theta_tail_term_le hmw hw_pow32) hdom
      _ = (8 * Real.exp (-((w : ℝ) ^ 2) / 32)) * ∑' d : ℕ, (Real.exp (-u)) ^ (d + 1) :=
          tsum_mul_left
      _ ≤ (8 * Real.exp (-((w : ℝ) ^ 2) / 32)) * (2 / u) := by
          gcongr; exact tsum_exp_neg_succ_le hu0 hu1
      _ = 32 * Real.sqrt (m : ℝ) * Real.exp (-((w : ℝ) ^ 2) / 32) := by
          dsimp only [u]; field_simp [hs_pos.ne']; ring
  calc |∑' d : ℕ, f (d + (m + 2))| * (2 / Real.sqrt (m : ℝ))
      ≤ (32 * Real.sqrt (m : ℝ) * Real.exp (-((w : ℝ) ^ 2) / 32)) * (2 / Real.sqrt (m : ℝ)) := by
        gcongr
    _ = 64 * Real.exp (-((w : ℝ) ^ 2) / 32) := by field_simp [hs_pos.ne']; ring

/-- Integer lattice index offset `(r : ℤ) - j * (m - 2 * r + 2)` on the summation grid. -/
@[expose] noncomputable def zOfGrid (m : ℕ) (p : ℕ × ℕ) : ℤ :=
  (p.1 : ℤ) - (p.2 : ℤ) * ((m - 2 * p.1 + 2 : ℕ) : ℤ)

theorem zOfGrid_def (m : ℕ) (p : ℕ × ℕ) :
    zOfGrid m p = (p.1 : ℤ) - (p.2 : ℤ) * ((m - 2 * p.1 + 2 : ℕ) : ℤ) := rfl

/-- Rescaled Gaussian coordinate `(2 * j + 1) * (m - 2 * r + 2) / √m` on the summation grid. -/
@[expose] noncomputable def yOfGrid (m : ℕ) (p : ℕ × ℕ) : ℝ :=
  (2 * (p.2 : ℝ) + 1) * (((m - 2 * p.1 + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))

theorem yOfGrid_def (m : ℕ) (p : ℕ × ℕ) :
    yOfGrid m p = (2 * (p.2 : ℝ) + 1) * (((m - 2 * p.1 + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) := rfl

/-- Weighted binomial second-difference summand on the `(r, j)` summation grid. -/
@[expose] noncomputable def termLGrid (m : ℕ) (p : ℕ × ℕ) : ℝ :=
  (m : ℝ) * (Δ2Choose m (zOfGrid m p) : ℝ) * (1 / 2 : ℝ) ^ m

theorem termLGrid_def (m : ℕ) (p : ℕ × ℕ) :
    termLGrid m p = (m : ℝ) * (Δ2Choose m (zOfGrid m p) : ℝ) * (1 / 2 : ℝ) ^ m := rfl

/-- Scaled Gaussian derivative summand matching `termLGrid` on the `(r, j)` summation grid. -/
@[expose] noncomputable def termGGrid (m : ℕ) (p : ℕ × ℕ) : ℝ :=
  (4 / Real.sqrt (2 * Real.pi)) *
    (((yOfGrid m p ^ 2 - 1) * Real.exp (-yOfGrid m p ^ 2 / 2)) * (2 / Real.sqrt (m : ℝ)))

theorem termGGrid_def (m : ℕ) (p : ℕ × ℕ) :
    termGGrid m p = (4 / Real.sqrt (2 * Real.pi)) *
      (((yOfGrid m p ^ 2 - 1) * Real.exp (-yOfGrid m p ^ 2 / 2)) * (2 / Real.sqrt (m : ℝ))) := rfl

private lemma near_single_term_bound {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) {p : ℕ × ℕ}
    (hr : p.1 ≤ m / 2) (hz2 : (2 : ℤ) ≤ zOfGrid m p)
    (hprod : (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ (fifthIterSqrt m) ^ 17) :
    let w := fifthIterSqrt m
    |termLGrid m p - termGGrid m p| ≤
      2000 * (yOfGrid m p ^ 2 + 2) ^ 2 * Real.exp (-yOfGrid m p ^ 2 / 8) / (m : ℝ) +
        160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 := by
  intro w
  have hw32_le_m : w ^ 32 ≤ m := fifthIterSqrt_pow32_le m
  have hm16 : 16 ≤ m := by have : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pow32_le : (w : ℝ) ^ 32 ≤ (m : ℝ) := by exact_mod_cast hw32_le_m
  have h1 := single_term_secondDiff_sub_gaussian_le hm16 hr hz2
  have hy_sq_le : yOfGrid m p ^ 2 ≤ (w : ℝ) ^ 2 := by
    dsimp only [yOfGrid]
    have hnum : ((2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ)) ^ 2 ≤ (w : ℝ) ^ 34 := by
      have hcast : (2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ) ≤ (w : ℝ) ^ 17 := by
        exact_mod_cast hprod
      calc ((2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ)) ^ 2
          ≤ ((w : ℝ) ^ 17) ^ 2 := pow_le_pow_left₀ (by positivity) hcast 2
        _ = (w : ℝ) ^ 34 := by ring
    have hrew : ((2 * (p.2 : ℝ) + 1) *
          (((m - 2 * p.1 + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 =
        ((2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ)) ^ 2 / (m : ℝ) := by
      rw [mul_div_assoc', div_pow, hs_sq]
    rw [hrew, div_le_iff₀ hm_pos]
    calc ((2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ)) ^ 2 ≤ (w : ℝ) ^ 34 := hnum
      _ = (w : ℝ) ^ 2 * (w : ℝ) ^ 32 := by ring
      _ ≤ (w : ℝ) ^ 2 * (m : ℝ) := by gcongr
  have h2 : 160000 * (yOfGrid m p ^ 2 + 2) / (m : ℝ) ≤
      160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) hw_pow32_le
  dsimp only [termLGrid, termGGrid, zOfGrid, yOfGrid] at h1 h2 ⊢
  linarith only [h1, h2]

/-- Local Gaussian approximation error summed over near-grid pairs. -/
theorem near_pairs_err_bound {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) :
    let w := fifthIterSqrt m
    let P := (Finset.Iic (m / 2)) ×ˢ (Finset.range (m + 2))
    let P_near := P.filter fun p : ℕ × ℕ ↦
      (2 : ℤ) ≤ zOfGrid m p ∧ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17
    |∑ p ∈ P_near, (termLGrid m p - termGGrid m p)| ≤
      640000 * ((w : ℝ) + 1) ^ 26 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 +
        2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) / (m : ℝ) := by
  intro w P P_near
  have hw32_le_m : w ^ 32 ≤ m := fifthIterSqrt_pow32_le m
  have hm16 : 16 ≤ m := by have : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_near_card : (P_near.card : ℝ) ≤ 4 * ((w : ℝ) + 1) ^ 26 := by
    have hsub : P_near ⊆ P.filter
        (fun p : ℕ × ℕ ↦ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17) := by
      intro p hp; rcases mem_filter.mp hp with ⟨hpP, _, h2⟩; exact mem_filter.mpr ⟨hpP, h2⟩
    exact_mod_cast (card_le_card hsub).trans (card_near_pairs_le m)
  have hterm_near : ∀ p ∈ P_near,
      |termLGrid m p - termGGrid m p| ≤
        2000 * (yOfGrid m p ^ 2 + 2) ^ 2 * Real.exp (-yOfGrid m p ^ 2 / 8) / (m : ℝ) +
          160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 := by
    intro p hp; rcases mem_filter.mp hp with ⟨hpP, hz2, hprod⟩
    exact near_single_term_bound hmw (mem_Iic.mp (mem_product.mp hpP).1) hz2 hprod
  have hgrid : (∑ x ∈ Finset.Iic (m / 2), ∑ x_1 ∈ Finset.range (m + 2),
        Real.exp (-yOfGrid m (x, x_1) ^ 2 / 16)) ≤
      144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) :=
    sum_exp_sixteenth_grid_le hm16
  have hdiv_le : (2000 * 1024) *
      (∑ x ∈ Finset.Iic (m / 2), ∑ x_1 ∈ Finset.range (m + 2),
        Real.exp (-yOfGrid m (x, x_1) ^ 2 / 16)) / (m : ℝ) ≤
      2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) / (m : ℝ) := by
    have hgrid := sum_exp_sixteenth_grid_le hm16
    have hmul : (2000 * 1024 : ℝ) * (∑ x ∈ Finset.Iic (m / 2), ∑ x_1 ∈ Finset.range (m + 2),
        Real.exp (-yOfGrid m (x, x_1) ^ 2 / 16)) ≤
        2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) :=
      (mul_le_mul_of_nonneg_left hgrid (by positivity)).trans_eq (by ring)
    exact div_le_div_of_nonneg_right hmul hm_pos.le
  have hmul_le : (P_near.card : ℝ) * (160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32) ≤
      640000 * ((w : ℝ) + 1) ^ 26 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 := by
    calc (P_near.card : ℝ) * (160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32)
        ≤ (4 * ((w : ℝ) + 1) ^ 26) * (160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32) := by gcongr
      _ = 640000 * ((w : ℝ) + 1) ^ 26 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 := by ring
  have hsum_poly : (∑ p ∈ P_near,
        2000 * (yOfGrid m p ^ 2 + 2) ^ 2 * Real.exp (-yOfGrid m p ^ 2 / 8) / (m : ℝ)) ≤
      (2000 * 1024) * (∑ x ∈ Finset.Iic (m / 2), ∑ x_1 ∈ Finset.range (m + 2),
          Real.exp (-yOfGrid m (x, x_1) ^ 2 / 16)) / (m : ℝ) := by
    calc (∑ p ∈ P_near,
          2000 * (yOfGrid m p ^ 2 + 2) ^ 2 * Real.exp (-yOfGrid m p ^ 2 / 8) / (m : ℝ))
        ≤ ∑ p ∈ P,
            2000 * (yOfGrid m p ^ 2 + 2) ^ 2 * Real.exp (-yOfGrid m p ^ 2 / 8) / (m : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ ∑ p ∈ P, 2000 * 1024 * Real.exp (-yOfGrid m p ^ 2 / 16) / (m : ℝ) := by
          refine sum_le_sum fun p _ ↦ ?_
          have hp := mul_le_mul_of_nonneg_left (poly_exp_eighth_le (yOfGrid m p))
            (by norm_num : (0 : ℝ) ≤ 2000)
          exact div_le_div_of_nonneg_right (by linarith only [hp]) hm_pos.le
      _ = (2000 * 1024) * (∑ x ∈ Finset.Iic (m / 2), ∑ x_1 ∈ Finset.range (m + 2),
              Real.exp (-yOfGrid m (x, x_1) ^ 2 / 16)) / (m : ℝ) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_product]
  calc |∑ p ∈ P_near, (termLGrid m p - termGGrid m p)|
      ≤ ∑ p ∈ P_near, |termLGrid m p - termGGrid m p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P_near, (2000 * (yOfGrid m p ^ 2 + 2) ^ 2 * Real.exp (-yOfGrid m p ^ 2 / 8) /
          (m : ℝ) + 160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32) := sum_le_sum hterm_near
    _ = (∑ p ∈ P_near,
            2000 * (yOfGrid m p ^ 2 + 2) ^ 2 * Real.exp (-yOfGrid m p ^ 2 / 8) / (m : ℝ)) +
          (P_near.card : ℝ) * (160000 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) / (m : ℝ) +
          640000 * ((w : ℝ) + 1) ^ 26 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 :=
        add_le_add (hsum_poly.trans hdiv_le) hmul_le
    _ = 640000 * ((w : ℝ) + 1) ^ 26 * ((w : ℝ) ^ 2 + 2) / (w : ℝ) ^ 32 +
          2000 * 1024 * 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) / (m : ℝ) :=
        add_comm _ _

/-- Lattice tail bound over outside index pairs with `zOfGrid m p < 2`. -/
theorem low_pairs_err_bound {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) :
    let w := fifthIterSqrt m
    let P := (Finset.Iic (m / 2)) ×ˢ (Finset.range (m + 2))
    let P_out := P.filter fun p : ℕ × ℕ ↦
      ¬((2 : ℤ) ≤ zOfGrid m p ∧ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17)
    let P_low := P_out.filter fun p : ℕ × ℕ ↦ zOfGrid m p < 2
    |∑ p ∈ P_low, termLGrid m p| ≤
      ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
  intro w P P_out P_low
  have hw32_le_m : w ^ 32 ≤ m := fifthIterSqrt_pow32_le m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by
    have hpow : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega)
  let P_low_nn := P_low.filter fun p : ℕ × ℕ ↦ 0 ≤ zOfGrid m p
  have hsum_eq : ∑ p ∈ P_low, termLGrid m p = ∑ p ∈ P_low_nn, termLGrid m p := by
    rw [← Finset.sum_filter_add_sum_filter_not P_low (fun p ↦ 0 ≤ zOfGrid m p) (termLGrid m)]
    have hzero : ∑ p ∈ P_low.filter (fun p ↦ ¬(0 ≤ zOfGrid m p)), termLGrid m p = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hneg : zOfGrid m p < 0 := by have := (mem_filter.mp hp).2; omega
      have hd0 := (delta2Choose_outside_bound (m := m) (Or.inl (by omega))).1 (Or.inl hneg)
      dsimp only [termLGrid]; rw [hd0]; simp
    rw [hzero, add_zero]
  have hcard_low : (P_low_nn.card : ℝ) ≤ (m : ℝ) + 1 := by
    let S := (Finset.Iic (m / 2)).biUnion fun r ↦
      ((Finset.range (m + 2)).filter fun j ↦
        0 ≤ zOfGrid m (r, j) ∧ zOfGrid m (r, j) < 2).image fun j ↦ (r, j)
    have hsub : P_low_nn ⊆ S := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpLow, hnn⟩
      rcases mem_filter.mp hpLow with ⟨hpOut, hlt2⟩
      rcases mem_product.mp (mem_filter.mp hpOut).1 with ⟨hr, hj⟩
      exact mem_biUnion.mpr ⟨p.1, hr, mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hj, hnn, hlt2⟩,
        Prod.mk.eta⟩⟩
    have hle_nat : P_low_nn.card ≤ m / 2 + 1 := by
      calc P_low_nn.card ≤ S.card := card_le_card hsub
        _ ≤ ∑ r ∈ Finset.Iic (m / 2), (((Finset.range (m + 2)).filter fun j ↦
              0 ≤ zOfGrid m (r, j) ∧ zOfGrid m (r, j) < 2).image fun j ↦ (r, j)).card :=
            card_biUnion_le
        _ ≤ ∑ _r ∈ Finset.Iic (m / 2), 1 := by
            refine sum_le_sum fun r hr ↦ (card_image_le).trans (Finset.card_le_one.mpr ?_)
            intro j₁ hj₁ j₂ hj₂
            have hz₁ := (mem_filter.mp hj₁).2; have hz₂ := (mem_filter.mp hj₂).2
            have hr_le : r ≤ m / 2 := mem_Iic.mp hr
            have hb2 : (2 : ℤ) ≤ ((m - 2 * r + 2 : ℕ) : ℤ) :=
              by exact_mod_cast (by omega : 2 ≤ m - 2 * r + 2)
            dsimp only [zOfGrid] at hz₁ hz₂
            nlinarith only [hz₁.1, hz₁.2, hz₂.1, hz₂.2, hb2]
        _ = m / 2 + 1 := by simp
    exact_mod_cast (by omega : P_low_nn.card ≤ m + 1)
  rw [hsum_eq]
  calc |∑ p ∈ P_low_nn, termLGrid m p|
      ≤ ∑ p ∈ P_low_nn, |termLGrid m p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P_low_nn, (m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
        refine sum_le_sum fun p hp ↦ ?_
        have hb := (delta2Choose_outside_bound (m := m)
          (Or.inl (mem_filter.mp (mem_filter.mp hp).1).2)).2
        dsimp only [termLGrid]
        rw [abs_mul, abs_mul, abs_of_pos hm_pos,
          abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm_pos.le) (by positivity)
    _ = (P_low_nn.card : ℝ) * ((m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
        have hnn : 0 ≤ (m : ℝ) * ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by positivity
        nlinarith only [hcard_low, hnn]

private lemma far_single_term_bound {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) {p : ℕ × ℕ}
    (hr : p.1 ≤ m / 2) (hz2 : (2 : ℤ) ≤ zOfGrid m p)
    (hprod_gt : (fifthIterSqrt m) ^ 17 < (2 * p.2 + 1) * (m - 2 * p.1 + 2)) :
    |termLGrid m p| ≤ 16 * ((m : ℝ) + 2) * Real.exp (-((fifthIterSqrt m : ℝ) ^ 2) / 32) := by
  set w := fifthIterSqrt m
  have hw32_le_m : w ^ 32 ≤ m := fifthIterSqrt_pow32_le m
  have hm16 : 16 ≤ m := by have : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw1_pow32 : ((w : ℝ) + 1) ^ 32 ≤ 4 * (w : ℝ) ^ 32 := add_one_pow32_le_four_mul hmw
  set k : ℕ := (zOfGrid m p).toNat
  have hmul_nn : 0 ≤ (p.2 : ℤ) * ((m - 2 * p.1 + 2 : ℕ) : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hkr : k ≤ p.1 := by dsimp only [k, zOfGrid] at *; omega
  have hkm : k ≤ m := by omega
  have hkm2 : k ≤ m / 2 := by omega
  have hz_eq : zOfGrid m p = (k : ℤ) := by dsimp only [k]; omega
  have hmk_eq : m - 2 * k + 2 = (2 * p.2 + 1) * (m - 2 * p.1 + 2) := by
    have hk_z : (k : ℤ) = (p.1 : ℤ) - (p.2 : ℤ) * ((m - 2 * p.1 + 2 : ℕ) : ℤ) := by
      dsimp only [k, zOfGrid] at *; omega
    have h_id : (m : ℤ) - 2 * (k : ℤ) + 2 =
        (2 * (p.2 : ℤ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℤ) := by
      have : 2 * (p.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by omega : 2 * p.1 ≤ m)
      have hcast : ((m - 2 * p.1 + 2 : ℕ) : ℤ) = (m : ℤ) - 2 * (p.1 : ℤ) + 2 := by omega
      rw [hk_z, hcast]; ring
    have hc : ((m - 2 * k + 2 : ℕ) : ℤ) = (m : ℤ) - 2 * (k : ℤ) + 2 := by omega
    exact_mod_cast (show ((m - 2 * k + 2 : ℕ) : ℤ) =
      (((2 * p.2 + 1) * (m - 2 * p.1 + 2) : ℕ) : ℤ) by rw [hc, h_id]; push_cast; rfl)
  have hmk_ge : w ^ 17 < m - 2 * k + 2 := hmk_eq ▸ hprod_gt
  have hw17_ge : 16 ≤ w ^ 17 := by have : 32 ^ 17 ≤ w ^ 17 := Nat.pow_le_pow_left hmw 17; omega
  have hmk_half : w ^ 17 ≤ 2 * (m - 2 * k) := by omega
  have hexp_bound : Real.exp (-2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) ≤
      Real.exp (-((w : ℝ) ^ 2) / 32) := by
    rw [Real.exp_le_exp]
    have hmkR : (w : ℝ) ^ 17 ≤ 2 * ((m : ℝ) - 2 * (k : ℝ)) := by
      have : ((w ^ 17 : ℕ) : ℝ) ≤ ((2 * (m - 2 * k) : ℕ) : ℝ) := Nat.cast_le.mpr hmk_half
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega : 2 * k ≤ m)] at this
      push_cast at this; exact this
    have hsq1 : (w : ℝ) ^ 34 ≤ 4 * ((m : ℝ) - 2 * (k : ℝ)) ^ 2 := by
      calc (w : ℝ) ^ 34 = ((w : ℝ) ^ 17) ^ 2 := by ring
        _ ≤ (2 * ((m : ℝ) - 2 * (k : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hmkR 2
        _ = 4 * ((m : ℝ) - 2 * (k : ℝ)) ^ 2 := by ring
    have hm_lt : (m : ℝ) ≤ 4 * (w : ℝ) ^ 32 := by
      have : (m : ℝ) ≤ ((w : ℝ) + 1) ^ 32 := by
        exact_mod_cast (lt_fifthIterSqrt_add_one_pow32 m).le
      linarith only [this, hw1_pow32]
    rw [show (-2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) =
          -(2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) by ring,
        show -((w : ℝ) ^ 2) / 32 = -((w : ℝ) ^ 2 / 32) by ring,
        neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hm_pos]
    calc (w : ℝ) ^ 2 * (m : ℝ) ≤ (w : ℝ) ^ 2 * (4 * (w : ℝ) ^ 32) := by gcongr
      _ = 4 * (w : ℝ) ^ 34 := by ring
      _ ≤ 4 * (4 * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by gcongr
      _ = 2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 * 32 := by ring
  set D : ℝ := ((m - k + 1 : ℕ) : ℝ) * ((m - k + 2 : ℕ) : ℝ)
  have hD_ge : (m : ℝ) ^ 2 / 4 ≤ D := by
    have h1 : (m : ℝ) ≤ 2 * ((m - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 2 * (m - k + 1))
    have h2 : (m : ℝ) ≤ 2 * ((m - k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 2 * (m - k + 2))
    dsimp only [D]; nlinarith only [h1, h2, hm_pos]
  have hD_pos : 0 < D := by positivity
  have hd2 := delta2Choose_nat_eq (m := m) (k := k) hk2 hkm
  dsimp only [termLGrid]; rw [hz_eq]
  have hd2_abs : |(Δ2Choose m (k : ℤ) : ℝ)| ≤ (m.choose k : ℝ) * (2 * ((m : ℝ) + 2) ^ 2) / D := by
    have h1 : (Δ2Choose m (k : ℤ) : ℝ) =
        (m.choose k : ℝ) * (((m : ℝ) - 2 * (k : ℝ) + 2) ^ 2 - ((m : ℝ) + 2)) / D := by
      rw [eq_div_iff hD_pos.ne']; exact hd2
    rw [h1, abs_div, abs_of_pos hD_pos, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hnum : |((m : ℝ) - 2 * (k : ℝ) + 2) ^ 2 - ((m : ℝ) + 2)| ≤ 2 * ((m : ℝ) + 2) ^ 2 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkmR : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
      rw [abs_le]; constructor <;> nlinarith only [hk_nn, hkmR, hm_pos]
    gcongr
  rw [abs_mul, abs_mul, abs_of_pos hm_pos,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)]
  calc (m : ℝ) * |(Δ2Choose m (k : ℤ) : ℝ)| * (1 / 2 : ℝ) ^ m
      ≤ (m : ℝ) * ((m.choose k : ℝ) * (2 * ((m : ℝ) + 2) ^ 2) / D) * (1 / 2 : ℝ) ^ m := by gcongr
    _ = ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ m) * ((m : ℝ) * (2 * ((m : ℝ) + 2) ^ 2) / D) := by ring
    _ ≤ Real.exp (-2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) *
          ((m : ℝ) * (2 * ((m : ℝ) + 2) ^ 2) / ((m : ℝ) ^ 2 / 4)) := by
        gcongr; exact choose_half_pow_le_exp (by omega) hkm2
    _ ≤ Real.exp (-((w : ℝ) ^ 2) / 32) * (16 * ((m : ℝ) + 2)) := by
        have hfrac : (m : ℝ) * (2 * ((m : ℝ) + 2) ^ 2) / ((m : ℝ) ^ 2 / 4) ≤
          16 * ((m : ℝ) + 2) := by
          rw [div_le_iff₀ (by positivity)]
          have hm2_ge : 0 ≤ (m : ℝ) + 2 := by positivity
          have hm2_le : (m : ℝ) + 2 ≤ 2 * (m : ℝ) := by
            have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
            linarith only [this]
          calc (m : ℝ) * (2 * ((m : ℝ) + 2) ^ 2)
              = 2 * (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 2) := by ring
            _ ≤ 2 * (m : ℝ) * ((m : ℝ) + 2) * (2 * (m : ℝ)) := by gcongr
            _ = 16 * ((m : ℝ) + 2) * ((m : ℝ) ^ 2 / 4) := by ring
        gcongr
    _ = 16 * ((m : ℝ) + 2) * Real.exp (-((w : ℝ) ^ 2) / 32) := by ring

/-- Lattice tail bound over outside index pairs with `zOfGrid m p ≥ 2`. -/
theorem far_pairs_err_bound {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) :
    let w := fifthIterSqrt m
    let P := (Finset.Iic (m / 2)) ×ˢ (Finset.range (m + 2))
    let P_out := P.filter fun p : ℕ × ℕ ↦
      ¬((2 : ℤ) ≤ zOfGrid m p ∧ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17)
    let P_far := P_out.filter fun p : ℕ × ℕ ↦ ¬(zOfGrid m p < 2)
    |∑ p ∈ P_far, termLGrid m p| ≤
      16 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * Real.exp (-((w : ℝ) ^ 2) / 32) := by
  intro w P P_out P_far
  have hterm_far : ∀ p ∈ P_far,
      |termLGrid m p| ≤ 16 * ((m : ℝ) + 2) * Real.exp (-((w : ℝ) ^ 2) / 32) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpOut, hnot_lt2⟩
    rcases mem_filter.mp hpOut with ⟨hpP, hnot_near⟩
    have hz2 : (2 : ℤ) ≤ zOfGrid m p := by omega
    have hprod_gt : w ^ 17 < (2 * p.2 + 1) * (m - 2 * p.1 + 2) := by
      by_contra hle; exact hnot_near ⟨hz2, Nat.le_of_not_lt hle⟩
    exact far_single_term_bound hmw (mem_Iic.mp (mem_product.mp hpP).1) hz2 hprod_gt
  calc |∑ p ∈ P_far, termLGrid m p|
      ≤ ∑ p ∈ P_far, |termLGrid m p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P_far, 16 * ((m : ℝ) + 2) * Real.exp (-((w : ℝ) ^ 2) / 32) := sum_le_sum hterm_far
    _ = (P_far.card : ℝ) * (16 * ((m : ℝ) + 2) * Real.exp (-((w : ℝ) ^ 2) / 32)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
          (16 * ((m : ℝ) + 2) * Real.exp (-((w : ℝ) ^ 2) / 32)) := by
        gcongr
        exact le_trans
          (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _))))
          (card_grid_le m)
    _ = 16 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * Real.exp (-((w : ℝ) ^ 2) / 32) := by ring

private lemma gout_single_term_bound {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) {p : ℕ × ℕ}
    (hr : p.1 ≤ m / 2)
    (hnot_near : ¬((2 : ℤ) ≤ zOfGrid m p ∧
      (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ (fifthIterSqrt m) ^ 17)) :
    |termGGrid m p| ≤ 64 * Real.exp (-((fifthIterSqrt m : ℝ) ^ 2) / 32) := by
  set w := fifthIterSqrt m
  have hw32_le_m : w ^ 32 ≤ m := fifthIterSqrt_pow32_le m
  have hm16 : 16 ≤ m := by have : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_ge4 : 4 ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hm16)
  have hw_ge32 : (32 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hmw
  have hw1_pow32 : ((w : ℝ) + 1) ^ 32 ≤ 4 * (w : ℝ) ^ 32 := add_one_pow32_le_four_mul hmw
  have hw_le_sqrt : (w : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 32 := pow_le_pow_right₀ (by linarith) (by decide)
    exact Real.le_sqrt_of_sq_le (this.trans (by exact_mod_cast hw32_le_m))
  have hcoef4 : 4 / Real.sqrt (2 * Real.pi) ≤ 4 := by
    have : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    exact div_le_self (by norm_num) this
  have hy_ge_half : (w : ℝ) / 2 ≤ yOfGrid m p := by
    by_cases hz2 : (2 : ℤ) ≤ zOfGrid m p
    · have hprod_gt : w ^ 17 < (2 * p.2 + 1) * (m - 2 * p.1 + 2) := by
        by_contra hle; exact hnot_near ⟨hz2, Nat.le_of_not_lt hle⟩
      have hprodR : (w : ℝ) ^ 17 ≤ (2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ) := by
        exact_mod_cast hprod_gt.le
      have hs_le_w16 : Real.sqrt (m : ℝ) ≤ 2 * (w : ℝ) ^ 16 := by
        have hm_le : (m : ℝ) ≤ 4 * (w : ℝ) ^ 32 := by
          have : (m : ℝ) ≤ ((w : ℝ) + 1) ^ 32 := by
            exact_mod_cast (lt_fifthIterSqrt_add_one_pow32 m).le
          linarith only [this, hw1_pow32]
        have hsq : (m : ℝ) ≤ (2 * (w : ℝ) ^ 16) ^ 2 := by
          nlinarith only [hm_le, show (2 * (w : ℝ) ^ 16) ^ 2 = 4 * (w : ℝ) ^ 32 by ring]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      dsimp only [yOfGrid]
      rw [mul_div_assoc', le_div_iff₀ hs_pos]
      calc ((w : ℝ) / 2) * Real.sqrt (m : ℝ) ≤ ((w : ℝ) / 2) * (2 * (w : ℝ) ^ 16) := by gcongr
        _ = (w : ℝ) ^ 17 := by ring
        _ ≤ (2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ) := hprodR
    · have hz_lt2 : zOfGrid m p < 2 := by omega
      have hprod_ge_m : m ≤ (2 * p.2 + 1) * (m - 2 * p.1 + 2) := by
        have h1 : (p.1 : ℤ) - (p.2 : ℤ) * ((m - 2 * p.1 + 2 : ℕ) : ℤ) ≤ 1 := by
          dsimp only [zOfGrid] at hz_lt2; omega
        have h2 : 2 * (p.1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by omega : 2 * p.1 ≤ m)
        have hb_z : ((m - 2 * p.1 + 2 : ℕ) : ℤ) = (m : ℤ) - 2 * (p.1 : ℤ) + 2 := by omega
        have hz_id : (2 * (p.2 : ℤ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℤ) =
            (m : ℤ) + 2 * ((p.2 : ℤ) * ((m - 2 * p.1 + 2 : ℕ) : ℤ) - (p.1 : ℤ) + 1) := by
          rw [hb_z]; ring
        exact_mod_cast (by omega : (m : ℤ) ≤ (2 * (p.2 : ℤ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℤ))
      have hprodR : (m : ℝ) ≤ (2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ) := by
        exact_mod_cast hprod_ge_m
      dsimp only [yOfGrid]; rw [mul_div_assoc', le_div_iff₀ hs_pos]
      calc ((w : ℝ) / 2) * Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := by
            nlinarith only [hw_le_sqrt, hs_pos]
        _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        _ ≤ (2 * (p.2 : ℝ) + 1) * ((m - 2 * p.1 + 2 : ℕ) : ℝ) := hprodR
  dsimp only [termGGrid]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.sqrt (2 * Real.pi)),
    abs_of_pos (by positivity : 0 < 2 / Real.sqrt (m : ℝ)), abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have habs_y : |yOfGrid m p ^ 2 - 1| ≤ yOfGrid m p ^ 2 + 2 := by
    rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (yOfGrid m p)]
  have h2s : 2 / Real.sqrt (m : ℝ) ≤ 1 := by rw [div_le_one hs_pos]; linarith only [hs_ge4]
  have hexp_w : Real.exp (-yOfGrid m p ^ 2 / 8) ≤ Real.exp (-((w : ℝ) ^ 2) / 32) := by
    rw [Real.exp_le_exp]
    have : ((w : ℝ) / 2) ^ 2 ≤ yOfGrid m p ^ 2 := pow_le_pow_left₀ (by positivity) hy_ge_half 2
    linarith only [this]
  calc (4 / Real.sqrt (2 * Real.pi)) *
        (|yOfGrid m p ^ 2 - 1| * Real.exp (-yOfGrid m p ^ 2 / 2) * (2 / Real.sqrt (m : ℝ)))
      ≤ 4 * ((yOfGrid m p ^ 2 + 2) * Real.exp (-yOfGrid m p ^ 2 / 4) * 1) := by
        refine mul_le_mul hcoef4 (mul_le_mul (mul_le_mul habs_y (Real.exp_le_exp.mpr
          (by linarith only [sq_nonneg (yOfGrid m p)])) (Real.exp_pos _).le (by positivity))
          h2s (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ ≤ 4 * (8 * Real.exp (-yOfGrid m p ^ 2 / 8)) := by
        have := quad_exp_quarter_le (yOfGrid m p); linarith only [this]
    _ ≤ 64 * Real.exp (-((w : ℝ) ^ 2) / 32) := by
        linarith only [hexp_w, (Real.exp_pos (-((w : ℝ) ^ 2) / 32)).le]

/-- Gaussian tail bound over all index pairs outside the near-grid region. -/
theorem gout_pairs_err_bound {m : ℕ} (hmw : 32 ≤ fifthIterSqrt m) :
    let w := fifthIterSqrt m
    let P := (Finset.Iic (m / 2)) ×ˢ (Finset.range (m + 2))
    let P_out := P.filter fun p : ℕ × ℕ ↦
      ¬((2 : ℤ) ≤ zOfGrid m p ∧ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17)
    |∑ p ∈ P_out, termGGrid m p| ≤
      64 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * Real.exp (-((w : ℝ) ^ 2) / 32) := by
  intro w P P_out
  have hw32_le_m : w ^ 32 ≤ m := fifthIterSqrt_pow32_le m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by
    have : 32 ^ 32 ≤ w ^ 32 := Nat.pow_le_pow_left hmw 32; omega)
  have hterm_gout : ∀ p ∈ P_out, |termGGrid m p| ≤ 64 * Real.exp (-((w : ℝ) ^ 2) / 32) := by
    intro p hp; rcases mem_filter.mp hp with ⟨hpP, hnot_near⟩
    exact gout_single_term_bound hmw (mem_Iic.mp (mem_product.mp hpP).1) hnot_near
  calc |∑ p ∈ P_out, termGGrid m p|
      ≤ ∑ p ∈ P_out, |termGGrid m p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P_out, 64 * Real.exp (-((w : ℝ) ^ 2) / 32) := sum_le_sum hterm_gout
    _ = (P_out.card : ℝ) * (64 * Real.exp (-((w : ℝ) ^ 2) / 32)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2)) * (64 * Real.exp (-((w : ℝ) ^ 2) / 32)) := by
        gcongr; exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (card_grid_le m)
    _ = 64 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.exp (-((w : ℝ) ^ 2) / 32) := by ring
    _ ≤ 64 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * Real.exp (-((w : ℝ) ^ 2) / 32) := by
        have hm2_ge : 1 ≤ (m : ℝ) + 2 := by linarith only [hm_pos]
        gcongr; exact le_self_pow₀ hm2_ge (by decide)

end BridgeGridBounds

end Papers.arxiv_2310_16657
