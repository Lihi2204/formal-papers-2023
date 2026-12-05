module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03690.InverseBranch

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Slit-Disk Normal Form and Analytic Continuation for Branching Leaf PGFs

This module establishes the local quadratic normal form and global analytic inverse near the
closed unit disk for `invBranchFn μ` (`Papers.arxiv_2305_03690.InverseBranch`), constructing
the square-root uniformization `g(w)² = γ² (1 - invBranchFn μ w)` and its biholomorphic inverse
`GInv` on an open neighborhood of `0` for Boris Pittel, "Counting subtrees of the branching process
tree by the number of leaves" (`arXiv:2305.03690v1`, Section 4, equation `\eqref{9}`):

1. **Local quadratic factorization**: `exists_factor_sub_one_sq`, factoring an analytic function
   vanishing to order two at `1` as `(c₂ / 2) * (1 - w)^2 * h(w)` with `h(1) = 1`.
2. **Global positive real part on the closed unit disk**: `quadFactor`,
   `one_sub_sq_mul_quadFactor`, and `re_sum_range_nat_sub_mul_pow_ge`, proving
   `0 < (h w).re` for all `‖w‖ ≤ 1`.
3. **Normal-form disk and analytic inverse**: `exists_normalForm_disk`, constructing `r_w > 1`,
   `g`, and `GInv` such that `g(w)² = γ² (1 - invBranchFn μ w)` and `GInv ∘ g = id` on
   `Metric.ball 0 r_w`.

## Main declarations

- `Papers.arxiv_2305_03690.exists_normalForm_disk`: local quadratic normal form and global
  analytic inverse `GInv` of `g` on a disk `Metric.ball 0 r_w` (`r_w > 1`).

## Source correspondence

- `main.tex`:
  - Section 4, equation `\eqref{9}`: square-root normal form `(1 - z)^{1/2}` near `z = 1` and
    analytic continuation of the leaf PGF to `D(0, ρ) \ [1, ρ)`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03690

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory ProbabilityTheory
open scoped Nat NNReal ENNReal Topology

/-! ### Quadratic Factorization and Global Analytic Inverse Near the Unit Disk -/

private lemma exists_factor_sub_one_sq {G : ℂ → ℂ} {c₂ : ℂ}
    (hG : AnalyticAt ℂ G 1) (hG0 : G 1 = 0) (hG1 : deriv G 1 = 0)
    (hG2 : iteratedDeriv 2 G 1 = c₂) (hc₂ : c₂ ≠ 0) :
    ∃ r > 0, ∃ h : ℂ → ℂ,
      AnalyticOnNhd ℂ h (Metric.ball 1 r) ∧ h 1 = 1 ∧
      ∀ w ∈ Metric.ball 1 r, G w = (c₂ / 2) * (1 - w) ^ 2 * h w := by
  obtain ⟨p, r_p, hp⟩ := hG
  let a : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have ha_fac : ∀ n : ℕ, (n ! : ℂ) * a n = iteratedDeriv n G 1 := fun n ↦ by
    have h1 := hp.factorial_smul 1 n
    rw [← iteratedDeriv_eq_iteratedFDeriv] at h1
    simpa [a, nsmul_eq_mul] using h1
  have ha0 : a 0 = 0 := by simpa [hG0] using ha_fac 0
  have ha1 : a 1 = 0 := by simpa [iteratedDeriv_one, hG1] using ha_fac 1
  have ha2 : 2 * a 2 = c₂ := by
    have h2 := ha_fac 2
    rw [hG2] at h2
    simpa [Nat.factorial_two] using h2
  have hp_term : ∀ (y : ℂ) (n : ℕ), p n (fun _ ↦ y) = a n * y ^ n := fun y n ↦ by
    simp [a]
    ring
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ a (n + 2)
  have hr_le : r_p ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    rcases eq_or_ne r' 0 with rfl | hr'0
    · exact bot_le
    · have hy_eb : ((r' : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) r_p := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg r'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact hr'
      have hsum_p := (hp.hasSum hy_eb).summable
      have hsum_a : Summable (fun n : ℕ ↦ ‖a n‖ * (r' : ℝ) ^ n) := by
        refine hsum_p.norm.congr fun n ↦ ?_
        simp [hp_term]
      have hsum_q : Summable (fun n : ℕ ↦ ‖q n‖ * (r' : ℝ) ^ n) := by
        have hshift := ((summable_nat_add_iff 2).mpr hsum_a).mul_left ((r' : ℝ) ^ 2)⁻¹
        refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hshift
        rw [FormalMultilinearSeries.ofScalars_norm, pow_add]
        field_simp
        exact le_rfl
      exact q.le_radius_of_summable_norm hsum_q
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ≥0, 0 < r₀ ∧ (r₀ : ℝ≥0∞) < r_p := by
    rcases eq_or_ne r_p ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, ENNReal.coe_lt_top⟩
    · lift r_p to ℝ≥0 using htop
      exact ⟨r_p / 2, half_pos (ENNReal.coe_pos.mp hp.r_pos),
        ENNReal.coe_lt_coe.mpr (NNReal.half_lt_self (ENNReal.coe_pos.mp hp.r_pos).ne')⟩
  have hr₀_posR : (0 : ℝ) < r₀ := NNReal.coe_pos.mpr hr₀_pos
  have hr₀_q : (r₀ : ℝ≥0∞) < q.radius := hr₀_lt.trans_le hr_le
  have hq_fps : HasFPowerSeriesOnBall q.sum q 0 q.radius :=
    q.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr hr₀_pos) (hr₀_lt.le.trans hr_le))
  let h : ℂ → ℂ := fun w ↦ (c₂ / 2)⁻¹ * q.sum (w - 1)
  refine ⟨(r₀ : ℝ), hr₀_posR, h, ?_, ?_, ?_⟩
  · intro w hw
    have hw_eb : w - 1 ∈ Metric.eball (0 : ℂ) q.radius := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_posR).mpr hw).trans_le
        (by rw [ENNReal.ofReal_coe_nnreal]; exact hr₀_q.le)
    have hq_an := hq_fps.analyticOnNhd _ hw_eb
    exact analyticAt_const.mul
      (hq_an.comp_of_eq ((analyticAt_id : AnalyticAt ℂ id w).sub analyticAt_const) rfl)
  · have hq0 : q.sum 0 = a 2 := by
      dsimp only [FormalMultilinearSeries.sum]
      rw [tsum_eq_single 0]
      · simp [q]
      · intro n hn
        rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
        simp [q, zero_pow (Nat.succ_ne_zero m)]
    simp only [h, sub_self, hq0]
    field_simp
    exact ha2
  · intro w hw
    have hy_eb : w - 1 ∈ Metric.eball (0 : ℂ) r_p := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_posR).mpr hw).trans_le
        (by rw [ENNReal.ofReal_coe_nnreal]; exact hr₀_lt.le)
    have hsum_G := hp.hasSum hy_eb
    rw [add_sub_cancel] at hsum_G
    have hsum_a : Summable (fun n : ℕ ↦ a n * (w - 1) ^ n) :=
      hsum_G.summable.congr (hp_term (w - 1))
    have hG_eq : G w = ∑' n : ℕ, a n * (w - 1) ^ n := by
      rw [← hsum_G.tsum_eq]
      congr 1 with n
      exact hp_term (w - 1) n
    rw [← hsum_a.sum_add_tsum_nat_add 2] at hG_eq
    have hhead : ∑ i ∈ Finset.range 2, a i * (w - 1) ^ i = 0 := by
      simp [Finset.sum_range_succ, ha0, ha1]
    have htail : (∑' n : ℕ, a (n + 2) * (w - 1) ^ (n + 2)) =
        q.sum (w - 1) * (w - 1) ^ 2 := by
      rw [FormalMultilinearSeries.sum, ← tsum_mul_right]
      congr 1 with n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, pow_add]
      ring
    rw [hhead, zero_add, htail] at hG_eq
    have hsq : (1 - w) ^ 2 = (w - 1) ^ 2 := by ring
    simp only [h]
    rw [hG_eq, hsq]
    field_simp

private noncomputable def quadFactor (μ : Measure ℕ) (w : ℂ) : ℂ :=
  ∑' j : ℕ, ((μ.real {j + 2} : ℝ) : ℂ) *
    ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m

private lemma one_sub_sq_mul_sum_range (j : ℕ) (w : ℂ) :
    (1 - w) ^ 2 * ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m =
      ((j + 1 : ℕ) : ℂ) - ((j + 2 : ℕ) : ℂ) * w + w ^ (j + 2) := by
  induction j with
  | zero =>
    simp
    ring
  | succ j ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ x ∈ Finset.range (j + 1), ((j + 1 + 1 - (x + 1) : ℕ) : ℂ) * w ^ (x + 1) =
        w * ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsub : j + 1 + 1 - (x + 1) = j + 1 - x := by omega
      rw [hsub, pow_succ]
      ring
    rw [pow_zero, mul_one, hshift, mul_add, mul_left_comm ((1 - w) ^ 2) w, ih]
    push_cast
    ring

private lemma tsum_nat_add_two_mul_measureReal {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {K β : ℝ} (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1) :
    Summable (fun j : ℕ ↦ μ.real {j + 2} * ((j + 2 : ℕ) : ℝ)) ∧
      (∑' j : ℕ, μ.real {j + 2} * ((j + 2 : ℕ) : ℝ)) = 1 - μ.real {1} ∧
      Summable (fun j : ℕ ↦ μ.real {j + 2} * ((j + 1 : ℕ) : ℝ)) ∧
      (∑' j : ℕ, μ.real {j + 2} * ((j + 1 : ℕ) : ℝ)) = μ.real {0} := by
  obtain ⟨hsum1, htsum1⟩ := tsum_nat_add_one_mul_measureReal hTail hmean
  have hsum2 : Summable (fun j : ℕ ↦ μ.real {j + 2} * ((j + 2 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum1
  have htsum2 : (∑' j : ℕ, μ.real {j + 2} * ((j + 2 : ℕ) : ℝ)) = 1 - μ.real {1} := by
    have h0 := hsum1.tsum_eq_zero_add
    rw [htsum1, Nat.cast_one, mul_one] at h0
    linarith
  have hsum_prob : Summable (fun k : ℕ ↦ μ.real {k}) := by
    simpa only [one_pow, mul_one] using
      (TauCeti.Probability.hasSum_pgf μ (t := 1) (by simp)).summable
  have htsum_prob : (∑' k : ℕ, μ.real {k}) = 1 := by
    have hsum := TauCeti.Probability.hasSum_pgf μ (t := 1) (by simp)
    rw [TauCeti.Probability.pgf_one, probReal_univ] at hsum
    simpa only [one_pow, mul_one] using hsum.tsum_eq
  have hsum_prob1 : Summable (fun j : ℕ ↦ μ.real {j + 1}) :=
    (summable_nat_add_iff 1).mpr hsum_prob
  have htsum_prob1 : (∑' j : ℕ, μ.real {j + 1}) = 1 - μ.real {0} := by
    have h0 := hsum_prob.tsum_eq_zero_add
    rw [htsum_prob] at h0
    linarith
  have hsum_diff : Summable (fun j : ℕ ↦ μ.real {j + 1} * (((j + 1 : ℕ) : ℝ) - 1)) :=
    (hsum1.sub hsum_prob1).congr fun j ↦ by ring
  have htsum_diff : (∑' j : ℕ, μ.real {j + 1} * (((j + 1 : ℕ) : ℝ) - 1)) = μ.real {0} := by
    have hsub := hsum1.tsum_sub hsum_prob1
    rw [htsum1, htsum_prob1] at hsub
    have heq : (∑' j : ℕ, μ.real {j + 1} * (((j + 1 : ℕ) : ℝ) - 1)) =
        (∑' j : ℕ, (μ.real {j + 1} * ((j + 1 : ℕ) : ℝ) - μ.real {j + 1})) := by
      congr 1 with j
      ring
    linarith
  have hsum_j1 : Summable (fun j : ℕ ↦ μ.real {j + 2} * ((j + 1 : ℕ) : ℝ)) := by
    have h1 := (summable_nat_add_iff 1).mpr hsum_diff
    refine h1.congr fun j ↦ ?_
    push_cast
    ring
  have htsum_j1 : (∑' j : ℕ, μ.real {j + 2} * ((j + 1 : ℕ) : ℝ)) = μ.real {0} := by
    have h0 := hsum_diff.tsum_eq_zero_add
    rw [htsum_diff, Nat.cast_one, sub_self, mul_zero, zero_add] at h0
    refine Eq.trans ?_ h0.symm
    congr 1 with j
    push_cast
    ring
  exact ⟨hsum2, htsum2, hsum_j1, htsum_j1⟩

private lemma summable_quadFactor {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable (fun j : ℕ ↦ ((μ.real {j + 2} : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m) := by
  have hR_gt : (1 : ℝ) < Real.exp β⁻¹ :=
    Real.one_lt_exp_iff.mpr (inv_pos.mpr hTail.pos_scale)
  let R : ℝ := (1 + Real.exp β⁻¹) / 2
  have hR1 : 1 < R := by dsimp only [R]; linarith
  have hR_lt : R < Real.exp β⁻¹ := by dsimp only [R]; linarith
  have hsum_R : Summable (fun k : ℕ ↦ μ.real {k} * R ^ k) :=
    summable_mul_pow_of_hasExpTail hTail (by positivity) hR_lt
  have hsum_R2 : Summable (fun j : ℕ ↦ μ.real {j + 2} * R ^ j) := by
    have h1 := ((summable_nat_add_iff 2).mpr hsum_R).div_const (R ^ 2)
    refine h1.congr fun j ↦ ?_
    rw [pow_add]
    field_simp
  have hratio : 0 ≤ R⁻¹ := by positivity
  have hratio_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  have htend : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ 2 * (R⁻¹) ^ j) atTop (𝓝 0) := by
    have hR_ne : R ≠ 0 := by positivity
    have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (by rw [abs_of_nonneg hratio]; exact hratio_lt)).comp (tendsto_add_atTop_nat 1)).mul_const R
    rw [zero_mul] at h
    refine h.congr fun j ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  obtain ⟨M, hM⟩ := htend.bddAbove_range
  refine .of_norm_bounded (g := fun j : ℕ ↦ M * (μ.real {j + 2} * R ^ j))
    (hsum_R2.mul_left M) fun j ↦ ?_
  have hpoly : ‖∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m‖ ≤
      ((j + 1 : ℕ) : ℝ) ^ 2 := by
    calc ‖∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m‖
        ≤ ∑ m ∈ Finset.range (j + 1), ‖((j + 1 - m : ℕ) : ℂ) * w ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range (j + 1), ((j + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [norm_mul, Complex.norm_natCast, norm_pow]
          have hm_le : ((j + 1 - m : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le (j + 1) m
          exact mul_le_of_le_one_right (Nat.cast_nonneg _)
            (pow_le_one₀ (norm_nonneg w) hw) |>.trans hm_le
      _ = ((j + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have hM_le : ((j + 1 : ℕ) : ℝ) ^ 2 * (R⁻¹) ^ j ≤ M := hM ⟨j, rfl⟩
  have hpow_pos : 0 < R ^ j := pow_pos (by positivity) j
  have hsq_le : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ M * R ^ j := by
    rw [inv_pow] at hM_le
    exact (mul_inv_le_iff₀ hpow_pos).mp hM_le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
  calc μ.real {j + 2} * ‖∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m‖
      ≤ μ.real {j + 2} * ((j + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hpoly measureReal_nonneg
    _ ≤ μ.real {j + 2} * (M * R ^ j) :=
        mul_le_mul_of_nonneg_left hsq_le measureReal_nonneg
    _ = M * (μ.real {j + 2} * R ^ j) := by ring

private lemma one_sub_sq_mul_quadFactor {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 - w) ^ 2 * quadFactor μ w = complexPgf μ w - w := by
  obtain ⟨hsum2, htsum2, hsum_j1, htsum_j1⟩ := tsum_nat_add_two_mul_measureReal hTail hmean
  have hsum_qf := summable_quadFactor hTail hw
  rw [quadFactor, ← hsum_qf.tsum_mul_left]
  have hterm : ∀ j : ℕ,
      (1 - w) ^ 2 * (((μ.real {j + 2} : ℝ) : ℂ) *
        ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m) =
      (((μ.real {j + 2} : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) -
        ((μ.real {j + 2} : ℝ) : ℂ) * ((j + 2 : ℕ) : ℂ) * w) +
      ((μ.real {j + 2} : ℝ) : ℂ) * w ^ (j + 2) := fun j ↦ by
    rw [mul_left_comm ((1 - w) ^ 2), one_sub_sq_mul_sum_range]
    ring
  simp_rw [hterm]
  have hs1 : Summable (fun j : ℕ ↦ ((μ.real {j + 2} : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ)) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_natCast] using
      Complex.ofRealCLM.summable hsum_j1
  have hs2 : Summable (fun j : ℕ ↦ ((μ.real {j + 2} : ℝ) : ℂ) * ((j + 2 : ℕ) : ℂ) * w) := by
    have h2 : Summable (fun j : ℕ ↦ ((μ.real {j + 2} : ℝ) : ℂ) * ((j + 2 : ℕ) : ℂ)) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_natCast] using
        Complex.ofRealCLM.summable hsum2
    exact h2.mul_right w
  have hs_pgf : Summable (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * w ^ k) :=
    (hasSum_complexPgf_of_summable_norm (summable_norm_pow_of_norm_le_one μ hw)).summable
  have hs3 : Summable (fun j : ℕ ↦ ((μ.real {j + 2} : ℝ) : ℂ) * w ^ (j + 2)) :=
    (summable_nat_add_iff 2).mpr hs_pgf
  rw [(hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2]
  have ht1 : (∑' j : ℕ, ((μ.real {j + 2} : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ)) = (μ.real {0} : ℂ) := by
    have h := (Complex.ofRealCLM.hasSum hsum_j1.hasSum).tsum_eq
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_natCast] at h
    rw [h, htsum_j1]
  have ht2 : (∑' j : ℕ, ((μ.real {j + 2} : ℝ) : ℂ) * ((j + 2 : ℕ) : ℂ) * w) =
      (1 - (μ.real {1} : ℂ)) * w := by
    rw [tsum_mul_right]
    have h := (Complex.ofRealCLM.hasSum hsum2.hasSum).tsum_eq
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_natCast] at h
    rw [h, htsum2, Complex.ofReal_sub, Complex.ofReal_one]
  have ht3 : (∑' j : ℕ, ((μ.real {j + 2} : ℝ) : ℂ) * w ^ (j + 2)) =
      complexPgf μ w - (μ.real {0} : ℂ) - (μ.real {1} : ℂ) * w := by
    have h0 := hs_pgf.tsum_eq_zero_add
    have h1 := ((summable_nat_add_iff 1).mpr hs_pgf).tsum_eq_zero_add
    rw [← complexPgf_def] at h0
    simp only [pow_zero, mul_one] at h0 h1
    rw [h1] at h0
    linear_combination -h0
  rw [ht1, ht2, ht3]
  ring

private lemma re_sum_range_nat_sub_mul_pow_ge {w : ℂ} (hw : ‖w‖ ≤ 1) (N : ℕ) :
    (N : ℝ) / 2 ≤ ∑ m ∈ Finset.range N, ((N - m : ℕ) : ℝ) * (w ^ m).re := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h1mw : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  let c : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have hc2 : (c : ℂ) ^ 2 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1mw]
  have hpow_conj : ∀ m : ℕ, w ^ m * star (w ^ m) = ((‖w‖ ^ 2 : ℝ) : ℂ) ^ m := fun m ↦ by
    change w ^ m * (starRingEnd ℂ) (w ^ m) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← Complex.ofReal_pow]
    congr 1
    rw [← pow_mul, mul_comm m 2, pow_mul]
  let v : ℕ → ℕ → ℂ := fun k t ↦
    if t = 0 then w ^ k else if t ≤ k then (c : ℂ) * w ^ (k - t) else 0
  have hinner_le : ∀ j k : ℕ, k ≤ j → j < M + 1 →
      ∑ t ∈ Finset.range (M + 1), v j t * star (v k t) = w ^ (j - k) := by
    intro j k hkj hjM
    rw [Finset.sum_range_succ']
    have ht0 : v j 0 * star (v k 0) = w ^ (j - k) * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ k := by
      simp only [v, ↓reduceIte]
      have hj_eq : w ^ j = w ^ (j - k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hkj]
      rw [hj_eq, mul_assoc, hpow_conj k]
    have htail : ∑ t ∈ Finset.range M, v j (t + 1) * star (v k (t + 1)) =
        w ^ (j - k) * (1 - ((‖w‖ ^ 2 : ℝ) : ℂ) ^ k) := by
      have hsub : Finset.range k ⊆ Finset.range M := Finset.range_mono (by omega)
      have hzero : ∀ t ∈ Finset.range M, t ∉ Finset.range k →
          v j (t + 1) * star (v k (t + 1)) = 0 := fun t _ ht ↦ by
        rw [Finset.mem_range, not_lt] at ht
        simp [v, show ¬(t + 1 ≤ k) by omega]
      rw [← Finset.sum_subset hsub hzero]
      have hterm : ∀ t ∈ Finset.range k,
          v j (t + 1) * star (v k (t + 1)) =
            ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * w ^ (j - k) * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ (k - 1 - t) := by
        intro t ht
        rw [Finset.mem_range] at ht
        have htk : t + 1 ≤ k := by omega
        have htj : t + 1 ≤ j := by omega
        simp only [v, Nat.succ_ne_zero, ↓reduceIte, htk, htj]
        have hj_eq : w ^ (j - (t + 1)) = w ^ (j - k) * w ^ (k - 1 - t) := by
          rw [← pow_add]; congr 1; omega
        have hkt_eq : k - (t + 1) = k - 1 - t := by omega
        rw [hj_eq, hkt_eq, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hmul : ((c : ℂ) * (w ^ (j - k) * w ^ (k - 1 - t))) *
            ((starRingEnd ℂ) (w ^ (k - 1 - t)) * (c : ℂ)) =
            (c : ℂ) ^ 2 * w ^ (j - k) * (w ^ (k - 1 - t) * star (w ^ (k - 1 - t))) := by
          change _ = (c : ℂ) ^ 2 * w ^ (j - k) *
            (w ^ (k - 1 - t) * (starRingEnd ℂ) (w ^ (k - 1 - t)))
          ring
        rw [hmul, hc2, hpow_conj]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hrefl : ∑ t ∈ Finset.range k, ((‖w‖ ^ 2 : ℝ) : ℂ) ^ (k - 1 - t) =
          ∑ s ∈ Finset.range k, ((‖w‖ ^ 2 : ℝ) : ℂ) ^ s := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
          simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum]
          congr 1
          exact Finset.sum_range_reflect (fun s ↦ (‖w‖ ^ 2) ^ s) (k' + 1)
      rw [hrefl]
      have hgeom : (1 - ((‖w‖ ^ 2 : ℝ) : ℂ)) *
          ∑ s ∈ Finset.range k, ((‖w‖ ^ 2 : ℝ) : ℂ) ^ s =
          1 - ((‖w‖ ^ 2 : ℝ) : ℂ) ^ k := by
        have hg := (Commute.all ((‖w‖ ^ 2 : ℝ) : ℂ) 1).geom_sum₂_mul k
        simp only [one_pow, mul_one] at hg
        linear_combination -hg
      calc ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * w ^ (j - k) *
            ∑ s ∈ Finset.range k, ((‖w‖ ^ 2 : ℝ) : ℂ) ^ s
          = w ^ (j - k) * ((1 - ((‖w‖ ^ 2 : ℝ) : ℂ)) *
              ∑ s ∈ Finset.range k, ((‖w‖ ^ 2 : ℝ) : ℂ) ^ s) := by
            push_cast; ring
        _ = w ^ (j - k) * (1 - ((‖w‖ ^ 2 : ℝ) : ℂ) ^ k) := by rw [hgeom]
    rw [ht0, htail]
    ring
  have hinner_re : ∀ j k : ℕ, j < M + 1 → k < M + 1 →
      (∑ t ∈ Finset.range (M + 1), v j t * star (v k t)).re =
        if k ≤ j then (w ^ (j - k)).re else (w ^ (k - j)).re := by
    intro j k hjM hkM
    rcases le_or_gt k j with hkj | hjk
    · split_ifs
      · rw [hinner_le j k hkj hjM]
      · omega
    · split_ifs
      · omega
      · have hconj : ∑ t ∈ Finset.range (M + 1), v j t * star (v k t) =
            star (∑ t ∈ Finset.range (M + 1), v k t * star (v j t)) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [star_mul, star_star, mul_comm]
        rw [hconj, hinner_le k j hjk.le hkM, Complex.star_def, Complex.conj_re]
  have hgram_nonneg : 0 ≤ ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
      (∑ t ∈ Finset.range (M + 1), v j t * star (v k t)).re := by
    have hswap : (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        ∑ t ∈ Finset.range (M + 1), v j t * star (v k t)) =
        ∑ t ∈ Finset.range (M + 1),
          (∑ j ∈ Finset.range (M + 1), v j t) * star (∑ k ∈ Finset.range (M + 1), v k t) := by
      trans ∑ j ∈ Finset.range (M + 1), ∑ t ∈ Finset.range (M + 1),
          ∑ k ∈ Finset.range (M + 1), v j t * star (v k t)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
    have hre_eq : (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        (∑ t ∈ Finset.range (M + 1), v j t * star (v k t)).re) =
        ∑ t ∈ Finset.range (M + 1), ‖∑ j ∈ Finset.range (M + 1), v j t‖ ^ 2 := by
      simp_rw [← Complex.re_sum]
      rw [hswap, Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change ((∑ j ∈ Finset.range (M + 1), v j t) *
        (starRingEnd ℂ) (∑ j ∈ Finset.range (M + 1), v j t)).re = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre_eq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdouble_eq : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        if k ≤ j then (w ^ (j - k)).re else (w ^ (k - j)).re) =
      2 * (∑ m ∈ Finset.range n, ((n - m : ℕ) : ℝ) * (w ^ m).re) - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ∀ j ∈ Finset.range n,
          (∑ k ∈ Finset.range (n + 1), if k ≤ j then (w ^ (j - k)).re else (w ^ (k - j)).re) =
          (∑ k ∈ Finset.range n, if k ≤ j then (w ^ (j - k)).re else (w ^ (k - j)).re) +
            (w ^ (n - j)).re := fun j hj ↦ by
        rw [Finset.sum_range_succ]
        split_ifs
        · exfalso; rw [Finset.mem_range] at hj; omega
        · rfl
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih]
      have hlast : (∑ k ∈ Finset.range (n + 1),
          if k ≤ n then (w ^ (n - k)).re else (w ^ (k - n)).re) =
          (∑ k ∈ Finset.range n, (w ^ (n - k)).re) + 1 := by
        rw [Finset.sum_range_succ]
        split_ifs
        · simp only [Nat.sub_self, pow_zero, Complex.one_re]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          split_ifs with hkn
          · rfl
          · exact (hkn hk.le).elim
        · omega
      rw [hlast]
      have hrefl : ∑ k ∈ Finset.range n, (w ^ (n - k)).re =
          ∑ m ∈ Finset.range n, (w ^ (m + 1)).re := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
          have hr := Finset.sum_range_reflect (fun m ↦ (w ^ (m + 1)).re) (n' + 1)
          refine Eq.trans ?_ hr
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          congr 2
          omega
      rw [hrefl]
      have hrhs : ∑ m ∈ Finset.range (n + 1), ((n + 1 - m : ℕ) : ℝ) * (w ^ m).re =
          ((n + 1 : ℕ) : ℝ) + ∑ m ∈ Finset.range n, ((n - m : ℕ) : ℝ) * (w ^ (m + 1)).re := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, Complex.one_re, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsub : n + 1 - (m + 1) = n - m := by omega
        rw [hsub]
      have hdiff_sum : (∑ m ∈ Finset.range n, ((n - m : ℕ) : ℝ) * (w ^ (m + 1)).re) =
          (∑ m ∈ Finset.range n, ((n - m : ℕ) : ℝ) * (w ^ m).re) +
          (∑ m ∈ Finset.range n, (w ^ (m + 1)).re) - n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
          have h1 : ∑ m ∈ Finset.range (n' + 1), ((n' + 1 - m : ℕ) : ℝ) * (w ^ m).re =
              ((n' + 1 : ℕ) : ℝ) +
              ∑ m ∈ Finset.range n', ((n' - m : ℕ) : ℝ) * (w ^ (m + 1)).re := by
            rw [Finset.sum_range_succ']
            simp only [Nat.sub_zero, pow_zero, Complex.one_re, mul_one, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hsub : n' + 1 - (m + 1) = n' - m := by omega
            rw [hsub]
          have h2 : ∑ m ∈ Finset.range (n' + 1), ((n' + 1 - m : ℕ) : ℝ) * (w ^ (m + 1)).re =
              (∑ m ∈ Finset.range n', ((n' - m : ℕ) : ℝ) * (w ^ (m + 1)).re) +
              ∑ m ∈ Finset.range (n' + 1), (w ^ (m + 1)).re := by
            have hsub0 : n' + 1 - n' = 1 := by omega
            rw [Finset.sum_range_succ, hsub0, Nat.cast_one, one_mul]
            have hsplit2 : ∑ m ∈ Finset.range (n' + 1), (w ^ (m + 1)).re =
                (∑ m ∈ Finset.range n', (w ^ (m + 1)).re) + (w ^ (n' + 1)).re :=
              Finset.sum_range_succ _ n'
            rw [hsplit2, ← add_assoc, ← Finset.sum_add_distrib]
            have hadd : ∀ m ∈ Finset.range n',
                ((n' - m : ℕ) : ℝ) * (w ^ (m + 1)).re + (w ^ (m + 1)).re =
                ((n' + 1 - m : ℕ) : ℝ) * (w ^ (m + 1)).re := fun m hm ↦ by
              rw [Finset.mem_range] at hm
              have hcast : ((n' - m : ℕ) : ℝ) + 1 = ((n' + 1 - m : ℕ) : ℝ) := by
                have : n' - m + 1 = n' + 1 - m := by omega
                rw [← this, Nat.cast_add, Nat.cast_one]
              calc ((n' - m : ℕ) : ℝ) * (w ^ (m + 1)).re + (w ^ (m + 1)).re
                  = (((n' - m : ℕ) : ℝ) + 1) * (w ^ (m + 1)).re := by ring
                _ = ((n' + 1 - m : ℕ) : ℝ) * (w ^ (m + 1)).re := by rw [hcast]
            rw [Finset.sum_congr rfl hadd]
          linarith
      rw [hrhs, hdiff_sum]
      push_cast
      ring
  have hsum_eq : (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
      (∑ t ∈ Finset.range (M + 1), v j t * star (v k t)).re) =
      2 * (∑ m ∈ Finset.range (M + 1), ((M + 1 - m : ℕ) : ℝ) * (w ^ m).re) -
        ((M + 1 : ℕ) : ℝ) := by
    rw [← hdouble_eq (M + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    exact hinner_re j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  linarith

private lemma exists_ball_gt_one_subset_of_closedBall_subset {O : Set ℂ} (hO : IsOpen O)
    (hsub : Metric.closedBall (0 : ℂ) 1 ⊆ O) :
    ∃ R : ℝ, 1 < R ∧ Metric.ball (0 : ℂ) R ⊆ O := by
  classical
  have hrad : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∃ r : ℝ, 0 < r ∧ Metric.ball w r ⊆ O :=
    fun w hw ↦ Metric.isOpen_iff.mp hO w (hsub hw)
  let rad' : ℂ → ℝ := fun w ↦
    if hw : w ∈ Metric.closedBall (0 : ℂ) 1 then (hrad w hw).choose / 2 else 1
  have hrad'_pos : ∀ w : ℂ, 0 < rad' w := fun w ↦ by
    dsimp only [rad']
    split_ifs with hw
    · exact half_pos (hrad w hw).choose_spec.1
    · exact zero_lt_one
  let U_cov : ℂ → Set ℂ := fun w ↦
    if _ : w ∈ Metric.closedBall (0 : ℂ) 1 then Metric.ball w (rad' w) else ∅
  have hU_open : ∀ w : ℂ, IsOpen (U_cov w) := fun w ↦ by
    dsimp only [U_cov]
    split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  obtain ⟨s, hs_cov⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_finite_subcover U_cov hU_open
    fun w hw ↦ Set.mem_iUnion.mpr ⟨w, by
      simp only [U_cov, hw, ↓reduceDIte, Metric.mem_ball_self (hrad'_pos w)]⟩
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hs_cov
    have h0 := hs_cov (Metric.mem_closedBall_self zero_le_one)
    simp at h0
  let η : ℝ := s.inf' hs_ne rad'
  have hη : 0 < η := (Finset.lt_inf'_iff hs_ne).mpr fun w _ ↦ hrad'_pos w
  refine ⟨1 + η, by linarith, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · exact hsub (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1)
  · have hz0 : ‖z‖ ≠ 0 := (zero_lt_one.trans hz1).ne'
    let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hw_mem : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hz0]
    obtain ⟨wi, hwi_s, hwi_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hw_mem)
    have hwi_closed : wi ∈ Metric.closedBall (0 : ℂ) 1 := by
      by_contra hnot
      simp only [U_cov, hnot, ↓reduceDIte, Set.mem_empty_iff_false] at hwi_ball
    have hwi_ball' : w ∈ Metric.ball wi (rad' wi) := by
      simpa only [U_cov, hwi_closed, ↓reduceDIte] using hwi_ball
    have hzw : dist z w < η := by
      rw [dist_eq_norm]
      have hsub_eq : z - w = (((1 - ‖z‖⁻¹ : ℝ)) : ℂ) * z := by
        simp only [w, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
        (inv_le_one_of_one_le₀ hz1.le)), sub_mul, one_mul, inv_mul_cancel₀ hz0]
      linarith
    have hη_le : η ≤ rad' wi := Finset.inf'_le rad' hwi_s
    have hrad_eq : rad' wi = (hrad wi hwi_closed).choose / 2 := by
      simp only [rad', hwi_closed, ↓reduceDIte]
    have hz_ball : z ∈ Metric.ball wi (hrad wi hwi_closed).choose := by
      rw [Metric.mem_ball]
      rw [Metric.mem_ball] at hwi_ball'
      have hrpos := (hrad wi hwi_closed).choose_spec.1
      linarith [dist_triangle z w wi]
    exact (hrad wi hwi_closed).choose_spec.2 hz_ball

private lemma exists_global_analytic_inverse {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hinj : Set.InjOn g U) (hd : ∀ w ∈ U, deriv g w ≠ 0) :
    IsOpen (g '' U) ∧ ∃ GInv : ℂ → ℂ,
      AnalyticOnNhd ℂ GInv (g '' U) ∧
      (∀ w ∈ U, GInv (g w) = w) ∧
      (∀ u ∈ g '' U, GInv u ∈ U ∧ g (GInv u) = u) ∧
      (∀ w ∈ U, deriv GInv (g w) = (deriv g w)⁻¹) := by
  classical
  have hopen : IsOpen (g '' U) := by
    rw [Metric.isOpen_iff]
    rintro u ⟨w, hw, rfl⟩
    obtain ⟨_, _, δ_w, hδ_w, f_w, hball_sub, _, hf_prop⟩ :=
      Complex.exists_localInverse_analyticOnNhd hU hw hg (hd w hw)
    refine ⟨δ_w, hδ_w, fun y hy ↦ ⟨f_w y, hball_sub (hf_prop y hy).1, (hf_prop y hy).2.1⟩⟩
  let GInv : ℂ → ℂ := fun u ↦ if hu : u ∈ g '' U then hu.choose else 0
  have hGInv_mem : ∀ u ∈ g '' U, GInv u ∈ U ∧ g (GInv u) = u := fun u hu ↦ by
    simpa only [GInv, hu, ↓reduceDIte] using hu.choose_spec
  have hGInv_left : ∀ w ∈ U, GInv (g w) = w := fun w hw ↦
    hinj (hGInv_mem (g w) ⟨w, hw, rfl⟩).1 hw (hGInv_mem (g w) ⟨w, hw, rfl⟩).2
  have hGInv_an : AnalyticOnNhd ℂ GInv (g '' U) := by
    intro u₀ hu₀
    set w₀ : ℂ := GInv u₀
    have hw₀_mem : w₀ ∈ U := (hGInv_mem u₀ hu₀).1
    have hw₀_eq : g w₀ = u₀ := (hGInv_mem u₀ hu₀).2
    obtain ⟨_, _, δ_w, hδ_w, f_w, hball_sub, hf_an, hf_prop⟩ :=
      Complex.exists_localInverse_analyticOnNhd hU hw₀_mem hg (hd w₀ hw₀_mem)
    rw [← hw₀_eq]
    have hev : GInv =ᶠ[𝓝 (g w₀)] f_w := by
      filter_upwards [Metric.ball_mem_nhds (g w₀) hδ_w] with u hu
      have hfw_U : f_w u ∈ U := hball_sub (hf_prop u hu).1
      calc GInv u = GInv (g (f_w u)) := by rw [(hf_prop u hu).2.1]
        _ = f_w u := hGInv_left (f_w u) hfw_U
    exact (hf_an (g w₀) (Metric.mem_ball_self hδ_w)).congr hev.symm
  have hGInv_deriv : ∀ w ∈ U, deriv GInv (g w) = (deriv g w)⁻¹ := by
    intro w hw
    have hcomp : HasDerivAt (fun z ↦ GInv (g z)) (deriv GInv (g w) * deriv g w) w :=
      (hGInv_an (g w) ⟨w, hw, rfl⟩).differentiableAt.hasDerivAt.comp w
        (hg w hw).differentiableAt.hasDerivAt
    have hid : (fun z ↦ GInv (g z)) =ᶠ[𝓝 w] id := by
      filter_upwards [hU.mem_nhds hw] with z hz using hGInv_left z hz
    have h1 : deriv GInv (g w) * deriv g w = 1 :=
      (hcomp.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id w)
    exact eq_inv_of_mul_eq_one_left h1
  exact ⟨hopen, GInv, hGInv_an, hGInv_left, hGInv_mem, hGInv_deriv⟩

/-- **Quadratic normal form and global analytic inverse near the unit disk.**
For a critical, aperiodic offspring distribution `μ` on `ℕ` with `0 < μ.real {0}` and exponential
tail, there exist `r_w > 1`, an analytic uniformizing map `g` on `Metric.ball 0 r_w` satisfying
`g(w)² = γ² (1 - invBranchFn μ w)`, `g(1) = 0`, and `g'(1) = -1`, and its biholomorphic inverse
`GInv` on the open image `V_u = g '' Metric.ball 0 r_w` with `GInv(0) = 1` and `GInv'(0) = -1`. -/
theorem exists_normalForm_disk {μ : Measure ℕ} [IsProbabilityMeasure μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1) (hp0 : 0 < μ.real {0})
    (haper : IsAperiodicBranching μ) :
    let σSq : ℝ := ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ
    let γ : ℝ := Real.sqrt (2 * μ.real {0} / σSq)
    ∃ (r_w : ℝ) (g GInv : ℂ → ℂ) (V_u : Set ℂ),
      1 < r_w ∧
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r_w) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r_w,
        g w ^ 2 = (γ : ℂ) ^ 2 * (1 - invBranchFn μ w)) ∧
      g 1 = 0 ∧
      deriv g 1 = -1 ∧
      IsOpen V_u ∧
      V_u = g '' Metric.ball (0 : ℂ) r_w ∧
      AnalyticOnNhd ℂ GInv V_u ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r_w, GInv (g w) = w) ∧
      (∀ u ∈ V_u, GInv u ∈ Metric.ball (0 : ℂ) r_w ∧ g (GInv u) = u) ∧
      GInv 0 = 1 ∧
      deriv GInv 0 = -1 := by
  intro σSq γ
  have hσ_pos : 0 < σSq := branchingVariance_pos_of_expTail hTail hp0
  have hp0' : (μ.real {0} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hσ' : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  let G : ℂ → ℂ := fun w ↦ 1 - invBranchFn μ w
  have hR_exp : (1 : ℝ) < Real.exp β⁻¹ :=
    Real.one_lt_exp_iff.mpr (inv_pos.mpr hTail.pos_scale)
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 (Real.exp β⁻¹)) := fun w hw ↦
    analyticAt_const.sub (analyticOnNhd_invBranchFn hTail w hw)
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR_exp
  have hG0 : G 1 = 0 := by simp [G, invBranchFn_one hp0]
  have hG1 : deriv G 1 = 0 := by
    have hd : HasDerivAt G (-deriv (invBranchFn μ) 1) 1 :=
      ((hasDerivAt_const 1 (1 : ℂ)).sub
        (analyticOnNhd_invBranchFn hTail 1 h1_ball).differentiableAt.hasDerivAt).congr_deriv
        (zero_sub _)
    rw [hd.deriv, deriv_invBranchFn_one hTail hmean hp0, neg_zero]
  have hG2 : iteratedDeriv 2 G 1 = (σSq : ℂ) / (μ.real {0} : ℂ) := by
    have hev : deriv G =ᶠ[𝓝 1] fun w ↦ -deriv (invBranchFn μ) w := by
      filter_upwards [Metric.ball_mem_nhds 1 (by linarith : 0 < Real.exp β⁻¹ - 1)] with w hw
      have hw_ball : w ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) := by
        rw [Metric.mem_ball] at hw ⊢
        have h10 : dist (1 : ℂ) 0 = 1 := by simp
        linarith [dist_triangle w 1 0]
      exact (((hasDerivAt_const w (1 : ℂ)).sub
        (analyticOnNhd_invBranchFn hTail w hw_ball).differentiableAt.hasDerivAt).congr_deriv
        (zero_sub _)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hd2 : HasDerivAt (fun w ↦ -deriv (invBranchFn μ) w)
        (-deriv (deriv (invBranchFn μ)) 1) 1 :=
      (analyticOnNhd_invBranchFn hTail 1 h1_ball).deriv.differentiableAt.hasDerivAt.neg
    rw [hd2.deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ',
      iteratedDeriv_two_invBranchFn_one hTail hmean hp0, neg_neg]
  obtain ⟨r_h, hr_h, h_loc, hh_an, hh1, hG_fac⟩ :=
    exists_factor_sub_one_sq (hG_an 1 h1_ball) hG0 hG1 hG2 (div_ne_zero hσ' hp0')
  let c₂ : ℂ := (σSq : ℂ) / (μ.real {0} : ℂ)
  let h : ℂ → ℂ := fun w ↦ if w = 1 then 1 else (c₂ / 2)⁻¹ * G w / (1 - w) ^ 2
  have hh_global_an : AnalyticOnNhd ℂ h (Metric.ball 0 (Real.exp β⁻¹)) := by
    intro w hw
    rcases eq_or_ne w 1 with rfl | hw1
    · have hev : h =ᶠ[𝓝 (1 : ℂ)] h_loc := by
        filter_upwards [Metric.ball_mem_nhds 1 hr_h] with z hz
        rcases eq_or_ne z 1 with rfl | hz1
        · simp [h, hh1]
        · have h1mz : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz1.symm)
          have hc2_ne : c₂ / 2 ≠ 0 := div_ne_zero (div_ne_zero hσ' hp0') two_ne_zero
          simp only [h, hz1, ↓reduceIte]
          rw [hG_fac z hz]
          dsimp only [c₂]
          field_simp
      obtain ⟨p, hp⟩ := hh_an 1 (Metric.mem_ball_self hr_h)
      exact ⟨p, hp.congr hev.symm⟩
    · have hopen_ne : IsOpen (Metric.ball (0 : ℂ) (Real.exp β⁻¹) \ {1}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hev : h =ᶠ[𝓝 w] fun z ↦ (c₂ / 2)⁻¹ * G z / (1 - z) ^ 2 := by
        filter_upwards [hopen_ne.mem_nhds ⟨hw, hw1⟩] with z hz
        have hz1 : z ≠ 1 := hz.2
        simp [h, hz1]
      have han_quot : AnalyticAt ℂ (fun z ↦ (c₂ / 2)⁻¹ * G z / (1 - z) ^ 2) w :=
        (analyticAt_const.mul (hG_an w hw)).div
          (((analyticAt_const.sub (analyticAt_id : AnalyticAt ℂ id w))).pow 2)
          (pow_ne_zero 2 (sub_ne_zero.mpr hw1.symm))
      obtain ⟨p, hp⟩ := han_quot
      exact ⟨p, hp.congr hev.symm⟩
  have hG_eq_h : ∀ w ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹),
      G w = (c₂ / 2) * (1 - w) ^ 2 * h w := by
    intro w hw
    rcases eq_or_ne w 1 with rfl | hw1
    · simp [h, hG0]
    · have h1mw : (1 - w) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hw1.symm)
      have hc2_ne : c₂ / 2 ≠ 0 := div_ne_zero (div_ne_zero hσ' hp0') two_ne_zero
      simp only [h, hw1, ↓reduceIte]
      dsimp only [c₂]
      field_simp
  have hh_re_pos : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, 0 < (h w).re := by
    intro w hw
    rcases eq_or_ne w 1 with rfl | hw1
    · simp [h]
    · have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hqf := one_sub_sq_mul_quadFactor hTail hmean hw_norm
      have hGw_qf : G w = ((1 - w) ^ 2 / (μ.real {0} : ℂ)) * quadFactor μ w := by
        dsimp only [G]
        rw [invBranchFn_def]
        have hsub_pgf : w - complexPgf μ w = -(complexPgf μ w - w) := by ring
        rw [hsub_pgf, ← hqf]
        field_simp
        ring
      have h1mw : (1 - w) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hw1.symm)
      have hh_qf : h w = ((2 : ℂ) / (σSq : ℂ)) * quadFactor μ w := by
        simp only [h, hw1, ↓reduceIte, c₂]
        rw [hGw_qf]
        field_simp
      have hsum_qf := summable_quadFactor hTail hw_norm
      have hterm_re : ∀ j : ℕ,
          (((μ.real {j + 2} : ℝ) : ℂ) *
            ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℂ) * w ^ m).re =
          μ.real {j + 2} *
            ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℝ) * (w ^ m).re := fun j ↦ by
        rw [Complex.re_ofReal_mul, Complex.re_sum]
        congr 2
        funext m
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      have hre_qf : (quadFactor μ w).re = ∑' j : ℕ, μ.real {j + 2} *
          ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℝ) * (w ^ m).re := by
        rw [quadFactor]
        simp_rw [← Complex.reCLM_apply]
        rw [Complex.reCLM.map_tsum hsum_qf]
        exact tsum_congr hterm_re
      obtain ⟨_, _, hsum_j1, htsum_j1⟩ := tsum_nat_add_two_mul_measureReal hTail hmean
      have hre_ge : μ.real {0} / 2 ≤ (quadFactor μ w).re := by
        rw [hre_qf, ← htsum_j1, ← tsum_div_const]
        have hsum_re : Summable (fun j : ℕ ↦ μ.real {j + 2} *
            ∑ m ∈ Finset.range (j + 1), ((j + 1 - m : ℕ) : ℝ) * (w ^ m).re) :=
          (Complex.reCLM.summable hsum_qf).congr hterm_re
        refine (hsum_j1.div_const 2).tsum_le_tsum (fun j ↦ ?_) hsum_re
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (re_sum_range_nat_sub_mul_pow_ge hw_norm (j + 1))
          measureReal_nonneg
      have hh_re_eq : (h w).re = (2 / σSq) * (quadFactor μ w).re := by
        rw [hh_qf, show ((2 : ℂ) / (σSq : ℂ)) = (((2 / σSq : ℝ)) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
      rw [hh_re_eq]
      have hpos_prod : 0 < (2 / σSq) * (μ.real {0} / 2) := by positivity
      have hle_prod : (2 / σSq) * (μ.real {0} / 2) ≤ (2 / σSq) * (quadFactor μ w).re :=
        mul_le_mul_of_nonneg_left hre_ge (by positivity)
      linarith
  let O₁ : Set ℂ := Metric.ball 0 (Real.exp β⁻¹) ∩ {w : ℂ | 0 < (h w).re}
  have hO₁_open : IsOpen O₁ :=
    (Complex.continuous_re.comp_continuousOn hh_global_an.continuousOn).isOpen_inter_preimage
      Metric.isOpen_ball isOpen_Ioi
  have hO₁_sub : Metric.closedBall (0 : ℂ) 1 ⊆ O₁ := fun w hw ↦
    ⟨Metric.closedBall_subset_ball hR_exp hw, hh_re_pos w hw⟩
  obtain ⟨R₀, hR₀_gt, hR₀_sub⟩ := exists_ball_gt_one_subset_of_closedBall_subset hO₁_open hO₁_sub
  let g : ℂ → ℂ := fun w ↦ (1 - w) * (h w) ^ (1 / 2 : ℂ)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R₀) :=
    (((differentiableOn_const 1).sub differentiableOn_id).mul
      (hh_global_an.differentiableOn.mono (fun w hw ↦ (hR₀_sub hw).1) |>.cpow_const
        fun w hw ↦ Or.inl (hR₀_sub hw).2)).analyticOnNhd Metric.isOpen_ball
  have hg_sq : ∀ w ∈ Metric.ball (0 : ℂ) R₀,
      g w ^ 2 = (γ : ℂ) ^ 2 * (1 - invBranchFn μ w) := by
    intro w hw
    have hw_ne : h w ≠ 0 := Complex.slitPlane_ne_zero (Or.inl (hR₀_sub hw).2)
    have hpow2 : ((h w) ^ (1 / 2 : ℂ)) ^ 2 = h w := by
      rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_nat_mul]
      have hexp : (2 : ℕ) * (Complex.log (h w) * (1 / 2 : ℂ)) = Complex.log (h w) := by
        push_cast; ring
      rw [hexp, Complex.exp_log hw_ne]
    have hγ2 : (γ : ℂ) ^ 2 = (2 * (μ.real {0} : ℂ)) / (σSq : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    calc g w ^ 2
        = (1 - w) ^ 2 * ((h w) ^ (1 / 2 : ℂ)) ^ 2 := by dsimp only [g]; ring
      _ = (1 - w) ^ 2 * h w := by rw [hpow2]
      _ = ((2 * (μ.real {0} : ℂ)) / (σSq : ℂ)) * G w := by
          rw [hG_eq_h w (hR₀_sub hw).1]; simp only [c₂]; field_simp
      _ = (γ : ℂ) ^ 2 * (1 - invBranchFn μ w) := by rw [hγ2]
  have hg1 : g 1 = 0 := by simp [g]
  have hg_d1 : deriv g 1 = -1 := by
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR₀_gt
    have hpow_d := (hh_global_an 1 (hR₀_sub h1_mem).1).differentiableAt.hasDerivAt.cpow_const
      (Or.inl (hR₀_sub h1_mem).2) (c := (1 / 2 : ℂ))
    have hhas := ((hasDerivAt_const 1 (1 : ℂ)).sub (hasDerivAt_id 1)).mul hpow_d
    have hh1_val : h 1 = 1 := by simp [h]
    change deriv (((fun x : ℂ ↦ 1) - id) * fun x : ℂ ↦ (h x) ^ (1 / 2 : ℂ)) 1 = -1
    rw [hhas.deriv, hh1_val]
    simp
  have hg_deriv_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, deriv g w ≠ 0 := by
    intro w hw
    rcases eq_or_ne w 1 with rfl | hw1
    · rw [hg_d1]; norm_num
    · have hw_ball : w ∈ Metric.ball (0 : ℂ) R₀ := Metric.closedBall_subset_ball hR₀_gt hw
      have hev : (fun z ↦ g z ^ 2) =ᶠ[𝓝 w] fun z ↦ (γ : ℂ) ^ 2 * (1 - invBranchFn μ z) := by
        filter_upwards [Metric.ball_mem_nhds w (by
          rw [Metric.mem_ball] at hw_ball; exact sub_pos.mpr hw_ball)] with z hz
        have hz_ball : z ∈ Metric.ball (0 : ℂ) R₀ := by
          rw [Metric.mem_ball] at hw_ball hz ⊢; linarith [dist_triangle z w 0]
        exact hg_sq z hz_ball
      have hd1 : HasDerivAt (fun z ↦ g z ^ 2) (2 * g w ^ 1 * deriv g w) w :=
        (hg_an w hw_ball).differentiableAt.hasDerivAt.pow 2
      have hd2 : HasDerivAt (fun z ↦ (γ : ℂ) ^ 2 * (1 - invBranchFn μ z))
          ((γ : ℂ) ^ 2 * (0 - deriv (invBranchFn μ) w)) w :=
        ((hasDerivAt_const w (1 : ℂ)).sub
          ((analyticOnNhd_invBranchFn hTail w
            (hR₀_sub hw_ball).1).differentiableAt.hasDerivAt)).const_mul _
      have heq_d := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hinv_ne : deriv (invBranchFn μ) w ≠ 0 :=
        deriv_invBranchFn_ne_zero_of_closedBall_ne_one hTail hmean hp0 haper hw hw1
      intro hdg0
      rw [hdg0, mul_zero] at heq_d
      have hprod0 : (γ : ℂ) ^ 2 * (0 - deriv (invBranchFn μ) w) = 0 := heq_d.symm
      rw [mul_eq_zero, sub_eq_zero] at hprod0
      rcases hprod0 with h0 | h0
      · exact pow_ne_zero 2 hγ_ne h0
      · exact hinv_ne h0.symm
  have hg_inj_closed : Set.InjOn g (Metric.closedBall (0 : ℂ) 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hsq_eq : (γ : ℂ) ^ 2 * (1 - invBranchFn μ w₁) =
        (γ : ℂ) ^ 2 * (1 - invBranchFn μ w₂) := by
      rw [← hg_sq w₁ (Metric.closedBall_subset_ball hR₀_gt hw₁),
        ← hg_sq w₂ (Metric.closedBall_subset_ball hR₀_gt hw₂), heq]
    have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hinv_eq : invBranchFn μ w₁ = invBranchFn μ w₂ := by
      have h1 : 1 - invBranchFn μ w₁ = 1 - invBranchFn μ w₂ :=
        mul_left_cancel₀ (pow_ne_zero 2 hγ_ne) hsq_eq
      linear_combination -h1
    exact injOn_invBranchFn_closedBall hTail hmean hp0 haper hw₁ hw₂ hinv_eq
  let O₂ : Set ℂ := Metric.ball 0 R₀ ∩ {w : ℂ | deriv g w ≠ 0}
  have hO₂_open : IsOpen O₂ :=
    hg_an.deriv.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
  have hO₂_sub : Metric.closedBall (0 : ℂ) 1 ⊆ O₂ := fun w hw ↦
    ⟨Metric.closedBall_subset_ball hR₀_gt hw, hg_deriv_ne w hw⟩
  obtain ⟨R₁, hR₁_gt, hR₁_sub⟩ := exists_ball_gt_one_subset_of_closedBall_subset hO₂_open hO₂_sub
  let R₂ : ℝ := (1 + R₁) / 2
  have hR₂_gt : 1 < R₂ := by dsimp only [R₂]; linarith
  have hR₂_lt : R₂ < R₁ := by dsimp only [R₂]; linarith
  have hinj_ball : ∃ r_w : ℝ, 1 < r_w ∧ r_w ≤ R₁ ∧ Set.InjOn g (Metric.ball (0 : ℂ) r_w) := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ p : ℂ × ℂ,
        p.1 ∈ Metric.ball (0 : ℂ) (1 + (R₂ - 1) / (n + 1 : ℝ)) ∧
        p.2 ∈ Metric.ball (0 : ℂ) (1 + (R₂ - 1) / (n + 1 : ℝ)) ∧
        g p.1 = g p.2 ∧ p.1 ≠ p.2 := fun n ↦ by
      have hrn1 : 1 < 1 + (R₂ - 1) / (n + 1 : ℝ) := by
        have h1 : 0 < (R₂ - 1) / (n + 1 : ℝ) := by positivity
        linarith
      have hrn2 : 1 + (R₂ - 1) / (n + 1 : ℝ) ≤ R₁ := by
        have h1 : (R₂ - 1) / (n + 1 : ℝ) ≤ R₂ - 1 := div_le_self (by linarith) (by norm_num)
        linarith
      have hninj := hnot (1 + (R₂ - 1) / (n + 1 : ℝ)) hrn1 hrn2
      rw [Set.InjOn] at hninj
      push Not at hninj
      obtain ⟨x, hx, y, hy, hxy, hne⟩ := hninj
      exact ⟨(x, y), hx, hy, hxy, hne⟩
    choose seq hseq1 hseq2 hseq_eq hseq_ne using hex
    have hmem_K : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : ℂ) R₂ ×ˢ Metric.closedBall (0 : ℂ) R₂ :=
      fun n ↦ by
        have hrad_le : 1 + (R₂ - 1) / (n + 1 : ℝ) ≤ R₂ := by
          have h1 : (R₂ - 1) / (n + 1 : ℝ) ≤ R₂ - 1 := div_le_self (by linarith) (by norm_num)
          linarith
        refine ⟨Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hseq1 n)).le.trans hrad_le),
          Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hseq2 n)).le.trans hrad_le)⟩
    obtain ⟨⟨x, y⟩, _, sub, hsub_mono, hsub_lim⟩ :=
      ((isCompact_closedBall (0 : ℂ) R₂).prod (isCompact_closedBall (0 : ℂ) R₂)).tendsto_subseq
        hmem_K
    have hx_lim : Tendsto (fun k ↦ (seq (sub k)).1) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp hsub_lim
    have hy_lim : Tendsto (fun k ↦ (seq (sub k)).2) atTop (𝓝 y) :=
      continuous_snd.continuousAt.tendsto.comp hsub_lim
    have htend_rad : Tendsto (fun k : ℕ ↦ 1 + (R₂ - 1) / (sub k + 1 : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (R₂ - 1) / (sub k + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h1
    have hx_closed : x ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_tendsto_of_tendsto hx_lim.norm htend_rad
        (Eventually.of_forall fun k ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp (hseq1 (sub k))).le)
    have hy_closed : y ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_tendsto_of_tendsto hy_lim.norm htend_rad
        (Eventually.of_forall fun k ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp (hseq2 (sub k))).le)
    have hx_ball : x ∈ Metric.ball (0 : ℂ) R₁ := Metric.closedBall_subset_ball hR₁_gt hx_closed
    have hy_ball : y ∈ Metric.ball (0 : ℂ) R₁ := Metric.closedBall_subset_ball hR₁_gt hy_closed
    have hgx_lim : Tendsto (fun k ↦ g (seq (sub k)).1) atTop (𝓝 (g x)) :=
      (hg_an x (hR₁_sub hx_ball).1).continuousAt.tendsto.comp hx_lim
    have hgy_lim : Tendsto (fun k ↦ g (seq (sub k)).2) atTop (𝓝 (g y)) :=
      (hg_an y (hR₁_sub hy_ball).1).continuousAt.tendsto.comp hy_lim
    have hgx_eq : g x = g y :=
      tendsto_nhds_unique hgx_lim (hgy_lim.congr fun k ↦ (hseq_eq (sub k)).symm)
    have hxy_eq : x = y := hg_inj_closed hx_closed hy_closed hgx_eq
    subst hxy_eq
    obtain ⟨ρ_x, hρ_x, δ_x, hδ_x, _, _, _, hf_prop⟩ := Complex.exists_localInverse_analyticOnNhd
      Metric.isOpen_ball (hR₁_sub hx_ball).1 hg_an (hR₁_sub hx_ball).2
    have hev_x : ∀ᶠ k in atTop, (seq (sub k)).1 ∈ Metric.ball x ρ_x :=
      hx_lim.eventually (Metric.ball_mem_nhds x hρ_x)
    have hev_y : ∀ᶠ k in atTop, (seq (sub k)).2 ∈ Metric.ball x ρ_x :=
      hy_lim.eventually (Metric.ball_mem_nhds x hρ_x)
    have hev_gx : ∀ᶠ k in atTop, g (seq (sub k)).1 ∈ Metric.ball (g x) δ_x :=
      hgx_lim.eventually (Metric.ball_mem_nhds (g x) hδ_x)
    obtain ⟨k, hkx, hky, hkgx⟩ := (hev_x.and (hev_y.and hev_gx)).exists
    have h1 := (hf_prop (g (seq (sub k)).1) hkgx).2.2 (seq (sub k)).1 hkx rfl
    have h2 := (hf_prop (g (seq (sub k)).1) hkgx).2.2 (seq (sub k)).2 hky (hseq_eq (sub k)).symm
    exact hseq_ne (sub k) (h1.trans h2.symm)
  obtain ⟨r_w, hr_w_gt, hr_w_le, hr_w_inj⟩ := hinj_ball
  have hr_w_sub : Metric.ball (0 : ℂ) r_w ⊆ Metric.ball (0 : ℂ) R₀ :=
    fun w hw ↦ (hR₁_sub (Metric.ball_subset_ball hr_w_le hw)).1
  have hr_w_deriv : ∀ w ∈ Metric.ball (0 : ℂ) r_w, deriv g w ≠ 0 :=
    fun w hw ↦ (hR₁_sub (Metric.ball_subset_ball hr_w_le hw)).2
  obtain ⟨hopen_V, GInv, hGInv_an, hGInv_left, hGInv_mem, hGInv_deriv⟩ :=
    exists_global_analytic_inverse Metric.isOpen_ball (hg_an.mono hr_w_sub) hr_w_inj hr_w_deriv
  have h1_rw : (1 : ℂ) ∈ Metric.ball (0 : ℂ) r_w := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hr_w_gt
  have hGInv0 : GInv 0 = 1 := by rw [← hg1]; exact hGInv_left 1 h1_rw
  have hGInv_d0 : deriv GInv 0 = -1 := by rw [← hg1, hGInv_deriv 1 h1_rw, hg_d1]; norm_num
  exact ⟨r_w, g, GInv, g '' Metric.ball (0 : ℂ) r_w, hr_w_gt, hg_an.mono hr_w_sub,
    fun w hw ↦ hg_sq w (hr_w_sub hw), hg1, hg_d1, hopen_V, rfl, hGInv_an,
    hGInv_left, hGInv_mem, hGInv0, hGInv_d0⟩

end Papers.arxiv_2305_03690
