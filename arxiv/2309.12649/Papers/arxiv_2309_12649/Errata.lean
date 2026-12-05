module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.PsiMixingCorollaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Boundary and Numerical Witnesses for Source Statement Notes

Compiling Lean witnesses on genuine Rényi-type continued fraction carriers illustrating the
boundary restrictions and exact symbolic constants recorded in `README.md#formalization-notes`:

- `Papers.arxiv_2309_12649.renyiExtDigit_zero_one_zero_ne`: at the boundary point
  $(1, 0) \in I^2$, $\overline{a}_0(1, 0) = N + 1 \ne N = a_1(0)$.
- `Papers.arxiv_2309_12649.one_div_le_renyiStateError_one_zero`,
  `Papers.arxiv_2309_12649.renyiInitBound_lt_one_div`: at $t = 0$, $\alpha^0_{N, 1} \ge 1 / N >
  \delta_N$, verifying that $\delta_N$ bounds $|G^t_{N, 1}(s) - G_N(s)|$ only on
  $[1 / (N + 1), 1)$ and not on all of $I$.
- `Papers.arxiv_2309_12649.truncation_underestimates_at_two`: strict lower bounds showing that the
  decimal truncations $0.171$, $0.251$, $0.348$, $0.14018$, and $0.612302575$ at $N = 2$
  underestimate the exact symbolic constants.

## Main declarations

- `Papers.arxiv_2309_12649.renyiExtDigit_zero_one_zero_ne`
- `Papers.arxiv_2309_12649.one_div_le_renyiStateError_one_zero`
- `Papers.arxiv_2309_12649.renyiInitBound_lt_one_div`
- `Papers.arxiv_2309_12649.truncation_underestimates_at_two`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 2.2, lines 239–244: `renyiExtDigit_zero_one_zero_ne`.
- Section 3, `Theorem \ref{th.3.1}` (lines 529–546), eq. `(3.17)` (lines 750–755), and Appendix A
  (lines 1281–1300): `one_div_le_renyiStateError_one_zero`, `renyiInitBound_lt_one_div`,
  `truncation_underestimates_at_two`.
- Section 4, line 920 and `Corollary \ref{cor.4.3}` (line 1167): `truncation_underestimates_at_two`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2309_12649

private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)

/-- At the boundary point $(1, 0) \in I^2$, $\overline{a}_0(1, 0) = N + 1 \ne N = a_1(0)$,
illustrating why the coordinate identity $\overline{a}_0(x, y) = a_1(y)$ requires $x \ne 1$. -/
theorem renyiExtDigit_zero_one_zero_ne {N : ℕ} (hN : 2 ≤ N) :
    renyiExtDigit N 0 (1, 0) = ((N + 1 : ℕ) : ℕ∞) ∧
      renyiDigit₁ N 0 = (N : ℕ∞) ∧
      renyiExtDigit N 0 (1, 0) ≠ renyiDigit₁ N 0 := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have h0 : renyiDigit₁ N 0 = (N : ℕ∞) := by
    rw [renyiDigit₁_eq_coe_iff hN1 le_rfl 0]
    simp only [Set.Icc.coe_zero]
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    exact ⟨by rw [div_self hN_pos.ne', sub_self],
      sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith))⟩
  have h1 : renyiExtDigit N 0 (1, 0) = ((N + 1 : ℕ) : ℕ∞) := by
    rw [renyiExtDigit_def, zero_sub, renyiNatExtZPow_neg_one, renyiNatExtInv_def, h0,
      renyiExtBranch_coe]
    exact renyiDigit₁_renyiBranch_one hN1 le_rfl
  refine ⟨h1, h0, ?_⟩
  rw [h1, h0]
  exact_mod_cast (by omega : N + 1 ≠ N)

/-- At $t = 0$, $\alpha^0_{N, 1} \ge 1 / N > \delta_N$ for every $2 \le N$, showing that
$\delta_N$ is the supremum of $|G^t_{N, 1}(s) - G_N(s)|$ only over $s \in [1 / (N + 1), 1)$
and not over all $s \in I$. -/
theorem one_div_le_renyiStateError_one_zero {N : ℕ} (hN : 2 ≤ N) :
    1 / (N : ℝ) ≤ renyiStateError N 0 1 := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hcont : Continuous fun s : I ↦ renyiCDF N s := by
    have heq : (fun s : I ↦ renyiCDF N s) = fun s : I ↦
        (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
          Real.log (((s : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)) :=
      funext (renyiCDF_eq_log hN)
    rw [heq]
    refine continuous_const.mul (Continuous.log ?_ fun s ↦ ?_)
    · exact ((continuous_subtype_val.add continuous_const).sub continuous_const).div_const _
    · exact (div_pos (by linarith [s.2.1]) hN1_pos).ne'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.1 hcont 0 η hη
  let r : ℝ := min (1 / (2 * ((N : ℝ) + 1))) (δ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_branch : r < 1 / ((N : ℝ) + 1) := by
    have h1 : r ≤ 1 / (2 * ((N : ℝ) + 1)) := min_le_left _ _
    have h2 : 1 / (2 * ((N : ℝ) + 1)) < 1 / ((N : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hbranch_le : 1 / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr_pos.le, hr_lt_branch.le.trans hbranch_le⟩
  let s : I := ⟨r, hr_mem⟩
  have hGs_lt : renyiCDF N s < η := by
    have hG0 : renyiCDF N 0 = 0 := by
      rw [renyiCDF_eq_log hN]; simp [div_self hN1_pos.ne']
    have hdist : dist s 0 < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_pos hr_pos]
      have h1 : r ≤ δ / 2 := min_le_right _ _
      linarith
    have h1 := hδ s hdist
    rw [Real.dist_eq, hG0, sub_zero, abs_of_nonneg (by rw [renyiCDF_def]; exact measureReal_nonneg)]
      at h1
    exact h1
  have hGt_eq : renyiStateCDF N 0 1 s = 1 / (N : ℝ) := by
    have hset : renyiState N 0 1 ⁻¹' Set.Iio s =ᵐ[renyiCondMeasure N 0] renyiCylinder N ![N] := by
      rw [eventuallyEqSet_iff]
      have hne1 : ∀ᵐ u ∂(renyiCondMeasure N 0), u ≠ (1 : I) := by
        rw [ae_iff]; push Not; simp [measure_singleton]
      filter_upwards [hne1] with u hu1
      simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe]
      rw [coe_renyiState_succ_of_ne_one hN1 0 0 hu1, renyiState_zero, Set.Icc.coe_zero,
        add_zero, zero_add]
      have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
      have hd_ge : (N : ℝ) ≤ (renyiNatDigit N 1 u : ℝ) :=
        by exact_mod_cast le_renyiNatDigit hN1 (Or.inl hu1)
      constructor
      · intro hlt
        have hd_lt : (renyiNatDigit N 1 u : ℝ) < (N : ℝ) + 1 := by
          by_contra hge; push Not at hge
          have hbr_ge : 1 / ((N : ℝ) + 1) ≤ 1 - (N : ℝ) / (renyiNatDigit N 1 u : ℝ) := by
            have h1 : 1 - (N : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) := by field_simp; ring
            rw [← h1, sub_le_sub_iff_left, div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
          linarith [show (s : ℝ) = r from rfl]
        have hd_eq : renyiNatDigit N 1 u = N := by
          have hd_nat : renyiNatDigit N 1 u < N + 1 := by
            exact_mod_cast (show (renyiNatDigit N 1 u : ℝ) < ((N + 1 : ℕ) : ℝ) by
              push_cast; linarith)
          have hd_ge_nat : N ≤ renyiNatDigit N 1 u := le_renyiNatDigit hN1 (Or.inl hu1)
          omega
        rw [renyiCylinder_def, Set.mem_ofPred_eq]
        intro j; fin_cases j
        rw [renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1), hd_eq]; rfl
      · intro hcyl
        rw [renyiCylinder_def, Set.mem_ofPred_eq] at hcyl
        have h0 := hcyl ⟨0, zero_lt_one⟩
        rw [renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1)] at h0
        have hd_eq : renyiNatDigit N 1 u = N := ENat.natCast_inj.1 h0
        rw [hd_eq, div_self (by positivity), sub_self]
        exact hr_pos
    rw [renyiStateCDF_def, measureReal_congr hset,
      renyiCondMeasure_real_renyiCylinder_one hN le_rfl 0, renyiTransProb_def]
    simp only [Set.Icc.coe_zero, zero_add]
    field_simp [hN1_pos.ne']
  have habs := abs_renyiStateCDF_sub_renyiCDF_le hN 0 1 s
  rw [hGt_eq] at habs
  have hle := (le_abs_self _).trans habs
  linarith

/-- Strict inequality $\delta_N < 1 / N$ for all $2 \le N$. -/
theorem renyiInitBound_lt_one_div {N : ℕ} (hN : 2 ≤ N) :
    renyiInitBound N < 1 / (N : ℝ) := by
  rw [renyiInitBound_def]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hlog_le : Real.log ((N : ℝ) / ((N : ℝ) - 1)) ≤ 1 / ((N : ℝ) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos
      (x := (N : ℝ) / ((N : ℝ) - 1)) (div_pos (by linarith) hN1_pos)
    have h2 : (N : ℝ) / ((N : ℝ) - 1) - 1 = 1 / ((N : ℝ) - 1) := by field_simp; ring
    linarith
  have hlog2_ge : 1 / ((N : ℝ) ^ 2) ≤ Real.log ((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos
      (x := (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) (div_pos (by positivity) (by nlinarith))
    have h2 : 1 - ((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1))⁻¹ = 1 / ((N : ℝ) ^ 2) := by
      field_simp; ring
    linarith
  have hquot_ge : ((N : ℝ) - 1) / ((N : ℝ) ^ 2) ≤
      (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ * Real.log ((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) := by
    have hinv_ge : (N : ℝ) - 1 ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ := by
      rw [le_inv_comm₀ hN1_pos hlog_pos]; simpa only [one_div] using hlog_le
    calc
      ((N : ℝ) - 1) / ((N : ℝ) ^ 2) = ((N : ℝ) - 1) * (1 / ((N : ℝ) ^ 2)) := by ring
      _ ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ * Real.log ((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) :=
          mul_le_mul hinv_ge hlog2_ge (by positivity) (inv_nonneg.2 hlog_pos.le)
  have halg : 2 / ((N : ℝ) + 1) - ((N : ℝ) - 1) / ((N : ℝ) ^ 2) < 1 / (N : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    have hid : (1 / (N : ℝ) + ((N : ℝ) - 1) / ((N : ℝ) ^ 2)) * ((N : ℝ) + 1) =
        (2 * (N : ℝ) ^ 2 + (N : ℝ) - 1) / ((N : ℝ) ^ 2) := by
      field_simp; ring
    rw [hid, lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Strict lower bounds showing that the 3- and 5-digit decimal truncations in
`Theorem \ref{th.3.1}` and `Corollary \ref{cor.4.3}` at $N = 2$ underestimate the exact
symbolic constants. -/
theorem truncation_underestimates_at_two :
    (0.171 : ℝ) < renyiKernelSup 2 ∧
      (0.251 : ℝ) < renyiInitBound 2 ∧
      (0.348 : ℝ) < renyiContractionRate 2 ∧
      (0.14018 : ℝ) < renyiFutureError 2 2 ∧
      (0.612302575 : ℝ) <
        (renyiFutureError 2 1 + renyiFutureError 2 2) / (1 - renyiFutureError 2 2) := by
  have hsq2_hi : Real.sqrt 2 < 141422 / 100000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi_lo : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hl2_lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpi_sq_lo : 3.141592 ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hpi_sq_hi : Real.pi ^ 2 < 3.141593 ^ 2 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_nonneg (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [renyiKernelSup_def]; norm_num; linarith
  · rw [renyiInitBound_def]
    norm_num
    have hpow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by norm_num
    have hlog_pow : (84 : ℝ) * Real.log 2 < (53 : ℝ) * Real.log 3 := by
      have h1 := Real.log_lt_log (by positivity) hpow
      simpa [Real.log_pow] using h1
    have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hquot : (Real.log 2)⁻¹ * Real.log (4 / 3) < 22 / 53 := by
      rw [inv_mul_lt_iff₀ hl2_pos, h43]
      linarith
    linarith
  · rw [renyiContractionRate_two]; linarith
  · rw [renyiFutureError_two_two_eq]; nlinarith
  · rw [renyiFutureError_one_eq le_rfl, renyiFutureError_two_two_eq]
    norm_num
    have hden_pos : 0 < 1 - (Real.pi ^ 2 / 6 * Real.log 2 - 1) := by nlinarith
    rw [lt_div_iff₀ hden_pos]
    nlinarith

end Papers.arxiv_2309_12649
end
