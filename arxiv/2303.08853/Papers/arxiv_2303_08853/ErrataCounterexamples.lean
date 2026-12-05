module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel López Garza, "Finite Transforms
   with Applications to Bessel Differential Equations of Order Higher than Two",
   arXiv:2303.08853, https://arxiv.org/abs/2303.08853v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08853.MaclaurinAndZTransform
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Errata Counterexamples for `arXiv:2303.08853`

Compiling counterexamples under the source paper's standing assumptions demonstrating that four
compiled formulas in Gabriel López Garza, *Finite Transforms with Applications to Bessel
Differential Equations of Order Higher than Two* (`arXiv:2303.08853`) are mathematically false as
printed, alongside references to their repaired counterparts in this formalization:

1. **Erratum 1 (`erratum_bei_zero_and_sin_sign`)**: Section 3, Example 1, Equation `(\ref{bet6})`
   and Section 5, Table 1 write `{0, -1, 0, 1, \dots}` for `Bei_0` and
   `\sin t`, whereas both equal `s (1 + s^2)⁻¹ = {0, 1, 0, -1, \dots}`.
2. **Erratum 2 (`erratum_scaled_bessel_signs`)**: Section 3, Example 1, Equations `(\ref{13g})` and
   `(\ref{14g})` assign `\lambda^k` to `J_\nu(\sqrt{\lambda}\,t)` and `(-\lambda)^k` to
   `I_\nu(\sqrt{\lambda}\,t)`; at `\lambda = 1, \nu = 0, t = 1` this equates `J_0(1)` with `I_0(1)`.
3. **Erratum 3 (`erratum_limB_positive_order`)**: Section 3, Example 1, Equation `(\ref{limB})`
   states `a_m = \lim_{t \to 0^+} L_\nu^{[m]} f(t)` without dividing by `f_{0,\nu}(t)`; at
   `\nu = 1/2` and `f(t) = I_{1/2}(t)` (`a_0 = 1`), `\lim_{t \to 0^+} I_{1/2}(t) = 0 \neq 1`.
4. **Erratum 4 (`erratum_ztransform_exponent`)**: Section 4, Equation `(\ref{e342t2})` expands
   `3z / (z - 3)` as `3 \sum_{n=0}^\infty 3 / z^n` instead of `3 \sum_{n=0}^\infty 3^n / z^n`;
   at `z = 5` (`|z| = 5 > 3`), the printed series evaluates to `45/4 \neq 15/2`.
-/

public section

namespace Papers.arxiv_2303_08853

open PowerSeries Filter Topology

/-- **Erratum 1** (`arXiv:2303.08853`, Section 3, Example 1, Equation `(\ref{bet6})`, and
Section 5, Table 1, ): the `n = 1` coefficient of both
`\mathcal{T}_{B_0}[Bei_0]` and `\mathcal{T}_M[\sin]` is `+1` (matching `s (1 + s^2)⁻¹`),
disproving the printed sequence `{0, -1, 0, 1, \dots}`. -/
theorem erratum_bei_zero_and_sin_sign :
    Real.sin ((3 * (0 : ℝ) + 2 * (1 : ℕ)) * Real.pi / 4) = 1 ∧
      Real.sin ((3 * (0 : ℝ) + 2 * (1 : ℕ)) * Real.pi / 4) ≠ -1 ∧
      iteratedDeriv 1 Real.sin 0 = 1 ∧
      iteratedDeriv 1 Real.sin 0 ≠ -1 ∧
      coeff 1 sinHalfPiSeries = 1 := by
  have h1 : Real.sin ((3 * (0 : ℝ) + 2 * (1 : ℕ)) * Real.pi / 4) = 1 := by
    have harg : (3 * (0 : ℝ) + 2 * (1 : ℕ)) * Real.pi / 4 = Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.sin_pi_div_two]
  have h2 : iteratedDeriv 1 Real.sin 0 = 1 := by
    rw [← coeff_maclaurinTransform, maclaurinTransform_sin, coeff_sinHalfPiSeries]
    have harg : Real.pi / 2 * ((1 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two]
  have h3 : coeff 1 sinHalfPiSeries = 1 := by
    rw [coeff_sinHalfPiSeries]
    have harg : Real.pi / 2 * ((1 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two]
  refine ⟨h1, ?_, h2, ?_, h3⟩ <;> linarith

/-- **Erratum 2** (`arXiv:2303.08853`, Section 3, Example 1, Equations `(\ref{13g})` and
`(\ref{14g})`): at `\lambda = 1 > 0`, `\nu = 0 \ge 0`, `t = 1 > 0`, the unnegated series
`1^{0/2} \sum_{k=0}^\infty 1^k f_{k,0}(1)` equals `I_0(1)` while the alternating series
`1^{0/2} \sum_{k=0}^\infty (-1)^k f_{k,0}(1)` equals `J_0(1)`, and `J_0(1) < I_0(1)`. -/
theorem erratum_scaled_bessel_signs :
    (∑' k : ℕ, (1 : ℝ) ^ k * besselMonomial 0 k 1) = Real.besselI 0 1 ∧
      (∑' k : ℕ, (-1 : ℝ) ^ k * besselMonomial 0 k 1) = Real.besselJ 0 1 ∧
      Real.besselJ 0 1 < Real.besselI 0 1 := by
  have hI_has : HasSum (fun k : ℕ ↦ (1 : ℝ) ^ k * besselMonomial 0 k 1) (Real.besselI 0 1) := by
    simpa only [one_pow] using hasSum_besselI_besselMonomial 0 1
  have hI : (∑' k : ℕ, (1 : ℝ) ^ k * besselMonomial 0 k 1) = Real.besselI 0 1 := hI_has.tsum_eq
  have hJ : (∑' k : ℕ, (-1 : ℝ) ^ k * besselMonomial 0 k 1) = Real.besselJ 0 1 :=
    (hasSum_besselJ_besselMonomial 0 1).tsum_eq
  have hsumI := hI_has.summable
  have hsumJ := (hasSum_besselJ_besselMonomial 0 1).summable
  have hdiff_sum : Summable (fun k : ℕ ↦
      (1 : ℝ) ^ k * besselMonomial 0 k 1 - (-1 : ℝ) ^ k * besselMonomial 0 k 1) :=
    hsumI.sub hsumJ
  have hnonneg : ∀ k : ℕ,
      0 ≤ (1 : ℝ) ^ k * besselMonomial 0 k 1 - (-1 : ℝ) ^ k * besselMonomial 0 k 1 := by
    intro k
    have hpos : 0 < besselMonomial 0 k 1 := besselMonomial_pos le_rfl zero_lt_one k
    have hle : (-1 : ℝ) ^ k ≤ (1 : ℝ) ^ k := by
      rw [one_pow]
      exact le_trans (le_abs_self _) (by simp)
    nlinarith
  have hterm1_pos :
      0 < (1 : ℝ) ^ 1 * besselMonomial 0 1 1 - (-1 : ℝ) ^ 1 * besselMonomial 0 1 1 := by
    have hpos : 0 < besselMonomial 0 1 1 := besselMonomial_pos le_rfl zero_lt_one 1
    norm_num at hpos ⊢
    linarith
  have hle_tsum :
      (1 : ℝ) ^ 1 * besselMonomial 0 1 1 - (-1 : ℝ) ^ 1 * besselMonomial 0 1 1 ≤
        ∑' k : ℕ, ((1 : ℝ) ^ k * besselMonomial 0 k 1 - (-1 : ℝ) ^ k * besselMonomial 0 k 1) :=
    hdiff_sum.le_tsum 1 fun k _ ↦ hnonneg k
  rw [hsumI.tsum_sub hsumJ, hI, hJ] at hle_tsum
  exact ⟨hI, hJ, by linarith⟩

/-- **Erratum 3** (`arXiv:2303.08853`, Section 3, Example 1, Equation `(\ref{limB})`):
at `\nu = 1/2 > 0`, `f(t) = I_{1/2}(t)` has `\mathcal{T}_{B_{1/2}}[I_{1/2}] = \{1, 1, 1, \dots\}`
(`a_0 = 1`), yet `\lim_{t \to 0^+} I_{1/2}(t) = 0 \neq 1`; dividing by `f_{0,1/2}(t)` yields
`\lim_{t \to 0^+} I_{1/2}(t) / f_{0,1/2}(t) = 1`. -/
theorem erratum_limB_positive_order :
    HasSum (fun n : ℕ ↦ (1 : ℝ) * besselMonomial (1 / 2) n 1) (Real.besselI (1 / 2) 1) ∧
      Tendsto (fun t : ℝ ↦ Real.besselI (1 / 2) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.besselI (1 / 2) t / besselMonomial (1 / 2) 0 t)
        (𝓝[>] 0) (𝓝 1) := by
  have hzero : Real.besselI (1 / 2) 0 = 0 := by
    rw [Real.besselI_zero]; norm_num
  have hcont_pair : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselI p.1 p.2) (1 / 2, 0) :=
    Real.continuousAt_besselI (Or.inr (by norm_num : (0 : ℝ) < 1 / 2))
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.besselI (1 / 2) t) 0 :=
    hcont_pair.comp (continuous_const.prodMk continuous_id).continuousAt
  have ht0 : Tendsto (fun t : ℝ ↦ Real.besselI (1 / 2) t) (𝓝[>] 0) (𝓝 0) := by
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    exact hzero.symm
  have ht_div :
      Tendsto (fun t : ℝ ↦ Real.besselI (1 / 2) t / besselMonomial (1 / 2) 0 t)
        (𝓝[>] 0) (𝓝 1) := by
    have hlim := tendsto_besselSeries_div_zero (by norm_num : (0 : ℝ) ≤ 1 / 2)
      zero_le_one zero_le_one (fun _ : ℕ ↦ (1 : ℝ)) (fun n ↦ by simp)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [(hasSum_besselI_besselMonomial (1 / 2) t).tsum_eq]
  exact ⟨hasSum_besselI_besselMonomial (1 / 2) 1, ht0, ht_div⟩

/-- **Erratum 4** (`arXiv:2303.08853`, Section 4, Equation `(\ref{e342t2})`):
at `z = 5` (`|z| = 5 > 3`), the printed series `3 \sum_{n=0}^\infty 3 / z^n` equals `45 / 4`,
whereas `3z / (z - 3) = 15 / 2` (which equals `3 \sum_{n=0}^\infty 3^n / z^n`). -/
theorem erratum_ztransform_exponent :
    (3 : ℂ) * zTransform (fun _ : ℕ ↦ (3 : ℂ)) 5 = 45 / 4 ∧
      (3 : ℂ) * 5 / (5 - 3) = 15 / 2 ∧
      (3 : ℂ) * zTransform (fun _ : ℕ ↦ (3 : ℂ)) 5 ≠ (3 : ℂ) * 5 / (5 - 3) := by
  have hz1 : 1 < ‖(5 : ℂ)‖ := by norm_num
  have hZ_const : zTransform (fun _ : ℕ ↦ (3 : ℂ)) 5 = 3 * zTransform (fun _ : ℕ ↦ (1 : ℂ)) 5 := by
    rw [zTransform_def, zTransform_def]
    have hfun : (fun n : ℕ ↦ (3 : ℂ) / (5 : ℂ) ^ n) =
        (fun n : ℕ ↦ (3 : ℂ) * ((1 : ℂ) / (5 : ℂ) ^ n)) := by
      ext n; ring
    rw [hfun, tsum_mul_left (a := (3 : ℂ)) (f := fun n : ℕ ↦ (1 : ℂ) / (5 : ℂ) ^ n)]
  have hval : (3 : ℂ) * zTransform (fun _ : ℕ ↦ (3 : ℂ)) 5 = 45 / 4 := by
    rw [hZ_const, zTransform_ones hz1]
    norm_num
  have hrhs : (3 : ℂ) * 5 / (5 - 3) = 15 / 2 := by norm_num
  refine ⟨hval, hrhs, ?_⟩
  rw [hval, hrhs]
  norm_num

end Papers.arxiv_2303_08853
