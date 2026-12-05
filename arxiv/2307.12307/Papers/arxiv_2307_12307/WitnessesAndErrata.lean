module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Papers.arxiv_2307_12307.SampleAverageProblem
public import Papers.arxiv_2307_12307.BCDAlgorithm

/-!
# Simulation Benchmark Witnesses and Source Discrepancy Counterexamples

Non-vacuity benchmark witnesses and compiling counterexamples on genuine system carriers for
`arXiv:2307.12307v1`:

1. **Section IV simulation parameter benchmark**: `simNumSubArrays` (`8`), `simNumUsers`
   (`15`), `simNumSamples` (`500`), `simNoiseVar` (`1`), `simPowerBudget` (`10`), `simWeights`
   (`1`), `simQoSThresholds` (`1 / 10`), and `exists_simulation_p2_p3_p4_feasible` instantiating
   Problems `(P2)`, `(P3)`, and `(P4)` with strictly positive sample-average WASR on the Section IV
   configuration (`N_e = 32` per sub-array absorbed into `F ∈ ℂ^{N × (K + 1)}`).
2. **Compiled-source discrepancy counterexamples**:
   - `erratum_eq12_unconjugated_counterexample`: strict MSE suboptimality (`1 / 2 < 5 / 2`) and
     failure of the MMSE identity for the unconjugated equalizer in Eqs. (12a)–(12b).
   - `erratum_eq14_log2_wmse_counterexample`: violation of the variational rate lower bound
     `1 - R_{c,k}` under the unscaled base-2 WMSE `ω ε - log_2 ω` in Eqs. (14), (16a), and (17).
   - `erratum_eq16_outer_nonmono_counterexample`: strict increase of unscaled base-2 WMSE and
     loss of common-stream constraint feasibility under the outer weight update `ω* = ε⁻¹` across
     Algorithm 1 iterations.
   - `erratum_p4_nonconvex_in_p_counterexample`: strict concavity (`Re(⟪\bar{\theta}_{p,0},
     f_0⟫) = -1 / 4 < 0`) and failure of convexity in `p` for Subproblem `(P4.1)` on both a
     nonempty `(P4)`-feasible power slice and the feasible power simplex when conjugate alignment
     fails.

## Main declarations

- `simNumSubArrays`, `simNumUsers`, `simNumSamples`, `simNoiseVar`, `simPowerBudget`,
  `simWeights`, `simQoSThresholds`, `exists_simulation_p2_p3_p4_feasible`.
- `unscaledWMSE`, `unscaledWMSE_def`.
- `erratum_eq12_unconjugated_counterexample`, `erratum_eq14_log2_wmse_counterexample`,
  `erratum_eq16_outer_nonmono_counterexample`, `erratum_p4_nonconvex_in_p_counterexample`.

## Source correspondence

- `arXiv:2307.12307v1`, Section IV: `simNumSubArrays`, `simNumUsers`, `simNumSamples`,
  `simNoiseVar`, `simPowerBudget`, `simWeights`, `simQoSThresholds`,
  `exists_simulation_p2_p3_p4_feasible`.
- `arXiv:2307.12307v1`, Section III.B, Eqs. (12a)–(12b) & (13):
  `erratum_eq12_unconjugated_counterexample`.
- `arXiv:2307.12307v1`, Section III.B, Eqs. (14), (16a) & (17): `unscaledWMSE`,
  `erratum_eq14_log2_wmse_counterexample`.
- `arXiv:2307.12307v1`, Section III.B–III.C, Eqs. (14), (16a) & Algorithm 1:
  `erratum_eq16_outer_nonmono_counterexample`.
- `arXiv:2307.12307v1`, Section III.C, Subproblem `(P4.1)`:
  `erratum_p4_nonconvex_in_p_counterexample`.

## Formalization Notes

1. **Conjugation in MMSE equalizers (`erratum_eq12_unconjugated_counterexample`)**:
   `arXiv:2307.12307v1` (Section III.B, Eqs. (12a)–(12b)) omits complex conjugation on
   `\mathbf{h}_k^H \mathbf{f}_i`. On a `1`-subarray, `1`-user system with `\mathbf{h}_1 =
   (1)`, `p = (1, 0)`, and `\mathbf{f}_c = (i)`, the unconjugated equalizer yields MSE `5 / 2`
   instead of the MMSE `1 / 2`.
2. **Base-2 logarithm scaling in WMSE (`erratum_eq14_log2_wmse_counterexample`,
   `erratum_eq16_outer_nonmono_counterexample`)**: `arXiv:2307.12307v1` (Section III.B, Eq. (14))
   defines `\xi_{i,k} = \omega_{i,k} \varepsilon_{i,k} - \log_2(\omega_{i,k})` without `1 / \ln 2`.
   This breaks Eq. (17) (`3 * (1 / 2) - \log_2 3 < 0 = 1 - R_{c,1}` at `\omega = 3, g = 1 / 2`)
   and causes outer weight updates `\omega* = \varepsilon⁻¹` to strictly increase unscaled WMSE
   and violate common-stream feasibility.
3. **Conditional convexity of `(P4.1)` in `\mathbf{p}`
   (`erratum_p4_nonconvex_in_p_counterexample`)**: `arXiv:2307.12307v1` (Section III.C, following
   Eq. (21d)) claims `(P4)` is unconditionally convex in `\mathbf{p}` for fixed
   `(\mathbf{F}, \mathbf{c}, \mathbf{G}, \mathbf{\Omega})`. When
   `\Re\{\langle \bar{\boldsymbol{\theta}}_{p,k}, \mathbf{f}_k \rangle\} < 0`, the objective
   contains `+ 2 |\Re\{\cdot\}| \sqrt{p_k}` and fails to be convex on both a nonempty
   `(P4)`-feasible power slice and the feasible power simplex.
-/

@[expose] public section

namespace Papers.arxiv_2307_12307

noncomputable section

open PaperLib
open scoped InnerProductSpace

/-! ### Standard Coordinate Basis Helpers -/

private def stdBasis (N : ℕ) (k : Fin N) : EuclideanSpace ℂ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm (fun n ↦ if n = k then 1 else 0)

private lemma stdBasis_apply (N : ℕ) (k n : Fin N) :
    stdBasis N k n = if n = k then 1 else 0 := rfl

private lemma stdBasis_inner_self {N : ℕ} (k : Fin N) :
    ⟪stdBasis N k, stdBasis N k⟫_ℂ = 1 := by
  rw [PiLp.inner_apply]
  have hterm : ∀ n : Fin N, ⟪stdBasis N k n, stdBasis N k n⟫_ℂ =
      if n = k then (1 : ℂ) else 0 := fun n ↦ by
    rw [stdBasis_apply]
    rcases eq_or_ne n k with rfl | h
    · simp
    · simp [h]
  simp_rw [hterm]
  simp

private lemma stdBasis_norm_le_one (N : ℕ) (k n : Fin N) :
    ‖stdBasis N k n‖ ≤ 1 := by
  rw [stdBasis_apply]
  split_ifs <;> simp

private lemma neg_stdBasis_norm_le_one (N : ℕ) (k n : Fin N) :
    ‖(-stdBasis N k) n‖ ≤ 1 := by
  change ‖-(stdBasis N k n)‖ ≤ 1
  rw [norm_neg]
  exact stdBasis_norm_le_one N k n

/-! ### Section IV Simulation Benchmark -/

/-- Section IV number of transmissive RIS sub-arrays (`N = 8`). -/
def simNumSubArrays : ℕ := 8

/-- Definitional equality for `simNumSubArrays`. -/
theorem simNumSubArrays_def : simNumSubArrays = 8 := rfl

/-- Section IV number of single-antenna downlink users (`K = 15`). -/
def simNumUsers : ℕ := 15

/-- Definitional equality for `simNumUsers`. -/
theorem simNumUsers_def : simNumUsers = 15 := rfl

/-- Section IV number of SAA channel error realizations (`M = 500`). -/
def simNumSamples : ℕ := 500

/-- Definitional equality for `simNumSamples`. -/
theorem simNumSamples_def : simNumSamples = 500 := rfl

/-- Section IV receiver AWGN variance (`σ^2 = 1`). -/
def simNoiseVar : ℝ := 1

/-- Definitional equality for `simNoiseVar`. -/
theorem simNoiseVar_def : simNoiseVar = 1 := rfl

/-- Section IV reference maximum transmit power budget (`P_t = 10` W, i.e., `10` dBW). -/
def simPowerBudget : ℝ := 10

/-- Definitional equality for `simPowerBudget`. -/
theorem simPowerBudget_def : simPowerBudget = 10 := rfl

/-- Section IV equal user priority weights (`u_k = 1`). -/
def simWeights : Fin simNumUsers → ℝ := fun _ ↦ 1

/-- Definitional equality for `simWeights`. -/
theorem simWeights_def (k : Fin simNumUsers) : simWeights k = 1 := rfl

/-- Section IV per-user QoS rate thresholds (`R_k^{th} = 1 / 10` bps/Hz). -/
def simQoSThresholds : Fin simNumUsers → ℝ := fun _ ↦ 1 / 10

/-- Definitional equality for `simQoSThresholds`. -/
theorem simQoSThresholds_def (k : Fin simNumUsers) : simQoSThresholds k = 1 / 10 := rfl

/-- Joint feasibility and positive sample-average WASR witness for Problems `(P2)`, `(P3)`, and
`(P4)` on the Section IV simulation benchmark (`N = 8`, `K = 15`, `M = 500`, `σ^2 = 1`, `P_t = 10`,
`R_k^{th} = 1 / 10`, `u_k = 1`). -/
theorem exists_simulation_p2_p3_p4_feasible :
    ∃ (h : Fin simNumSamples → ChannelEnsemble simNumSubArrays simNumUsers)
      (p : PowerAllocation simNumUsers)
      (F : RISPrecoder simNumSubArrays simNumUsers)
      (c : CommonRateAllocation simNumUsers),
      (p, F, c) ∈ p2FeasibleSet simNoiseVar simPowerBudget simQoSThresholds h ∧
      IsP3Feasible simNoiseVar simPowerBudget simQoSThresholds h p F c
        (mmseEqualizerEnsemble simNoiseVar h p F)
        (mmseWeightEnsemble simNoiseVar h p F) ∧
      IsP4Feasible simNoiseVar simPowerBudget simQoSThresholds
        (computeBCDCoeffs h (mmseEqualizerEnsemble simNoiseVar h p F)
          (mmseWeightEnsemble simNoiseVar h p F)) p F c ∧
      0 < saaWASR simNoiseVar simWeights h p F c := by
  let k₀ : Fin simNumSubArrays := ⟨0, by rw [simNumSubArrays_def]; norm_num⟩
  let e₀ : EuclideanSpace ℂ (Fin simNumSubArrays) := stdBasis simNumSubArrays k₀
  let h : Fin simNumSamples → ChannelEnsemble simNumSubArrays simNumUsers := fun _ _ ↦ e₀
  let p : PowerAllocation simNumUsers := ⟨10, fun _ ↦ 0⟩
  let F : RISPrecoder simNumSubArrays simNumUsers := ⟨e₀, fun _ ↦ e₀⟩
  let c : CommonRateAllocation simNumUsers := ⟨fun _ ↦ 1 / 10⟩
  have hinner : ⟪e₀, e₀⟫_ℂ = 1 := stdBasis_inner_self k₀
  have hcomm_inst : ∀ (m : Fin simNumSamples) (k : Fin simNumUsers),
      commonRate simNoiseVar (h m k) p F = Real.logb 2 11 := fun m k ↦ by
    rw [commonRate_def, commonSINR_def, commonSignalPower_def, interfCommonPower_def,
      simNoiseVar_def]
    change Real.logb 2 (1 + 10 * Complex.normSq ⟪e₀, e₀⟫_ℂ /
      ((∑ _j : Fin simNumUsers, (0 : ℝ) * Complex.normSq ⟪e₀, e₀⟫_ℂ) + 1)) = Real.logb 2 11
    rw [hinner, Complex.normSq_one]
    norm_num
  have hcomm_saa : ∀ k : Fin simNumUsers, saaCommonRate simNoiseVar h p F k = Real.logb 2 11 :=
    fun k ↦ by
      rw [saaCommonRate_def]
      simp_rw [hcomm_inst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, simNumSamples_def]
      norm_num
  have hpriv_inst : ∀ (m : Fin simNumSamples) (k : Fin simNumUsers),
      privateRate simNoiseVar (h m k) p F k = 0 := fun m k ↦ by
    rw [privateRate_def, privateSINR_def, privateSignalPower_def, interfPrivatePower_def,
      simNoiseVar_def]
    change Real.logb 2 (1 + (0 : ℝ) * Complex.normSq ⟪e₀, e₀⟫_ℂ /
      ((∑ _j ∈ Finset.univ.erase k, (0 : ℝ) * Complex.normSq ⟪e₀, e₀⟫_ℂ) + 1)) = 0
    simp
  have hpriv_saa : ∀ k : Fin simNumUsers, saaPrivateRate simNoiseVar h p F k = 0 := fun k ↦ by
    rw [saaPrivateRate_def]
    simp_rw [hpriv_inst]
    simp
  have hc_tot : c.total = 3 / 2 := by
    rw [CommonRateAllocation.total_def]
    change (∑ _k : Fin simNumUsers, (1 / 10 : ℝ)) = 3 / 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, simNumUsers_def]
    norm_num
  have hlog8 : Real.logb 2 8 = 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.logb, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  have hlog8_le : (3 : ℝ) ≤ Real.logb 2 11 := by
    rw [← hlog8]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hc_nonneg : c.IsNonneg := by
    rw [CommonRateAllocation.isNonneg_iff]
    intro _
    norm_num [c]
  have hp_feas : p.IsFeasible simPowerBudget := by
    rw [PowerAllocation.isFeasible_iff, simPowerBudget_def]
    exact ⟨by norm_num [p], fun _ ↦ le_rfl, by norm_num [p]⟩
  have hF_unit : F.IsUnitModulus := by
    rw [RISPrecoder.isUnitModulus_iff]
    exact ⟨fun n ↦ stdBasis_norm_le_one simNumSubArrays k₀ n,
      fun _ n ↦ stdBasis_norm_le_one simNumSubArrays k₀ n⟩
  have hσ_pos : 0 < simNoiseVar := by
    rw [simNoiseVar_def]
    exact zero_lt_one
  have hp2 : (p, F, c) ∈ p2FeasibleSet simNoiseVar simPowerBudget simQoSThresholds h := by
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, hc_nonneg, hp_feas, hF_unit⟩
    · rw [hc_tot, hcomm_saa k]
      linarith
    · simp only [c, simQoSThresholds_def, hpriv_saa k]
      norm_num
  have hp3 : IsP3Feasible simNoiseVar simPowerBudget simQoSThresholds h p F c
      (mmseEqualizerEnsemble simNoiseVar h p F) (mmseWeightEnsemble simNoiseVar h p F) := by
    refine p3_feasible_of_rate_feasible (by norm_num [simNumSamples_def]) hσ_pos simQoSThresholds h
      hc_nonneg hp_feas hF_unit (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [← saaCommonRate_def, hc_tot, hcomm_saa k]
      linarith
    · rw [← saaPrivateRate_def, hpriv_saa k]
      norm_num [c, simQoSThresholds_def]
  have hp4 : IsP4Feasible simNoiseVar simPowerBudget simQoSThresholds
      (computeBCDCoeffs h (mmseEqualizerEnsemble simNoiseVar h p F)
        (mmseWeightEnsemble simNoiseVar h p F)) p F c :=
    (isP4Feasible_iff_isP3Feasible simNoiseVar simPowerBudget simQoSThresholds h p F c
      (mmseEqualizerEnsemble simNoiseVar h p F)
      (mmseWeightEnsemble_isPos hσ_pos h hp_feas.1 hp_feas.2.1 F)).mpr hp3
  have hwasr : 0 < saaWASR simNoiseVar simWeights h p F c := by
    rw [saaWASR_def]
    simp_rw [hpriv_saa, simWeights_def]
    change 0 < ∑ _k : Fin simNumUsers, (1 : ℝ) * (0 + 1 / 10)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, simNumUsers_def]
    norm_num
  exact ⟨h, p, F, c, hp2, hp3, hp4, hwasr⟩

/-! ### Compiled-Source Discrepancy Counterexamples -/

/-- Unscaled base-2 weighted MSE functional `ω * ε - log_2 ω` from `arXiv:2307.12307v1`. -/
def unscaledWMSE (ω ε : ℝ) : ℝ :=
  ω * ε - Real.logb 2 ω

/-- Definitional equality for `unscaledWMSE`. -/
theorem unscaledWMSE_def (ω ε : ℝ) :
    unscaledWMSE ω ε = ω * ε - Real.logb 2 ω := rfl

private lemma unscaled_log2_wmse_lt :
    (3 : ℝ) * (1 / 2) - Real.logb 2 3 < 1 - Real.logb 2 2 := by
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  norm_num at hpow
  have hlog2 : Real.logb 2 2 = 1 := by rw [Real.logb, div_self h2pos.ne']
  have hgt : (3 / 2 : ℝ) < Real.logb 2 3 := by
    rw [Real.logb, lt_div_iff₀ h2pos]
    linarith
  rw [hlog2]
  linarith

/-- Counterexample demonstrating that omitting complex conjugation on `⟪h_k, f_i⟫_ℂ` in the MMSE
equalizer formula produces a strictly larger MSE (`5 / 2 > 1 / 2`) and fails the closed-form MMSE
identity `I_{c,k} / T_{c,k}` on a `1`-subarray, `1`-user system. -/
theorem erratum_eq12_unconjugated_counterexample :
    ∃ (h_1 : EuclideanSpace ℂ (Fin 1)) (p : PowerAllocation 1) (F : RISPrecoder 1 1),
      p.IsFeasible 2 ∧ F.IsUnitModulus ∧
      let g_unconj : ℂ :=
        (Real.sqrt p.common : ℂ) * ⟪h_1, F.common⟫_ℂ * (totalCommonPower 1 h_1 p F)⁻¹
      commonMSE 1 h_1 p F (mmseCommonEqualizer 1 h_1 p F) < commonMSE 1 h_1 p F g_unconj ∧
      commonMSE 1 h_1 p F g_unconj ≠
        (totalCommonPower 1 h_1 p F)⁻¹ * interfCommonPower 1 h_1 p F := by
  let h_1 : EuclideanSpace ℂ (Fin 1) := stdBasis 1 0
  let p : PowerAllocation 1 := ⟨1, fun _ ↦ 0⟩
  let F : RISPrecoder 1 1 :=
    ⟨(EuclideanSpace.equiv (Fin 1) ℂ).symm (fun _ ↦ Complex.I), fun _ ↦ stdBasis 1 0⟩
  have hp : p.IsFeasible 2 := by
    rw [PowerAllocation.isFeasible_iff]
    exact ⟨zero_le_one, fun _ ↦ le_rfl, by norm_num [p]⟩
  have hF : F.IsUnitModulus := by
    rw [RISPrecoder.isUnitModulus_iff]
    exact ⟨fun n ↦ by fin_cases n; simp [F], fun _ n ↦ stdBasis_norm_le_one 1 0 n⟩
  have hinner_c : ⟪h_1, F.common⟫_ℂ = Complex.I := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [h_1, F, stdBasis_apply]
  have hinner_p : ⟪h_1, F.priv 0⟫_ℂ = 1 := stdBasis_inner_self 0
  have hinterf : interfCommonPower 1 h_1 p F = 1 := by
    rw [interfCommonPower_def, Fin.sum_univ_one]
    simp [p]
  have htot : totalCommonPower 1 h_1 p F = 2 := by
    rw [totalCommonPower_def, commonSignalPower_def, hinterf, hinner_c, Complex.normSq_I]
    norm_num [p]
  have hmmse : commonMSE 1 h_1 p F (mmseCommonEqualizer 1 h_1 p F) = 1 / 2 := by
    rw [commonMSE_mmse_eq zero_lt_one h_1 hp.1 hp.2.1 F, hinterf, htot]
  let g_unconj : ℂ :=
    (Real.sqrt p.common : ℂ) * ⟪h_1, F.common⟫_ℂ * (totalCommonPower 1 h_1 p F)⁻¹
  have hg_eq : g_unconj = Complex.I / 2 := by
    simp only [g_unconj, hinner_c, htot]
    have hp1 : p.common = 1 := rfl
    rw [hp1, Real.sqrt_one]
    push_cast
    ring
  have hunconj : commonMSE 1 h_1 p F g_unconj = 5 / 2 := by
    rw [commonMSE_def, hg_eq, htot, hinner_c]
    have hp1 : p.common = 1 := rfl
    rw [hp1, Real.sqrt_one]
    have hns : Complex.normSq (Complex.I / 2) = 1 / 4 := by
      rw [Complex.normSq_div, Complex.normSq_I]
      norm_num
    have hre : ((1 : ℂ) * (Complex.I / 2) * Complex.I).re = -1 / 2 := by
      have hmul : (1 : ℂ) * (Complex.I / 2) * Complex.I = (-1 / 2 : ℝ) := by
        calc (1 : ℂ) * (Complex.I / 2) * Complex.I
            = (Complex.I * Complex.I) / 2 := by ring
          _ = (-1 : ℂ) / 2 := by rw [Complex.I_mul_I]
          _ = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [hns]
    simp only [Complex.ofReal_one]
    rw [hre]
    norm_num
  refine ⟨h_1, p, F, hp, hF, ?_, ?_⟩
  · change commonMSE 1 h_1 p F (mmseCommonEqualizer 1 h_1 p F) < commonMSE 1 h_1 p F g_unconj
    rw [hmmse, hunconj]
    norm_num
  · change commonMSE 1 h_1 p F g_unconj ≠
      (totalCommonPower 1 h_1 p F)⁻¹ * interfCommonPower 1 h_1 p F
    rw [hunconj, htot, hinterf]
    norm_num

/-- Counterexample demonstrating that the unscaled base-2 WMSE `ω * ε - log_2 ω` violates the
variational lower bound `1 - R_{c,k}` on a `1`-subarray, `1`-user system at `ω = 3` and
`g = 1 / 2`. -/
theorem erratum_eq14_log2_wmse_counterexample :
    ∃ (h_1 : EuclideanSpace ℂ (Fin 1)) (p : PowerAllocation 1) (F : RISPrecoder 1 1),
      p.IsFeasible 2 ∧ F.IsUnitModulus ∧
      3 * commonMSE 1 h_1 p F (1 / 2) - Real.logb 2 3 < 1 - commonRate 1 h_1 p F := by
  let h_1 : EuclideanSpace ℂ (Fin 1) := stdBasis 1 0
  let p : PowerAllocation 1 := ⟨1, fun _ ↦ 0⟩
  let F : RISPrecoder 1 1 := ⟨stdBasis 1 0, fun _ ↦ stdBasis 1 0⟩
  have hp : p.IsFeasible 2 := by
    rw [PowerAllocation.isFeasible_iff]
    exact ⟨zero_le_one, fun _ ↦ le_rfl, by norm_num [p]⟩
  have hF : F.IsUnitModulus := by
    rw [RISPrecoder.isUnitModulus_iff]
    exact ⟨fun n ↦ stdBasis_norm_le_one 1 0 n, fun _ n ↦ stdBasis_norm_le_one 1 0 n⟩
  have hinner : ⟪h_1, F.common⟫_ℂ = 1 := stdBasis_inner_self 0
  have hinterf : interfCommonPower 1 h_1 p F = 1 := by
    rw [interfCommonPower_def, Fin.sum_univ_one]
    simp [p]
  have htot : totalCommonPower 1 h_1 p F = 2 := by
    rw [totalCommonPower_def, commonSignalPower_def, hinterf, hinner, Complex.normSq_one]
    norm_num [p]
  have hmse : commonMSE 1 h_1 p F (1 / 2) = 1 / 2 := by
    rw [commonMSE_def, htot, hinner]
    have hp1 : p.common = 1 := rfl
    rw [hp1, Real.sqrt_one]
    have hns : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.normSq_ofReal]
      norm_num
    rw [hns]
    simp only [Complex.ofReal_one, mul_one, one_mul]
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by simp
    rw [hre]
    norm_num
  have hrate : commonRate 1 h_1 p F = Real.logb 2 2 := by
    rw [commonRate_def, commonSINR_def, commonSignalPower_def, hinterf, hinner, Complex.normSq_one]
    norm_num [p]
  refine ⟨h_1, p, F, hp, hF, ?_⟩
  rw [hmse, hrate]
  exact unscaled_log2_wmse_lt

/-- Counterexample demonstrating that under the unscaled base-2 WMSE `unscaledWMSE` and the
outer weight update `ω*(ε) = ε⁻¹`, updating the weight from `(p₀, F₀)` (`ε₀ = 1 / 2`) to
`(p₁, F₁)` (`ε₁ = 3 / 5`) strictly increases `unscaledWMSE` and violates the common-stream
constraint `unscaledWMSE + C_1 ≤ 1` at `C_1 = 4 / 5`. -/
theorem erratum_eq16_outer_nonmono_counterexample :
    ∃ (h_1 : EuclideanSpace ℂ (Fin 1)) (p₀ p₁ : PowerAllocation 1) (F₀ F₁ : RISPrecoder 1 1),
      p₀.IsFeasible 2 ∧ F₀.IsUnitModulus ∧
      p₁.IsFeasible 2 ∧ F₁.IsUnitModulus ∧
      let ε₀ : ℝ := commonMSE 1 h_1 p₀ F₀ (mmseCommonEqualizer 1 h_1 p₀ F₀)
      let ε₁ : ℝ := commonMSE 1 h_1 p₁ F₁ (mmseCommonEqualizer 1 h_1 p₁ F₁)
      ε₀ = 1 / 2 ∧ ε₁ = 3 / 5 ∧
      unscaledWMSE ε₀⁻¹ ε₁ < unscaledWMSE ε₁⁻¹ ε₁ ∧
      unscaledWMSE ε₀⁻¹ ε₁ + 4 / 5 ≤ 1 ∧
      1 < unscaledWMSE ε₁⁻¹ ε₁ + 4 / 5 := by
  let h_1 : EuclideanSpace ℂ (Fin 1) := stdBasis 1 0
  let p₀ : PowerAllocation 1 := ⟨1, fun _ ↦ 0⟩
  let p₁ : PowerAllocation 1 := ⟨2 / 3, fun _ ↦ 0⟩
  let F₀ : RISPrecoder 1 1 := ⟨stdBasis 1 0, fun _ ↦ stdBasis 1 0⟩
  let F₁ : RISPrecoder 1 1 := ⟨stdBasis 1 0, fun _ ↦ stdBasis 1 0⟩
  have hp₀ : p₀.IsFeasible 2 := by
    rw [PowerAllocation.isFeasible_iff]
    exact ⟨zero_le_one, fun _ ↦ le_rfl, by norm_num [p₀]⟩
  have hp₁ : p₁.IsFeasible 2 := by
    rw [PowerAllocation.isFeasible_iff]
    exact ⟨by norm_num [p₁], fun _ ↦ le_rfl, by norm_num [p₁]⟩
  have hF₀ : F₀.IsUnitModulus := by
    rw [RISPrecoder.isUnitModulus_iff]
    exact ⟨fun n ↦ stdBasis_norm_le_one 1 0 n, fun _ n ↦ stdBasis_norm_le_one 1 0 n⟩
  have hF₁ : F₁.IsUnitModulus := hF₀
  have hinner : ⟪stdBasis 1 0, stdBasis 1 0⟫_ℂ = 1 := stdBasis_inner_self 0
  have hinterf₀ : interfCommonPower 1 h_1 p₀ F₀ = 1 := by
    rw [interfCommonPower_def, Fin.sum_univ_one]
    simp [p₀]
  have hinterf₁ : interfCommonPower 1 h_1 p₁ F₁ = 1 := by
    rw [interfCommonPower_def, Fin.sum_univ_one]
    simp [p₁]
  have htot₀ : totalCommonPower 1 h_1 p₀ F₀ = 2 := by
    rw [totalCommonPower_def, commonSignalPower_def, hinterf₀]
    change (1 : ℝ) * Complex.normSq ⟪stdBasis 1 0, stdBasis 1 0⟫_ℂ + 1 = 2
    rw [hinner, Complex.normSq_one]
    norm_num
  have htot₁ : totalCommonPower 1 h_1 p₁ F₁ = 5 / 3 := by
    rw [totalCommonPower_def, commonSignalPower_def, hinterf₁]
    change (2 / 3 : ℝ) * Complex.normSq ⟪stdBasis 1 0, stdBasis 1 0⟫_ℂ + 1 = 5 / 3
    rw [hinner, Complex.normSq_one]
    norm_num
  have hε₀ : commonMSE 1 h_1 p₀ F₀ (mmseCommonEqualizer 1 h_1 p₀ F₀) = 1 / 2 := by
    rw [commonMSE_mmse_eq zero_lt_one h_1 hp₀.1 hp₀.2.1 F₀, hinterf₀, htot₀]
  have hε₁ : commonMSE 1 h_1 p₁ F₁ (mmseCommonEqualizer 1 h_1 p₁ F₁) = 3 / 5 := by
    rw [commonMSE_mmse_eq zero_lt_one h_1 hp₁.1 hp₁.2.1 F₁, hinterf₁, htot₁]
    norm_num
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self h2pos.ne']
  have hval₀ : unscaledWMSE (1 / 2 : ℝ)⁻¹ (3 / 5) = 1 / 5 := by
    rw [unscaledWMSE_def]
    have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [hinv, hlog2]
    norm_num
  have hval₁ : unscaledWMSE (3 / 5 : ℝ)⁻¹ (3 / 5) = 1 - Real.logb 2 (5 / 3) := by
    rw [unscaledWMSE_def]
    have hinv : (3 / 5 : ℝ)⁻¹ = 5 / 3 := by norm_num
    rw [hinv]
    norm_num
  have hlog_lt : Real.logb 2 (5 / 3) < 4 / 5 := by
    have hpow : Real.log ((5 / 3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    norm_num at hpow
    rw [Real.logb, div_lt_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  refine ⟨h_1, p₀, p₁, F₀, F₁, hp₀, hF₀, hp₁, hF₁, hε₀, hε₁, ?_, ?_, ?_⟩
  · rw [hε₀, hε₁, hval₀, hval₁]
    linarith
  · rw [hε₀, hε₁, hval₀]
    norm_num
  · rw [hε₁, hval₁]
    linarith

/-- Counterexample demonstrating that Subproblem `(P4.1)` is not convex in `p` over either its
`(P4)`-feasible slice or the feasible power simplex when `Re(⟪\bar{\theta}_{p,0}, f_0⟫) < 0` on
a `1`-subarray, `1`-user, `1`-sample system (`P_t = 65`). -/
theorem erratum_p4_nonconvex_in_p_counterexample :
    ∃ (h : Fin 1 → ChannelEnsemble 1 1) (F : RISPrecoder 1 1) (c : CommonRateAllocation 1)
      (G : EqualizerEnsemble 1 1) (Ω : WeightEnsemble 1 1),
      F.IsUnitModulus ∧ Ω.IsPos ∧ c.IsNonneg ∧
      let coeffs := computeBCDCoeffs h G Ω
      (⟪(coeffs.priv 0).thetaBar, F.priv 0⟫_ℂ).re = -1 / 4 ∧
      {p : PowerAllocation 1 | IsP4Feasible 1 65 (fun _ ↦ 0) coeffs p F c}.Nonempty ∧
      ¬ ConvexOn ℝ {p : PowerAllocation 1 | IsP4Feasible 1 65 (fun _ ↦ 0) coeffs p F c}
        (fun p ↦ p4Objective 1 (fun _ ↦ 1) coeffs p F c) ∧
      ¬ ConvexOn ℝ {p : PowerAllocation 1 | p.IsFeasible 65}
        (fun p ↦ p4Objective 1 (fun _ ↦ 1) coeffs p F c) := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := stdBasis 1 0
  let h : Fin 1 → ChannelEnsemble 1 1 := fun _ _ ↦ e₀
  let F : RISPrecoder 1 1 := ⟨e₀, fun _ ↦ -e₀⟩
  let c : CommonRateAllocation 1 := ⟨fun _ ↦ 3⟩
  let G : EqualizerEnsemble 1 1 := ⟨fun _ _ ↦ 1 / 8, fun _ _ ↦ 1 / 4⟩
  let Ω : WeightEnsemble 1 1 := ⟨fun _ _ ↦ 64, fun _ _ ↦ 1⟩
  have hF : F.IsUnitModulus := by
    rw [RISPrecoder.isUnitModulus_iff]
    exact ⟨fun n ↦ stdBasis_norm_le_one 1 0 n, fun _ n ↦ neg_stdBasis_norm_le_one 1 0 n⟩
  have hΩ : Ω.IsPos := by
    rw [WeightEnsemble.isPos_iff]
    exact ⟨fun _ _ ↦ by norm_num [Ω], fun _ _ ↦ by norm_num [Ω]⟩
  have hc : c.IsNonneg := by
    rw [CommonRateAllocation.isNonneg_iff]
    intro _
    norm_num [c]
  let coeffs := computeBCDCoeffs h G Ω
  have htheta_priv : (coeffs.priv 0).thetaBar = (1 / 4 : ℂ) • e₀ := by
    rw [computeBCDCoeffs_priv, computeBCDStreamCoeffs_thetaBar, Fin.sum_univ_one]
    simp [Ω, G, h, e₀]
  have hinner_neg : (⟪(coeffs.priv 0).thetaBar, F.priv 0⟫_ℂ).re = -1 / 4 := by
    rw [htheta_priv]
    change (⟪(1 / 4 : ℂ) • e₀, -e₀⟫_ℂ).re = -1 / 4
    rw [inner_neg_right, inner_smul_left, stdBasis_inner_self 0]
    norm_num
  have htheta_comm : (coeffs.common 0).thetaBar = (8 : ℂ) • e₀ := by
    rw [computeBCDCoeffs_common, computeBCDStreamCoeffs_thetaBar, Fin.sum_univ_one]
    simp [Ω, G, h, e₀]
    norm_num
  have hinner_comm : (⟪(coeffs.common 0).thetaBar, F.common⟫_ℂ).re = 8 := by
    rw [htheta_comm]
    change (⟪(8 : ℂ) • e₀, e₀⟫_ℂ).re = 8
    rw [inner_smul_left, stdBasis_inner_self 0]
    norm_num
  have htBar_comm : (coeffs.common 0).tBar = 1 := by
    rw [computeBCDCoeffs_common, computeBCDStreamCoeffs_tBar, Fin.sum_univ_one]
    have hns : Complex.normSq (G.common 0 0) = 1 / 64 := by
      have hcast : G.common 0 0 = ((1 / 8 : ℝ) : ℂ) := by simp [G]
      rw [hcast, Complex.normSq_ofReal]
      norm_num
    simp only [Nat.cast_one, inv_one, one_mul, hns]
    norm_num [Ω]
  have htBar_priv : (coeffs.priv 0).tBar = 1 / 16 := by
    rw [computeBCDCoeffs_priv, computeBCDStreamCoeffs_tBar, Fin.sum_univ_one]
    have hns : Complex.normSq (G.priv 0 0) = 1 / 16 := by
      have hcast : G.priv 0 0 = ((1 / 4 : ℝ) : ℂ) := by simp [G]
      rw [hcast, Complex.normSq_ofReal]
      norm_num
    simp only [Nat.cast_one, inv_one, one_mul, hns]
    norm_num [Ω]
  have hquad_comm0 : hermitianQuad (coeffs.common 0).psiBar F.common = 1 := by
    rw [computeBCDCoeffs_common, computeBCDStreamCoeffs_psiBar, hermitianQuad_def,
      Optimization.re_quadForm_weightedHermitianAvg, Fin.sum_univ_one]
    have hns : Complex.normSq (G.common 0 0) = 1 / 64 := by
      have hcast : G.common 0 0 = ((1 / 8 : ℝ) : ℂ) := by simp [G]
      rw [hcast, Complex.normSq_ofReal]
      norm_num
    have hinner_sq : Complex.normSq ⟪h 0 0, F.common⟫_ℂ = 1 := by
      change Complex.normSq ⟪e₀, e₀⟫_ℂ = 1
      rw [stdBasis_inner_self 0, Complex.normSq_one]
    simp only [Nat.cast_one, inv_one, one_mul, hns, hinner_sq]
    norm_num [Ω]
  have hquad_comm1 : hermitianQuad (coeffs.common 0).psiBar (F.priv 0) = 1 := by
    rw [computeBCDCoeffs_common, computeBCDStreamCoeffs_psiBar, hermitianQuad_def,
      Optimization.re_quadForm_weightedHermitianAvg, Fin.sum_univ_one]
    have hns : Complex.normSq (G.common 0 0) = 1 / 64 := by
      have hcast : G.common 0 0 = ((1 / 8 : ℝ) : ℂ) := by simp [G]
      rw [hcast, Complex.normSq_ofReal]
      norm_num
    have hinner_sq : Complex.normSq ⟪h 0 0, F.priv 0⟫_ℂ = 1 := by
      change Complex.normSq ⟪e₀, -e₀⟫_ℂ = 1
      rw [inner_neg_right, stdBasis_inner_self 0, Complex.normSq_neg, Complex.normSq_one]
    simp only [Nat.cast_one, inv_one, one_mul, hns, hinner_sq]
    norm_num [Ω]
  have hquad_priv : hermitianQuad (coeffs.priv 0).psiBar (F.priv 0) = 1 / 16 := by
    rw [computeBCDCoeffs_priv, computeBCDStreamCoeffs_psiBar, hermitianQuad_def,
      Optimization.re_quadForm_weightedHermitianAvg, Fin.sum_univ_one]
    have hns : Complex.normSq (G.priv 0 0) = 1 / 16 := by
      have hcast : G.priv 0 0 = ((1 / 4 : ℝ) : ℂ) := by simp [G]
      rw [hcast, Complex.normSq_ofReal]
      norm_num
    have hinner_sq : Complex.normSq ⟪h 0 0, F.priv 0⟫_ℂ = 1 := by
      change Complex.normSq ⟪e₀, -e₀⟫_ℂ = 1
      rw [inner_neg_right, stdBasis_inner_self 0, Complex.normSq_neg, Complex.normSq_one]
    simp only [Nat.cast_one, inv_one, one_mul, hns, hinner_sq]
    norm_num [Ω]
  have hvBar_comm : (coeffs.common 0).vBar = 63 / Real.log 2 - 5 := by
    rw [computeBCDCoeffs_common, computeBCDStreamCoeffs_vBar, Fin.sum_univ_one]
    have hΩ64 : Ω.common 0 0 = 64 := rfl
    have hlog64 : Real.logb 2 64 = 6 := by
      have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb, Real.log_pow,
        Nat.cast_ofNat, mul_div_cancel_right₀ _ h2pos.ne']
    rw [Nat.cast_one, inv_one, one_mul, hΩ64, hlog64]
    ring
  have hvBar_priv : (coeffs.priv 0).vBar = 1 := by
    rw [computeBCDCoeffs_priv, computeBCDStreamCoeffs_vBar, Fin.sum_univ_one]
    have hΩ1 : Ω.priv 0 0 = 1 := rfl
    rw [Nat.cast_one, inv_one, one_mul, hΩ1, Real.logb_one]
    norm_num
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg] at h
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hexp_mul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 1 := by
      have h1 : (1 / 2 : ℝ) < 1 / Real.exp (1 / 2 : ℝ) := by simpa [one_div] using h
      exact (lt_div_iff₀ hexp_pos).mp h1
    have hexp_lt2 : Real.exp (1 / 2 : ℝ) < 2 := by linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt2
  have hcomm_lhs : ∀ p : PowerAllocation 1, p.common = 64 →
      p4CommonLHS 1 coeffs p F 0 = p.priv 0 / Real.log 2 - 5 := fun p hp_c ↦ by
    rw [p4CommonLHS_def, lambdaTerm_def, Fin.sum_univ_one, hquad_comm0, hquad_comm1, htBar_comm,
      muCommonTerm_def, hinner_comm, hvBar_comm, hp_c]
    have hsqrt64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt64]
    ring
  have hpriv_lhs : ∀ p : PowerAllocation 1,
      p4PrivateLHS 1 coeffs p F 0 =
        (p.priv 0 / 16 + (1 / 2) * Real.sqrt (p.priv 0) + 1 / 16) / Real.log 2 + 1 := fun p ↦ by
    rw [p4PrivateLHS_def, lambdaTerm_def, Fin.sum_univ_one, hquad_priv, htBar_priv,
      muPrivateTerm_def, hinner_neg, hvBar_priv]
    ring
  have hobj_eval : ∀ p : PowerAllocation 1,
      p4Objective 1 (fun _ ↦ 1) coeffs p F c =
        (p.priv 0 / 16 + (1 / 2) * Real.sqrt (p.priv 0) + 1 / 16) / Real.log 2 - 2 := fun p ↦ by
    rw [p4Objective_def, Fin.sum_univ_one, one_mul, hpriv_lhs]
    have hc3 : c.rate 0 = 3 := rfl
    rw [hc3]
    ring
  have hp_mem_p4 : ∀ p : PowerAllocation 1, p.common = 64 → 0 ≤ p.priv 0 → p.priv 0 ≤ 1 →
      IsP4Feasible 1 65 (fun _ ↦ 0) coeffs p F c := fun p hp_c hp0 hp1 ↦ by
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [isP4Feasible_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, hc, ?_, hF⟩
    · have hk : k = 0 := Fin.eq_zero k
      subst hk
      rw [hcomm_lhs p hp_c, CommonRateAllocation.total_def, Fin.sum_univ_one]
      have hc3 : c.rate 0 = 3 := rfl
      have hdiv : p.priv 0 / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ h2pos]
        nlinarith [hlog2_half, hp1]
      rw [hc3]
      linarith
    · have hk : k = 0 := Fin.eq_zero k
      subst hk
      rw [hpriv_lhs p]
      have hc3 : c.rate 0 = 3 := rfl
      have hsqrt_le : Real.sqrt (p.priv 0) ≤ 1 := by
        calc Real.sqrt (p.priv 0) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hp1
          _ = 1 := Real.sqrt_one
      have hnum_le : p.priv 0 / 16 + (1 / 2) * Real.sqrt (p.priv 0) + 1 / 16 ≤ 5 / 8 := by
        linarith
      have hdiv_le : (p.priv 0 / 16 + (1 / 2) * Real.sqrt (p.priv 0) + 1 / 16) / Real.log 2 ≤
          (5 / 8) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) hlog2_half.le
      rw [hc3]
      norm_num at hdiv_le ⊢
      linarith
    · rw [PowerAllocation.isFeasible_iff, Fin.sum_univ_one]
      exact ⟨by linarith, fun k ↦ by have hk : k = 0 := Fin.eq_zero k; subst hk; exact hp0,
        by linarith⟩
  let p_a : PowerAllocation 1 := ⟨64, fun _ ↦ 0⟩
  let p_b : PowerAllocation 1 := ⟨64, fun _ ↦ 1⟩
  have hp_a_p4 : p_a ∈ {p : PowerAllocation 1 | IsP4Feasible 1 65 (fun _ ↦ 0) coeffs p F c} :=
    hp_mem_p4 p_a rfl le_rfl zero_le_one
  have hp_b_p4 : p_b ∈ {p : PowerAllocation 1 | IsP4Feasible 1 65 (fun _ ↦ 0) coeffs p F c} :=
    hp_mem_p4 p_b rfl zero_le_one le_rfl
  have hmid_ineq : ¬ p4Objective 1 (fun _ ↦ 1) coeffs ((1 / 2 : ℝ) • p_a + (1 / 2 : ℝ) • p_b) F c ≤
      (1 / 2 : ℝ) • p4Objective 1 (fun _ ↦ 1) coeffs p_a F c +
        (1 / 2 : ℝ) • p4Objective 1 (fun _ ↦ 1) coeffs p_b F c := by
    intro hmid
    simp only [smul_eq_mul, hobj_eval] at hmid
    have hpriv_mid : ((1 / 2 : ℝ) • p_a + (1 / 2 : ℝ) • p_b).priv 0 = 1 / 2 := by
      rw [PowerAllocation.add_priv, PowerAllocation.smul_priv, PowerAllocation.smul_priv]
      norm_num [p_a, p_b]
    have hpa0 : p_a.priv 0 = 0 := rfl
    have hpb1 : p_b.priv 0 = 1 := rfl
    rw [hpriv_mid, hpa0, hpb1, Real.sqrt_zero, Real.sqrt_one] at hmid
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiff_le : ((3 / 32 + (1 / 2) * Real.sqrt (1 / 2)) - 11 / 32) / Real.log 2 ≤ 0 := by
      have hr : ((1 / 2 / 16 + 1 / 2 * Real.sqrt (1 / 2) + 1 / 16) / Real.log 2 - 2) -
          (1 / 2 * ((0 / 16 + 1 / 2 * 0 + 1 / 16) / Real.log 2 - 2) +
           1 / 2 * ((1 / 16 + 1 / 2 * 1 + 1 / 16) / Real.log 2 - 2)) =
          ((3 / 32 + (1 / 2) * Real.sqrt (1 / 2)) - 11 / 32) / Real.log 2 := by ring
      linarith
    have hle_num : 3 / 32 + (1 / 2) * Real.sqrt (1 / 2) ≤ 11 / 32 := by
      have hsub := (div_le_iff₀ h2pos).mp hdiff_le
      linarith
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  refine ⟨h, F, c, G, Ω, hF, hΩ, hc, hinner_neg, ⟨p_a, hp_a_p4⟩, fun hconv ↦ ?_, fun hconv ↦ ?_⟩
  · exact hmid_ineq (hconv.2 hp_a_p4 hp_b_p4 (by norm_num) (by norm_num) (by norm_num))
  · exact hmid_ineq (hconv.2 hp_a_p4.2.2.2.1 hp_b_p4.2.2.2.1 (by norm_num) (by norm_num)
      (by norm_num))

end
end Papers.arxiv_2307_12307
