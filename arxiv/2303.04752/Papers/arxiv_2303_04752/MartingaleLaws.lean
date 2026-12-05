module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2303_04752.Defs
public import Papers.arxiv_2303_04752.Distributions
public import Papers.arxiv_2303_04752.StochasticDomination

import PaperLib.Analysis.SpecialFunctions.Polygamma

/-!
# Martingale Convergence and Exact Limit Degree Laws

Formalization of the martingale properties of the renormalized Barabási–Albert degrees, almost
sure convergence (`\label{eq:degreelimite}`), rising-factorial moment recurrences, and the exact
explicit limit degree laws of Peköz, Röllin, and Ross used in *Eve, Adam and the Preferential
Attachment Tree* (`arXiv:2303.04752`):

1. **Martingale structure & almost sure convergence (`\label{eq:degreelimite}`)**:
   `martingale_baRenormDegree_shifted`, `martingale_baRenormDegree`, `ae_tendsto_baLimitDegree`,
   and `ae_forall_tendsto_baLimitDegree`.
2. **Rising-factorial moments & Gamma/Beta asymptotics**: exact one-step conditional expectation
   recurrences `setIntegral_risingFact_succ` and `setIntegral_jointRisingFact_succ`, closed-form
   normalization `baPochhammerSeq`, and convergence to Beta/generalized-Gamma moments via Wendel's
   Gamma-ratio bounds and Legendre duplication.
3. **Lemma 2.1 (`\label{lem:limit_degree_distribution}`) & symmetry**:
   `lem_limit_degree_distribution` identifies the conditional joint law of
   `(baLimitDegree 1, baLimitDegree 2)` given `ω 2 = 2` with
   `(B₁ B₂ Z₃, (1 - B₁) B₂ Z₃)` under `adamEveLimitMeasure`, and
   `baMeasure_adam_eve_not_in_limit_packet_eq` establishes exchangeability of vertices `1` and `2`.
4. **Lemma 3.1 (`\label{lem:lawdi}`)**:
   `lem_lawdi` identifies the conditional law of `baLimitDegree i` given `baDegree ω i k = m` with
   `(1 - B_{(m, k)}) Z_k` for `B_{(m, k)} ~ β(2(k - 1) - m, m)` and `Z_k ~ GG(2k - 1, 2)`, and
   `law_baLimitDegree_eq` specializes to `k = i, m = 1` for `i ≥ 2` and `k = 2, m = 1` for `i = 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology

/-! ### 1. Martingale property and almost sure convergence of renormalized degrees -/

section MartingaleConvergence

/-- One-step martingale identity for `baRenormDegree`: for `n ≥ 2`, `1 ≤ i ≤ n`, and any
`A ∈ baFiltration (n - 1)`, `∫ ω in A, baRenormDegree ω i (n + 1) ∂baMeasure` equals
`∫ ω in A, baRenormDegree ω i n ∂baMeasure`. -/
theorem setIntegral_baRenormDegree_succ {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    {A : Set BAHistory} (hA : MeasurableSet[baFiltration (n - 1)] A) :
    ∫ ω in A, baRenormDegree ω i (n + 1) ∂baMeasure =
      ∫ ω in A, baRenormDegree ω i n ∂baMeasure := by
  have hk : 1 ≤ n - 1 := by omega
  have hik : i ≤ (n - 1) + 1 := by omega
  have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  have hsub2 : (n - 1) + 2 = n + 1 := by omega
  have hdeg := setIntegral_baDegree_succ_baMeasure hk hi1 hik hA
  rw [hsub, hsub2] at hdeg
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hdeg
  simp_rw [baRenormDegree_def, div_eq_mul_inv]
  rw [integral_mul_const, integral_mul_const, hdeg, baAlpha_succ hn]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    linarith
  have hc_ne : 1 + 1 / (2 * ((n : ℝ) - 1)) ≠ 0 := by positivity
  have ha_ne : baAlpha n ≠ 0 := (baAlpha_pos n).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hc_ne, ha_ne, hpi_ne]

/-- For `k ≥ 1` and `1 ≤ i ≤ k + 1`, `m ↦ baRenormDegree ω i (k + 1 + m)` is a martingale with
respect to `shiftedFiltration baFiltration k` and `baMeasure`. -/
theorem martingale_baRenormDegree_shifted {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    Martingale (fun m ω ↦ baRenormDegree ω i (k + 1 + m))
      (shiftedFiltration baFiltration k) baMeasure := by
  refine martingale_nat
    (fun m ↦ by
      have heq : k + 1 + m - 1 = k + m := by omega
      rw [shiftedFiltration_apply, ← heq]
      exact stronglyMeasurable_baRenormDegree i (k + 1 + m) (by omega))
    (fun m ↦ integrable_baRenormDegree i (k + 1 + m))
    (fun m ↦ ?_)
  have hmeas_rhs :
      StronglyMeasurable[shiftedFiltration baFiltration k m]
        (fun ω ↦ baRenormDegree ω i (k + 1 + m)) := by
    have heq : k + 1 + m - 1 = k + m := by omega
    rw [shiftedFiltration_apply, ← heq]
    exact stronglyMeasurable_baRenormDegree i (k + 1 + m) (by omega)
  refine ae_eq_condExp_of_forall_setIntegral_eq
    ((shiftedFiltration baFiltration k).le m)
    (integrable_baRenormDegree i (k + 1 + (m + 1)))
    (fun _ _ _ ↦ (integrable_baRenormDegree i (k + 1 + m)).integrableOn)
    (fun A hA _ ↦ ?_)
    hmeas_rhs.aestronglyMeasurable
  have heq1 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
  have heq2 : (k + 1 + m) - 1 = k + m := by omega
  have hin' : i ≤ k + 1 + m := by omega
  rw [heq1]
  refine (setIntegral_baRenormDegree_succ (by omega) hi1 hin' ?_).symm
  rwa [heq2]

/-- For `i ∈ {1, 2}`, `n ↦ baRenormDegree ω i (n + 2)` is a martingale with respect to
`baShiftFiltration` and `baMeasure`. -/
theorem martingale_baRenormDegree {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    Martingale (fun n ω ↦ baRenormDegree ω i (n + 2)) baShiftFiltration baMeasure := by
  have hm := martingale_baRenormDegree_shifted (k := 1) le_rfl hi1 hi2
  have hfil : shiftedFiltration baFiltration 1 = baShiftFiltration := by
    ext m s
    rw [shiftedFiltration_apply, baShiftFiltration_apply, Nat.add_comm 1 m]
  rw [hfil] at hm
  have hfun : (fun n ω ↦ baRenormDegree ω i (1 + 1 + n)) =
      fun n ω ↦ baRenormDegree ω i (n + 2) := by
    ext n ω
    congr 1
    omega
  rwa [hfun] at hm

private lemma iSup_shiftedFiltration_eq_iSup_baShiftFiltration (k : ℕ) :
    (⨆ m, (shiftedFiltration baFiltration k) m) = ⨆ n, baShiftFiltration n := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m ↦ ?_
    exact le_iSup_of_le (k + m) (baFiltration.mono (by omega))
  · refine iSup_le fun n ↦ ?_
    exact le_iSup_of_le (n + 1) (baFiltration.mono (by omega))

/-- For every `i ≥ 1`, `baRenormDegree ω i n` converges almost surely to `baLimitDegree i ω` as
`n → ∞` (`\label{eq:degreelimite}`). -/
theorem ae_tendsto_baLimitDegree {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ ω ∂baMeasure, Tendsto (fun n ↦ baRenormDegree ω i n) atTop (nhds (baLimitDegree i ω)) := by
  let k : ℕ := max 1 (i - 1)
  have hk : 1 ≤ k := le_max_left _ _
  have hik : i ≤ k + 1 := by
    have : i - 1 ≤ k := le_max_right _ _
    omega
  let M : ℕ → BAHistory → ℝ := fun m ω ↦ baRenormDegree ω i (k + 1 + m)
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace BAHistory) :=
    shiftedFiltration baFiltration k
  have hM : Martingale M ℱ' baMeasure := martingale_baRenormDegree_shifted hk hi hik
  let R : ℝ≥0 := ⟨∫ ω, baRenormDegree ω i (k + 1) ∂baMeasure,
    integral_nonneg fun ω ↦ baRenormDegree_nonneg ω i (k + 1)⟩
  have hbdd : ∀ m, eLpNorm (M m) 1 baMeasure ≤ R := by
    intro m
    rw [eLpNorm_one_eq_lintegral_eNorm ((hM.stronglyMeasurable m).mono (ℱ'.le m)
      |>.aestronglyMeasurable)]
    have hnn : ∀ ω, 0 ≤ M m ω := fun ω ↦ baRenormDegree_nonneg ω i (k + 1 + m)
    have hnorm : (∫⁻ ω, ‖M m ω‖ₑ ∂baMeasure) = ∫⁻ ω, ENNReal.ofReal (M m ω) ∂baMeasure := by
      congr 1
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn ω)]
    rw [hnorm, ← ofReal_integral_eq_lintegral_ofReal (hM.integrable m) (Eventually.of_forall hnn)]
    have hint_eq : ∫ ω, M m ω ∂baMeasure = ∫ ω, M 0 ω ∂baMeasure := by
      rw [← integral_congr_ae (hM.condExp_ae_eq (Nat.zero_le m)),
        integral_condExp (ℱ'.le 0)]
    rw [hint_eq]
    dsimp [M, R]
    rw [Nat.add_zero]
    exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 le_rfl)
  have hbdd_sup : (⨆ m, eLpNorm (M m) 1 baMeasure) < ∞ :=
    lt_of_le_of_lt (iSup_le hbdd) (by simp)
  have hae_M : ∀ᵐ ω ∂baMeasure,
      Tendsto (fun m ↦ M m ω) atTop (nhds (ℱ'.limitProcess M baMeasure ω)) :=
    hM.submartingale.ae_tendsto_limitProcess hbdd_sup
  have hae_shift : ∀ᵐ ω ∂baMeasure,
      Tendsto (fun n ↦ baRenormDegree ω i (n + 2)) atTop
        (nhds (ℱ'.limitProcess M baMeasure ω)) := by
    filter_upwards [hae_M] with ω hω
    have hsub : Tendsto (fun n ↦ baRenormDegree ω i ((n + k) + 2)) atTop
        (nhds (ℱ'.limitProcess M baMeasure ω)) := by
      convert hω.comp (tendsto_add_atTop_nat 1) using 2 with n
      dsimp [M]
      have hidx : k + 1 + (n + 1) = (n + k) + 2 := by omega
      rw [hidx]
    exact (tendsto_add_atTop_iff_nat k).1 hsub
  have hm_lim : StronglyMeasurable[⨆ n, baShiftFiltration n] (ℱ'.limitProcess M baMeasure) := by
    rw [← iSup_shiftedFiltration_eq_iSup_baShiftFiltration k]
    exact Filtration.stronglyMeasurable_limitProcess
  have hlim_ae : baLimitDegree i =ᵐ[baMeasure] ℱ'.limitProcess M baMeasure :=
    Filtration.limitProcess_ae_eq hm_lim hae_shift
  filter_upwards [hae_M, hlim_ae] with ω hω hlim
  rw [hlim]
  have hmain : Tendsto (fun n ↦ baRenormDegree ω i (n + (k + 1))) atTop
      (nhds (ℱ'.limitProcess M baMeasure ω)) := by
    convert hω using 2 with n
    dsimp [M]
    ring_nf
  exact (tendsto_add_atTop_iff_nat (k + 1)).1 hmain

/-- Joint almost sure convergence of `(baRenormDegree ω i n : i ≥ 1)` to
`(baLimitDegree i ω : i ≥ 1)` (`\label{eq:degreelimite}`). -/
theorem ae_forall_tendsto_baLimitDegree :
    ∀ᵐ ω ∂baMeasure, ∀ i ≥ 1,
      Tendsto (fun n ↦ baRenormDegree ω i n) atTop (nhds (baLimitDegree i ω)) := by
  exact ae_all_iff.2 fun i ↦ by
    by_cases hi : 1 ≤ i
    · filter_upwards [ae_tendsto_baLimitDegree hi] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h ↦ (hi h).elim

/-- Almost surely, `0 ≤ baLimitDegree i ω` for every `i ≥ 1`. -/
theorem ae_baLimitDegree_nonneg :
    ∀ᵐ ω ∂baMeasure, ∀ i ≥ 1, 0 ≤ baLimitDegree i ω := by
  filter_upwards [ae_forall_tendsto_baLimitDegree] with ω hω i hi
  exact ge_of_tendsto' (hω i hi) fun n ↦ baRenormDegree_nonneg ω i n

end MartingaleConvergence

/-! ### 2. $L^2$-bounded convergence of expectations -/

section L2Convergence

private def clampReal (M x : ℝ) : ℝ :=
  max (-M) (min M x)

private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampReal M x| ≤ M := by
  dsimp [clampReal]
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clampReal_le_sq_div {M : ℝ} (hM : 0 < M) (x : ℝ) :
    |x - clampReal M x| ≤ x ^ 2 / M := by
  dsimp [clampReal]
  by_cases hx1 : x ≤ M
  · by_cases hx2 : -M ≤ x
    · rw [min_eq_right hx1, max_eq_right hx2, sub_self, abs_zero]
      positivity
    · push Not at hx2
      rw [min_eq_right hx1, max_eq_left hx2.le, sub_neg_eq_add, abs_of_nonpos (by linarith)]
      have h1 : -(x + M) ≤ -x := by linarith
      have h2 : M ≤ -x := by linarith
      rw [le_div_iff₀ hM]
      nlinarith
  · push Not at hx1
    rw [min_eq_left hx1.le, max_eq_right (by linarith), abs_of_pos (by linarith)]
    rw [le_div_iff₀ hM]
    nlinarith

/-- If `X n → X` a.e. under a finite measure `μ` and `∫ (X n) ^ 2 ∂μ ≤ C` uniformly in `n`, then
`∫ X n ∂μ → ∫ X ∂μ` as `n → ∞`. -/
theorem tendsto_integral_of_ae_tendsto_of_integral_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {X_lim : Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hlim_meas : Measurable X_lim)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (nhds (X_lim ω)))
    {C : ℝ} (hC : 0 ≤ C) (hsq_int : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hsq_le : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ ≤ C) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂μ) atTop (nhds (∫ ω, X_lim ω ∂μ)) := by
  have hX_int : ∀ n, Integrable (X n) μ := fun n ↦
    ((memLp_two_iff_integrable_sq (hX_meas n).aestronglyMeasurable).2 (hsq_int n)).integrable
      one_le_two
  have hlint_lim : ∫⁻ ω, ENNReal.ofReal ((X_lim ω) ^ 2) ∂μ ≤ ENNReal.ofReal C := by
    have hae_lim : (fun ω ↦ ENNReal.ofReal ((X_lim ω) ^ 2)) =ᵐ[μ]
        fun ω ↦ liminf (fun n ↦ ENNReal.ofReal ((X n ω) ^ 2)) atTop := by
      filter_upwards [hae] with ω hω
      exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _
        |>.comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    refine (lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp ((hX_meas n).pow_const 2))
      |>.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
    simp_rw [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (hsq_int n)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hsq_le n)
  have hlim_sq_int : Integrable (fun ω ↦ (X_lim ω) ^ 2) μ := by
    refine ⟨(hlim_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    have hnorm : (∫⁻ ω, ‖(X_lim ω) ^ 2‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal ((X_lim ω) ^ 2) ∂μ := by
      congr 1; ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    exact lt_of_le_of_lt (by simpa only [hnorm] using hlint_lim) ENNReal.ofReal_lt_top
  have hlim_int : Integrable X_lim μ :=
    ((memLp_two_iff_integrable_sq hlim_meas.aestronglyMeasurable).2 hlim_sq_int).integrable
      one_le_two
  have hlim_sq_le : ∫ ω, (X_lim ω) ^ 2 ∂μ ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hlim_sq_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint_lim
    exact (ENNReal.ofReal_le_ofReal_iff hC).1 hlint_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (4 * C + 4) / ε
  have hM : 0 < M := by positivity
  have hclamp_cont : Continuous (clampReal M) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_tendsto :
      Tendsto (fun n ↦ ∫ ω, clampReal M (X n ω) ∂μ) atTop
        (nhds (∫ ω, clampReal M (X_lim ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hclamp_cont.measurable.comp (hX_meas n)).aestronglyMeasurable)
      (integrable_const M)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_clampReal_le hM.le _)
      ?_
    filter_upwards [hae] with ω hω
    exact (hclamp_cont.tendsto _).comp hω
  rw [Metric.tendsto_atTop] at hclamp_tendsto
  obtain ⟨N, hN⟩ := hclamp_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hclamp_int_n : Integrable (fun ω ↦ clampReal M (X n ω)) μ :=
    Integrable.of_bound (hclamp_cont.measurable.comp (hX_meas n)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_clampReal_le hM.le _)
  have hclamp_int_lim : Integrable (fun ω ↦ clampReal M (X_lim ω)) μ :=
    Integrable.of_bound (hclamp_cont.measurable.comp hlim_meas).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_clampReal_le hM.le _)
  have herr_n : |∫ ω, X n ω ∂μ - ∫ ω, clampReal M (X n ω) ∂μ| ≤ C / M := by
    rw [← integral_sub (hX_int n) hclamp_int_n]
    calc
      |∫ ω, (X n ω - clampReal M (X n ω)) ∂μ|
          ≤ ∫ ω, |X n ω - clampReal M (X n ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (X n ω) ^ 2 / M ∂μ :=
            integral_mono ((hX_int n).sub hclamp_int_n).abs ((hsq_int n).div_const M)
              fun ω ↦ abs_sub_clampReal_le_sq_div hM _
      _ = (∫ ω, (X n ω) ^ 2 ∂μ) / M := integral_div M _
      _ ≤ C / M := div_le_div_of_nonneg_right (hsq_le n) hM.le
  have herr_lim : |∫ ω, X_lim ω ∂μ - ∫ ω, clampReal M (X_lim ω) ∂μ| ≤ C / M := by
    rw [← integral_sub hlim_int hclamp_int_lim]
    calc
      |∫ ω, (X_lim ω - clampReal M (X_lim ω)) ∂μ|
          ≤ ∫ ω, |X_lim ω - clampReal M (X_lim ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (X_lim ω) ^ 2 / M ∂μ :=
            integral_mono (hlim_int.sub hclamp_int_lim).abs (hlim_sq_int.div_const M)
              fun ω ↦ abs_sub_clampReal_le_sq_div hM _
      _ = (∫ ω, (X_lim ω) ^ 2 ∂μ) / M := integral_div M _
      _ ≤ C / M := div_le_div_of_nonneg_right hlim_sq_le hM.le
  have hCM : C / M < ε / 4 := by
    dsimp [M]
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmid := hN n hn
  rw [Real.dist_eq] at hmid ⊢
  calc
    |∫ ω, X n ω ∂μ - ∫ ω, X_lim ω ∂μ|
        ≤ |∫ ω, X n ω ∂μ - ∫ ω, clampReal M (X n ω) ∂μ| +
          |∫ ω, clampReal M (X n ω) ∂μ - ∫ ω, clampReal M (X_lim ω) ∂μ| +
          |∫ ω, X_lim ω ∂μ - ∫ ω, clampReal M (X_lim ω) ∂μ| := by
            have htri1 := abs_sub_le (∫ ω, X n ω ∂μ) (∫ ω, clampReal M (X n ω) ∂μ)
              (∫ ω, X_lim ω ∂μ)
            have htri2 := abs_sub_le (∫ ω, clampReal M (X n ω) ∂μ)
              (∫ ω, clampReal M (X_lim ω) ∂μ) (∫ ω, X_lim ω ∂μ)
            rw [abs_sub_comm (∫ ω, clampReal M (X_lim ω) ∂μ) (∫ ω, X_lim ω ∂μ)] at htri2
            linarith
    _ ≤ C / M + ε / 2 + C / M := by linarith
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

end L2Convergence

/-! ### 3. Rising-factorial recurrences and Pochhammer/Gamma moment asymptotics -/

section RisingFactorials

/-- Rising factorial `∏ a ∈ range r, (d + a)` in `ℝ`. -/
def risingFact (d : ℝ) (r : ℕ) : ℝ :=
  ∏ a ∈ Finset.range r, (d + (a : ℝ))

@[simp]
lemma risingFact_zero (d : ℝ) : risingFact d 0 = 1 := by
  simp [risingFact]

lemma risingFact_nonneg {d : ℝ} (hd : 0 ≤ d) (r : ℕ) : 0 ≤ risingFact d r :=
  Finset.prod_nonneg fun a _ ↦ by positivity

lemma risingFact_succ_arg (d : ℝ) (r : ℕ) :
    d * risingFact (d + 1) r = (d + (r : ℝ)) * risingFact d r := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [risingFact, Finset.prod_range_succ] at ih ⊢
    push_cast
    calc
      d * ((∏ a ∈ Finset.range r, (d + 1 + (a : ℝ))) * (d + 1 + (r : ℝ)))
          = (d * ∏ a ∈ Finset.range r, (d + 1 + (a : ℝ))) * (d + 1 + (r : ℝ)) := by ring
      _ = ((d + (r : ℝ)) * ∏ a ∈ Finset.range r, (d + (a : ℝ))) * (d + 1 + (r : ℝ)) := by
            rw [ih]
      _ = (d + ((r : ℝ) + 1)) * ((∏ a ∈ Finset.range r, (d + (a : ℝ))) * (d + (r : ℝ))) := by
            ring

lemma risingFact_natCast_eq_factorial (r : ℕ) : risingFact 1 r = (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [risingFact, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul] at ih ⊢
    rw [ih]
    push_cast
    ring

lemma risingFact_two_eq_factorial (s : ℕ) : risingFact 2 s = ((s + 1).factorial : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [risingFact, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul] at ih ⊢
    rw [ih]
    push_cast
    ring

lemma risingFact_pos_eq_gamma_div {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    risingFact (m : ℝ) r = Real.Gamma ((m : ℝ) + (r : ℝ)) / Real.Gamma (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  induction r with
  | zero => simp [div_self (Real.Gamma_pos_of_pos hm_pos).ne']
  | succ r ih =>
    simp only [risingFact, Finset.prod_range_succ] at ih ⊢
    have harg : (m : ℝ) + ((r + 1 : ℕ) : ℝ) = ((m : ℝ) + (r : ℝ)) + 1 := by push_cast; ring
    have hne : (m : ℝ) + (r : ℝ) ≠ 0 := by positivity
    rw [ih, harg, Real.Gamma_add_one hne]
    ring

lemma pow_le_risingFact {d : ℝ} (hd : 0 ≤ d) (r : ℕ) : d ^ r ≤ risingFact d r := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [risingFact, Finset.prod_range_succ, pow_succ] at ih ⊢
    exact mul_le_mul ih (le_add_of_nonneg_right (Nat.cast_nonneg r)) hd (by positivity)

lemma risingFact_sq_le_two_mul {d : ℝ} (hd : 0 ≤ d) (r : ℕ) :
    risingFact d r ^ 2 ≤ risingFact d (2 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2r]
    simp only [risingFact, Finset.prod_range_succ, sq] at ih ⊢
    have h1 : d + (r : ℝ) ≤ d + ((2 * r : ℕ) : ℝ) := by
      push_cast
      linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    have h2 : d + (r : ℝ) ≤ d + ((2 * r + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    have hstep1 :
        ((∏ a ∈ Finset.range r, (d + (a : ℝ))) * (d + (r : ℝ))) *
            ((∏ a ∈ Finset.range r, (d + (a : ℝ))) * (d + (r : ℝ))) =
          ((∏ a ∈ Finset.range r, (d + (a : ℝ))) * ∏ a ∈ Finset.range r, (d + (a : ℝ))) *
            ((d + (r : ℝ)) * (d + (r : ℝ))) := by ring
    have hstep2 :
        (∏ a ∈ Finset.range (2 * r), (d + (a : ℝ))) * (d + ((2 * r : ℕ) : ℝ)) *
            (d + ((2 * r + 1 : ℕ) : ℝ)) =
          (∏ a ∈ Finset.range (2 * r), (d + (a : ℝ))) *
            ((d + ((2 * r : ℕ) : ℝ)) * (d + ((2 * r + 1 : ℕ) : ℝ))) := by ring
    rw [hstep1, hstep2]
    exact mul_le_mul ih (mul_le_mul h1 h2 (by positivity) (by positivity))
      (by positivity) (by positivity)

lemma risingFact_le_add_pow {d : ℝ} (hd : 0 ≤ d) (r : ℕ) :
    risingFact d r ≤ (d + (r : ℝ)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : 0 ≤ risingFact d r := risingFact_nonneg hd r
    simp only [risingFact, Finset.prod_range_succ, pow_succ] at ih h2 ⊢
    have h1 : (d + (r : ℝ)) ^ r ≤ (d + ((r + 1 : ℕ) : ℝ)) ^ r := by
      gcongr
      linarith
    have h3 : (d + (r : ℝ)) ≤ d + ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul (ih.trans h1) h3 (by positivity) (pow_nonneg (by positivity) r)

lemma measurable_risingFact_baDegree (i n r : ℕ) :
    Measurable fun ω : BAHistory ↦ risingFact (baDegree ω i n : ℝ) r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [risingFact]
  · have hm : Measurable fun ω : BAHistory ↦ (baDegree ω i n : ℝ) :=
      ((stronglyMeasurable_baDegree i n hn).mono (baFiltration.le (n - 1))).measurable
    dsimp [risingFact]
    exact Finset.measurable_prod _ fun a _ ↦ hm.add measurable_const

lemma integrable_risingFact_baDegree (i n r : ℕ) :
    Integrable (fun ω : BAHistory ↦ risingFact (baDegree ω i n : ℝ) r) baMeasure := by
  refine Integrable.of_bound (measurable_risingFact_baDegree i n r).aestronglyMeasurable
    (((n : ℝ) + (r : ℝ)) ^ r) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (risingFact_nonneg (Nat.cast_nonneg _) r)]
  refine (risingFact_le_add_pow (Nat.cast_nonneg _) r).trans ?_
  have hdeg : (baDegree ω i n : ℝ) ≤ (n : ℝ) := by
    by_cases h : 1 ≤ i ∧ i ≤ n
    · exact_mod_cast (baDegree_le ω h.1 h.2).trans (Nat.sub_le n 1)
    · simp [baDegree_of_not_mem ω h]
  gcongr

lemma integrable_jointRisingFact_baDegree (i j n r s : ℕ) :
    Integrable
      (fun ω : BAHistory ↦
        risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s)
      baMeasure := by
  refine Integrable.of_bound
    ((measurable_risingFact_baDegree i n r).mul
      (measurable_risingFact_baDegree j n s)).aestronglyMeasurable
    ((((n : ℝ) + (r : ℝ)) ^ r) * (((n : ℝ) + (s : ℝ)) ^ s)) (Eventually.of_forall fun ω ↦ ?_)
  have hnn1 : 0 ≤ risingFact (baDegree ω i n : ℝ) r := risingFact_nonneg (Nat.cast_nonneg _) r
  have hnn2 : 0 ≤ risingFact (baDegree ω j n : ℝ) s := risingFact_nonneg (Nat.cast_nonneg _) s
  rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
  have hb1 : risingFact (baDegree ω i n : ℝ) r ≤ ((n : ℝ) + (r : ℝ)) ^ r := by
    refine (risingFact_le_add_pow (Nat.cast_nonneg _) r).trans ?_
    have hdeg : (baDegree ω i n : ℝ) ≤ (n : ℝ) := by
      by_cases h : 1 ≤ i ∧ i ≤ n
      · exact_mod_cast (baDegree_le ω h.1 h.2).trans (Nat.sub_le n 1)
      · simp [baDegree_of_not_mem ω h]
    gcongr
  have hb2 : risingFact (baDegree ω j n : ℝ) s ≤ ((n : ℝ) + (s : ℝ)) ^ s := by
    refine (risingFact_le_add_pow (Nat.cast_nonneg _) s).trans ?_
    have hdeg : (baDegree ω j n : ℝ) ≤ (n : ℝ) := by
      by_cases h : 1 ≤ j ∧ j ≤ n
      · exact_mod_cast (baDegree_le ω h.1 h.2).trans (Nat.sub_le n 1)
      · simp [baDegree_of_not_mem ω h]
    gcongr
  gcongr

/-- Conditional expectation of `1_{ω n = i}` given `baFiltration (n - 1)` is
`d_i(n) / (2(n - 1))`. -/
theorem condExp_indicator_eval_eq {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    baMeasure[({ω : BAHistory | ω n = i}).indicator (1 : BAHistory → ℝ) |
      baFiltration (n - 1)] =ᵐ[baMeasure]
      fun ω ↦ (baDegree ω i n : ℝ) / (2 * ((n : ℝ) - 1)) := by
  have hs_meas : MeasurableSet ({ω : BAHistory | ω n = i}) := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω n) ⁻¹' ({i} : Set ℕ))
    exact measurable_pi_apply n (measurableSet_singleton i)
  have hint1 :
      Integrable (({ω : BAHistory | ω n = i}).indicator (1 : BAHistory → ℝ)) baMeasure :=
    (integrable_const (1 : ℝ)).indicator hs_meas
  have hm_rhs :
      StronglyMeasurable[baFiltration (n - 1)]
        (fun ω ↦ (baDegree ω i n : ℝ) / (2 * ((n : ℝ) - 1))) :=
    ((stronglyMeasurable_baDegree i n (by omega)).measurable.div_const _).stronglyMeasurable
  have hint_rhs :
      Integrable (fun ω ↦ (baDegree ω i n : ℝ) / (2 * ((n : ℝ) - 1))) baMeasure :=
    (integrable_baDegree i n).div_const _
  refine (ae_eq_condExp_of_forall_setIntegral_eq (baFiltration.le (n - 1)) hint1
    (fun _ _ _ ↦ hint_rhs.integrableOn) (fun A hA _ ↦ ?_)
    hm_rhs.aestronglyMeasurable).symm
  simp only [Pi.one_apply, setIntegral_indicator hs_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hk : 1 ≤ n - 1 := by omega
  have hik : i ≤ (n - 1) + 1 := by omega
  have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hstep := setIntegral_indicator_eval_succ_baMeasure hk hi1 hik hA
  rw [hsub, hcast] at hstep
  exact hstep.symm

/-- For any `baFiltration (n - 1)`-measurable integrable `g`, integrating `g` over
`A ∩ {ω | ω n = i}` multiplies `g` by `d_i(n) / (2(n - 1))` over `A`. -/
theorem setIntegral_mul_indicator_eval_eq {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    {A : Set BAHistory} (hA : MeasurableSet[baFiltration (n - 1)] A)
    {g : BAHistory → ℝ} (hg_meas : StronglyMeasurable[baFiltration (n - 1)] g)
    (hg_int : Integrable g baMeasure) :
    ∫ ω in A ∩ {ω | ω n = i}, g ω ∂baMeasure =
      ∫ ω in A, g ω * ((baDegree ω i n : ℝ) / (2 * ((n : ℝ) - 1))) ∂baMeasure := by
  have hs_meas : MeasurableSet ({ω : BAHistory | ω n = i}) := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω n) ⁻¹' ({i} : Set ℕ))
    exact measurable_pi_apply n (measurableSet_singleton i)
  have hint1 :
      Integrable (({ω : BAHistory | ω n = i}).indicator (1 : BAHistory → ℝ)) baMeasure :=
    (integrable_const (1 : ℝ)).indicator hs_meas
  have hprod_eq : ({ω : BAHistory | ω n = i}).indicator g =
      g * ({ω : BAHistory | ω n = i}).indicator (1 : BAHistory → ℝ) := by
    ext ω
    by_cases hω : ω n = i <;> simp [hω]
  have hprod_int :
      Integrable (g * ({ω : BAHistory | ω n = i}).indicator (1 : BAHistory → ℝ)) baMeasure := by
    rw [← hprod_eq]
    exact hg_int.indicator hs_meas
  rw [← setIntegral_indicator hs_meas, hprod_eq,
    ← setIntegral_condExp (baFiltration.le (n - 1)) hprod_int hA]
  refine setIntegral_congr_ae (baFiltration.le (n - 1) A hA) ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_meas hprod_int hint1,
    condExp_indicator_eval_eq hn hi1 hin] with ω h1 h2 _
  rw [h1, Pi.mul_apply, h2]

/-- Exact one-step conditional expectation recurrence for the 1D rising factorial
`risingFact (baDegree ω i n) r`: for `n ≥ 2`, `1 ≤ i ≤ n`, and `A ∈ baFiltration (n - 1)`,
`∫ ω in A, risingFact (baDegree ω i (n + 1)) r ∂baMeasure` equals
`(1 + r / (2 * (n - 1))) * ∫ ω in A, risingFact (baDegree ω i n) r ∂baMeasure`. -/
theorem setIntegral_risingFact_succ {n i r : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    {A : Set BAHistory} (hA : MeasurableSet[baFiltration (n - 1)] A) :
    ∫ ω in A, risingFact (baDegree ω i (n + 1) : ℝ) r ∂baMeasure =
      (1 + (r : ℝ) / (2 * ((n : ℝ) - 1))) *
        ∫ ω in A, risingFact (baDegree ω i n : ℝ) r ∂baMeasure := by
  let g : BAHistory → ℝ := fun ω ↦
    if 1 ≤ baDegree ω i n then
      ((r : ℝ) / (baDegree ω i n : ℝ)) * risingFact (baDegree ω i n : ℝ) r
    else 0
  have hd := stronglyMeasurable_baDegree i n (by omega)
  have hr_meas : StronglyMeasurable[baFiltration (n - 1)]
      (fun ω ↦ risingFact (baDegree ω i n : ℝ) r) := by
    dsimp [risingFact]
    exact Finset.stronglyMeasurable_fun_prod _ fun a _ ↦
      (hd.measurable.add measurable_const).stronglyMeasurable
  have hset : MeasurableSet[baFiltration (n - 1)] {ω : BAHistory | 1 ≤ baDegree ω i n} := by
    have heq : {ω : BAHistory | 1 ≤ baDegree ω i n} =
        (fun ω ↦ (baDegree ω i n : ℝ)) ⁻¹' Set.Ici 1 := by
      ext ω; simp [Nat.one_le_cast]
    rw [heq]
    exact hd.measurable measurableSet_Ici
  have hg_meas : StronglyMeasurable[baFiltration (n - 1)] g :=
    StronglyMeasurable.ite hset
      ((measurable_const.div hd.measurable).mul hr_meas.measurable).stronglyMeasurable
      stronglyMeasurable_const
  have hg_int : Integrable g baMeasure := by
    refine (integrable_risingFact_baDegree i n r).const_mul (r : ℝ) |>.mono'
      (hg_meas.mono (baFiltration.le (n - 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp [g]
    by_cases hd1 : 1 ≤ baDegree ω i n
    · simp only [hd1, ↓reduceIte, abs_mul, abs_div, Nat.abs_cast,
        abs_of_nonneg (risingFact_nonneg (Nat.cast_nonneg _) r)]
      have hdiv_le : (r : ℝ) / (baDegree ω i n : ℝ) ≤ (r : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 hd1)
      nlinarith [risingFact_nonneg (Nat.cast_nonneg (α := ℝ) (baDegree ω i n)) r]
    · simp only [hd1, ↓reduceIte, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (risingFact_nonneg (Nat.cast_nonneg _) r)
  have hg_step : ∀ᵐ ω ∂baMeasure,
      risingFact (baDegree ω i (n + 1) : ℝ) r =
        risingFact (baDegree ω i n : ℝ) r +
          ({ω' : BAHistory | ω' n = i}).indicator g ω := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have hd_pos : 1 ≤ baDegree ω i n := baDegree_pos hvalid hn hi1 hin
    have hd_ne : (baDegree ω i n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [baDegree_succ ω hi1 hin]
    by_cases hω : ω n = i
    · simp only [hω, ↓reduceIte, Nat.cast_add, Nat.cast_one, Set.indicator_of_mem,
        Set.mem_ofPred_eq, g, hd_pos]
      have hid := risingFact_succ_arg (baDegree ω i n : ℝ) r
      field_simp [hd_ne] at hid ⊢
      linarith
    · simp [hω]
  have hs_meas : MeasurableSet ({ω : BAHistory | ω n = i}) := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω n) ⁻¹' ({i} : Set ℕ))
    exact measurable_pi_apply n (measurableSet_singleton i)
  rw [setIntegral_congr_ae (baFiltration.le (n - 1) A hA) (hg_step.mono fun ω h _ ↦ h),
    integral_add (integrable_risingFact_baDegree i n r).integrableOn
      (hg_int.indicator hs_meas).integrableOn,
    setIntegral_indicator hs_meas,
    setIntegral_mul_indicator_eval_eq hn hi1 hin hA hg_meas hg_int]
  have hae_simpl :
      (fun ω ↦ g ω * ((baDegree ω i n : ℝ) / (2 * ((n : ℝ) - 1)))) =ᵐ[baMeasure]
        fun ω ↦ ((r : ℝ) / (2 * ((n : ℝ) - 1))) * risingFact (baDegree ω i n : ℝ) r := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have hd_pos : 1 ≤ baDegree ω i n := baDegree_pos hvalid hn hi1 hin
    have hd_ne : (baDegree ω i n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [g, hd_pos, ↓reduceIte]
    field_simp [hd_ne]
  rw [setIntegral_congr_ae (baFiltration.le (n - 1) A hA) (hae_simpl.mono fun ω h _ ↦ h),
    integral_const_mul]
  ring

/-- Exact one-step conditional expectation recurrence for the 2D joint rising factorial
`risingFact (baDegree ω i n) r * risingFact (baDegree ω j n) s` when `i ≠ j`. -/
theorem setIntegral_jointRisingFact_succ {n i j r s : ℕ} (hn : 2 ≤ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) (hij : i ≠ j)
    {A : Set BAHistory} (hA : MeasurableSet[baFiltration (n - 1)] A) :
    ∫ ω in A, risingFact (baDegree ω i (n + 1) : ℝ) r *
        risingFact (baDegree ω j (n + 1) : ℝ) s ∂baMeasure =
      (1 + ((r : ℝ) + (s : ℝ)) / (2 * ((n : ℝ) - 1))) *
        ∫ ω in A, risingFact (baDegree ω i n : ℝ) r *
          risingFact (baDegree ω j n : ℝ) s ∂baMeasure := by
  let g₁ : BAHistory → ℝ := fun ω ↦
    if 1 ≤ baDegree ω i n then
      ((r : ℝ) / (baDegree ω i n : ℝ)) *
        (risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s)
    else 0
  let g₂ : BAHistory → ℝ := fun ω ↦
    if 1 ≤ baDegree ω j n then
      ((s : ℝ) / (baDegree ω j n : ℝ)) *
        (risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s)
    else 0
  have hdi := stronglyMeasurable_baDegree i n (by omega)
  have hdj := stronglyMeasurable_baDegree j n (by omega)
  have hri_meas : StronglyMeasurable[baFiltration (n - 1)]
      (fun ω ↦ risingFact (baDegree ω i n : ℝ) r) := by
    dsimp [risingFact]
    exact Finset.stronglyMeasurable_fun_prod _ fun a _ ↦
      (hdi.measurable.add measurable_const).stronglyMeasurable
  have hrj_meas : StronglyMeasurable[baFiltration (n - 1)]
      (fun ω ↦ risingFact (baDegree ω j n : ℝ) s) := by
    dsimp [risingFact]
    exact Finset.stronglyMeasurable_fun_prod _ fun a _ ↦
      (hdj.measurable.add measurable_const).stronglyMeasurable
  have hseti : MeasurableSet[baFiltration (n - 1)] {ω : BAHistory | 1 ≤ baDegree ω i n} := by
    have heq : {ω : BAHistory | 1 ≤ baDegree ω i n} =
        (fun ω ↦ (baDegree ω i n : ℝ)) ⁻¹' Set.Ici 1 := by
      ext ω; simp [Nat.one_le_cast]
    rw [heq]
    exact hdi.measurable measurableSet_Ici
  have hsetj : MeasurableSet[baFiltration (n - 1)] {ω : BAHistory | 1 ≤ baDegree ω j n} := by
    have heq : {ω : BAHistory | 1 ≤ baDegree ω j n} =
        (fun ω ↦ (baDegree ω j n : ℝ)) ⁻¹' Set.Ici 1 := by
      ext ω; simp [Nat.one_le_cast]
    rw [heq]
    exact hdj.measurable measurableSet_Ici
  have hg₁_meas : StronglyMeasurable[baFiltration (n - 1)] g₁ :=
    StronglyMeasurable.ite hseti ((measurable_const.div hdi.measurable).mul
      (hri_meas.measurable.mul hrj_meas.measurable)).stronglyMeasurable stronglyMeasurable_const
  have hg₂_meas : StronglyMeasurable[baFiltration (n - 1)] g₂ :=
    StronglyMeasurable.ite hsetj ((measurable_const.div hdj.measurable).mul
      (hri_meas.measurable.mul hrj_meas.measurable)).stronglyMeasurable stronglyMeasurable_const
  have hg₁_int : Integrable g₁ baMeasure := by
    refine (integrable_jointRisingFact_baDegree i j n r s).const_mul (r : ℝ) |>.mono'
      (hg₁_meas.mono (baFiltration.le (n - 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp [g₁]
    by_cases hd1 : 1 ≤ baDegree ω i n
    · have hnn := mul_nonneg (risingFact_nonneg (Nat.cast_nonneg (α := ℝ) (baDegree ω i n)) r)
        (risingFact_nonneg (Nat.cast_nonneg (α := ℝ) (baDegree ω j n)) s)
      simp only [hd1, ↓reduceIte, abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg hnn]
      have hdiv_le : (r : ℝ) / (baDegree ω i n : ℝ) ≤ (r : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 hd1)
      nlinarith [hnn]
    · simp only [hd1, ↓reduceIte, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (risingFact_nonneg (Nat.cast_nonneg _) r)
          (risingFact_nonneg (Nat.cast_nonneg _) s))
  have hg₂_int : Integrable g₂ baMeasure := by
    refine (integrable_jointRisingFact_baDegree i j n r s).const_mul (s : ℝ) |>.mono'
      (hg₂_meas.mono (baFiltration.le (n - 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp [g₂]
    by_cases hd1 : 1 ≤ baDegree ω j n
    · have hnn := mul_nonneg (risingFact_nonneg (Nat.cast_nonneg (α := ℝ) (baDegree ω i n)) r)
        (risingFact_nonneg (Nat.cast_nonneg (α := ℝ) (baDegree ω j n)) s)
      simp only [hd1, ↓reduceIte, abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg hnn]
      have hdiv_le : (s : ℝ) / (baDegree ω j n : ℝ) ≤ (s : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 hd1)
      nlinarith [hnn]
    · simp only [hd1, ↓reduceIte, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (risingFact_nonneg (Nat.cast_nonneg _) r)
          (risingFact_nonneg (Nat.cast_nonneg _) s))
  have hg_step : ∀ᵐ ω ∂baMeasure,
      risingFact (baDegree ω i (n + 1) : ℝ) r * risingFact (baDegree ω j (n + 1) : ℝ) s =
        risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s +
          (({ω' : BAHistory | ω' n = i}).indicator g₁ ω +
            ({ω' : BAHistory | ω' n = j}).indicator g₂ ω) := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have hdi_pos : 1 ≤ baDegree ω i n := baDegree_pos hvalid hn hi1 hin
    have hdj_pos : 1 ≤ baDegree ω j n := baDegree_pos hvalid hn hj1 hjn
    have hdi_ne : (baDegree ω i n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hdj_ne : (baDegree ω j n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [baDegree_succ ω hi1 hin, baDegree_succ ω hj1 hjn]
    by_cases hωi : ω n = i
    · have hωj : ω n ≠ j := fun h ↦ hij (hωi.symm.trans h)
      rw [ite_eq_left hωi, ite_eq_right hωj, Set.indicator_of_mem hωi, Set.indicator_of_notMem hωj]
      simp only [Nat.cast_add, Nat.cast_one, add_zero, g₁, hdi_pos, ↓reduceIte]
      have hid := risingFact_succ_arg (baDegree ω i n : ℝ) r
      field_simp [hdi_ne] at hid ⊢
      rw [hid]
    · by_cases hωj : ω n = j
      · rw [ite_eq_right hωi, ite_eq_left hωj, Set.indicator_of_notMem hωi,
          Set.indicator_of_mem hωj]
        simp only [Nat.cast_add, Nat.cast_one, add_zero, g₂, hdj_pos, ↓reduceIte]
        have hid := risingFact_succ_arg (baDegree ω j n : ℝ) s
        field_simp [hdj_ne] at hid ⊢
        rw [hid]
        ring
      · rw [ite_eq_right hωi, ite_eq_right hωj, Set.indicator_of_notMem hωi,
          Set.indicator_of_notMem hωj]
        simp
  have hsi_meas : MeasurableSet ({ω : BAHistory | ω n = i}) := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω n) ⁻¹' ({i} : Set ℕ))
    exact measurable_pi_apply n (measurableSet_singleton i)
  have hsj_meas : MeasurableSet ({ω : BAHistory | ω n = j}) := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω n) ⁻¹' ({j} : Set ℕ))
    exact measurable_pi_apply n (measurableSet_singleton j)
  have hsum_int :
      Integrable (fun ω ↦ ({ω' : BAHistory | ω' n = i}).indicator g₁ ω +
        ({ω' : BAHistory | ω' n = j}).indicator g₂ ω) baMeasure :=
    (hg₁_int.indicator hsi_meas).add (hg₂_int.indicator hsj_meas)
  rw [setIntegral_congr_ae (baFiltration.le (n - 1) A hA) (hg_step.mono fun ω h _ ↦ h),
    integral_add (integrable_jointRisingFact_baDegree i j n r s).integrableOn
      hsum_int.integrableOn,
    integral_add (hg₁_int.indicator hsi_meas).integrableOn
      (hg₂_int.indicator hsj_meas).integrableOn,
    setIntegral_indicator hsi_meas, setIntegral_indicator hsj_meas,
    setIntegral_mul_indicator_eval_eq hn hi1 hin hA hg₁_meas hg₁_int,
    setIntegral_mul_indicator_eval_eq hn hj1 hjn hA hg₂_meas hg₂_int]
  have hae_simpl1 :
      (fun ω ↦ g₁ ω * ((baDegree ω i n : ℝ) / (2 * ((n : ℝ) - 1)))) =ᵐ[baMeasure]
        fun ω ↦ ((r : ℝ) / (2 * ((n : ℝ) - 1))) *
          (risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s) := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have hdi_pos : 1 ≤ baDegree ω i n := baDegree_pos hvalid hn hi1 hin
    have hdi_ne : (baDegree ω i n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [g₁, hdi_pos, ↓reduceIte]
    field_simp [hdi_ne]
  have hae_simpl2 :
      (fun ω ↦ g₂ ω * ((baDegree ω j n : ℝ) / (2 * ((n : ℝ) - 1)))) =ᵐ[baMeasure]
        fun ω ↦ ((s : ℝ) / (2 * ((n : ℝ) - 1))) *
          (risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s) := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have hdj_pos : 1 ≤ baDegree ω j n := baDegree_pos hvalid hn hj1 hjn
    have hdj_ne : (baDegree ω j n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [g₂, hdj_pos, ↓reduceIte]
    field_simp [hdj_ne]
  rw [setIntegral_congr_ae (baFiltration.le (n - 1) A hA) (hae_simpl1.mono fun ω h _ ↦ h),
    setIntegral_congr_ae (baFiltration.le (n - 1) A hA) (hae_simpl2.mono fun ω h _ ↦ h),
    integral_const_mul, integral_const_mul]
  ring

/-- Rising-factorial normalization sequence `P(n, M) = ∏ k ∈ Ico 1 (n - 1), (1 + M / (2k))`. -/
def baPochhammerSeq (n M : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico 1 (n - 1), (1 + (M : ℝ) / (2 * (k : ℝ)))

@[simp]
lemma baPochhammerSeq_two (M : ℕ) : baPochhammerSeq 2 M = 1 := by
  simp [baPochhammerSeq]

lemma baPochhammerSeq_one (n : ℕ) : baPochhammerSeq n 1 = baAlpha n := by
  simp [baPochhammerSeq, baAlpha_def]

lemma baPochhammerSeq_pos (n M : ℕ) : 0 < baPochhammerSeq n M := by
  dsimp [baPochhammerSeq]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
  positivity

lemma baPochhammerSeq_succ {n : ℕ} (hn : 2 ≤ n) (M : ℕ) :
    baPochhammerSeq (n + 1) M = (1 + (M : ℝ) / (2 * ((n : ℝ) - 1))) * baPochhammerSeq n M := by
  dsimp [baPochhammerSeq]
  have h1le : 1 ≤ n - 1 := by omega
  have hico : Finset.Ico 1 n = insert (n - 1) (Finset.Ico 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hico, Finset.prod_insert (by simp)]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]

/-- Iterated 1D rising-factorial expectation from time `k ≥ 2` to any `n ≥ k`. -/
theorem setIntegral_risingFact_eq_of_le {k n i r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hi1 : 1 ≤ i) (hik : i ≤ k) {A : Set BAHistory} (hA : MeasurableSet[baFiltration (k - 1)] A) :
    ∫ ω in A, risingFact (baDegree ω i n : ℝ) r ∂baMeasure =
      (baPochhammerSeq n r / baPochhammerSeq k r) *
        ∫ ω in A, risingFact (baDegree ω i k : ℝ) r ∂baMeasure := by
  induction n, hkn using Nat.le_induction with
  | base =>
    rw [div_self (baPochhammerSeq_pos k r).ne', one_mul]
  | succ m hm ih =>
    have hAm : MeasurableSet[baFiltration (m - 1)] A :=
      baFiltration.mono (by omega) A hA
    rw [setIntegral_risingFact_succ (by omega) hi1 (hik.trans hm) hAm, ih,
      baPochhammerSeq_succ (by omega) r]
    have hpk : baPochhammerSeq k r ≠ 0 := (baPochhammerSeq_pos k r).ne'
    field_simp [hpk]

/-- Iterated 2D joint rising-factorial expectation from time `k ≥ 2` to any `n ≥ k`. -/
theorem setIntegral_jointRisingFact_eq_of_le {k n i j r s : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hi1 : 1 ≤ i) (hik : i ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hij : i ≠ j)
    {A : Set BAHistory} (hA : MeasurableSet[baFiltration (k - 1)] A) :
    ∫ ω in A, risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s ∂baMeasure =
      (baPochhammerSeq n (r + s) / baPochhammerSeq k (r + s)) *
        ∫ ω in A, risingFact (baDegree ω i k : ℝ) r *
          risingFact (baDegree ω j k : ℝ) s ∂baMeasure := by
  induction n, hkn using Nat.le_induction with
  | base =>
    rw [div_self (baPochhammerSeq_pos k (r + s)).ne', one_mul]
  | succ m hm ih =>
    have hAm : MeasurableSet[baFiltration (m - 1)] A :=
      baFiltration.mono (by omega) A hA
    rw [setIntegral_jointRisingFact_succ (by omega) hi1 (hik.trans hm) hj1 (hjk.trans hm) hij hAm,
      ih, baPochhammerSeq_succ (by omega) (r + s)]
    push_cast
    have hpk : baPochhammerSeq k (r + s) ≠ 0 := (baPochhammerSeq_pos k (r + s)).ne'
    field_simp [hpk]

/-- Closed-form Gamma representation of `baPochhammerSeq n M` for `n ≥ 2`. -/
lemma baPochhammerSeq_eq_gamma {n : ℕ} (hn : 2 ≤ n) (M : ℕ) :
    baPochhammerSeq n M =
      Real.Gamma ((n : ℝ) - 1 + (M : ℝ) / 2) /
        (Real.Gamma ((n : ℝ) - 1) * Real.Gamma (1 + (M : ℝ) / 2)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [baPochhammerSeq_two]
    norm_num [Real.Gamma_one]
    exact (div_self (Real.Gamma_pos_of_pos (by positivity)).ne').symm
  | succ m hm ih =>
    have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.2 hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hnum_pos : (0 : ℝ) < (m : ℝ) - 1 + (M : ℝ) / 2 := by positivity
    have harg1 : ((m + 1 : ℕ) : ℝ) - 1 + (M : ℝ) / 2 = ((m : ℝ) - 1 + (M : ℝ) / 2) + 1 := by
      push_cast; ring
    have harg2 : ((m + 1 : ℕ) : ℝ) - 1 = ((m : ℝ) - 1) + 1 := by push_cast; ring
    rw [baPochhammerSeq_succ hm M, ih, harg1, harg2,
      Real.Gamma_add_one hnum_pos.ne', Real.Gamma_add_one hm1_pos.ne']
    have hγ1 : Real.Gamma ((m : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hm1_pos).ne'
    have hγ2 : Real.Gamma (1 + (M : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hm1_pos.ne', hγ1, hγ2]

private lemma tendsto_prod_range {α : Type*} [CommMonoidWithZero α] [TopologicalSpace α]
    [ContinuousMul α] (q : ℕ) (f : ℕ → ℕ → α) (c : ℕ → α)
    (hf : ∀ j < q, Tendsto (fun n ↦ f j n) atTop (nhds (c j))) :
    Tendsto (fun n ↦ ∏ j ∈ Finset.range q, f j n) atTop (nhds (∏ j ∈ Finset.range q, c j)) := by
  induction q with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact tendsto_const_nhds
  | succ q ih =>
    simp only [Finset.prod_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).mul (hf q (Nat.lt_succ_self q))

private lemma tendsto_gamma_half_div_rpow :
    Tendsto (fun n : ℕ ↦
        (Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma ((n : ℝ) - 1)) /
          ((n : ℝ) - 1) ^ ((1 : ℝ) / 2))
      atTop (nhds 1) := by
  have hlower :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / ((n : ℝ) - 1 / 2)) ^ ((1 : ℝ) / 2))
        atTop (nhds 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / ((n : ℝ) - 1 / 2)) atTop (nhds 1) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) - 1) / ((n : ℝ) - 1 / 2) = 1 - (1 / 2 : ℝ) / ((n : ℝ) - 1 / 2) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
        have hne : (n : ℝ) - 1 / 2 ≠ 0 := by linarith
        rw [one_sub_div hne, div_left_inj₀ hne]
        ring
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have hinv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / ((n : ℝ) - 1 / 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    simpa using (hbase.rpow_const (Or.inl one_ne_zero))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    have hx : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hs : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hw := Real.mul_rpow_le_Gamma_add_div_Gamma hx hs
    have harg : (n : ℝ) - 1 + (1 : ℝ) / 2 = (n : ℝ) - 1 / 2 := by ring
    have hexp : ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) := by norm_num
    rw [harg, hexp] at hw
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
    have hrew_lhs : (((n : ℝ) - 1) / ((n : ℝ) - 1 / 2)) ^ ((1 : ℝ) / 2) *
        ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) =
        ((n : ℝ) - 1) * ((n : ℝ) - 1 / 2) ^ (-((1 : ℝ) / 2)) := by
      rw [Real.div_rpow hx.le (by linarith), div_mul_eq_mul_div, ← Real.rpow_add hx,
        show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, div_eq_mul_inv,
        Real.rpow_neg (by linarith)]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    have hx : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hs : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hw := Real.Gamma_add_div_Gamma_le_rpow hx hs
    have harg : (n : ℝ) - 1 + (1 : ℝ) / 2 = (n : ℝ) - 1 / 2 := by ring
    rw [harg] at hw
    exact (div_le_one (Real.rpow_pos_of_pos hx _)).2 hw

private lemma tendsto_alpha_mul_sqrt_pi_div_rpow :
    Tendsto (fun n : ℕ ↦ (baAlpha n * Real.sqrt Real.pi) / ((n : ℝ) - 1) ^ ((1 : ℝ) / 2))
      atTop (nhds 2) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (baAlpha n * Real.sqrt Real.pi) / ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) =
        2 * ((Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma ((n : ℝ) - 1)) /
          ((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← baPochhammerSeq_one n, baPochhammerSeq_eq_gamma hn 1, Nat.cast_one]
    have harg1 : (n : ℝ) - 1 + 1 / 2 = (n : ℝ) - 1 / 2 := by ring
    have hg32 : Real.Gamma (1 + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      rw [show (1 + 1 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [harg1, hg32]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hpi_ne]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  simpa using tendsto_gamma_half_div_rpow.const_mul 2

private lemma gamma_add_nat_div_gamma_eq_prod {x : ℝ} (hx0 : Real.Gamma x ≠ 0) (q : ℕ)
    (hx : ∀ j < q, x + (j : ℝ) ≠ 0) :
    Real.Gamma (x + (q : ℝ)) / Real.Gamma x = ∏ j ∈ Finset.range q, (x + (j : ℝ)) := by
  induction q with
  | zero =>
    simp [div_self hx0]
  | succ q ih =>
    rw [Finset.prod_range_succ, ← ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)]
    have harg : x + ((q + 1 : ℕ) : ℝ) = (x + (q : ℝ)) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one (hx q (Nat.lt_succ_self q))]
    ring

private lemma tendsto_gamma_add_half_nat_div_rpow (M : ℕ) :
    Tendsto (fun n : ℕ ↦
        (Real.Gamma ((n : ℝ) - 1 + (M : ℝ) / 2) / Real.Gamma ((n : ℝ) - 1)) /
          (((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) ^ M)
      atTop (nhds 1) := by
  let q : ℕ := M / 2
  let r : ℕ := M % 2
  have hM_eq : M = 2 * q + r := (Nat.div_add_mod M 2).symm
  have hr_le : r ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt M zero_lt_two)
  have hsplit_arg : ∀ n : ℕ,
      (n : ℝ) - 1 + (M : ℝ) / 2 = ((n : ℝ) - 1 + (r : ℝ) / 2) + (q : ℝ) := by
    intro n
    have : (M : ℝ) = 2 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hM_eq
    rw [this]
    ring
  have hsplit_pow : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) ^ M =
        ((n : ℝ) - 1) ^ q * ((n : ℝ) - 1) ^ ((r : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    have hx : 0 ≤ (n : ℝ) - 1 := by linarith
    rw [hM_eq, pow_add, pow_mul, ← Real.rpow_two, ← Real.rpow_mul hx,
      show (1 : ℝ) / 2 * 2 = 1 by norm_num, Real.rpow_one]
    congr 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr_le with hr0 | hr1
    · simp [hr0]
    · simp [hr1]
  have hrew : ∀ᶠ n : ℕ in atTop,
      (Real.Gamma ((n : ℝ) - 1 + (M : ℝ) / 2) / Real.Gamma ((n : ℝ) - 1)) /
        (((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) ^ M =
        (∏ j ∈ Finset.range q, (((n : ℝ) - 1 + (r : ℝ) / 2 + (j : ℝ)) / ((n : ℝ) - 1))) *
          ((Real.Gamma ((n : ℝ) - 1 + (r : ℝ) / 2) / Real.Gamma ((n : ℝ) - 1)) /
            ((n : ℝ) - 1) ^ ((r : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 2, hsplit_pow] with n hn hpow
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    have hx : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hγx : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    have hγxr : Real.Gamma ((n : ℝ) - 1 + (r : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hsplit_arg n, hpow]
    have hprod_gamma := gamma_add_nat_div_gamma_eq_prod hγxr q (fun j _ ↦ by positivity)
    have hprod_div :
        (∏ j ∈ Finset.range q, (((n : ℝ) - 1 + (r : ℝ) / 2 + (j : ℝ)) / ((n : ℝ) - 1))) =
          (∏ j ∈ Finset.range q, ((n : ℝ) - 1 + (r : ℝ) / 2 + (j : ℝ))) / ((n : ℝ) - 1) ^ q := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod_div, ← hprod_gamma]
    field_simp [hγx, hγxr, hx.ne', (Real.rpow_pos_of_pos hx _).ne']
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hprod_tendsto :
      Tendsto (fun n : ℕ ↦
          ∏ j ∈ Finset.range q, (((n : ℝ) - 1 + (r : ℝ) / 2 + (j : ℝ)) / ((n : ℝ) - 1)))
        atTop (nhds 1) := by
    simpa using tendsto_prod_range q
      (fun j n ↦ ((n : ℝ) - 1 + (r : ℝ) / 2 + (j : ℝ)) / ((n : ℝ) - 1))
      (fun _ ↦ (1 : ℝ)) fun j _ ↦ by
        have hrew_j : ∀ᶠ n : ℕ in atTop,
            ((n : ℝ) - 1 + (r : ℝ) / 2 + (j : ℝ)) / ((n : ℝ) - 1) =
              1 + ((r : ℝ) / 2 + (j : ℝ)) / ((n : ℝ) - 1) := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
          have hne : (n : ℝ) - 1 ≠ 0 := by linarith
          rw [one_add_div hne, div_left_inj₀ hne]
          ring
        refine Tendsto.congr' (EventuallyEq.symm hrew_j) ?_
        have hinv : Tendsto (fun n : ℕ ↦ ((r : ℝ) / 2 + (j : ℝ)) / ((n : ℝ) - 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add hinv
  have hrem_tendsto :
      Tendsto (fun n : ℕ ↦
          (Real.Gamma ((n : ℝ) - 1 + (r : ℝ) / 2) / Real.Gamma ((n : ℝ) - 1)) /
            ((n : ℝ) - 1) ^ ((r : ℝ) / 2))
        atTop (nhds 1) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr_le with hr0 | hr1
    · have h1 : ∀ᶠ n : ℕ in atTop,
          (Real.Gamma ((n : ℝ) - 1 + (r : ℝ) / 2) / Real.Gamma ((n : ℝ) - 1)) /
            ((n : ℝ) - 1) ^ ((r : ℝ) / 2) = 1 := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
        have hx : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        simp [hr0, div_self (Real.Gamma_pos_of_pos hx).ne']
      exact tendsto_const_nhds.congr' (EventuallyEq.symm h1)
    · have h1 : (fun n : ℕ ↦
          (Real.Gamma ((n : ℝ) - 1 + (r : ℝ) / 2) / Real.Gamma ((n : ℝ) - 1)) /
            ((n : ℝ) - 1) ^ ((r : ℝ) / 2)) =
          fun n : ℕ ↦
            (Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma ((n : ℝ) - 1)) /
              ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) := by
        ext n
        have harg : (n : ℝ) - 1 + 1 / 2 = (n : ℝ) - 1 / 2 := by ring
        simp only [hr1, Nat.cast_one, harg]
      rw [h1]
      exact tendsto_gamma_half_div_rpow
  simpa using hprod_tendsto.mul hrem_tendsto

private lemma two_pow_mul_gamma_one_add_half_eq (M : ℕ) :
    (2 : ℝ) ^ M * Real.Gamma (1 + (M : ℝ) / 2) =
      (M.factorial : ℝ) * Real.Gamma (1 / 2) / Real.Gamma ((1 + (M : ℝ)) / 2) := by
  have hdup := Real.Gamma_mul_Gamma_add_half ((1 + (M : ℝ)) / 2)
  have harg1 : (1 + (M : ℝ)) / 2 + 1 / 2 = 1 + (M : ℝ) / 2 := by ring
  have harg3 : 1 - 2 * ((1 + (M : ℝ)) / 2) = -((M : ℝ)) := by ring
  have harg2 : 2 * ((1 + (M : ℝ)) / 2) = (M : ℝ) + 1 := by ring
  rw [harg1, harg3, harg2, Real.Gamma_nat_eq_factorial, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, ← Real.Gamma_one_half_eq] at hdup
  have hγ_pos : 0 < Real.Gamma ((1 + (M : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2_ne : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M two_ne_zero
  rw [eq_div_iff hγ_pos.ne']
  calc
    (2 : ℝ) ^ M * Real.Gamma (1 + (M : ℝ) / 2) * Real.Gamma ((1 + (M : ℝ)) / 2)
        = (2 : ℝ) ^ M * (Real.Gamma ((1 + (M : ℝ)) / 2) * Real.Gamma (1 + (M : ℝ) / 2)) := by ring
    _ = (2 : ℝ) ^ M * ((M.factorial : ℝ) * ((2 : ℝ) ^ M)⁻¹ * Real.Gamma (1 / 2)) := by rw [hdup]
    _ = (M.factorial : ℝ) * Real.Gamma (1 / 2) := by field_simp [h2_ne]

/-- Exact asymptotic limit of `baPochhammerSeq n M / (baAlpha n * √π) ^ M` as `n → ∞`. -/
theorem tendsto_baPochhammerSeq_div_alpha_pow (M : ℕ) :
    Tendsto (fun n : ℕ ↦ baPochhammerSeq n M / (baAlpha n * Real.sqrt Real.pi) ^ M)
      atTop
      (nhds ((1 / (M.factorial : ℝ)) * (Real.Gamma ((1 + (M : ℝ)) / 2) / Real.Gamma (1 / 2)))) := by
  have hrew : ∀ᶠ n : ℕ in atTop,
      baPochhammerSeq n M / (baAlpha n * Real.sqrt Real.pi) ^ M =
        (1 / Real.Gamma (1 + (M : ℝ) / 2)) *
          ((Real.Gamma ((n : ℝ) - 1 + (M : ℝ) / 2) / Real.Gamma ((n : ℝ) - 1)) /
            (((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) ^ M) /
          (((baAlpha n * Real.sqrt Real.pi) / ((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) ^ M) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    have hx : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hrpow_ne : (((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) ^ M ≠ 0 :=
      pow_ne_zero M (Real.rpow_pos_of_pos hx _).ne'
    have hα_ne : (baAlpha n * Real.sqrt Real.pi) ^ M ≠ 0 :=
      pow_ne_zero M (mul_pos (baAlpha_pos n) (Real.sqrt_pos.2 Real.pi_pos)).ne'
    have hγ1_ne : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    have hγ2_ne : Real.Gamma (1 + (M : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [baPochhammerSeq_eq_gamma hn M, div_pow]
    field_simp [hrpow_ne, hα_ne, hγ1_ne, hγ2_ne]
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hlim := ((tendsto_gamma_add_half_nat_div_rpow M).const_mul
    (1 / Real.Gamma (1 + (M : ℝ) / 2))).div
    (tendsto_alpha_mul_sqrt_pi_div_rpow.pow M) (pow_ne_zero M two_ne_zero)
  have hval :
      (1 / Real.Gamma (1 + (M : ℝ) / 2)) * 1 / (2 : ℝ) ^ M =
        (1 / (M.factorial : ℝ)) * (Real.Gamma ((1 + (M : ℝ)) / 2) / Real.Gamma (1 / 2)) := by
    have hdup := two_pow_mul_gamma_one_add_half_eq M
    have harg_g : 1 + (M : ℝ) / 2 = (2 + (M : ℝ)) / 2 := by ring
    have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero M)
    have hγ12_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hγ1M_ne : Real.Gamma ((1 + (M : ℝ)) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hγM_ne : Real.Gamma (1 + (M : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2_ne : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M two_ne_zero
    rw [eq_div_iff hγ1M_ne, harg_g] at hdup
    field_simp [hfac_ne, hγ12_ne, hγ1M_ne, hγM_ne, h2_ne]
    rw [← hdup]
    ring
  rwa [hval] at hlim

lemma tendsto_inv_alpha_mul_sqrt_pi :
    Tendsto (fun n : ℕ ↦ 1 / (baAlpha n * Real.sqrt Real.pi)) atTop (nhds 0) := by
  have hprod :
      Tendsto (fun n : ℕ ↦
          ((baAlpha n * Real.sqrt Real.pi) / ((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) *
            ((n : ℝ) - 1) ^ ((1 : ℝ) / 2))
        atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_two tendsto_alpha_mul_sqrt_pi_div_rpow
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hα_atTop : Tendsto (fun n : ℕ ↦ baAlpha n * Real.sqrt Real.pi) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hprod
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    have hx : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']
  exact tendsto_const_nhds.div_atTop hα_atTop

lemma ae_tendsto_risingFact_div_alpha_pow {i : ℕ} (hi : 1 ≤ i) (r : ℕ) :
    ∀ᵐ ω ∂baMeasure,
      Tendsto (fun n : ℕ ↦
          risingFact (baDegree ω i n : ℝ) r / (baAlpha n * Real.sqrt Real.pi) ^ r)
        atTop (nhds ((baLimitDegree i ω) ^ r)) := by
  filter_upwards [ae_tendsto_baLimitDegree hi] with ω hω
  have hrew : ∀ n : ℕ,
      risingFact (baDegree ω i n : ℝ) r / (baAlpha n * Real.sqrt Real.pi) ^ r =
        ∏ a ∈ Finset.range r,
          (baRenormDegree ω i n + (a : ℝ) * (1 / (baAlpha n * Real.sqrt Real.pi))) := by
    intro n
    dsimp [risingFact, baRenormDegree_def]
    have hpow : (baAlpha n * Real.sqrt Real.pi) ^ r =
        ∏ _ ∈ Finset.range r, (baAlpha n * Real.sqrt Real.pi) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [add_div, mul_one_div]
  simp_rw [hrew]
  have hprod := tendsto_prod_range r
    (fun a n ↦ baRenormDegree ω i n + (a : ℝ) * (1 / (baAlpha n * Real.sqrt Real.pi)))
    (fun _ ↦ baLimitDegree i ω) fun a _ ↦ by
      have hterm := hω.add (tendsto_inv_alpha_mul_sqrt_pi.const_mul (a : ℝ))
      rwa [mul_zero, add_zero] at hterm
  simpa using hprod

/-- Convergence of 1D moments on any measurable event `A`: for `i ≥ 1` and `r : ℕ`,
`∫ ω in A, (baLimitDegree i ω) ^ r ∂baMeasure` is the limit of
`∫ ω in A, risingFact (baDegree ω i n : ℝ) r / (baAlpha n * √π) ^ r ∂baMeasure`. -/
theorem tendsto_setIntegral_risingFact_div_alpha_pow {i : ℕ} (hi : 1 ≤ i) (r : ℕ)
    {A : Set BAHistory} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ ↦
        (∫ ω in A, risingFact (baDegree ω i n : ℝ) r ∂baMeasure) /
          (baAlpha n * Real.sqrt Real.pi) ^ r)
      atTop (nhds (∫ ω in A, (baLimitDegree i ω) ^ r ∂baMeasure)) := by
  let _ := hA
  let μA := baMeasure.restrict A
  let X : ℕ → BAHistory → ℝ := fun n ω ↦
    risingFact (baDegree ω i n : ℝ) r / (baAlpha n * Real.sqrt Real.pi) ^ r
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    (measurable_risingFact_baDegree i n r).div_const _
  have hlim_meas : Measurable (fun ω ↦ (baLimitDegree i ω) ^ r) :=
    (measurable_baLimitDegree i).pow_const r
  have hae : ∀ᵐ ω ∂μA, Tendsto (fun n ↦ X n ω) atTop (nhds ((baLimitDegree i ω) ^ r)) :=
    ae_restrict_of_ae (ae_tendsto_risingFact_div_alpha_pow hi r)
  let k₀ : ℕ := max 2 i
  have hk₀ : 2 ≤ k₀ := le_max_left _ _
  have hik₀ : i ≤ k₀ := le_max_right _ _
  have hseq_tendsto := tendsto_baPochhammerSeq_div_alpha_pow (2 * r)
  obtain ⟨B, hB⟩ := hseq_tendsto.isBoundedUnder_le
  rw [Filter.eventually_map] at hB
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hB
  let C₀ : ℝ := max 1 (B * ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) ∂baMeasure) /
      baPochhammerSeq k₀ (2 * r)))
  let C : ℝ := max C₀
    ((Finset.range (max k₀ N₀)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ fun n ↦
      ∫ ω, (X n ω) ^ 2 ∂baMeasure)
  have hC : 0 ≤ C := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  have hα_pos : ∀ n, 0 < baAlpha n * Real.sqrt Real.pi := fun n ↦
    mul_pos (baAlpha_pos n) (Real.sqrt_pos.2 Real.pi_pos)
  have hsq_int_univ : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) baMeasure := fun n ↦ by
    refine ((integrable_risingFact_baDegree i n (2 * r)).div_const
      ((baAlpha n * Real.sqrt Real.pi) ^ (2 * r))).mono'
      ((hX_meas n).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [X]
    rw [div_pow, ← pow_mul, mul_comm r 2]
    exact div_le_div_of_nonneg_right (risingFact_sq_le_two_mul (Nat.cast_nonneg _) r)
      (pow_pos (hα_pos n) (2 * r)).le
  have hsq_int : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μA := fun n ↦
    (hsq_int_univ n).integrableOn
  have hsq_le : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μA ≤ C := by
    intro n
    have hle_univ : ∫ ω, (X n ω) ^ 2 ∂μA ≤ ∫ ω, (X n ω) ^ 2 ∂baMeasure :=
      setIntegral_le_integral (hsq_int_univ n) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    refine hle_univ.trans ?_
    by_cases hlt : n < max k₀ N₀
    · exact (Finset.le_sup' (fun m ↦ ∫ ω, (X m ω) ^ 2 ∂baMeasure)
        (Finset.mem_range.2 hlt)).trans (le_max_right _ _)
    · push Not at hlt
      have hkn : k₀ ≤ n := (le_max_left k₀ N₀).trans hlt
      have hNn : N₀ ≤ n := (le_max_right k₀ N₀).trans hlt
      have hdom : ∫ ω, (X n ω) ^ 2 ∂baMeasure ≤
          (∫ ω, risingFact (baDegree ω i n : ℝ) (2 * r) ∂baMeasure) /
            (baAlpha n * Real.sqrt Real.pi) ^ (2 * r) := by
        rw [← integral_div]
        refine integral_mono (hsq_int_univ n)
          ((integrable_risingFact_baDegree i n (2 * r)).div_const _) fun ω ↦ ?_
        dsimp [X]
        rw [div_pow, ← pow_mul, mul_comm r 2]
        exact div_le_div_of_nonneg_right (risingFact_sq_le_two_mul (Nat.cast_nonneg _) r)
          (pow_pos (hα_pos n) (2 * r)).le
      have hexact := setIntegral_risingFact_eq_of_le (r := 2 * r) (A := Set.univ) hk₀ hkn hi hik₀
        MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at hexact
      rw [hexact] at hdom
      have hpos_int : 0 ≤ (∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) ∂baMeasure) /
          baPochhammerSeq k₀ (2 * r) :=
        div_nonneg (integral_nonneg fun _ ↦ risingFact_nonneg (Nat.cast_nonneg _) _)
          (baPochhammerSeq_pos k₀ (2 * r)).le
      have hrew_prod :
          ((baPochhammerSeq n (2 * r) / baPochhammerSeq k₀ (2 * r)) *
            ∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) ∂baMeasure) /
              (baAlpha n * Real.sqrt Real.pi) ^ (2 * r) =
            (baPochhammerSeq n (2 * r) / (baAlpha n * Real.sqrt Real.pi) ^ (2 * r)) *
              ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) ∂baMeasure) /
                baPochhammerSeq k₀ (2 * r)) := by ring
      rw [hrew_prod] at hdom
      calc
        ∫ ω, (X n ω) ^ 2 ∂baMeasure
            ≤ (baPochhammerSeq n (2 * r) / (baAlpha n * Real.sqrt Real.pi) ^ (2 * r)) *
                ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) ∂baMeasure) /
                  baPochhammerSeq k₀ (2 * r)) := hdom
        _ ≤ B * ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) ∂baMeasure) /
                baPochhammerSeq k₀ (2 * r)) :=
              mul_le_mul_of_nonneg_right (hN₀ n hNn) hpos_int
        _ ≤ C₀ := le_max_right _ _
        _ ≤ C := le_max_left _ _
  have hmain :=
    tendsto_integral_of_ae_tendsto_of_integral_sq_le hX_meas hlim_meas hae hC hsq_int hsq_le
  simpa [μA, X, integral_div] using hmain

/-- Convergence of 2D joint moments on any measurable event `A`: for `1 ≤ i`, `1 ≤ j`, `i ≠ j`,
and `r, s : ℕ`, `∫ ω in A, (baLimitDegree i ω) ^ r * (baLimitDegree j ω) ^ s ∂baMeasure` is the
limit of `(∫ ω in A, risingFact (baDegree ω i n) r * risingFact (baDegree ω j n) s ∂baMeasure) /
(baAlpha n * √π) ^ (r + s)`. -/
theorem tendsto_setIntegral_jointRisingFact_div_alpha_pow {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i ≠ j) (r s : ℕ) {A : Set BAHistory} (hA : MeasurableSet A) :
    Tendsto
      (fun n : ℕ ↦
        (∫ ω in A, risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s
          ∂baMeasure) / (baAlpha n * Real.sqrt Real.pi) ^ (r + s))
      atTop (nhds (∫ ω in A, (baLimitDegree i ω) ^ r * (baLimitDegree j ω) ^ s ∂baMeasure)) := by
  let _ := hA
  let μA := baMeasure.restrict A
  let X : ℕ → BAHistory → ℝ := fun n ω ↦
    (risingFact (baDegree ω i n : ℝ) r * risingFact (baDegree ω j n : ℝ) s) /
      (baAlpha n * Real.sqrt Real.pi) ^ (r + s)
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    ((measurable_risingFact_baDegree i n r).mul (measurable_risingFact_baDegree j n s)).div_const _
  have hlim_meas : Measurable (fun ω ↦ (baLimitDegree i ω) ^ r * (baLimitDegree j ω) ^ s) :=
    ((measurable_baLimitDegree i).pow_const r).mul ((measurable_baLimitDegree j).pow_const s)
  have hae : ∀ᵐ ω ∂μA,
      Tendsto (fun n ↦ X n ω) atTop
        (nhds ((baLimitDegree i ω) ^ r * (baLimitDegree j ω) ^ s)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_tendsto_risingFact_div_alpha_pow hi r,
      ae_tendsto_risingFact_div_alpha_pow hj s] with ω h1 h2
    have hrew : ∀ n : ℕ,
        X n ω = (risingFact (baDegree ω i n : ℝ) r / (baAlpha n * Real.sqrt Real.pi) ^ r) *
          (risingFact (baDegree ω j n : ℝ) s / (baAlpha n * Real.sqrt Real.pi) ^ s) := by
      intro n
      dsimp [X]
      rw [pow_add]
      ring
    simp_rw [hrew]
    exact h1.mul h2
  let k₀ : ℕ := max 2 (max i j)
  have hk₀ : 2 ≤ k₀ := le_max_left _ _
  have hik₀ : i ≤ k₀ := (le_max_left i j).trans (le_max_right _ _)
  have hjk₀ : j ≤ k₀ := (le_max_right i j).trans (le_max_right _ _)
  have hseq_tendsto := tendsto_baPochhammerSeq_div_alpha_pow (2 * r + 2 * s)
  obtain ⟨B, hB⟩ := hseq_tendsto.isBoundedUnder_le
  rw [Filter.eventually_map] at hB
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hB
  let C₀ : ℝ := max 1 (B *
    ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) * risingFact (baDegree ω j k₀ : ℝ) (2 * s)
      ∂baMeasure) / baPochhammerSeq k₀ (2 * r + 2 * s)))
  let C : ℝ := max C₀
    ((Finset.range (max k₀ N₀)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ fun n ↦
      ∫ ω, (X n ω) ^ 2 ∂baMeasure)
  have hC : 0 ≤ C := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  have hα_pos : ∀ n, 0 < baAlpha n * Real.sqrt Real.pi := fun n ↦
    mul_pos (baAlpha_pos n) (Real.sqrt_pos.2 Real.pi_pos)
  have hsq_bound : ∀ n ω, (X n ω) ^ 2 ≤
      (risingFact (baDegree ω i n : ℝ) (2 * r) * risingFact (baDegree ω j n : ℝ) (2 * s)) /
        (baAlpha n * Real.sqrt Real.pi) ^ (2 * r + 2 * s) := by
    intro n ω
    dsimp [X]
    rw [div_pow, mul_pow, ← pow_mul, show (r + s) * 2 = 2 * r + 2 * s by ring]
    refine div_le_div_of_nonneg_right ?_ (pow_pos (hα_pos n) (2 * r + 2 * s)).le
    exact mul_le_mul (risingFact_sq_le_two_mul (Nat.cast_nonneg _) r)
      (risingFact_sq_le_two_mul (Nat.cast_nonneg _) s) (sq_nonneg _)
      (risingFact_nonneg (Nat.cast_nonneg _) (2 * r))
  have hsq_int_univ : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) baMeasure := fun n ↦ by
    refine ((integrable_jointRisingFact_baDegree i j n (2 * r) (2 * s)).div_const
      ((baAlpha n * Real.sqrt Real.pi) ^ (2 * r + 2 * s))).mono'
      ((hX_meas n).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq_bound n ω
  have hsq_int : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μA := fun n ↦
    (hsq_int_univ n).integrableOn
  have hsq_le : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μA ≤ C := by
    intro n
    have hle_univ : ∫ ω, (X n ω) ^ 2 ∂μA ≤ ∫ ω, (X n ω) ^ 2 ∂baMeasure :=
      setIntegral_le_integral (hsq_int_univ n) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    refine hle_univ.trans ?_
    by_cases hlt : n < max k₀ N₀
    · exact (Finset.le_sup' (fun m ↦ ∫ ω, (X m ω) ^ 2 ∂baMeasure)
        (Finset.mem_range.2 hlt)).trans (le_max_right _ _)
    · push Not at hlt
      have hkn : k₀ ≤ n := (le_max_left k₀ N₀).trans hlt
      have hNn : N₀ ≤ n := (le_max_right k₀ N₀).trans hlt
      have hdom : ∫ ω, (X n ω) ^ 2 ∂baMeasure ≤
          (∫ ω, risingFact (baDegree ω i n : ℝ) (2 * r) *
              risingFact (baDegree ω j n : ℝ) (2 * s) ∂baMeasure) /
            (baAlpha n * Real.sqrt Real.pi) ^ (2 * r + 2 * s) := by
        rw [← integral_div]
        refine integral_mono (hsq_int_univ n)
          ((integrable_jointRisingFact_baDegree i j n (2 * r) (2 * s)).div_const _)
          (hsq_bound n)
      have hexact := setIntegral_jointRisingFact_eq_of_le (r := 2 * r) (s := 2 * s)
        (A := Set.univ) hk₀ hkn hi hik₀ hj hjk₀ hij MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at hexact
      rw [hexact] at hdom
      have hpos_int : 0 ≤
          (∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) *
            risingFact (baDegree ω j k₀ : ℝ) (2 * s) ∂baMeasure) /
            baPochhammerSeq k₀ (2 * r + 2 * s) :=
        div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (risingFact_nonneg (Nat.cast_nonneg _) _)
          (risingFact_nonneg (Nat.cast_nonneg _) _)) (baPochhammerSeq_pos k₀ _).le
      have hrew_prod :
          ((baPochhammerSeq n (2 * r + 2 * s) / baPochhammerSeq k₀ (2 * r + 2 * s)) *
            ∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) *
              risingFact (baDegree ω j k₀ : ℝ) (2 * s) ∂baMeasure) /
              (baAlpha n * Real.sqrt Real.pi) ^ (2 * r + 2 * s) =
            (baPochhammerSeq n (2 * r + 2 * s) /
              (baAlpha n * Real.sqrt Real.pi) ^ (2 * r + 2 * s)) *
              ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) *
                risingFact (baDegree ω j k₀ : ℝ) (2 * s) ∂baMeasure) /
                baPochhammerSeq k₀ (2 * r + 2 * s)) := by ring
      rw [hrew_prod] at hdom
      calc
        ∫ ω, (X n ω) ^ 2 ∂baMeasure
            ≤ (baPochhammerSeq n (2 * r + 2 * s) /
                (baAlpha n * Real.sqrt Real.pi) ^ (2 * r + 2 * s)) *
                ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) *
                  risingFact (baDegree ω j k₀ : ℝ) (2 * s) ∂baMeasure) /
                  baPochhammerSeq k₀ (2 * r + 2 * s)) := hdom
        _ ≤ B * ((∫ ω, risingFact (baDegree ω i k₀ : ℝ) (2 * r) *
                  risingFact (baDegree ω j k₀ : ℝ) (2 * s) ∂baMeasure) /
                  baPochhammerSeq k₀ (2 * r + 2 * s)) :=
              mul_le_mul_of_nonneg_right (hN₀ n hNn) hpos_int
        _ ≤ C₀ := le_max_right _ _
        _ ≤ C := le_max_left _ _
  have hmain :=
    tendsto_integral_of_ae_tendsto_of_integral_sq_le hX_meas hlim_meas hae hC hsq_int hsq_le
  simpa [μA, X, integral_div] using hmain

end RisingFactorials

end Papers.arxiv_2303_04752

end

