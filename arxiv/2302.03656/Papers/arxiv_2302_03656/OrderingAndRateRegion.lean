module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Revealing the Impact of SIC in NOMA-ISAC", arXiv:2302.03656 (v1),
   https://arxiv.org/abs/2302.03656. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_03656/README.md.
-/

public import Papers.arxiv_2302_03656.ChannelModel
public import Papers.arxiv_2302_03656.ErgodicCommRate
public import Papers.arxiv_2302_03656.MutualInformationRates
public import Papers.arxiv_2302_03656.OutageDiversity
public import Papers.arxiv_2302_03656.SensingWaterfilling

import Mathlib.Analysis.Matrix.Order

/-!
# SIC Ordering Comparison, Time-Sharing Rate Region, and FDSAC Baseline

Formalizes the high-SNR power-offset comparisons between communications-centric SIC (C-SIC) and
sensing-centric SIC (S-SIC), the time-sharing ISAC rate region and its asymptotic properties,
the frequency-division sensing and communications (FDSAC) baseline, rate-region inclusion, and
concrete numerical parameter verification for Chongjun Ouyang, Yuanwei Liu, and Hongwen Yang,
"Revealing the Impact of SIC in NOMA-ISAC", `arXiv:2302.03656` (v1).

## Main declarations

* `Papers.arxiv_2302_03656.sensingPowerOffsetGap`,
  `Papers.arxiv_2302_03656.tendsto_maxSensingRateSSIC_sub_maxSensingRateCSIC`,
  `Papers.arxiv_2302_03656.commPowerOffsetGap`,
  `Papers.arxiv_2302_03656.tendsto_ergodicCommRateCSIC_sub_ergodicCommRateSSIC`: high-SNR
  sensing and communication power-offset gaps (`\mathcal{E}_{\mathrm{s}}` and
  `\mathcal{E}_{\mathrm{c}}`) and asymptotic rate-difference limits (Corollaries 1 and 2).
* `Papers.arxiv_2302_03656.timeSharingSensingRate`,
  `Papers.arxiv_2302_03656.timeSharingSumCommRate`,
  `Papers.arxiv_2302_03656.timeSharingErgodicCommRate`,
  `Papers.arxiv_2302_03656.isacRateRegion`,
  `Papers.arxiv_2302_03656.outageProbTimeSharing_isTheta_rpow`,
  `Papers.arxiv_2302_03656.tendsto_neg_log_outageProbTimeSharing_div_log`,
  `Papers.arxiv_2302_03656.tendsto_timeSharingErgodicCommRate_sub_asymptotic`,
  `Papers.arxiv_2302_03656.tendsto_timeSharingSensingRate_sub_asymptotic`: ISAC time-sharing
  rate region and Corollaries 3, 4, and 5.
* `Papers.arxiv_2302_03656.fdsacSumCommRate`,
  `Papers.arxiv_2302_03656.fdsacMaxSensingRate`,
  `Papers.arxiv_2302_03656.fdsacErgodicCommRate`,
  `Papers.arxiv_2302_03656.fdsacOutageProb`,
  `Papers.arxiv_2302_03656.fdsacRateRegion`,
  `Papers.arxiv_2302_03656.tendsto_neg_log_fdsacOutageProb_div_log`,
  `Papers.arxiv_2302_03656.tendsto_fdsacErgodicCommRate_sub_asymptotic`,
  `Papers.arxiv_2302_03656.tendsto_fdsacMaxSensingRate_sub_asymptotic`: FDSAC performance,
  Corollaries 6 and 7, Table I degrees-of-freedom comparison, and rate-region inclusion.

## Source correspondence

* Section III-C: `sensingPowerOffsetGap`,
  `tendsto_maxSensingRateSSIC_sub_maxSensingRateCSIC`, `commPowerOffsetGap`,
  `tendsto_ergodicCommRateCSIC_sub_ergodicCommRateSSIC`.
* Section III-D (`\label{Rate_Regio_ISAC}`, Corollaries 3, 4, 5): `timeSharingSensingRate`,
  `timeSharingSumCommRate`, `timeSharingErgodicCommRate`, `isacRateRegion`,
  `outageProbTimeSharing_isTheta_rpow`, `tendsto_neg_log_outageProbTimeSharing_div_log`,
  `tendsto_timeSharingErgodicCommRate_sub_asymptotic`,
  `tendsto_timeSharingSensingRate_sub_asymptotic`.
* Section IV: `fdsacSumCommRate`,
  `fdsacMaxSensingRate`, `fdsacErgodicCommRate`, `fdsacOutageProb`, `fdsacRateRegion`,
  `tendsto_neg_log_fdsacOutageProb_div_log`, `tendsto_fdsacErgodicCommRate_sub_asymptotic`,
  `tendsto_fdsacMaxSensingRate_sub_asymptotic`, `fdsacRateRegion_endpoints_mem_isacRateRegion`,
  `eventually_fdsacPoint_mem_isacRateRegion`.
* Section V: `sectionFive_benchmark_witness`.

## Formalization Notes

None for Sections III-C, III-D, IV, and V (`arXiv:2302.03656v1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Asymptotics ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2302_03656

/-! ### 1. Scaling Invariance and Monotonicity of Maximum Sensing Rate -/

/-- Rescaling the effective noise variance by `σ² > 0` scales the sensing power budget by `σ⁻²`:
`max_{tr(S Sᴴ) ≤ L p_s} R_s(σ², S) = R_s^s(p_s / σ²)`. -/
theorem maxSensingRateOfNoiseVar_eq_maxSensingRateSSIC_div (N M L : ℕ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (p_s : ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    maxSensingRateOfNoiseVar N M L σ_sq p_s R = maxSensingRateSSIC N M L (p_s / σ_sq) R := by
  simp only [maxSensingRateSSIC_def, maxSensingRateOfNoiseVar_def, sensingRateCSIC_def]
  congr 1; ext r; constructor
  · rintro ⟨S, htr, rfl⟩
    let c : ℝ := (Real.sqrt σ_sq)⁻¹
    have hc_sq : c ^ 2 = σ_sq⁻¹ := by
      dsimp [c]; rw [inv_pow, Real.sq_sqrt hσ.le]
    refine ⟨(c : ℂ) • S, ?_, ?_⟩
    · have hmat : ((c : ℂ) • S) * ((c : ℂ) • S)ᴴ = (c ^ 2 : ℝ) • (S * Sᴴ) := by
        ext i j; simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hmat, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hc_sq, inv_mul_eq_div, div_le_iff₀' hσ]
      have hmul : (L : ℝ) * (p_s / σ_sq) * σ_sq = (L : ℝ) * p_s := by field_simp [hσ.ne']
      linarith
    · simp only [inv_one, Complex.ofReal_one, one_smul]
      have hmat : (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S) = ((c : ℂ) • S)ᴴ * R * ((c : ℂ) • S) := by
        ext i j; simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        have hcc : (c : ℂ) * (c : ℂ) = (σ_sq⁻¹ : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hc_sq, Complex.ofReal_inv]
        rw [← mul_assoc, hcc]
      rw [hmat]
  · rintro ⟨S', htr, rfl⟩
    let c : ℝ := Real.sqrt σ_sq
    have hc_sq : c ^ 2 = σ_sq := Real.sq_sqrt hσ.le
    refine ⟨(c : ℂ) • S', ?_, ?_⟩
    · have hmat : ((c : ℂ) • S') * ((c : ℂ) • S')ᴴ = (c ^ 2 : ℝ) • (S' * S'ᴴ) := by
        ext i j; simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hmat, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hc_sq]
      calc σ_sq * (S' * S'ᴴ).trace.re ≤ σ_sq * (L * (p_s / σ_sq)) :=
            mul_le_mul_of_nonneg_left htr hσ.le
        _ = L * p_s := by field_simp [hσ.ne']
    · simp only [inv_one, Complex.ofReal_one, one_smul]
      have hmat : (σ_sq⁻¹ : ℂ) • (((c : ℂ) • S')ᴴ * R * ((c : ℂ) • S')) = S'ᴴ * R * S' := by
        ext i j; simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        have hcc : (σ_sq⁻¹ : ℂ) * ((c : ℂ) * (c : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, ← sq, hc_sq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hσ.ne', Complex.ofReal_one]
        calc (σ_sq⁻¹ : ℂ) * ((c : ℂ) * ((c : ℂ) * (S'ᴴ * R * S') i j))
            = ((σ_sq⁻¹ : ℂ) * ((c : ℂ) * (c : ℂ))) * (S'ᴴ * R * S') i j := by ring
          _ = (S'ᴴ * R * S') i j := by rw [hcc, one_mul]
      rw [hmat]

/-- Monotonicity of `maxSensingRateSSIC` in sensing power `p_s`. -/
theorem maxSensingRateSSIC_mono_power (N M L : ℕ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    (R : Matrix (Fin N) (Fin N) ℂ) (hnonempty : ∃ S : Matrix (Fin N) (Fin L) ℂ,
      ((S * Sᴴ).trace).re ≤ L * p₁)
    (hbdd : BddAbove { r : ℝ | ∃ S : Matrix (Fin N) (Fin L) ℂ,
      ((S * Sᴴ).trace).re ≤ L * p₂ ∧
      r = sensingRateCSIC M 1 R S }) :
    maxSensingRateSSIC N M L p₁ R ≤ maxSensingRateSSIC N M L p₂ R := by
  simp only [maxSensingRateSSIC_def, maxSensingRateOfNoiseVar_def]
  obtain ⟨S₀, hS₀⟩ := hnonempty
  refine csSup_le_csSup hbdd ⟨_, S₀, hS₀, rfl⟩ ?_
  rintro r ⟨S, htr, rfl⟩
  refine ⟨S, htr.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg L)), rfl⟩

/-- Under nonnegative power budgets and path-loss gains, C-SIC maximum sensing rate never exceeds
S-SIC maximum sensing rate: $\mathcal{R}_{\mathrm{s}}^{\mathrm{c}} \le
\mathcal{R}_{\mathrm{s}}^{\mathrm{s}}$. -/
theorem maxSensingRateCSIC_le_maxSensingRateSSIC {N M L K : ℕ} (hN : 1 ≤ N) (hNL : N ≤ L)
    {p_s p_c : ℝ} (hps : 0 ≤ p_s) (hpc : 0 ≤ p_c) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    maxSensingRateCSIC N M L K p_s p_c α R ≤ maxSensingRateSSIC N M L p_s R := by
  have hσ_ge : 1 ≤ csicInterfNoiseVar p_c α := one_le_csicInterfNoiseVar hpc hα
  have hσ_pos : 0 < csicInterfNoiseVar p_c α := zero_lt_one.trans_le hσ_ge
  rw [maxSensingRateCSIC_eq_waterfilling hN hNL hps hpc hα hR hU hR_ed,
    maxSensingRateSSIC_eq_waterfilling hN hNL hps hR hU hR_ed]
  have hlam : ∀ n, 0 < lam n := pos_eigenvalues_of_unitary_diag hR hU hR_ed
  have hN_pos : 0 < N := hN
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (lt_of_lt_of_le hN hNL)
  have hP : 0 ≤ (L : ℝ) * p_s := mul_nonneg hL_pos.le hps
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg M) hL_pos.le)
  calc ∑ n : Fin N, Real.logb 2
        (1 + (csicInterfNoiseVar p_c α)⁻¹ * lam n *
          waterfillingAlloc N (csicInterfNoiseVar p_c α) lam (L * p_s) n)
      ≤ ∑ n : Fin N, Real.logb 2
          (1 + (1 : ℝ)⁻¹ * lam n *
            waterfillingAlloc N (csicInterfNoiseVar p_c α) lam (L * p_s) n) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hlam_nn : 0 ≤ lam n := (hlam n).le
        have hwa := waterfillingAlloc_nonneg N (csicInterfNoiseVar p_c α) lam (L * p_s) n
        have hpos1 : 0 < 1 + (csicInterfNoiseVar p_c α)⁻¹ * lam n *
            waterfillingAlloc N (csicInterfNoiseVar p_c α) lam (L * p_s) n := by positivity
        refine Real.logb_le_logb_of_le one_lt_two hpos1 ?_
        gcongr
    _ ≤ ∑ n : Fin N, Real.logb 2
          (1 + (1 : ℝ)⁻¹ * lam n * waterfillingAlloc N 1 lam (L * p_s) n) :=
        waterfillingAlloc_optimal hN_pos zero_lt_one hlam hP
          (waterfillingAlloc_nonneg N (csicInterfNoiseVar p_c α) lam (L * p_s))
          (sum_waterfillingAlloc hN_pos hσ_pos hlam hP).le

/-! ### 2. High-SNR Power-Offset Comparisons (Section III-C, Corollaries 1 & 2) -/

/-- Remark 7: C-SIC and S-SIC achieve the identical high-SNR sensing rate slope `N M / L`. -/
theorem sensingHighSNRSlopeCSIC_eq_sensingHighSNRSlopeSSIC (N M L : ℕ) :
    sensingHighSNRSlopeCSIC N M L = sensingHighSNRSlopeSSIC N M L := by
  rw [sensingHighSNRSlopeCSIC_def, sensingHighSNRSlopeSSIC_def]

/-- High-SNR sensing rate power-offset gap
$\mathcal{E}_{\mathrm{s}} = \frac{NM}{L} \log_2\left(1 + p_{\mathrm{c}}\sum_{k=1}^K \alpha_k\right)$
between S-SIC and C-SIC (Eq. (14)). -/
def sensingPowerOffsetGap (N M L K : ℕ) (p_c : ℝ) (α : Fin K → ℝ) : ℝ :=
  (N * M : ℝ) / L * Real.logb 2 (1 + p_c * ∑ k : Fin K, α k)

/-- Definitional unfolding of `sensingPowerOffsetGap`. -/
theorem sensingPowerOffsetGap_def (N M L K : ℕ) (p_c : ℝ) (α : Fin K → ℝ) :
    sensingPowerOffsetGap N M L K p_c α =
      (N * M : ℝ) / L * Real.logb 2 (1 + p_c * ∑ k : Fin K, α k) := (rfl)

/-- Exact algebraic identity relating the sensing high-SNR power offsets of C-SIC and S-SIC:
$\frac{NM}{L}(\mathcal{L}_{\mathrm{s}}^{\mathrm{c}} - \mathcal{L}_{\mathrm{s}}^{\mathrm{s}}) =
\mathcal{E}_{\mathrm{s}}$ (Eqs. (13)–(14)). -/
theorem sensingHighSNRSlope_mul_powerOffset_sub_eq {N M L K : ℕ} (hN : 1 ≤ N)
    {p_c : ℝ} {α : Fin K → ℝ} (hσ : 0 < 1 + p_c * ∑ k : Fin K, α k)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) :
    sensingHighSNRSlopeCSIC N M L *
      (sensingPowerOffsetCSIC N L K p_c α lam - sensingPowerOffsetSSIC N L lam) =
      sensingPowerOffsetGap N M L K p_c α := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hL0 : L = 0
  · subst hL0; simp [sensingHighSNRSlopeCSIC_def, sensingPowerOffsetGap_def]
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
    have hdiff (n : Fin N) :
        Real.logb 2 (N * csicInterfNoiseVar p_c α / (L * lam n)) -
          Real.logb 2 (N / (L * lam n)) =
          Real.logb 2 (1 + p_c * ∑ k : Fin K, α k) := by
      have hnum : N * csicInterfNoiseVar p_c α / (L * lam n) =
          (N / (L * lam n)) * (1 + p_c * ∑ k : Fin K, α k) := by
        rw [csicInterfNoiseVar_def]; field_simp [hL_pos.ne', (hlam n).ne']
      rw [hnum, Real.logb_mul (div_pos hN_pos (mul_pos hL_pos (hlam n))).ne' hσ.ne',
        add_sub_cancel_left]
    simp only [sensingHighSNRSlopeCSIC_def, sensingPowerOffsetCSIC_def, sensingPowerOffsetSSIC_def,
      sensingPowerOffsetGap_def, ← mul_sub, ← Finset.sum_sub_distrib, hdiff, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne', hL_pos.ne']

/-- **Corollary 1 (`Corollary_SR_Power_Compare`)**: as $p_{\mathrm{s}} \to \infty$, the sensing
rate advantage $\mathcal{R}_{\mathrm{s}}^{\mathrm{s}} - \mathcal{R}_{\mathrm{s}}^{\mathrm{c}}$
converges to $\mathcal{E}_{\mathrm{s}} = \frac{NM}{L}\log_2(1 + p_{\mathrm{c}}
\sum_{k=1}^K \alpha_k)$. -/
theorem tendsto_maxSensingRateSSIC_sub_maxSensingRateCSIC {N M L K : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {p_c : ℝ} (hpc : 0 ≤ p_c)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    Tendsto
      (fun p_s : ℝ ↦ maxSensingRateSSIC N M L p_s R - maxSensingRateCSIC N M L K p_s p_c α R)
      atTop (𝓝 (sensingPowerOffsetGap N M L K p_c α)) := by
  have hlam : ∀ n, 0 < lam n := pos_eigenvalues_of_unitary_diag hR hU hR_ed
  have hσ : 0 < 1 + p_c * ∑ k : Fin K, α k :=
    csicInterfNoiseVar_def p_c α ▸ csicInterfNoiseVar_pos hpc hα
  have h1 := tendsto_maxSensingRateSSIC_sub_asymptotic (M := M) hN hNL hR hU hR_ed
  have h2 := tendsto_maxSensingRateCSIC_sub_asymptotic (M := M) hN hNL hpc hα hR hU hR_ed
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  have heq :
      (fun p_s : ℝ ↦ maxSensingRateSSIC N M L p_s R - maxSensingRateCSIC N M L K p_s p_c α R) =
      fun p_s : ℝ ↦
        (maxSensingRateSSIC N M L p_s R -
          sensingHighSNRSlopeSSIC N M L * (Real.logb 2 p_s - sensingPowerOffsetSSIC N L lam)) -
        (maxSensingRateCSIC N M L K p_s p_c α R -
          sensingHighSNRSlopeCSIC N M L *
            (Real.logb 2 p_s - sensingPowerOffsetCSIC N L K p_c α lam)) +
        sensingPowerOffsetGap N M L K p_c α := by
    ext p_s
    have hgap := sensingHighSNRSlope_mul_powerOffset_sub_eq (M := M) (L := L) hN hσ hlam
    simp only [sensingHighSNRSlopeSSIC_def, sensingHighSNRSlopeCSIC_def] at hgap ⊢
    linarith
  rw [heq]
  simpa using hsub.add_const (sensingPowerOffsetGap N M L K p_c α)

/-- Positivity of $\mathcal{E}_{\mathrm{s}}$ for positive dimensions, $p_{\mathrm{c}} > 0$,
and positive path losses $\alpha_k > 0$. -/
theorem sensingPowerOffsetGap_pos {N M L K : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hK : 1 ≤ K) {p_c : ℝ} (hpc : 0 < p_c) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    0 < sensingPowerOffsetGap N M L K p_c α := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsum : 0 < ∑ k : Fin K, α k := Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty
  have hgt : 1 < 1 + p_c * ∑ k : Fin K, α k := by nlinarith
  rw [sensingPowerOffsetGap_def]
  exact mul_pos (div_pos (by positivity) (by positivity)) (Real.logb_pos one_lt_two hgt)

/-- Strict monotonicity of $\mathcal{E}_{\mathrm{s}}$ with respect to $p_{\mathrm{c}} \ge 0$
(Remark 8). -/
theorem sensingPowerOffsetGap_strictMonoOn {N M L K : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hK : 1 ≤ K) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    StrictMonoOn (fun p_c ↦ sensingPowerOffsetGap N M L K p_c α) (Set.Ici 0) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsum : 0 < ∑ k : Fin K, α k := Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty
  intro p₁ hp₁ p₂ hp₂ hlt
  have hpos1 : 0 < 1 + p₁ * ∑ k : Fin K, α k := by nlinarith [Set.mem_Ici.mp hp₁]
  have hlt12 : 1 + p₁ * ∑ k : Fin K, α k < 1 + p₂ * ∑ k : Fin K, α k := by nlinarith
  simp only [sensingPowerOffsetGap_def]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two hpos1 hlt12)
    (div_pos (by positivity) (by positivity))

/-- High-SNR communication rate power-offset gap
$\mathcal{E}_{\mathrm{c}} = K L^{-1} \sum_{l=1}^L \log_2(1 + \lvert \mathbf{s}_l^{\mathsf{H}}
\mathbf{R}\mathbf{s}_l \rvert)$ between C-SIC and S-SIC (Eq. (16)). -/
noncomputable def commPowerOffsetGap {N L : ℕ} (K : ℕ) (R : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) : ℝ :=
  (K : ℝ) / L * ∑ l : Fin L, Real.logb 2 (ssicSlotNoiseVar R (fun n ↦ S n l))

/-- Definitional unfolding of `commPowerOffsetGap`. -/
theorem commPowerOffsetGap_def {N L : ℕ} (K : ℕ) (R : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) :
    commPowerOffsetGap K R S =
      (K : ℝ) / L * ∑ l : Fin L, Real.logb 2 (ssicSlotNoiseVar R (fun n ↦ S n l)) := (rfl)

/-- Exact algebraic identity relating the communication high-SNR power offsets of C-SIC and S-SIC:
$K(\mathcal{L}_{\mathrm{c}}^{\mathrm{s}} - \mathcal{L}_{\mathrm{c}}^{\mathrm{c}}) =
\mathcal{E}_{\mathrm{c}}$ (Eqs. (15)–(16)). -/
theorem commHighSNRSlope_mul_powerOffset_sub_eq {M N K L : ℕ} (hL : 1 ≤ L) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) :
    commHighSNRSlope K *
      (commPowerOffsetSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) -
        commPowerOffsetCSIC M α) =
      commPowerOffsetGap K R S := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  simp only [commHighSNRSlope_def, commPowerOffsetSSIC_def, commPowerOffsetCSIC_def,
    commPowerOffsetGap_def, add_sub_cancel_right]
  field_simp [hL_pos.ne']

/-- **Corollary 2 (`Corollary_CR_Power_Compare`)**: as $p_{\mathrm{c}} \to \infty$, the ergodic
communication sum-rate advantage $\mathcal{R}_{\mathrm{c}}^{\mathrm{c}} -
\mathcal{R}_{\mathrm{c}}^{\mathrm{s}}$ converges to $\mathcal{E}_{\mathrm{c}} = K L^{-1}
\sum_{l=1}^L \log_2(1 + \lvert \mathbf{s}_l^{\mathsf{H}}\mathbf{R}\mathbf{s}_l \rvert)$. -/
theorem tendsto_ergodicCommRateCSIC_sub_ergodicCommRateSSIC {M N K L : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M) (hL : 1 ≤ L) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) :
    Tendsto
      (fun p_c : ℝ ↦
        ergodicCommRateCSIC M α p_c -
          ergodicCommRateSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) p_c)
      atTop (𝓝 (commPowerOffsetGap K R S)) := by
  have hϱ : ∀ l : Fin L, 0 < ssicSlotNoiseVar R (fun n ↦ S n l) :=
    fun l ↦ ssicSlotNoiseVar_pos R _
  have h1 := tendsto_ergodicCommRateCSIC_sub_asymptotic hK hKM hα
  have h2 := tendsto_ergodicCommRateSSIC_sub_asymptotic hK hKM hL hα hϱ
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  have heq :
      (fun p_c : ℝ ↦
        ergodicCommRateCSIC M α p_c -
          ergodicCommRateSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) p_c) =
      fun p_c : ℝ ↦
        (ergodicCommRateCSIC M α p_c -
          commHighSNRSlope K * (Real.logb 2 p_c - commPowerOffsetCSIC M α)) -
        (ergodicCommRateSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) p_c -
          commHighSNRSlope K *
            (Real.logb 2 p_c -
              commPowerOffsetSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)))) +
        commPowerOffsetGap K R S := by
    ext p_c
    have hgap := commHighSNRSlope_mul_powerOffset_sub_eq (M := M) hL α R S
    linarith
  rw [heq]
  simpa using hsub.add_const (commPowerOffsetGap K R S)

/-- Nonnegativity of $\mathcal{E}_{\mathrm{c}}$ for all waveforms `S`. -/
theorem commPowerOffsetGap_nonneg {N L : ℕ} (K : ℕ) (R : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) :
    0 ≤ commPowerOffsetGap K R S := by
  rw [commPowerOffsetGap_def]
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun l _ ↦ Real.logb_nonneg one_lt_two (one_le_ssicSlotNoiseVar R _))

/-- Strict positivity of $\mathcal{E}_{\mathrm{c}}$ when $K, L \ge 1$, $\mathbf{R} \succ 0$,
and $\mathbf{S} \ne 0$ (Remark 10). -/
theorem commPowerOffsetGap_pos {N L : ℕ} (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {S : Matrix (Fin N) (Fin L) ℂ} (hS : S ≠ 0) :
    0 < commPowerOffsetGap K R S := by
  obtain ⟨n₀, l₀, hnl₀⟩ : ∃ n₀ l₀, S n₀ l₀ ≠ 0 := by
    by_contra! hall; apply hS; ext n l; exact hall n l
  have hcol_ne : (fun n ↦ S n l₀) ≠ 0 := fun h0 ↦ hnl₀ (congr_fun h0 n₀)
  have hquad_pos : 0 < (star (fun n ↦ S n l₀) ⬝ᵥ (R *ᵥ fun n ↦ S n l₀)).re := by
    have hp := RCLike.pos_iff.mp (hR.dotProduct_mulVec_pos hcol_ne)
    simpa using hp.1
  have hvar_gt : 1 < ssicSlotNoiseVar R (fun n ↦ S n l₀) := by
    rw [ssicSlotNoiseVar_eq_one_add_re hR.posSemidef]; linarith
  have hterm_pos : 0 < Real.logb 2 (ssicSlotNoiseVar R (fun n ↦ S n l₀)) :=
    Real.logb_pos one_lt_two hvar_gt
  rw [commPowerOffsetGap_def]
  refine mul_pos (div_pos (by positivity) (by positivity))
    (Finset.sum_pos' (fun l _ ↦ Real.logb_nonneg one_lt_two (one_le_ssicSlotNoiseVar R _))
      ⟨l₀, Finset.mem_univ l₀, hterm_pos⟩)

/-! ### 3. Time-Sharing Strategy & ISAC Rate Region (Section III-D, Corollaries 3–5) -/

/-- Time-sharing maximum sensing rate
$\mathcal{R}_{\mathrm{s}}^p = p\mathcal{R}_{\mathrm{s}}^{\mathrm{s}} +
(1 - p)\mathcal{R}_{\mathrm{s}}^{\mathrm{c}}$. -/
def timeSharingSensingRate (N M L K : ℕ) (p_s p_c : ℝ) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : ℝ) : ℝ :=
  p * maxSensingRateSSIC N M L p_s R + (1 - p) * maxSensingRateCSIC N M L K p_s p_c α R

/-- Definitional unfolding of `timeSharingSensingRate`. -/
theorem timeSharingSensingRate_def (N M L K : ℕ) (p_s p_c : ℝ) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : ℝ) :
    timeSharingSensingRate N M L K p_s p_c α R p =
      p * maxSensingRateSSIC N M L p_s R +
        (1 - p) * maxSensingRateCSIC N M L K p_s p_c α R := (rfl)

/-- Time-sharing instantaneous communication sum-rate
$\overline{\mathcal{R}}_{\mathrm{c}}^p = p\overline{\mathcal{R}}_{\mathrm{c}}^{\mathrm{s}} +
(1 - p)\overline{\mathcal{R}}_{\mathrm{c}}^{\mathrm{c}}$. -/
def timeSharingSumCommRate {M N K L : ℕ} (p_c : ℝ) (R : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin M) (Fin K) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (p : ℝ) : ℝ :=
  p * sumCommRateSSIC p_c R H S + (1 - p) * sumCommRateCSIC p_c H

/-- Definitional unfolding of `timeSharingSumCommRate`. -/
theorem timeSharingSumCommRate_def {M N K L : ℕ} (p_c : ℝ) (R : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin M) (Fin K) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (p : ℝ) :
    timeSharingSumCommRate p_c R H S p =
      p * sumCommRateSSIC p_c R H S + (1 - p) * sumCommRateCSIC p_c H := (rfl)

/-- Time-sharing ergodic communication sum-rate
$\mathcal{R}_{\mathrm{c}}^p = p\mathcal{R}_{\mathrm{c}}^{\mathrm{s}} +
(1 - p)\mathcal{R}_{\mathrm{c}}^{\mathrm{c}}$. -/
def timeSharingErgodicCommRate {N L : ℕ} (M : ℕ) {K : ℕ} (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (p_c p : ℝ) : ℝ :=
  p * ergodicCommRateSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) p_c +
    (1 - p) * ergodicCommRateCSIC M α p_c

/-- Definitional unfolding of `timeSharingErgodicCommRate`. -/
theorem timeSharingErgodicCommRate_def {N L : ℕ} (M : ℕ) {K : ℕ} (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (p_c p : ℝ) :
    timeSharingErgodicCommRate M α R S p_c p =
      p * ergodicCommRateSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) p_c +
        (1 - p) * ergodicCommRateCSIC M α p_c := (rfl)

/-- Time-sharing communication sum-rate outage probability
$\mathcal{P}_{\mathrm{c}}^p = \Pr(\overline{\mathcal{R}}_{\mathrm{c}}^p < \mathcal{R})$. -/
def outageProbTimeSharing (M : ℕ) {K N L : ℕ} (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ)
    (p_c p targetRate : ℝ) : ℝ :=
  (rayleighChannelMatrixMeasure M α).real
    { H | timeSharingSumCommRate p_c R H S p < targetRate }

/-- Definitional unfolding of `outageProbTimeSharing`. -/
theorem outageProbTimeSharing_def (M : ℕ) {K N L : ℕ} (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ)
    (p_c p targetRate : ℝ) :
    outageProbTimeSharing M α R S p_c p targetRate =
      (rayleighChannelMatrixMeasure M α).real
        { H | timeSharingSumCommRate p_c R H S p < targetRate } := (rfl)

/-- Achievable sensing-and-communications rate region $\mathcal{C}_{\mathrm{i}}$ of NOMA-ISAC
via time sharing between S-SIC and C-SIC (Eq. (17)). -/
def isacRateRegion (N M L K : ℕ) (p_s p_c : ℝ) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) : Set (ℝ × ℝ) :=
  { rate | ∃ p ∈ Set.Icc (0 : ℝ) 1,
    rate.1 ∈ Set.Icc 0 (timeSharingSensingRate N M L K p_s p_c α R p) ∧
    rate.2 ∈ Set.Icc 0 (timeSharingErgodicCommRate M α R S p_c p) }

/-- Definitional unfolding of `isacRateRegion`. -/
theorem isacRateRegion_def (N M L K : ℕ) (p_s p_c : ℝ) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) :
    isacRateRegion N M L K p_s p_c α R S =
      { rate | ∃ p ∈ Set.Icc (0 : ℝ) 1,
        rate.1 ∈ Set.Icc 0 (timeSharingSensingRate N M L K p_s p_c α R p) ∧
        rate.2 ∈ Set.Icc 0 (timeSharingErgodicCommRate M α R S p_c p) } := (rfl)

/-- Sandwich inequality between C-SIC, time-sharing (`p ∈ [0, 1]`), and S-SIC outage
probabilities. -/
theorem outageProbTimeSharing_sandwich (M : ℕ) {K N L : ℕ} (hL : 1 ≤ L) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ)
    {p_c p : ℝ} (hpc : 0 ≤ p_c) (hp : p ∈ Set.Icc (0 : ℝ) 1) (targetRate : ℝ) :
    outageProbCSIC M α p_c targetRate ≤
      outageProbTimeSharing M α R S p_c p targetRate ∧
    outageProbTimeSharing M α R S p_c p targetRate ≤
      outageProbSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) p_c targetRate := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hrate_le (H : Matrix (Fin M) (Fin K) ℂ) :
      sumCommRateSSIC p_c R H S ≤ sumCommRateCSIC p_c H := by
    rw [sumCommRateSSIC_def]
    have hslot (l : Fin L) :
        sumCommRateSSICSlot p_c R H (fun n ↦ S n l) ≤ sumCommRateCSIC p_c H := by
      rw [sumCommRateSSICSlot_def, sumCommRateCSIC_def]
      have hvar_ge : 1 ≤ ssicSlotNoiseVar R (fun n ↦ S n l) := one_le_ssicSlotNoiseVar R _
      have hc1 : 0 ≤ p_c * (ssicSlotNoiseVar R (fun n ↦ S n l))⁻¹ :=
        mul_nonneg hpc (inv_nonneg.mpr (zero_lt_one.trans_le hvar_ge).le)
      have hc2 : p_c * (ssicSlotNoiseVar R (fun n ↦ S n l))⁻¹ ≤ p_c :=
        mul_le_of_le_one_right hpc (inv_le_one_of_one_le₀ hvar_ge)
      have hA₁ := posDef_one_add_smul_mul_conjTranspose hc1 H
      have hdiff : (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)) -
          ((1 : Matrix (Fin M) (Fin M) ℂ) +
            ((p_c * (ssicSlotNoiseVar R (fun n ↦ S n l))⁻¹ : ℝ) : ℂ) • (H * Hᴴ))).PosSemidef := by
        have heq : (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)) -
            ((1 : Matrix (Fin M) (Fin M) ℂ) +
              ((p_c * (ssicSlotNoiseVar R (fun n ↦ S n l))⁻¹ : ℝ) : ℂ) • (H * Hᴴ))) =
            ((p_c - p_c * (ssicSlotNoiseVar R (fun n ↦ S n l))⁻¹ : ℝ) : ℂ) • (H * Hᴴ) := by
          push_cast; rw [sub_smul]; abel
        rw [heq]; exact posSemidef_ofReal_smul_mul_conjTranspose (sub_nonneg.mpr hc2) H
      exact Real.logb_le_logb_of_le one_lt_two (RCLike.pos_iff.mp hA₁.det_pos).1
        (posDef_det_re_le_det_re hA₁ hdiff)
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hslot l
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc (L : ℝ)⁻¹ * ∑ l : Fin L, sumCommRateSSICSlot p_c R H (fun n ↦ S n l)
        ≤ (L : ℝ)⁻¹ * ((L : ℝ) * sumCommRateCSIC p_c H) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hL_pos.le)
      _ = sumCommRateCSIC p_c H := by field_simp [hL_pos.ne']
  have hts_bounds (H : Matrix (Fin M) (Fin K) ℂ) :
      sumCommRateSSIC p_c R H S ≤ timeSharingSumCommRate p_c R H S p ∧
      timeSharingSumCommRate p_c R H S p ≤ sumCommRateCSIC p_c H := by
    have hle := hrate_le H
    rw [timeSharingSumCommRate_def]
    refine ⟨?_, ?_⟩ <;> nlinarith [hp.1, hp.2]
  simp only [outageProbCSIC_def, outageProbTimeSharing_def, outageProbSSIC_def,
    sumCommRateCSIC_def, sumCommRateSSIC_def, sumCommRateSSICSlot_def, div_eq_mul_inv,
    one_mul] at hts_bounds ⊢
  exact ⟨measureReal_mono (fun H hH ↦ (hts_bounds H).2.trans_lt hH) (measure_ne_top _ _),
    measureReal_mono (fun H hH ↦ (hts_bounds H).1.trans_lt hH) (measure_ne_top _ _)⟩

/-- **Corollary 3 (outage decay rate)**: for any time-sharing parameter $p \in [0, 1]$,
$\mathcal{P}_{\mathrm{c}}^p(p_{\mathrm{c}}) = \Theta(p_{\mathrm{c}}^{-MK})$ as
$p_{\mathrm{c}} \to \infty$. -/
theorem outageProbTimeSharing_isTheta_rpow {M K N L : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (R : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {targetRate : ℝ} (hR : 0 < targetRate) :
    (fun p_c ↦ outageProbTimeSharing M α R S p_c p targetRate) =Θ[atTop]
      (fun p_c ↦ p_c ^ (-(M * K : ℝ))) := by
  have hϱ : ∀ l : Fin L, 1 ≤ ssicSlotNoiseVar R (fun n ↦ S n l) :=
    fun l ↦ one_le_ssicSlotNoiseVar R _
  have hlo := outageProbCSIC_isTheta_rpow hM hK hα hR
  have hhi := outageProbSSIC_isTheta_rpow hM hK hL hα hϱ hR
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hhi.1.bound; rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 0] with p_c hpC hpc0
    have hle := (outageProbTimeSharing_sandwich M hL α R S hpc0 hp targetRate).2
    rw [outageProbSSIC_def] at hpC hle
    rw [outageProbTimeSharing_def] at hle ⊢
    rw [Real.norm_of_nonneg measureReal_nonneg] at hpC ⊢
    exact hle.trans hpC
  · obtain ⟨C, hC0, hC⟩ := hlo.2.exists_pos; rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [hC.bound, eventually_ge_atTop 0] with p_c hpC hpc0
    have hle := (outageProbTimeSharing_sandwich M hL α R S hpc0 hp targetRate).1
    rw [outageProbCSIC_def] at hpC hle
    rw [outageProbTimeSharing_def] at hle ⊢
    rw [Real.norm_of_nonneg measureReal_nonneg] at hpC ⊢
    exact hpC.trans (mul_le_mul_of_nonneg_left hle hC0.le)

/-- **Corollary 3 (diversity order)**: for any $p \in [0, 1]$, the time-sharing communication
sum-rate achieves outage diversity order $MK$:
$-\log \mathcal{P}_{\mathrm{c}}^p(p_{\mathrm{c}}) / \log p_{\mathrm{c}} \to MK$ as
$p_{\mathrm{c}} \to \infty$. -/
theorem tendsto_neg_log_outageProbTimeSharing_div_log {M K N L : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hL : 1 ≤ L) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (R : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin L) ℂ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {targetRate : ℝ} (hR : 0 < targetRate) :
    Tendsto
      (fun p_c ↦ -Real.log (outageProbTimeSharing M α R S p_c p targetRate) / Real.log p_c)
      atTop (𝓝 ((M * K : ℝ))) := by
  have hϱ : ∀ l : Fin L, 1 ≤ ssicSlotNoiseVar R (fun n ↦ S n l) :=
    fun l ↦ one_le_ssicSlotNoiseVar R _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_neg_log_outageProbSSIC_div_log hM hK hL hα hϱ hR)
    (tendsto_neg_log_outageProbCSIC_div_log hM hK hα hR) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p_c hp1
    have hpc0 : 0 < p_c := zero_lt_one.trans hp1
    have hs := outageProbTimeSharing_sandwich M hL α R S hpc0.le hp targetRate
    rw [div_le_div_iff_of_pos_right (Real.log_pos hp1), neg_le_neg_iff]
    exact Real.log_le_log ((outageProbCSIC_pos hM hK hα hpc0 hR).trans_le hs.1) hs.2
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p_c hp1
    have hpc0 : 0 < p_c := zero_lt_one.trans hp1
    have hs := (outageProbTimeSharing_sandwich M hL α R S hpc0.le hp targetRate).1
    rw [div_le_div_iff_of_pos_right (Real.log_pos hp1), neg_le_neg_iff]
    exact Real.log_le_log (outageProbCSIC_pos hM hK hα hpc0 hR) hs

/-- Time-sharing communication high-SNR power offset
$\mathcal{L}_{\mathrm{c}}^p = (1 - p)\mathcal{L}_{\mathrm{c}}^{\mathrm{c}} +
p\mathcal{L}_{\mathrm{c}}^{\mathrm{s}}$. -/
def timeSharingCommPowerOffset {N L : ℕ} (M : ℕ) {K : ℕ} (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (p : ℝ) : ℝ :=
  (1 - p) * commPowerOffsetCSIC M α +
    p * commPowerOffsetSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l))

/-- Definitional unfolding of `timeSharingCommPowerOffset`. -/
theorem timeSharingCommPowerOffset_def {N L : ℕ} (M : ℕ) {K : ℕ} (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (p : ℝ) :
    timeSharingCommPowerOffset M α R S p =
      (1 - p) * commPowerOffsetCSIC M α +
        p * commPowerOffsetSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) := (rfl)

/-- For $p \in [0, 1]$, $\mathcal{L}_{\mathrm{c}}^p \in
[\mathcal{L}_{\mathrm{c}}^{\mathrm{c}}, \mathcal{L}_{\mathrm{c}}^{\mathrm{s}}]$. -/
theorem timeSharingCommPowerOffset_mem_Icc {N L : ℕ} (M : ℕ) {K : ℕ} (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    timeSharingCommPowerOffset M α R S p ∈
      Set.Icc (commPowerOffsetCSIC M α)
        (commPowerOffsetSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l))) := by
  have hle : commPowerOffsetCSIC M α ≤
      commPowerOffsetSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) := by
    rw [commPowerOffsetSSIC_def]
    have hsum_nn : 0 ≤ (1 / (L : ℝ)) * ∑ l : Fin L,
        Real.logb 2 (ssicSlotNoiseVar R (fun n ↦ S n l)) :=
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg L))
        (Finset.sum_nonneg fun l _ ↦ Real.logb_nonneg one_lt_two (one_le_ssicSlotNoiseVar R _))
    linarith
  rw [timeSharingCommPowerOffset_def]
  refine ⟨?_, ?_⟩ <;> nlinarith [hp.1, hp.2]

/-- **Corollary 4**: for any $p \in [0, 1]$, $\mathcal{R}_{\mathrm{c}}^p -
K(\log_2 p_{\mathrm{c}} - \mathcal{L}_{\mathrm{c}}^p) \to 0$ as $p_{\mathrm{c}} \to \infty$. -/
theorem tendsto_timeSharingErgodicCommRate_sub_asymptotic {M N K L : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M) (hL : 1 ≤ L) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (p : ℝ) :
    Tendsto
      (fun p_c : ℝ ↦
        timeSharingErgodicCommRate M α R S p_c p -
          commHighSNRSlope K * (Real.logb 2 p_c - timeSharingCommPowerOffset M α R S p))
      atTop (𝓝 0) := by
  have hϱ : ∀ l : Fin L, 0 < ssicSlotNoiseVar R (fun n ↦ S n l) :=
    fun l ↦ ssicSlotNoiseVar_pos R _
  have h1 := (tendsto_ergodicCommRateSSIC_sub_asymptotic hK hKM hL hα hϱ).const_mul p
  have h2 := (tendsto_ergodicCommRateCSIC_sub_asymptotic hK hKM hα).const_mul (1 - p)
  have hadd := h1.add h2
  rw [mul_zero, mul_zero, add_zero] at hadd
  refine hadd.congr fun p_c ↦ ?_
  rw [timeSharingErgodicCommRate_def, timeSharingCommPowerOffset_def]
  ring

/-- Time-sharing sensing high-SNR power offset
$\mathcal{L}_{\mathrm{s}}^p = p\mathcal{L}_{\mathrm{s}}^{\mathrm{s}} +
(1 - p)\mathcal{L}_{\mathrm{s}}^{\mathrm{c}}$. -/
def timeSharingSensingPowerOffset (N L K : ℕ) (p_c : ℝ) (α : Fin K → ℝ)
    (lam : Fin N → ℝ) (p : ℝ) : ℝ :=
  p * sensingPowerOffsetSSIC N L lam + (1 - p) * sensingPowerOffsetCSIC N L K p_c α lam

/-- Definitional unfolding of `timeSharingSensingPowerOffset`. -/
theorem timeSharingSensingPowerOffset_def (N L K : ℕ) (p_c : ℝ) (α : Fin K → ℝ)
    (lam : Fin N → ℝ) (p : ℝ) :
    timeSharingSensingPowerOffset N L K p_c α lam p =
      p * sensingPowerOffsetSSIC N L lam +
        (1 - p) * sensingPowerOffsetCSIC N L K p_c α lam := (rfl)

/-- For $p \in [0, 1]$, $\mathcal{L}_{\mathrm{s}}^p \in
[\mathcal{L}_{\mathrm{s}}^{\mathrm{s}}, \mathcal{L}_{\mathrm{s}}^{\mathrm{c}}]$. -/
theorem timeSharingSensingPowerOffset_mem_Icc {N L K : ℕ} (hN : 1 ≤ N)
    {p_c : ℝ} (hpc : 0 ≤ p_c) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    timeSharingSensingPowerOffset N L K p_c α lam p ∈
      Set.Icc (sensingPowerOffsetSSIC N L lam) (sensingPowerOffsetCSIC N L K p_c α lam) := by
  have hσ_ge : 1 ≤ 1 + p_c * ∑ k : Fin K, α k := csicInterfNoiseVar_def p_c α ▸
    one_le_csicInterfNoiseVar hpc hα
  have hle : sensingPowerOffsetSSIC N L lam ≤ sensingPowerOffsetCSIC N L K p_c α lam := by
    have hgap := sensingHighSNRSlope_mul_powerOffset_sub_eq (M := 1) (L := L) hN
      (zero_lt_one.trans_le hσ_ge) hlam
    have hgap_nn : 0 ≤ sensingPowerOffsetGap N 1 L K p_c α := by
      rw [sensingPowerOffsetGap_def]
      exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg L))
        (Real.logb_nonneg one_lt_two hσ_ge)
    rw [sensingHighSNRSlopeCSIC_def] at hgap
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    by_cases hL0 : L = 0
    · subst hL0; simp [sensingPowerOffsetSSIC_def, sensingPowerOffsetCSIC_def]
    · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
      have hfac : 0 < (N * (1 : ℕ) : ℝ) / L := div_pos (by positivity) hL_pos
      have hdiff_nn : 0 ≤ sensingPowerOffsetCSIC N L K p_c α lam - sensingPowerOffsetSSIC N L lam :=
        nonneg_of_mul_nonneg_right (hgap ▸ hgap_nn) hfac
      linarith
  rw [timeSharingSensingPowerOffset_def]
  refine ⟨?_, ?_⟩ <;> nlinarith [hp.1, hp.2]

/-- **Corollary 5**: for any $p \in [0, 1]$, $\mathcal{R}_{\mathrm{s}}^p -
\frac{NM}{L}(\log_2 p_{\mathrm{s}} - \mathcal{L}_{\mathrm{s}}^p) \to 0$ as
$p_{\mathrm{s}} \to \infty$. -/
theorem tendsto_timeSharingSensingRate_sub_asymptotic {N M L K : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {p_c : ℝ} (hpc : 0 ≤ p_c)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) (p : ℝ) :
    Tendsto
      (fun p_s : ℝ ↦
        timeSharingSensingRate N M L K p_s p_c α R p -
          sensingHighSNRSlopeSSIC N M L *
            (Real.logb 2 p_s - timeSharingSensingPowerOffset N L K p_c α lam p))
      atTop (𝓝 0) := by
  have h1 := (tendsto_maxSensingRateSSIC_sub_asymptotic (M := M) hN hNL hR hU hR_ed).const_mul p
  have h2 :=
    (tendsto_maxSensingRateCSIC_sub_asymptotic (M := M) hN hNL hpc hα hR hU hR_ed).const_mul (1 - p)
  have hadd := h1.add h2
  rw [mul_zero, mul_zero, add_zero] at hadd
  refine hadd.congr fun p_s ↦ ?_
  rw [timeSharingSensingRate_def, timeSharingSensingPowerOffset_def, sensingHighSNRSlopeSSIC_def,
    sensingHighSNRSlopeCSIC_def]
  ring

/-! ### 4. FDSAC Baseline Performance & Rate Region Comparison (Section IV, Corollaries 6 & 7) -/

/-- Instantaneous FDSAC communication sum-rate
$\overline{\mathcal{R}}_{\mathrm{c}}^{\mathrm{f}} = \alpha \log_2\det(\mathbf{I}_M +
p_{\mathrm{c}} \alpha^{-1} \mathbf{H}\mathbf{H}^{\mathsf{H}})$ for bandwidth fraction
`bw = α ∈ [0, 1]`. -/
def fdsacSumCommRate {M K : ℕ} (bw p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  if bw = 0 then 0 else bw * sumCommRateCSIC (p_c / bw) H

/-- Definitional unfolding of `fdsacSumCommRate`. -/
theorem fdsacSumCommRate_def {M K : ℕ} (bw p_c : ℝ) (H : Matrix (Fin M) (Fin K) ℂ) :
    fdsacSumCommRate bw p_c H =
      if bw = 0 then 0 else bw * sumCommRateCSIC (p_c / bw) H := (rfl)

/-- Maximum FDSAC sensing rate
$\mathcal{R}_{\mathrm{s}}^{\mathrm{f}} = \max_{\mathsf{tr}(\mathbf{S}\mathbf{S}^{\mathsf{H}})
\le L p_{\mathrm{s}}} \frac{M(1 - \alpha)}{L} \log_2\det(\mathbf{I}_L +
(1 - \alpha)^{-1} \mathbf{S}^{\mathsf{H}}\mathbf{R}\mathbf{S})$ for bandwidth fraction
`bw = α ∈ [0, 1]`. -/
def fdsacMaxSensingRate (N M L : ℕ) (bw p_s : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  if bw = 1 then 0 else (1 - bw) * maxSensingRateOfNoiseVar N M L (1 - bw) p_s R

/-- Definitional unfolding of `fdsacMaxSensingRate`. -/
theorem fdsacMaxSensingRate_def (N M L : ℕ) (bw p_s : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    fdsacMaxSensingRate N M L bw p_s R =
      if bw = 1 then 0 else (1 - bw) * maxSensingRateOfNoiseVar N M L (1 - bw) p_s R := (rfl)

/-- Ergodic FDSAC communication sum-rate
$\mathcal{R}_{\mathrm{c}}^{\mathrm{f}} =
\mathbb{E}\{\overline{\mathcal{R}}_{\mathrm{c}}^{\mathrm{f}}\}$. -/
def fdsacErgodicCommRate (M : ℕ) {K : ℕ} (pathLoss : Fin K → ℝ)
    (bw p_c : ℝ) : ℝ :=
  if bw = 0 then 0 else bw * ergodicCommRateCSIC M pathLoss (p_c / bw)

/-- Definitional unfolding of `fdsacErgodicCommRate`. -/
theorem fdsacErgodicCommRate_def (M : ℕ) {K : ℕ} (pathLoss : Fin K → ℝ)
    (bw p_c : ℝ) :
    fdsacErgodicCommRate M pathLoss bw p_c =
      if bw = 0 then 0 else bw * ergodicCommRateCSIC M pathLoss (p_c / bw) := (rfl)

/-- Outage probability of the FDSAC communication sum-rate
$\mathcal{P}_{\mathrm{c}}^{\mathrm{f}} = \Pr(\overline{\mathcal{R}}_{\mathrm{c}}^{\mathrm{f}} <
\mathcal{R})$. -/
def fdsacOutageProb (M : ℕ) {K : ℕ} (pathLoss : Fin K → ℝ)
    (bw p_c targetRate : ℝ) : ℝ :=
  (rayleighChannelMatrixMeasure M pathLoss).real { H | fdsacSumCommRate bw p_c H < targetRate }

/-- Definitional unfolding of `fdsacOutageProb`. -/
theorem fdsacOutageProb_def (M : ℕ) {K : ℕ} (pathLoss : Fin K → ℝ)
    (bw p_c targetRate : ℝ) :
    fdsacOutageProb M pathLoss bw p_c targetRate =
      (rayleighChannelMatrixMeasure M pathLoss).real
        { H | fdsacSumCommRate bw p_c H < targetRate } := (rfl)

/-- Achievable sensing-and-communications rate region $\mathcal{C}_{\mathrm{f}}$ of FDSAC
over bandwidth split $\alpha \in [0, 1]$ (Eq. (18)). -/
def fdsacRateRegion (N M L K : ℕ) (p_s p_c : ℝ) (pathLoss : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) : Set (ℝ × ℝ) :=
  { rate | ∃ bw ∈ Set.Icc (0 : ℝ) 1,
    rate.1 ∈ Set.Icc 0 (fdsacMaxSensingRate N M L bw p_s R) ∧
    rate.2 ∈ Set.Icc 0 (fdsacErgodicCommRate M pathLoss bw p_c) }

/-- Definitional unfolding of `fdsacRateRegion`. -/
theorem fdsacRateRegion_def (N M L K : ℕ) (p_s p_c : ℝ) (pathLoss : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    fdsacRateRegion N M L K p_s p_c pathLoss R =
      { rate | ∃ bw ∈ Set.Icc (0 : ℝ) 1,
        rate.1 ∈ Set.Icc 0 (fdsacMaxSensingRate N M L bw p_s R) ∧
        rate.2 ∈ Set.Icc 0 (fdsacErgodicCommRate M pathLoss bw p_c) } := (rfl)

/-- For `bw > 0`, `fdsacOutageProb` equals `outageProbCSIC` at scaled SNR `p_c / bw` and scaled
target rate `targetRate / bw`. -/
theorem fdsacOutageProb_eq_outageProbCSIC (M : ℕ) {K : ℕ} (pathLoss : Fin K → ℝ)
    {bw : ℝ} (hbw : 0 < bw) (p_c targetRate : ℝ) :
    fdsacOutageProb M pathLoss bw p_c targetRate =
      outageProbCSIC M pathLoss (p_c / bw) (targetRate / bw) := by
  rw [outageProbCSIC_def, fdsacOutageProb_def]
  congr 1; ext H
  simp only [Set.mem_ofPred_eq, fdsacSumCommRate_def, hbw.ne', ↓reduceIte, sumCommRateCSIC_def]
  rw [mul_comm bw, ← lt_div_iff₀ hbw]

/-- **Corollary 6 (`FDSAC_Diversity_Order`)**: for any positive communication bandwidth fraction
`bw > 0` and `targetRate > 0`, FDSAC achieves communication sum-rate outage diversity order `M * K`:
$-\log \mathcal{P}_{\mathrm{c}}^{\mathrm{f}}(p_{\mathrm{c}}) / \log p_{\mathrm{c}} \to M K$ as
$p_{\mathrm{c}} \to \infty$. -/
theorem tendsto_neg_log_fdsacOutageProb_div_log {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {pathLoss : Fin K → ℝ} (hα : ∀ k, 0 < pathLoss k) {bw : ℝ} (hbw : 0 < bw)
    {targetRate : ℝ} (hR : 0 < targetRate) :
    Tendsto
      (fun p_c ↦ -Real.log (fdsacOutageProb M pathLoss bw p_c targetRate) / Real.log p_c)
      atTop (𝓝 ((M * K : ℝ))) := by
  have h1 := (tendsto_neg_log_outageProbCSIC_div_log hM hK hα (div_pos hR hbw)).comp
    (Filter.tendsto_id.atTop_div_const hbw)
  have h2 : Tendsto (fun p_c : ℝ ↦ Real.log (p_c / bw) / Real.log p_c) atTop (𝓝 1) := by
    have heq : ∀ᶠ p_c : ℝ in atTop,
        Real.log (p_c / bw) / Real.log p_c = 1 - Real.log bw / Real.log p_c := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with p_c hp1
      rw [Real.log_div (zero_lt_one.trans hp1).ne' hbw.ne', sub_div,
        div_self (Real.log_pos hp1).ne']
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hmul := h1.mul h2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 bw)] with p_c hpc
  have hlog_ne : Real.log (p_c / bw) ≠ 0 :=
    (Real.log_pos ((one_lt_div hbw).mpr ((le_max_right _ _).trans_lt hpc))).ne'
  rw [fdsacOutageProb_eq_outageProbCSIC M pathLoss hbw]
  dsimp [Function.comp_apply]; field_simp [hlog_ne]

/-- High-SNR communication slope `bw * K` of FDSAC (Table I). -/
def fdsacCommHighSNRSlope (K : ℕ) (bw : ℝ) : ℝ := bw * K

/-- Definitional unfolding of `fdsacCommHighSNRSlope`. -/
theorem fdsacCommHighSNRSlope_def (K : ℕ) (bw : ℝ) :
    fdsacCommHighSNRSlope K bw = bw * K := (rfl)

/-- High-SNR communication power offset $\mathcal{L}_{\mathrm{c}}^{\mathrm{c}} + \log_2 \alpha$
of FDSAC for `bw = α > 0`. -/
def fdsacCommPowerOffset (M : ℕ) {K : ℕ} (pathLoss : Fin K → ℝ) (bw : ℝ) : ℝ :=
  commPowerOffsetCSIC M pathLoss + Real.logb 2 bw

/-- Definitional unfolding of `fdsacCommPowerOffset`. -/
theorem fdsacCommPowerOffset_def (M : ℕ) {K : ℕ} (pathLoss : Fin K → ℝ) (bw : ℝ) :
    fdsacCommPowerOffset M pathLoss bw =
      commPowerOffsetCSIC M pathLoss + Real.logb 2 bw := (rfl)

/-- High-SNR sensing slope `(1 - bw) * (N * M / L)` of FDSAC (Table I). -/
def fdsacSensingHighSNRSlope (N M L : ℕ) (bw : ℝ) : ℝ :=
  (1 - bw) * ((N * M : ℝ) / L)

/-- Definitional unfolding of `fdsacSensingHighSNRSlope`. -/
theorem fdsacSensingHighSNRSlope_def (N M L : ℕ) (bw : ℝ) :
    fdsacSensingHighSNRSlope N M L bw = (1 - bw) * ((N * M : ℝ) / L) := (rfl)

/-- High-SNR sensing power offset $\mathcal{L}_{\mathrm{s}}^{\mathrm{s}} + \log_2(1 - \alpha)$
of FDSAC for `bw = α < 1`. -/
def fdsacSensingPowerOffset (N L : ℕ) (lam : Fin N → ℝ) (bw : ℝ) : ℝ :=
  sensingPowerOffsetSSIC N L lam + Real.logb 2 (1 - bw)

/-- Definitional unfolding of `fdsacSensingPowerOffset`. -/
theorem fdsacSensingPowerOffset_def (N L : ℕ) (lam : Fin N → ℝ) (bw : ℝ) :
    fdsacSensingPowerOffset N L lam bw =
      sensingPowerOffsetSSIC N L lam + Real.logb 2 (1 - bw) := (rfl)

/-- **Corollary 7 (`FDSAC_HSPO`, communication)**: for `0 < bw`, FDSAC achieves high-SNR
communication slope `bw * K` and power offset `commPowerOffsetCSIC M pathLoss + log₂ bw`. -/
theorem tendsto_fdsacErgodicCommRate_sub_asymptotic {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {pathLoss : Fin K → ℝ} (hα : ∀ k, 0 < pathLoss k) {bw : ℝ} (hbw : 0 < bw) :
    Tendsto
      (fun p_c : ℝ ↦
        fdsacErgodicCommRate M pathLoss bw p_c -
          fdsacCommHighSNRSlope K bw * (Real.logb 2 p_c - fdsacCommPowerOffset M pathLoss bw))
      atTop (𝓝 0) := by
  have h1 := ((tendsto_ergodicCommRateCSIC_sub_asymptotic hK hKM hα).comp
    (Filter.tendsto_id.atTop_div_const hbw)).const_mul bw
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p_c hp0
  dsimp [Function.comp]
  rw [fdsacErgodicCommRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hbw.ne',
    fdsacCommHighSNRSlope_def, fdsacCommPowerOffset_def, commHighSNRSlope_def,
    Real.logb_div hp0.ne' hbw.ne']
  ring

/-- **Corollary 7 (`FDSAC_HSPO`, sensing)**: for `bw < 1`, FDSAC achieves high-SNR sensing slope
`(1 - bw) * (N * M / L)` and power offset `sensingPowerOffsetSSIC N L lam + log₂(1 - bw)`. -/
theorem tendsto_fdsacMaxSensingRate_sub_asymptotic {N M L : ℕ} (hN : 1 ≤ N) (hNL : N ≤ L)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U)
    {bw : ℝ} (hbw : bw < 1) :
    Tendsto
      (fun p_s : ℝ ↦
        fdsacMaxSensingRate N M L bw p_s R -
          fdsacSensingHighSNRSlope N M L bw *
            (Real.logb 2 p_s - fdsacSensingPowerOffset N L lam bw))
      atTop (𝓝 0) := by
  have h1m : 0 < 1 - bw := sub_pos.mpr hbw
  have h1 := ((tendsto_maxSensingRateSSIC_sub_asymptotic (M := M) hN hNL hR hU hR_ed).comp
    (Filter.tendsto_id.atTop_div_const h1m)).const_mul (1 - bw)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p_s hp0
  have hne1 : bw ≠ 1 := ne_of_lt hbw
  dsimp [Function.comp]
  rw [fdsacMaxSensingRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
    maxSensingRateOfNoiseVar_eq_maxSensingRateSSIC_div N M L h1m, fdsacSensingHighSNRSlope_def,
    fdsacSensingPowerOffset_def, sensingHighSNRSlopeSSIC_def, Real.logb_div hp0.ne' h1m.ne']
  ring

/-- Table I & Remark 12 (`High_SNR_Slope_Compare`): for every `bw ∈ [0, 1]`, FDSAC's communication
and sensing high-SNR slopes are bounded above by ISAC's slopes `K` and `N * M / L`, and their
normalized sum equals `1` (versus `2` for ISAC). -/
theorem fdsac_slopes_le_isac_slopes {N M L K : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hK : 1 ≤ K) {bw : ℝ} (hbw : bw ∈ Set.Icc (0 : ℝ) 1) :
    fdsacCommHighSNRSlope K bw ≤ commHighSNRSlope K ∧
    fdsacSensingHighSNRSlope N M L bw ≤ sensingHighSNRSlopeSSIC N M L ∧
    fdsacCommHighSNRSlope K bw / commHighSNRSlope K +
      fdsacSensingHighSNRSlope N M L bw / sensingHighSNRSlopeSSIC N M L = 1 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hS_pos : (0 : ℝ) < (N * M : ℝ) / L := div_pos (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · simp only [fdsacCommHighSNRSlope_def, commHighSNRSlope_def]; nlinarith [hbw.2]
  · simp only [fdsacSensingHighSNRSlope_def, sensingHighSNRSlopeSSIC_def]; nlinarith [hbw.1]
  · simp only [fdsacCommHighSNRSlope_def, commHighSNRSlope_def, fdsacSensingHighSNRSlope_def,
      sensingHighSNRSlopeSSIC_def]
    field_simp [hK_pos.ne', hS_pos.ne']
    ring

/-- The FDSAC boundary points at `bw = 0` (pure sensing) and `bw = 1` (pure communication) always
belong to the NOMA-ISAC rate region $\mathcal{C}_{\mathrm{i}}$ (corresponding to time-sharing
parameters $p = 1$ and $p = 0$). -/
theorem fdsacRateRegion_endpoints_mem_isacRateRegion (N M L K : ℕ) (p_s p_c : ℝ)
    (α : Fin K → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ)
    (hSR_ssic : 0 ≤ maxSensingRateSSIC N M L p_s R)
    (hSR_csic : 0 ≤ maxSensingRateCSIC N M L K p_s p_c α R)
    (hCR_ssic : 0 ≤ ergodicCommRateSSIC M α (fun l ↦ ssicSlotNoiseVar R (fun n ↦ S n l)) p_c)
    (hCR_csic : 0 ≤ ergodicCommRateCSIC M α p_c) :
    (fdsacMaxSensingRate N M L 0 p_s R, fdsacErgodicCommRate M α 0 p_c) ∈
      isacRateRegion N M L K p_s p_c α R S ∧
    (fdsacMaxSensingRate N M L 1 p_s R, fdsacErgodicCommRate M α 1 p_c) ∈
      isacRateRegion N M L K p_s p_c α R S := by
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩⟩
  · simp only [fdsacMaxSensingRate_def, zero_ne_one, ↓reduceIte, sub_zero, one_mul,
      ← maxSensingRateSSIC_def, timeSharingSensingRate_def, sub_self, zero_mul, add_zero,
      Set.mem_Icc]
    exact ⟨hSR_ssic, le_rfl⟩
  · simp [fdsacErgodicCommRate_def, timeSharingErgodicCommRate_def, hCR_ssic]
  · simp [fdsacMaxSensingRate_def, timeSharingSensingRate_def, hSR_csic]
  · simp [fdsacErgodicCommRate_def, timeSharingErgodicCommRate_def, hCR_csic]

/-- **High-SNR rate-region dominance (`Rate_Regio_FDSAC` vs `Rate_Regio_ISAC`)**: for every interior
bandwidth fraction `bw ∈ (0, 1)`, as `p_s → ∞` and `p_c → ∞`, the FDSAC Pareto boundary pair
`(R_s^f(bw, p_s), R_c^f(bw, p_c))` is eventually strictly dominated in both coordinates by the
NOMA-ISAC time-sharing boundary pair at `p = 1 - bw`, and hence lies in `isacRateRegion`. -/
theorem eventually_fdsacPoint_mem_isacRateRegion {N M L K : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) (hK : 1 ≤ K) (hKM : K ≤ M)
    {p_c_ref : ℝ} (hpc_ref : 0 ≤ p_c_ref)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U)
    (S : Matrix (Fin N) (Fin L) ℂ)
    {bw : ℝ} (hbw0 : 0 < bw) (hbw1 : bw < 1) :
    (∀ᶠ p_s : ℝ in atTop,
      0 ≤ fdsacMaxSensingRate N M L bw p_s R ∧
      fdsacMaxSensingRate N M L bw p_s R <
        timeSharingSensingRate N M L K p_s p_c_ref α R (1 - bw)) ∧
    (∀ᶠ p_c : ℝ in atTop,
      0 ≤ fdsacErgodicCommRate M α bw p_c ∧
      fdsacErgodicCommRate M α bw p_c <
        timeSharingErgodicCommRate M α R S p_c (1 - bw)) := by
  have h1m : 0 < 1 - bw := sub_pos.mpr hbw1
  have hM : 1 ≤ M := le_trans hK hKM
  have hL : 1 ≤ L := le_trans hN hNL
  have hs_slope : 0 < (N * M : ℝ) / L := div_pos (by positivity) (by positivity)
  have hc_slope : 0 < (K : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have h_fd := tendsto_fdsacMaxSensingRate_sub_asymptotic (M := M) hN hNL hR hU hR_ed hbw1
    have h_ts := tendsto_timeSharingSensingRate_sub_asymptotic
      (M := M) hN hNL hpc_ref (fun k ↦ (hα k).le) hR hU hR_ed (1 - bw)
    have h_fd_atTop : Tendsto (fun p_s : ℝ ↦ fdsacMaxSensingRate N M L bw p_s R) atTop atTop := by
      have hlin : Tendsto (fun p_s : ℝ ↦
          fdsacSensingHighSNRSlope N M L bw *
            (Real.logb 2 p_s - fdsacSensingPowerOffset N L lam bw)) atTop atTop := by
        rw [fdsacSensingHighSNRSlope_def]
        exact ((Real.tendsto_logb_atTop one_lt_two).atTop_add tendsto_const_nhds).const_mul_atTop
          (mul_pos h1m hs_slope)
      exact (hlin.atTop_add h_fd).congr fun p_s ↦ by ring
    let C_s : ℝ :=
      (1 - bw) * ((N * M : ℝ) / L) * fdsacSensingPowerOffset N L lam bw -
        ((N * M : ℝ) / L) * timeSharingSensingPowerOffset N L K p_c_ref α lam (1 - bw)
    have h_gap_atTop : Tendsto (fun p_s : ℝ ↦
        timeSharingSensingRate N M L K p_s p_c_ref α R (1 - bw) -
          fdsacMaxSensingRate N M L bw p_s R) atTop atTop := by
      have hlin : Tendsto (fun p_s : ℝ ↦
          bw * ((N * M : ℝ) / L) * Real.logb 2 p_s + C_s) atTop atTop :=
        ((Real.tendsto_logb_atTop one_lt_two).const_mul_atTop
          (mul_pos hbw0 hs_slope)).atTop_add tendsto_const_nhds
      have hdiff0 := h_ts.sub h_fd
      rw [sub_zero] at hdiff0
      refine (hlin.atTop_add hdiff0).congr fun p_s ↦ ?_
      simp only [fdsacSensingHighSNRSlope_def, sensingHighSNRSlopeSSIC_def, C_s]
      ring
    filter_upwards [tendsto_atTop.mp h_fd_atTop 0, tendsto_atTop.mp h_gap_atTop 1] with p_s h0 h1
    exact ⟨h0, by linarith⟩
  · have h_fd := tendsto_fdsacErgodicCommRate_sub_asymptotic hK hKM hα hbw0
    have h_ts := tendsto_timeSharingErgodicCommRate_sub_asymptotic hK hKM hL hα R S (1 - bw)
    have h_fd_atTop : Tendsto (fun p_c : ℝ ↦ fdsacErgodicCommRate M α bw p_c) atTop atTop := by
      have hlin : Tendsto (fun p_c : ℝ ↦
          fdsacCommHighSNRSlope K bw *
            (Real.logb 2 p_c - fdsacCommPowerOffset M α bw)) atTop atTop := by
        rw [fdsacCommHighSNRSlope_def]
        exact ((Real.tendsto_logb_atTop one_lt_two).atTop_add tendsto_const_nhds).const_mul_atTop
          (mul_pos hbw0 hc_slope)
      exact (hlin.atTop_add h_fd).congr fun p_c ↦ by ring
    let C_c : ℝ :=
      (bw * (K : ℝ)) * fdsacCommPowerOffset M α bw -
        (K : ℝ) * timeSharingCommPowerOffset M α R S (1 - bw)
    have h_gap_atTop : Tendsto (fun p_c : ℝ ↦
        timeSharingErgodicCommRate M α R S p_c (1 - bw) -
          fdsacErgodicCommRate M α bw p_c) atTop atTop := by
      have hlin : Tendsto (fun p_c : ℝ ↦
          (1 - bw) * (K : ℝ) * Real.logb 2 p_c + C_c) atTop atTop :=
        ((Real.tendsto_logb_atTop one_lt_two).const_mul_atTop
          (mul_pos h1m hc_slope)).atTop_add tendsto_const_nhds
      have hdiff0 := h_ts.sub h_fd
      rw [sub_zero] at hdiff0
      refine (hlin.atTop_add hdiff0).congr fun p_c ↦ ?_
      simp only [fdsacCommHighSNRSlope_def, commHighSNRSlope_def, C_c]
      ring
    filter_upwards [tendsto_atTop.mp h_fd_atTop 0, tendsto_atTop.mp h_gap_atTop 1] with p_c h0 h1
    exact ⟨h0, by linarith⟩

/-! ### 5. Section V Numerical Benchmark Parameter Witness -/

/-- Intended-domain witness instantiating the Section V simulation parameters of
`arXiv:2302.03656v1`: `M = 3`, `N = 3`, `K = 3`, `L = 4`, path-loss gains `α = (0.1, 0.5, 1)`, and
target covariance `R = diag(1, 0.1, 0.05)` with unitary eigenbasis `U = I_3`. -/
theorem sectionFive_benchmark_witness :
    let M : ℕ := 3
    let N : ℕ := 3
    let K : ℕ := 3
    let L : ℕ := 4
    let α : Fin 3 → ℝ := ![0.1, 0.5, 1]
    let lam : Fin 3 → ℝ := ![1, 0.1, 0.05]
    let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (Complex.ofReal ∘ lam)
    let U : Matrix (Fin 3) (Fin 3) ℂ := 1
    1 ≤ N ∧ N ≤ L ∧ K ≤ M ∧
    (∀ k, 0 < α k) ∧
    R.PosDef ∧
    U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U ∧
    sensingHighSNRSlopeCSIC N M L = 9 / 4 ∧
    commHighSNRSlope K = 3 ∧
    0 < sensingPowerOffsetGap N M L K 1 α := by
  intro M N K L α lam R U
  have hα : ∀ k : Fin 3, 0 < α k := by
    intro k; fin_cases k <;> simp [α] <;> norm_num
  have hlam : ∀ n : Fin 3, 0 < lam n := by
    intro n; fin_cases n <;> simp [lam] <;> norm_num
  have hR : R.PosDef := Matrix.PosDef.diagonal fun n ↦ Complex.zero_lt_real.mpr (hlam n)
  refine ⟨by norm_num, by norm_num, by norm_num, hα, hR, Submonoid.one_mem _,
    by simp [R, U], ?_, ?_, ?_⟩
  · simp [sensingHighSNRSlopeCSIC_def, N, M, L]; norm_num
  · simp [commHighSNRSlope_def, K]
  · exact sensingPowerOffsetGap_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hα

end Papers.arxiv_2302_03656
