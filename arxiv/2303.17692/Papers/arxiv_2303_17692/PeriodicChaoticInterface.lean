module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.MonotonicInterface
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Periodic Interface, DFT Power Spectrum, and Chaotic Interface (Sections 8–9)

Formalization of Sections 8–9 (`arXiv:2303.17692`, , ):
normalized discrete Fourier transform `\eqref{dft}`, bridge to `ZMod.dft` (`CyclicPlancherel`),
Parseval identity and average power spectrum `\eqref{eq:power_spectrum}`, Periodic Interface (PI),
chaos divergence measure `\eqref{eq:chaos}`, exponential/constant witnesses, and Chaotic Interface
(CI).

## Main declarations

- Section 8: `piWaveSpeeds`, `piMeanConc`, `piTimeHorizon`, `piOutflowRate`,
  `piParameters_pos`, `rawDFT`, `maxRawDFTNorm`, `normalizedDFT`, `averagePowerSpectrum`,
  `rawDFT_stdGrid_eq_zmodDft`, `sum_norm_rawDFT_stdGrid_sq`, `normalizedDFT_norm_le_one`,
  `averagePowerSpectrum_nonneg`, `averagePowerSpectrum_le_hundred`,
  `averagePowerSpectrum_const_zero`, `averagePowerSpectrum_impulse_eq_hundred`,
  `averagePowerSpectrum_nyquist_eq`, `periodicThreshold`, `PeriodicInterface`,
  `PeriodicResponseRegion`, `line632_dft_missing_dt_counterexample`,
  `line647_fig5_outflow_missing_area`.
- Section 9: `ciTimeHorizon`, `ciSamples`, `ciInitialWindow`,
  `ciFinalWindow`, `ciParameters_valid`, `logDiffSeries`, `chaosMeasure`,
  `chaosMeasure_eq_mean_log_diff`, `chaosMeasure_exp_growth`, `chaosMeasure_const_sep_zero`,
  `chaoticThreshold`, `ChaoticInterface`, `ChaoticResponseRegion`.

## Source correspondence

- `main.tex`: , ,
  , , .

## Formalization Notes

- Lines 632–634 (`\eqref{dft}`): sampling frequencies use $\omega_n = n / (0.4 T)$ (cyc/hr)
  while $e^{-j 2\pi \omega_n k}$ omits $\Delta t = T / N$; `rawDFT_stdGrid_eq_zmodDft` bridges
  $\omega_n = n / M$ to `ZMod.dft`, and `line632_dft_missing_dt_counterexample` verifies that
  evaluating $\omega_n = n / (0.4 T)$ at $T = 10$, $M = 10$ without $\Delta t$ aliases
  integers and exceeds the Parseval bound.
- Line 647 (Fig. 5 caption): writes $\bm{w}_2(t) = 75$ omitting the cross-sectional factor
  $\pi (D / 2)^2$ present in Figs. 2–4 and line 711 (`line647_fig5_outflow_missing_area`).
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators ZMod

namespace Papers.arxiv_2303_17692


private lemma csInf_insert_one_Icc_mem' {S : Set ℝ} (hS : ∀ k ∈ S, k ∈ Icc (0 : ℝ) 1) :
    sInf (insert 1 S) ∈ Icc 0 1 := by
  refine ⟨le_csInf ⟨1, Set.mem_insert 1 _⟩ fun k hk ↦ ?_,
    csInf_le ⟨0, fun k hk ↦ ?_⟩ (Set.mem_insert 1 _)⟩
  · rcases hk with rfl | hkS; exacts [zero_le_one, (hS k hkS).1]
  · rcases hk with rfl | hkS; exacts [zero_le_one, (hS k hkS).1]

private lemma bddBelow_insert_one_Icc' (S : Set ℝ) :
    BddBelow (insert 1 {κ ∈ Icc (0 : ℝ) 1 | κ ∈ S}) :=
  ⟨0, fun k hk ↦ by rcases hk with rfl | ⟨hkIcc, _⟩ <;> [exact zero_le_one; exact hkIcc.1]⟩


/-! ### 3. Periodic Interface and Discrete Fourier Transform (Section 8) -/

section PeriodicInterface

/-- Constituent wave speeds for Section 8 ($\sigma_1 = 338.38\ \mathrm{m/s}$,
$\sigma_2 = 4\sigma_1$). -/
def piWaveSpeeds : GasMixtureWaveSpeeds :=
  { sigma1 := 338.38, sigma2 := 4 * 338.38, sigma1_pos := by norm_num, sigma2_pos := by norm_num }
/-- Mean hydrogen mass fraction $\alpha_1 = 0.2$ in Sections 8–9. -/
def piMeanConc : ℝ := 0.2
/-- Simulation time horizon $T = 400\ \mathrm{hr}$ in Section 8. -/
def piTimeHorizon : ℝ := 400
/-- Constant outlet mass outflow rate $\bm{w}_2 = 75 \pi (D / 2)^2\ (\mathrm{kg/s})$. -/
noncomputable def piOutflowRate : ℝ := 75 * miGasPipe.crossSectionArea

/-- Section 8 baseline parameter positivity check. -/
theorem piParameters_pos :
    0 < piWaveSpeeds.sigma1 ∧ 0 < piWaveSpeeds.sigma2 ∧ piMeanConc ∈ Icc 0 1 ∧
      0 < piTimeHorizon ∧ 0 < piOutflowRate :=
  ⟨piWaveSpeeds.sigma1_pos, piWaveSpeeds.sigma2_pos, by norm_num [piMeanConc],
    by norm_num [piTimeHorizon], mul_pos (by norm_num) miGasPipe.crossSectionArea_pos⟩

/-- Unnormalized DFT $\sum_{k=0}^{M-1} \psi[k] e^{-2\pi i \omega k}$ (`\eqref{dft}`). -/
noncomputable def rawDFT {M : ℕ} (ψ : Fin M → ℂ) (ω : ℝ) : ℂ :=
  ∑ k : Fin M, ψ k * Complex.exp (-2 * Real.pi * Complex.I * ω * (k : ℕ))
/-- Unfolding formula for `rawDFT`. -/
theorem rawDFT_def {M : ℕ} (ψ : Fin M → ℂ) (ω : ℝ) :
    rawDFT ψ ω = ∑ k : Fin M, ψ k * Complex.exp (-2 * Real.pi * Complex.I * ω * (k : ℕ)) := rfl

/-- Peak spectral magnitude $\max_n |\mathrm{rawDFT}(\psi, \omega_n)|$ over a nonempty grid. -/
noncomputable def maxRawDFTNorm {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (ω : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n : Fin M ↦ ‖rawDFT ψ (ω n)‖
/-- Unfolding formula for `maxRawDFTNorm`. -/
theorem maxRawDFTNorm_def {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (ω : Fin M → ℝ) :
    maxRawDFTNorm ψ ω = Finset.univ.sup' Finset.univ_nonempty fun n : Fin M ↦ ‖rawDFT ψ (ω n)‖ :=
  rfl
/-- `maxRawDFTNorm` dominates every frequency component magnitude. -/
theorem norm_rawDFT_le_maxRawDFTNorm {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (ω : Fin M → ℝ)
    (n : Fin M) : ‖rawDFT ψ (ω n)‖ ≤ maxRawDFTNorm ψ ω :=
  Finset.le_sup' (fun m : Fin M ↦ ‖rawDFT ψ (ω m)‖) (Finset.mem_univ n)
/-- Nonnegativity of `maxRawDFTNorm`. -/
theorem maxRawDFTNorm_nonneg {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (ω : Fin M → ℝ) :
    0 ≤ maxRawDFTNorm ψ ω := (norm_nonneg _).trans (norm_rawDFT_le_maxRawDFTNorm ψ ω 0)

/-- Normalized discrete Fourier transform `\eqref{dft}`. -/
noncomputable def normalizedDFT {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (ω : Fin M → ℝ)
    (n : Fin M) : ℂ := rawDFT ψ (ω n) / (maxRawDFTNorm ψ ω : ℂ)
/-- Unfolding formula for `normalizedDFT`. -/
theorem normalizedDFT_def {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (ω : Fin M → ℝ) (n : Fin M) :
    normalizedDFT ψ ω n = rawDFT ψ (ω n) / (maxRawDFTNorm ψ ω : ℂ) := rfl

/-- Normalization bound `‖normalizedDFT ψ ω n‖ ≤ 1`. -/
theorem normalizedDFT_norm_le_one {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (ω : Fin M → ℝ)
    (n : Fin M) : ‖normalizedDFT ψ ω n‖ ≤ 1 := by
  rw [normalizedDFT_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (maxRawDFTNorm_nonneg ψ ω)]
  rcases eq_or_lt_of_le (maxRawDFTNorm_nonneg ψ ω) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (norm_rawDFT_le_maxRawDFTNorm ψ ω n)

/-- Average power spectrum $\mathcal{P} = \frac{1}{M} \sum_n |\{\mathcal{F}(p - p_0)\}[\omega_n]|^2
\times 100$ (`\eqref{eq:power_spectrum}`). -/
noncomputable def averagePowerSpectrum {M : ℕ} [NeZero M] (p : Fin M → ℝ) (p₀ : ℝ)
    (ω : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * (∑ n : Fin M, ‖normalizedDFT (fun k ↦ ((p k - p₀ : ℝ) : ℂ)) ω n‖ ^ 2) * 100
/-- Unfolding formula for `averagePowerSpectrum`. -/
theorem averagePowerSpectrum_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (p₀ : ℝ) (ω : Fin M → ℝ) :
    averagePowerSpectrum p p₀ ω = (1 / (M : ℝ)) *
      (∑ n : Fin M, ‖normalizedDFT (fun k ↦ ((p k - p₀ : ℝ) : ℂ)) ω n‖ ^ 2) * 100 := rfl

/-- Nonnegativity of `averagePowerSpectrum`. -/
theorem averagePowerSpectrum_nonneg {M : ℕ} [NeZero M] (p : Fin M → ℝ) (p₀ : ℝ) (ω : Fin M → ℝ) :
    0 ≤ averagePowerSpectrum p p₀ ω := by
  rw [averagePowerSpectrum_def]
  exact mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by norm_num)

/-- Uniform upper bound `averagePowerSpectrum p p₀ ω ≤ 100`. -/
theorem averagePowerSpectrum_le_hundred {M : ℕ} [NeZero M] (p : Fin M → ℝ) (p₀ : ℝ)
    (ω : Fin M → ℝ) : averagePowerSpectrum p p₀ ω ≤ 100 := by
  rw [averagePowerSpectrum_def]
  have hsum : ∑ n : Fin M, ‖normalizedDFT (fun k ↦ ((p k - p₀ : ℝ) : ℂ)) ω n‖ ^ 2 ≤ M := by
    calc ∑ n : Fin M, ‖normalizedDFT (fun k ↦ ((p k - p₀ : ℝ) : ℂ)) ω n‖ ^ 2
        ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
          have h1 := normalizedDFT_norm_le_one (fun k ↦ ((p k - p₀ : ℝ) : ℂ)) ω n
          nlinarith [norm_nonneg (normalizedDFT (fun k ↦ ((p k - p₀ : ℝ) : ℂ)) ω n)]
      _ = M := by simp
  have hdiv : (1 / (M : ℝ)) *
      (∑ n : Fin M, ‖normalizedDFT (fun k ↦ ((p k - p₀ : ℝ) : ℂ)) ω n‖ ^ 2) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one (Nat.cast_pos.mpr (NeZero.pos M))]; exact hsum
  linarith

/-- Constant signal $p \equiv p_0$ has vanishing `averagePowerSpectrum`. -/
theorem averagePowerSpectrum_const_zero {M : ℕ} [NeZero M] (p₀ : ℝ) (ω : Fin M → ℝ) :
    averagePowerSpectrum (fun _ ↦ p₀) p₀ ω = 0 := by
  rw [averagePowerSpectrum_def]
  have hnorm : ∀ n : Fin M,
      ‖normalizedDFT (fun _ : Fin M ↦ ((p₀ - p₀ : ℝ) : ℂ)) ω n‖ ^ 2 = 0 := fun n ↦ by
    rw [normalizedDFT_def, show rawDFT (fun _ : Fin M ↦ ((p₀ - p₀ : ℝ) : ℂ)) (ω n) = 0 from by
      rw [rawDFT_def]; simp, zero_div, norm_zero, zero_pow two_ne_zero]
  simp_rw [hnorm, Finset.sum_const_zero]; norm_num

/-- **Bridge to Mathlib's `ZMod.dft` (`CyclicPlancherel`)**: on the uniform frequency grid
$\omega_n = n / M$, `rawDFT` equals `ZMod.dft` (`𝓕`) under `ZMod.finEquiv M`. -/
theorem rawDFT_stdGrid_eq_zmodDft {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) (n : Fin M) :
    rawDFT ψ ((n : ℝ) / M) =
      (𝓕 (fun j : ZMod M ↦ ψ ((ZMod.finEquiv M).symm j))) (ZMod.finEquiv M n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rw [rawDFT_def, ZMod.dft_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv (m + 1)).toEquiv _ _ fun k ↦ ?_
  have hcast : ∀ a : Fin (m + 1),
      ZMod.finEquiv (m + 1) a = ((a.val : ℕ) : ZMod (m + 1)) := fun a ↦
    (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) a)).symm
  rw [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, (ZMod.finEquiv (m + 1)).symm_apply_apply,
    smul_eq_mul, hcast k, hcast n]
  have hneg : -(((k.val : ℕ) : ZMod (m + 1)) * ((n.val : ℕ) : ZMod (m + 1))) =
      ((-(k.val * n.val : ℤ) : ℤ) : ZMod (m + 1)) := by push_cast; ring
  rw [hneg, ZMod.stdAddChar_coe, mul_comm]; congr 2; push_cast
  have hM : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp [hM]

/-- Parseval–Plancherel identity for `rawDFT` on the uniform grid via `ZMod.sum_norm_dft_sq_eq`. -/
theorem sum_norm_rawDFT_stdGrid_sq {M : ℕ} [NeZero M] (ψ : Fin M → ℂ) :
    ∑ n : Fin M, ‖rawDFT ψ ((n : ℝ) / M)‖ ^ 2 = (M : ℝ) * ∑ k : Fin M, ‖ψ k‖ ^ 2 := by
  simp_rw [rawDFT_stdGrid_eq_zmodDft]
  have hL := Fintype.sum_equiv (ZMod.finEquiv M).toEquiv
    (fun n ↦ ‖𝓕 (fun j ↦ ψ ((ZMod.finEquiv M).symm j)) (ZMod.finEquiv M n)‖ ^ 2)
    (fun k ↦ ‖𝓕 (fun j ↦ ψ ((ZMod.finEquiv M).symm j)) k‖ ^ 2) (fun _ ↦ rfl)
  have hR := Fintype.sum_equiv (ZMod.finEquiv M).toEquiv
    (fun k ↦ ‖ψ k‖ ^ 2) (fun j ↦ ‖ψ ((ZMod.finEquiv M).symm j)‖ ^ 2)
    (fun k ↦ by change ‖ψ k‖ ^ 2 = ‖ψ ((ZMod.finEquiv M).symm (ZMod.finEquiv M k))‖ ^ 2
                rw [(ZMod.finEquiv M).symm_apply_apply])
  rw [hL, hR, ZMod.sum_norm_dft_sq_eq]

/-- Broadband impulse witness: `![1, 0]` on `Fin 2` attains `averagePowerSpectrum = 100`. -/
theorem averagePowerSpectrum_impulse_eq_hundred :
    averagePowerSpectrum (![1, 0] : Fin 2 → ℝ) 0 (fun n ↦ (n : ℝ) / 2) = 100 := by
  rw [averagePowerSpectrum_def]
  have hraw : ∀ ω : ℝ, rawDFT (fun k : Fin 2 ↦ ((![(1 : ℝ), 0] k - 0 : ℝ) : ℂ)) ω = 1 :=
    fun ω ↦ by rw [rawDFT_def, Fin.sum_univ_two]; simp
  have hmax : maxRawDFTNorm (fun k : Fin 2 ↦ ((![(1 : ℝ), 0] k - 0 : ℝ) : ℂ))
      (fun n ↦ (n : ℝ) / 2) = 1 := by rw [maxRawDFTNorm_def]; simp_rw [hraw]; simp
  have hnorm : ∀ n : Fin 2, ‖normalizedDFT (fun k : Fin 2 ↦ ((![(1 : ℝ), 0] k - 0 : ℝ) : ℂ))
      (fun m ↦ (m : ℝ) / 2) n‖ ^ 2 = 1 := fun n ↦ by rw [normalizedDFT_def, hraw, hmax]; norm_num
  simp_rw [hnorm]; norm_num

/-- Nonzero periodic single-tone witness: `(-1)^k` on `M = 400` samples gives
`averagePowerSpectrum = 1 / 4 = 0.25` (strictly positive and below `0.3`). -/
theorem averagePowerSpectrum_nyquist_eq :
    let p : Fin 400 → ℝ := fun k ↦ (-1 : ℝ) ^ k.val
    let ω : Fin 400 → ℝ := fun n ↦ (n : ℝ) / 400
    averagePowerSpectrum p 0 ω = 1 / 4 ∧ 0 < averagePowerSpectrum p 0 ω ∧
      averagePowerSpectrum p 0 ω < 0.3 := by
  intro p ω; let ψ : Fin 400 → ℂ := fun k ↦ ((p k - 0 : ℝ) : ℂ); let h : ZMod 400 := 200
  have hhalf : ZMod.stdAddChar h = -1 := ZMod.stdAddChar_half_period (h := 200) rfl
  have hψ_eq : ∀ j : ZMod 400,
      ψ ((ZMod.finEquiv 400).symm j) = ZMod.stdAddChar (j * h) := fun j ↦ by
    have hval : ((ZMod.finEquiv 400).symm j).val = j.val := rfl
    dsimp only [ψ, p]; rw [sub_zero, hval]; push_cast
    rw [← hhalf, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val j]
  have hdft_eval : ∀ n : Fin 400,
      rawDFT ψ (ω n) = if n = 200 then (400 : ℂ) else 0 := fun n ↦ by
    have h400 : (400 : ℝ) = ((400 : ℕ) : ℝ) := by norm_num
    dsimp only [ω]; rw [h400, rawDFT_stdGrid_eq_zmodDft]
    have hfun : (fun j : ZMod 400 ↦ ψ ((ZMod.finEquiv 400).symm j)) =
        fun j : ZMod 400 ↦ 𝓕 (Pi.single (-h) (1 : ℂ)) j := by
      ext j; rw [hψ_eq, ZMod.dft_delta, neg_mul, neg_neg, mul_comm]
    rw [hfun, ZMod.dft_dft]; dsimp only
    have hn_eq : -(ZMod.finEquiv 400 n) = -h ↔ n = 200 := by
      rw [neg_inj]; exact (ZMod.finEquiv 400).injective.eq_iff.trans Iff.rfl
    by_cases hn : n = 200
    · rw [hn_eq.mpr hn, Pi.single_eq_same]; simp [hn]
    · rw [Pi.single_eq_of_ne (mt hn_eq.mp hn)]; simp [hn]
  have hmax : maxRawDFTNorm ψ ω = 400 := by
    rw [maxRawDFTNorm_def]; refine le_antisymm (Finset.sup'_le _ _ fun n _ ↦ ?_) ?_
    · rw [hdft_eval n]; split_ifs <;> norm_num
    · have h200 := Finset.le_sup' (fun n : Fin 400 ↦ ‖rawDFT ψ (ω n)‖)
        (Finset.mem_univ (200 : Fin 400))
      rw [hdft_eval 200] at h200; simp only [ite_true] at h200; norm_num at h200; exact h200
  have hterm : ∀ n : Fin 400, ‖normalizedDFT ψ ω n‖ ^ 2 = if n = 200 then 1 else 0 := fun n ↦ by
    rw [normalizedDFT_def, hdft_eval n, hmax]; split_ifs <;> norm_num
  have hval : averagePowerSpectrum p 0 ω = 1 / 4 := by
    rw [averagePowerSpectrum_def]
    change (1 / (400 : ℝ)) * (∑ n : Fin 400, ‖normalizedDFT ψ ω n‖ ^ 2) * 100 = 1 / 4
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
  exact ⟨hval, by linarith, by linarith⟩

/-- Threshold $\kappa^*(\omega_*)$ below which $\mathcal{P}(\omega_*, \kappa) < 0.3$ (`1` if
$\mathcal{P} < 0.3$ on `[0, 1]`). -/
noncomputable def periodicThreshold {M : ℕ} [NeZero M]
    (p : ℝ → ℝ → Fin M → ℝ) (p₀ : ℝ → ℝ → ℝ) (ωGrid : Fin M → ℝ) (ω : ℝ) : ℝ :=
  sInf (insert 1 {κ ∈ Icc (0 : ℝ) 1 | ¬ averagePowerSpectrum (p ω κ) (p₀ ω κ) ωGrid < 0.3})
/-- Unfolding formula for `periodicThreshold`. -/
theorem periodicThreshold_def {M : ℕ} [NeZero M] (p : ℝ → ℝ → Fin M → ℝ)
    (p₀ : ℝ → ℝ → ℝ) (ωGrid : Fin M → ℝ) (ω : ℝ) :
    periodicThreshold p p₀ ωGrid ω =
      sInf (insert 1 {κ ∈ Icc (0 : ℝ) 1 | ¬ averagePowerSpectrum (p ω κ) (p₀ ω κ) ωGrid < 0.3}) :=
  rfl
/-- The **Periodic Interface (PI)** $\{(\omega_*, \kappa^*(\omega_*)) \mid \omega_* \in [0, 2]\}$.
-/
def PeriodicInterface {M : ℕ} [NeZero M] (p : ℝ → ℝ → Fin M → ℝ) (p₀ : ℝ → ℝ → ℝ)
    (ωGrid : Fin M → ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Icc 0 2 ∧ q.2 = periodicThreshold p p₀ ωGrid q.1}
/-- The **Periodic Response Region (PRR)** $\{(\omega_*, \kappa) \mid \omega_* \in [0, 2],\,
0 \le \kappa < \kappa^*(\omega_*)\}$. -/
def PeriodicResponseRegion {M : ℕ} [NeZero M] (p : ℝ → ℝ → Fin M → ℝ) (p₀ : ℝ → ℝ → ℝ)
    (ωGrid : Fin M → ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Icc 0 2 ∧ 0 ≤ q.2 ∧ q.2 < periodicThreshold p p₀ ωGrid q.1}
/-- Membership characterization of `PeriodicInterface`. -/
@[simp, grind =] theorem mem_periodicInterface_iff {M : ℕ} [NeZero M] (p : ℝ → ℝ → Fin M → ℝ)
    (p₀ : ℝ → ℝ → ℝ) (ωGrid : Fin M → ℝ) (q : ℝ × ℝ) : q ∈ PeriodicInterface p p₀ ωGrid ↔
      q.1 ∈ Icc 0 2 ∧ q.2 = periodicThreshold p p₀ ωGrid q.1 := Iff.rfl
/-- Membership characterization of `PeriodicResponseRegion`. -/
@[simp, grind =] theorem mem_periodicResponseRegion_iff {M : ℕ} [NeZero M] (p : ℝ → ℝ → Fin M → ℝ)
    (p₀ : ℝ → ℝ → ℝ) (ωGrid : Fin M → ℝ) (q : ℝ × ℝ) : q ∈ PeriodicResponseRegion p p₀ ωGrid ↔
      q.1 ∈ Icc 0 2 ∧ 0 ≤ q.2 ∧ q.2 < periodicThreshold p p₀ ωGrid q.1 := Iff.rfl

/-- `periodicThreshold` always lies in `[0, 1]`. -/
theorem periodicThreshold_mem_Icc {M : ℕ} [NeZero M] (p : ℝ → ℝ → Fin M → ℝ)
    (p₀ : ℝ → ℝ → ℝ) (ωGrid : Fin M → ℝ) (ω : ℝ) :
    periodicThreshold p p₀ ωGrid ω ∈ Icc 0 1 := csInf_insert_one_Icc_mem' fun _ hk ↦ hk.1

/-- Every `(ω, κ)` in `PeriodicResponseRegion` satisfies `averagePowerSpectrum < 0.3`. -/
theorem averagePowerSpectrum_lt_of_mem_periodicResponseRegion {M : ℕ} [NeZero M]
    {p : ℝ → ℝ → Fin M → ℝ} {p₀ : ℝ → ℝ → ℝ} {ωGrid : Fin M → ℝ} {ω κ : ℝ}
    (hmem : (ω, κ) ∈ PeriodicResponseRegion p p₀ ωGrid) :
    averagePowerSpectrum (p ω κ) (p₀ ω κ) ωGrid < 0.3 := by
  rw [mem_periodicResponseRegion_iff] at hmem
  have hκ_le : κ ≤ 1 := hmem.2.2.le.trans (periodicThreshold_mem_Icc p p₀ ωGrid ω).2
  by_contra hnot
  exact not_le.mpr hmem.2.2 (csInf_le (bddBelow_insert_one_Icc'
    {κ' | ¬ averagePowerSpectrum (p ω κ') (p₀ ω κ') ωGrid < 0.3})
    (Set.mem_insert_of_mem 1 ⟨⟨hmem.2.1, hκ_le⟩, hnot⟩))

end PeriodicInterface


/-- Erratum witness for `main.tex` line 632 (`\eqref{dft}`): using the sampling frequency grid
$\omega_n = n / (0.4 T)$ ($T = 10$) directly in $e^{-j 2\pi \omega_n k}$ without $\Delta t = T / N$
aliases $n = 4$ and $n = 8$ to integer frequencies for the $M = 10$ constant signal, inflating
$\sum_n \lVert \mathrm{rawDFT}\, \psi(\omega_n) \rVert^2$ above the Parseval value
$M \sum_k \lVert \psi_k \rVert^2$ of `sum_norm_rawDFT_stdGrid_sq`. -/
theorem line632_dft_missing_dt_counterexample :
    let ψ : Fin 10 → ℂ := fun _ ↦ 1
    let ωNoDt : Fin 10 → ℝ := fun n ↦ (n : ℝ) / (0.4 * 10)
    (10 : ℝ) * (∑ k : Fin 10, ‖ψ k‖ ^ 2) <
      ∑ n : Fin 10, ‖rawDFT ψ (ωNoDt n)‖ ^ 2 := by
  intro ψ ωNoDt
  have hsumψ : (10 : ℝ) * (∑ k : Fin 10, ‖ψ k‖ ^ 2) = 10 * 10 := by simp [ψ]
  have heval_zero : ∀ n : Fin 10, n.val = 0 ∨ n.val = 4 ∨ n.val = 8 →
      ‖rawDFT ψ (ωNoDt n)‖ ^ 2 = 10 ^ 2 := by
    intro n hn
    have hω_int : ∀ k : Fin 10,
        Complex.exp (-2 * Real.pi * Complex.I * ωNoDt n * (k : ℕ)) = 1 := fun k ↦ by
      rcases hn with h | h | h
      · simp [ωNoDt, h]
      · have h4 : ωNoDt n = 1 := by dsimp only [ωNoDt]; rw [h]; norm_num
        rw [h4]; convert Complex.exp_int_mul_two_pi_mul_I (-k) using 2
        push_cast; ring
      · have h8 : ωNoDt n = 2 := by dsimp only [ωNoDt]; rw [h]; norm_num
        rw [h8]; convert Complex.exp_int_mul_two_pi_mul_I (-(2 * k)) using 2
        push_cast; ring
    rw [rawDFT_def]
    simp_rw [ψ, one_mul, hω_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hsum_ge :
      ‖rawDFT ψ (ωNoDt ⟨0, by decide⟩)‖ ^ 2 + ‖rawDFT ψ (ωNoDt ⟨4, by decide⟩)‖ ^ 2 +
        ‖rawDFT ψ (ωNoDt ⟨8, by decide⟩)‖ ^ 2 ≤
        ∑ n : Fin 10, ‖rawDFT ψ (ωNoDt n)‖ ^ 2 := by
    have hsub : ({⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩} : Finset (Fin 10)) ⊆
        Finset.univ := Finset.subset_univ _
    have hle :
        (∑ n ∈ ({⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩} : Finset (Fin 10)),
          ‖rawDFT ψ (ωNoDt n)‖ ^ 2) ≤ ∑ n : Fin 10, ‖rawDFT ψ (ωNoDt n)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
    linarith
  rw [heval_zero _ (Or.inl rfl), heval_zero _ (Or.inr (Or.inl rfl)),
    heval_zero _ (Or.inr (Or.inr rfl))] at hsum_ge
  linarith

/-- Erratum witness for `main.tex` line 647 (Fig. 5 caption): `piOutflowRate = 75 π (D / 2)^2`
strictly differs from the bare caption figure `75` since `miGasPipe.crossSectionArea < 1`. -/
theorem line647_fig5_outflow_missing_area :
    0 < piOutflowRate ∧ piOutflowRate < 75 ∧ piOutflowRate ≠ 75 := by
  have hχ_pos := miGasPipe.crossSectionArea_pos
  have hχ_lt : miGasPipe.crossSectionArea < 1 := by
    rw [GasPipe.crossSectionArea_def, PipeFlow.crossSectionArea_def, miGasPipe_diameter]
    nlinarith only [Real.pi_lt_four]
  have hpos : 0 < piOutflowRate := mul_pos (by norm_num) hχ_pos
  have hlt : piOutflowRate < 75 := by dsimp only [piOutflowRate]; nlinarith only [hχ_lt]
  exact ⟨hpos, hlt, hlt.ne⟩


/-! ### 4. Chaotic Interface and Divergence Measure (Section 9) -/

section ChaoticInterface

/-- Simulation time horizon $T = 100\ \mathrm{hr}$ in Section 9. -/
def ciTimeHorizon : ℝ := 100
/-- Number of time steps $N = 10{,}000$ in Section 9. -/
def ciSamples : ℕ := 10000
/-- Initial comparison window $I_0 = [800, 1500]$ in Section 9. -/
def ciInitialWindow : Finset ℕ := Finset.Icc 800 1500
/-- Final comparison window $I_T = [5000, 8000]$ in Section 9. -/
def ciFinalWindow : Finset ℕ := Finset.Icc 5000 8000

/-- Validation of Section 9 simulation parameters and comparison windows. -/
theorem ciParameters_valid :
    0 < ciTimeHorizon ∧ 0 < ciSamples ∧ ciInitialWindow.Nonempty ∧ ciFinalWindow.Nonempty :=
  ⟨by norm_num [ciTimeHorizon], by norm_num [ciSamples],
    ⟨800, Finset.mem_Icc.mpr (by norm_num)⟩, ⟨5000, Finset.mem_Icc.mpr (by norm_num)⟩⟩

/-- Discrete logarithmic difference $\Psi[n] = \log |(\psi_2[n] - \psi_1[n]) /
(\psi_2[0] - \psi_1[0])|$. -/
noncomputable def logDiffSeries (ψ₁ ψ₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (|(ψ₂ n - ψ₁ n) / (ψ₂ 0 - ψ₁ 0)|)
/-- Unfolding formula for `logDiffSeries`. -/
theorem logDiffSeries_def (ψ₁ ψ₂ : ℕ → ℝ) (n : ℕ) :
    logDiffSeries ψ₁ ψ₂ n = Real.log (|(ψ₂ n - ψ₁ n) / (ψ₂ 0 - ψ₁ 0)|) := rfl

/-- Chaos measure $\mathcal{C}$ (`\eqref{eq:chaos}`), comparing the mean of $\Psi$ over
$I_T = [n_2, n_3]$ and $I_0 = [n_0, n_1]$. -/
noncomputable def chaosMeasure (n₀ n₁ n₂ n₃ : ℕ) (ψ₁ ψ₂ : ℕ → ℝ) : ℝ :=
  (1 / ((n₂ : ℝ) - n₁)) *
    ((1 / ((Finset.Icc n₂ n₃).card : ℝ)) * (∑ n ∈ Finset.Icc n₂ n₃, logDiffSeries ψ₁ ψ₂ n) -
     (1 / ((Finset.Icc n₀ n₁).card : ℝ)) * (∑ n ∈ Finset.Icc n₀ n₁, logDiffSeries ψ₁ ψ₂ n))
/-- Unfolding formula for `chaosMeasure`. -/
theorem chaosMeasure_def (n₀ n₁ n₂ n₃ : ℕ) (ψ₁ ψ₂ : ℕ → ℝ) :
    chaosMeasure n₀ n₁ n₂ n₃ ψ₁ ψ₂ = (1 / ((n₂ : ℝ) - n₁)) *
      ((1 / ((Finset.Icc n₂ n₃).card : ℝ)) * (∑ n ∈ Finset.Icc n₂ n₃, logDiffSeries ψ₁ ψ₂ n) -
       (1 / ((Finset.Icc n₀ n₁).card : ℝ)) * (∑ n ∈ Finset.Icc n₀ n₁, logDiffSeries ψ₁ ψ₂ n)) :=
  rfl

/-- **Exact cancellation identity (`\eqref{eq:chaos}`)**: when `ψ₂ 0 - ψ₁ 0 ≠ 0` and
`ψ₂ n - ψ₁ n ≠ 0` on $I_0 \cup I_T$, the $\log |\psi_2[0] - \psi_1[0]|$ normalization cancels. -/
theorem chaosMeasure_eq_mean_log_diff {n₀ n₁ n₂ n₃ : ℕ} {ψ₁ ψ₂ : ℕ → ℝ}
    (hn01 : n₀ ≤ n₁) (hn12 : n₁ < n₂) (hn23 : n₂ ≤ n₃) (h0 : ψ₂ 0 - ψ₁ 0 ≠ 0)
    (hpos : ∀ n ∈ Finset.Icc n₀ n₁ ∪ Finset.Icc n₂ n₃, ψ₂ n - ψ₁ n ≠ 0) :
    chaosMeasure n₀ n₁ n₂ n₃ ψ₁ ψ₂ =
      (1 / (((n₂ : ℝ) - n₁) * ((Finset.Icc n₂ n₃).card : ℝ))) *
          (∑ n ∈ Finset.Icc n₂ n₃, Real.log |ψ₂ n - ψ₁ n|) -
        (1 / (((n₂ : ℝ) - n₁) * ((Finset.Icc n₀ n₁).card : ℝ))) *
          (∑ n ∈ Finset.Icc n₀ n₁, Real.log |ψ₂ n - ψ₁ n|) := by
  rw [chaosMeasure_def]
  have hlog : ∀ n ∈ Finset.Icc n₀ n₁ ∪ Finset.Icc n₂ n₃,
      logDiffSeries ψ₁ ψ₂ n = Real.log |ψ₂ n - ψ₁ n| - Real.log |ψ₂ 0 - ψ₁ 0| := fun n hn ↦ by
    rw [logDiffSeries_def, abs_div,
      Real.log_div (abs_ne_zero.mpr (hpos n hn)) (abs_ne_zero.mpr h0)]
  have hsum_0 : ∑ n ∈ Finset.Icc n₀ n₁, logDiffSeries ψ₁ ψ₂ n =
      (∑ n ∈ Finset.Icc n₀ n₁, Real.log |ψ₂ n - ψ₁ n|) -
        ((Finset.Icc n₀ n₁).card : ℝ) * Real.log |ψ₂ 0 - ψ₁ 0| := by
    rw [Finset.sum_congr rfl fun n hn ↦ hlog n (Finset.mem_union_left _ hn),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum_T : ∑ n ∈ Finset.Icc n₂ n₃, logDiffSeries ψ₁ ψ₂ n =
      (∑ n ∈ Finset.Icc n₂ n₃, Real.log |ψ₂ n - ψ₁ n|) -
        ((Finset.Icc n₂ n₃).card : ℝ) * Real.log |ψ₂ 0 - ψ₁ 0| := by
    rw [Finset.sum_congr rfl fun n hn ↦ hlog n (Finset.mem_union_right _ hn),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc0 : ((Finset.Icc n₀ n₁).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨n₀, Finset.mem_Icc.mpr ⟨le_rfl, hn01⟩⟩).ne'
  have hcT : ((Finset.Icc n₂ n₃).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨n₂, Finset.mem_Icc.mpr ⟨le_rfl, hn23⟩⟩).ne'
  have hdiff : (n₂ : ℝ) - n₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn12.ne')
  rw [hsum_0, hsum_T]; field_simp [hc0, hcT, hdiff]; ring

private lemma mean_Icc_bounds {a b : ℕ} {lam : ℝ} (hab : a ≤ b) (hlam : 0 ≤ lam) :
    lam * (a : ℝ) ≤ (1 / ((Finset.Icc a b).card : ℝ)) *
        (∑ n ∈ Finset.Icc a b, lam * (n : ℝ)) ∧
      (1 / ((Finset.Icc a b).card : ℝ)) *
        (∑ n ∈ Finset.Icc a b, lam * (n : ℝ)) ≤ lam * (b : ℝ) := by
  have hc : (0 : ℝ) < (Finset.Icc a b).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  rw [one_div_mul_eq_div, le_div_iff₀ hc, div_le_iff₀ hc]
  refine ⟨?_, ?_⟩
  · calc lam * (a : ℝ) * ((Finset.Icc a b).card : ℝ) = ∑ _ ∈ Finset.Icc a b, lam * (a : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ Finset.Icc a b, lam * (n : ℝ) := Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hn).1) hlam
  · calc ∑ n ∈ Finset.Icc a b, lam * (n : ℝ) ≤ ∑ _ ∈ Finset.Icc a b, lam * (b : ℝ) :=
          Finset.sum_le_sum fun n hn ↦
            mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hlam
      _ = lam * (b : ℝ) * ((Finset.Icc a b).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exponential-growth trajectories $|\psi_2[n] - \psi_1[n]| = \delta e^{\lambda n}$ with
$\delta > 0, \lambda > 0$ yield `lam ≤ chaosMeasure` and `0 < chaosMeasure`. -/
theorem chaosMeasure_exp_growth {n₀ n₁ n₂ n₃ : ℕ} {δ lam : ℝ} {ψ₁ ψ₂ : ℕ → ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hn01 : n₀ ≤ n₁) (hn12 : n₁ < n₂) (hn23 : n₂ ≤ n₃)
    (hexp : ∀ n : ℕ, |ψ₂ n - ψ₁ n| = δ * Real.exp (lam * n)) :
    lam ≤ chaosMeasure n₀ n₁ n₂ n₃ ψ₁ ψ₂ ∧ 0 < chaosMeasure n₀ n₁ n₂ n₃ ψ₁ ψ₂ := by
  have hlog : ∀ n : ℕ, logDiffSeries ψ₁ ψ₂ n = lam * n := fun n ↦ by
    rw [logDiffSeries_def, abs_div, hexp n, hexp 0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    rw [mul_div_cancel_left₀ _ hδ.ne', Real.log_exp]
  rw [chaosMeasure_def]; simp_rw [hlog]
  have hmean0 := (mean_Icc_bounds hn01 hlam.le).2
  have hmeanT := (mean_Icc_bounds hn23 hlam.le).1
  have hbound : lam ≤ (1 / ((n₂ : ℝ) - n₁)) *
      ((1 / ((Finset.Icc n₂ n₃).card : ℝ)) * (∑ n ∈ Finset.Icc n₂ n₃, lam * (n : ℝ)) -
       (1 / ((Finset.Icc n₀ n₁).card : ℝ)) * (∑ n ∈ Finset.Icc n₀ n₁, lam * (n : ℝ))) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hn12))]; linarith
  exact ⟨hbound, hlam.trans_le hbound⟩

/-- Constant-separation trajectories $|\psi_2[n] - \psi_1[n]| = \delta > 0$ yield
`chaosMeasure = 0`. -/
theorem chaosMeasure_const_sep_zero {n₀ n₁ n₂ n₃ : ℕ} {δ : ℝ} {ψ₁ ψ₂ : ℕ → ℝ}
    (hδ : 0 < δ) (hconst : ∀ n : ℕ, |ψ₂ n - ψ₁ n| = δ) :
    chaosMeasure n₀ n₁ n₂ n₃ ψ₁ ψ₂ = 0 := by
  rw [chaosMeasure_def]
  have hlog : ∀ n : ℕ, logDiffSeries ψ₁ ψ₂ n = 0 := fun n ↦ by
    rw [logDiffSeries_def, abs_div, hconst n, hconst 0, div_self hδ.ne', Real.log_one]
  simp [hlog]

/-- Chaotic threshold $\kappa^*(\omega_*)$: lower bound on
$\kappa \in [0, 1]$ above which $\mathcal{C}(\omega_*, \kappa') > 0$ for $\kappa' \in (\kappa, 1]$
(`1` if none exists). -/
noncomputable def chaoticThreshold (n₀ n₁ n₂ n₃ : ℕ) (ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ) (ω : ℝ) : ℝ :=
  sInf (insert 1 {κ ∈ Icc (0 : ℝ) 1 |
    ∀ κ' ∈ Ioc κ 1, 0 < chaosMeasure n₀ n₁ n₂ n₃ (ψ₁ ω κ') (ψ₂ ω κ')})
/-- Unfolding formula for `chaoticThreshold`. -/
theorem chaoticThreshold_def (n₀ n₁ n₂ n₃ : ℕ) (ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ) (ω : ℝ) :
    chaoticThreshold n₀ n₁ n₂ n₃ ψ₁ ψ₂ ω =
      sInf (insert 1 {κ ∈ Icc (0 : ℝ) 1 |
        ∀ κ' ∈ Ioc κ 1, 0 < chaosMeasure n₀ n₁ n₂ n₃ (ψ₁ ω κ') (ψ₂ ω κ')}) := rfl
/-- The **Chaotic Interface (CI)** $\{(\omega_*, \kappa^*(\omega_*)) \mid \omega_* \in [0, 2]\}$. -/
def ChaoticInterface (n₀ n₁ n₂ n₃ : ℕ) (ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 2 ∧ p.2 = chaoticThreshold n₀ n₁ n₂ n₃ ψ₁ ψ₂ p.1}
/-- The **Chaotic Response Region** $\{(\omega_*, \kappa) \mid \omega_* \in [0, 2],\,
\kappa^*(\omega_*) < \kappa \le 1\}$. -/
def ChaoticResponseRegion (n₀ n₁ n₂ n₃ : ℕ) (ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 2 ∧ chaoticThreshold n₀ n₁ n₂ n₃ ψ₁ ψ₂ p.1 < p.2 ∧ p.2 ≤ 1}
/-- Membership characterization of `ChaoticInterface`. -/
@[simp, grind =] theorem mem_chaoticInterface_iff (n₀ n₁ n₂ n₃ : ℕ)
    (ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ) (p : ℝ × ℝ) : p ∈ ChaoticInterface n₀ n₁ n₂ n₃ ψ₁ ψ₂ ↔
      p.1 ∈ Icc 0 2 ∧ p.2 = chaoticThreshold n₀ n₁ n₂ n₃ ψ₁ ψ₂ p.1 := Iff.rfl
/-- Membership characterization of `ChaoticResponseRegion`. -/
@[simp, grind =] theorem mem_chaoticResponseRegion_iff (n₀ n₁ n₂ n₃ : ℕ)
    (ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ) (p : ℝ × ℝ) : p ∈ ChaoticResponseRegion n₀ n₁ n₂ n₃ ψ₁ ψ₂ ↔
      p.1 ∈ Icc 0 2 ∧ chaoticThreshold n₀ n₁ n₂ n₃ ψ₁ ψ₂ p.1 < p.2 ∧ p.2 ≤ 1 := Iff.rfl

/-- `chaoticThreshold` always lies in `[0, 1]`. -/
theorem chaoticThreshold_mem_Icc (n₀ n₁ n₂ n₃ : ℕ) (ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ) (ω : ℝ) :
    chaoticThreshold n₀ n₁ n₂ n₃ ψ₁ ψ₂ ω ∈ Icc 0 1 :=
  csInf_insert_one_Icc_mem' fun _ hk ↦ hk.1

/-- Every `(ω, κ)` in `ChaoticResponseRegion` exhibits strictly positive chaos measure. -/
theorem chaosMeasure_pos_of_mem_chaoticResponseRegion {n₀ n₁ n₂ n₃ : ℕ}
    {ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℝ} {ω κ : ℝ}
    (hmem : (ω, κ) ∈ ChaoticResponseRegion n₀ n₁ n₂ n₃ ψ₁ ψ₂) :
    0 < chaosMeasure n₀ n₁ n₂ n₃ (ψ₁ ω κ) (ψ₂ ω κ) := by
  rw [mem_chaoticResponseRegion_iff, chaoticThreshold_def] at hmem
  obtain ⟨κ₀, hκ₀_mem, hκ₀_lt⟩ := (csInf_lt_iff (bddBelow_insert_one_Icc'
    {κ' | ∀ u ∈ Ioc κ' 1, 0 < chaosMeasure n₀ n₁ n₂ n₃ (ψ₁ ω u) (ψ₂ ω u)})
    ⟨1, Set.mem_insert 1 _⟩).mp hmem.2.1
  rcases hκ₀_mem with rfl | ⟨_, hκ₀_all⟩
  · linarith [hmem.2.2]
  · exact hκ₀_all κ ⟨hκ₀_lt, hmem.2.2⟩

end ChaoticInterface

end Papers.arxiv_2303_17692
