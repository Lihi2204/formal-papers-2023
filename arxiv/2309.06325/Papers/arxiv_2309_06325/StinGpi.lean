module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v4),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06325.ProblemP3Kkt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Papers.arxiv_2309_06325.SignalAndRates

/-!
# STIN-GPI Algorithm, Multi-Layer RS Extension & Joint Non-Vacuity (`arXiv:2309.06325v4`)

Section II-D (Remark 3), Section IV-C (`Algorithm 1` / `STIN-GPI`), physical `rxSignalTu` power
derivation for the `P_s / P_t` errata on Eq. (27) (line 596) and unnormalized common-stream
formulas, and a joint non-degenerate intended-domain witness in `arXiv:2309.06325v4` under standard
Lean axioms:

1. **Algorithm 1 (`STIN-GPI`, Section IV-C, `alg:1`)**:
   Unit-normalized MRT initializations (`mrtBsPrecoder`, `mrtSatPrecoder`) with nonvanishing desired
   signal quadratic forms, Stage-1/Stage-2 generalized power-iteration steps (`stinGpiSatStep`,
   `stinGpiBsStep`), Section IV-C blockwise step decompositions (`stinGpiSatStep_block_eq`,
   `stinGpiBsStep_block_eq`), `Nat.iterate` trajectories preserving `normSqVec = 1` for all `t`,
   and exact equivalence between `STIN-GPI` fixed points and unit-sphere KKT stationarity.
2. **Remark 3 multi-layer Rate-Splitting embedding**:
   Higher-dimensional `(K_s + 2) × M` 2-common-stream precoder `stackPrecoderSatTwoLayer` and
   transmit signal `txSignalSatTwoLayer` (matching `arXiv:2309.06325v4` Remark 3, lines 546–563),
   together with the `(K_s + 3) × M` 3-common-stream extension `stackPrecoderSatMultiLayer` and
   `txSignalSatMultiLayer` (`main.tex` commented extension at line 560), reducing
   identically to 1-layer RS when sub-common precoders vanish.
3. **`P_s / P_t` power-ratio derivation & erratum witnesses**:
   Exact second-moment decomposition `rxSignalTu_power_eq` under Eq. (10) signal statistics, exact
   algebraic equivalence (`sinrCommonTu_eq_v4`, `rateCommonTuLb_eq_v4`) with `v4` `P_s`-normalized
   Eqs. (12) and (20), and concrete `P_s ≠ P_t` mismatch witnesses for `v4` Eq. (27) `U_{c,k}^{bs}`
   (`counterexample_printed_v4_matUcBs_mismatch`) as well as unnormalized / unscaled formulas
   (`counterexample_printed_sinrCommonTu_and_rateCommonTuLb`,
   `counterexample_printed_matScBs_matCcBs_mismatch`).
4. **Joint non-degenerate intended-domain witness**:
   Concrete `K_s = 2, K_t = 2, |K_t^{int}| = 1, M = Fin 2, N = Fin 2, P_s = 4 ≠ 2 = P_t` system
   jointly satisfying all hypotheses of `P₁`, `P₂`, `P₃`, Lemma 1, Section IV-C blockwise
   inversion, and `STIN-GPI`.

## Main declarations

- **Algorithm 1 (`STIN-GPI`)**: `mrtBsPrecoder`, `mrtSatCommonDir`, `mrtSatPrecoder`,
  `normSqVec_mrtBsPrecoder`, `pos_bsNum_mrtBsPrecoder`, `normSqVec_mrtSatPrecoder`, `stinGpiStep`,
  `stinGpiSatStep`, `stinGpiBsStep`, `stinGpiSatIter`, `stinGpiBsIter`, `stinGpiConverged`,
  `mulVec_streamBlockDiag`, `stinGpiSatStep_block_eq`, `stinGpiBsStep_block_eq`,
  `normSqVec_stinGpiSatStep`, `normSqVec_stinGpiSatIter`, `normSqVec_stinGpiBsStep`,
  `pos_bsNum_stinGpiBsStep`, `normSqVec_stinGpiBsIter`, `stinGpiStep_fixed_iff_invMulVec`,
  `stinGpiSatStep_fixed_iff_sphereKKT`, `stinGpiBsStep_fixed_iff_sphereKKT`
- **Remark 3 multi-layer RS**: `stackPrecoderSatTwoLayer`, `txSignalSatTwoLayer`,
  `normSqVec_stackPrecoderSatTwoLayer`, `txSignalSatTwoLayer_zero_supercommon`,
  `normSqVec_stackPrecoderSatTwoLayer_zero_supercommon`, `stackPrecoderSatMultiLayer`,
  `txSignalSatMultiLayer`, `normSqVec_stackPrecoderSatMultiLayer`,
  `txSignalSatMultiLayer_zero_subcommon`, `normSqVec_stackPrecoderSatMultiLayer_zero_subcommon`
- **`P_s / P_t` power ratio & joint witness**: `rxSignalTu_power_eq`, `sinrCommonTu_eq_v4`,
  `rateCommonTuLb_eq_v4`, `printedMatUcBsV4`, `printedStackedRateCommonTuV4`,
  `counterexample_printed_v4_matUcBs_mismatch`, `printedSinrCommonTu`, `printedRateCommonTuLb`,
  `counterexample_printed_sinrCommonTu_and_rateCommonTuLb`, `printedMatScBs`, `printedMatCcBs`,
  `printedStackedRateCommonTu`, `counterexample_printed_matScBs_matCcBs_mismatch`,
  `stin_joint_nondegenerate_witness`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v4`):
- Section II-C, II-D, & III-A: Eq. (10) (line 396), Eq. (12) (line 418), Eq. (20) (line 464), and
  Eq. (27) (lines 594–596).
- Section II-D, Remark 3 (lines 546–563) and Section IV-C, Algorithm 1 (lines 1007–1021).

## Formalization Notes

See `Defs.lean` and `SignalAndRates.lean`: `rxSignalTu_power_eq` confirms the uniform `P_s / P_t`
satellite scaling at TU `k`, `sinrCommonTu_eq_v4` and `rateCommonTuLb_eq_v4` match `v4` Eqs. (12)
and (20), and `counterexample_printed_v4_matUcBs_mismatch` witnesses the `v4` Eq. (27)
`U_{c,k}^{bs}` scaling discrepancy (line 596) when `P_s ≠ P_t`.
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix MeasureTheory
open scoped ComplexOrder Kronecker Topology

/-! ### 1. Algorithm 1 (`STIN-GPI`) Initialization, Iteration & Fixed-Point Equivalence -/

/-- Unit-normalized Maximum Ratio Transmission (MRT) initial BS precoder
`v̄^{(0)} = rayNormalize (stackPrecoderBs h_hat)` (Algorithm 1, line 1009). -/
noncomputable def mrtBsPrecoder {N : Type*} [Fintype N] {K_t : ℕ}
    (h_hat : Fin K_t → N → ℂ) : Fin K_t × N → ℂ :=
  rayNormalize (stackPrecoderBs h_hat)

/-- Definitional unfolding of `mrtBsPrecoder`. -/
theorem mrtBsPrecoder_def {N : Type*} [Fintype N] {K_t : ℕ} (h_hat : Fin K_t → N → ℂ) :
    mrtBsPrecoder h_hat = rayNormalize (stackPrecoderBs h_hat) := by rfl

/-- Default MRT common-stream direction `∑_{k ∈ K_t^{int}} ẑ_k + ∑_u ĝ_u` for satellite
initialization. -/
def mrtSatCommonDir {M : Type*} {K_s K_t : ℕ} (K_t_int : Finset (Fin K_t))
    (g_hat : Fin K_s → M → ℂ) (z_hat : Fin K_t → M → ℂ) : M → ℂ :=
  (∑ k ∈ K_t_int, z_hat k) + ∑ u : Fin K_s, g_hat u

/-- Definitional unfolding of `mrtSatCommonDir`. -/
theorem mrtSatCommonDir_def {M : Type*} {K_s K_t : ℕ} (K_t_int : Finset (Fin K_t))
    (g_hat : Fin K_s → M → ℂ) (z_hat : Fin K_t → M → ℂ) :
    mrtSatCommonDir K_t_int g_hat z_hat =
      (∑ k ∈ K_t_int, z_hat k) + ∑ u : Fin K_s, g_hat u := by rfl

/-- Unit-normalized MRT initial satellite precoder
`f̄^{(0)} = rayNormalize (stackPrecoderSat f_{c,MRT} g_hat)` (Algorithm 1, line 1009). -/
noncomputable def mrtSatPrecoder {M : Type*} [Fintype M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (g_hat : Fin K_s → M → ℂ) (z_hat : Fin K_t → M → ℂ) :
    Fin (K_s + 1) × M → ℂ :=
  rayNormalize (stackPrecoderSat (mrtSatCommonDir K_t_int g_hat z_hat) g_hat)

/-- Definitional unfolding of `mrtSatPrecoder`. -/
theorem mrtSatPrecoder_def {M : Type*} [Fintype M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (g_hat : Fin K_s → M → ℂ) (z_hat : Fin K_t → M → ℂ) :
    mrtSatPrecoder K_t_int g_hat z_hat =
      rayNormalize (stackPrecoderSat (mrtSatCommonDir K_t_int g_hat z_hat) g_hat) := by rfl

/-- MRT BS initialization `mrtBsPrecoder` lies on the unit sphere whenever some `h_hat k ≠ 0`. -/
theorem normSqVec_mrtBsPrecoder {N : Type*} [Fintype N] {K_t : ℕ}
    {h_hat : Fin K_t → N → ℂ} (hh : ∃ k, h_hat k ≠ 0) :
    normSqVec (mrtBsPrecoder h_hat) = 1 := by
  obtain ⟨k, hk⟩ := hh
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hk
  have hne : stackPrecoderBs h_hat ≠ 0 := fun h0 ↦
    hn (by simpa [stackPrecoderBs_apply] using congrFun h0 (k, n))
  rw [mrtBsPrecoder_def]
  exact normSqVec_rayNormalize hne

/-- Desired-signal quadratic form `v̄ᴴ S_{p,k}^{bs} v̄` is strictly positive at MRT BS
initialization whenever `h_hat k ≠ 0`. -/
theorem pos_bsNum_mrtBsPrecoder {N : Type*} [Fintype N] {K_t : ℕ}
    {h_hat : Fin K_t → N → ℂ} {k : Fin K_t} (hk : h_hat k ≠ 0) :
    0 < hermitianQuadForm (stinP3BsNum h_hat k) (mrtBsPrecoder h_hat) := by
  have hne : stackPrecoderBs h_hat ≠ 0 := by
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hk
    exact fun h0 ↦ hn (by simpa [stackPrecoderBs_apply] using congrFun h0 (k, n))
  have hc : ((Real.sqrt (normSqVec (stackPrecoderBs h_hat)))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (normSqVec_pos_of_ne_zero hne)).ne')
  have hsp : hermitianQuadForm (matSpBs (h_hat k) k) (stackPrecoderBs h_hat) =
      (normSqVec (h_hat k)) ^ 2 := by
    rw [matSpBs_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Finset.sum_eq_single k]
    · simp only [↓reduceIte, stackPrecoderBs_apply, hermitianQuadForm_vecMulVec_self_star]
      have hdot : star (h_hat k) ⬝ᵥ h_hat k = (normSqVec (h_hat k) : ℂ) := by
        rw [dotProduct, normSqVec_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hdot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (normSqVec_nonneg _)]
    · intro j _ hjk; simp [hjk]
    · intro hmem; exact (hmem (Finset.mem_univ k)).elim
  rw [stinP3BsNum_def, mrtBsPrecoder_def, rayNormalize_def, hermitianQuadForm_smul, hsp]
  exact mul_pos (Complex.normSq_pos.mpr hc) (sq_pos_of_pos (normSqVec_pos_of_ne_zero hk))

/-- MRT satellite initialization `mrtSatPrecoder` lies on the unit sphere whenever some
`g_hat u ≠ 0`. -/
theorem normSqVec_mrtSatPrecoder {M : Type*} [Fintype M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) {g_hat : Fin K_s → M → ℂ} (z_hat : Fin K_t → M → ℂ)
    (hg : ∃ u, g_hat u ≠ 0) :
    normSqVec (mrtSatPrecoder K_t_int g_hat z_hat) = 1 := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hu
  have hne : stackPrecoderSat (mrtSatCommonDir K_t_int g_hat z_hat) g_hat ≠ 0 := fun h0 ↦
    hm (by simpa [stackPrecoderSat_succ] using congrFun h0 (u.succ, m))
  rw [mrtSatPrecoder_def]
  exact normSqVec_rayNormalize hne

/-- Generic normalized generalized power iteration step `rayNormalize (M *ᵥ x)`. -/
noncomputable def stinGpiStep {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    ι → ℂ :=
  rayNormalize (M *ᵥ x)

/-- Definitional unfolding of `stinGpiStep`. -/
theorem stinGpiStep_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    stinGpiStep M x = rayNormalize (M *ᵥ x) := by rfl

/-- Stage-1 STIN-GPI power iteration update on `f̄` (Algorithm 1, line 1014). -/
noncomputable def stinGpiSatStep {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) : Fin (K_s + 1) × M → ℂ :=
  stinGpiStep
    ((stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ *
      stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar)
    f_bar

/-- Definitional unfolding of `stinGpiSatStep`. -/
theorem stinGpiSatStep_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinGpiSatStep K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      stinGpiStep
        ((stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ *
          stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar)
        f_bar := by rfl

/-- Stage-2 STIN-GPI power iteration update on `v̄` (Algorithm 1, line 1018). -/
noncomputable def stinGpiBsStep {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) : Fin K_t × N → ℂ :=
  stinGpiStep
    ((stinP3MatD P_t σ_sq h_hat Φ_bs v_bar)⁻¹ * stinP3MatC h_hat v_bar) v_bar

/-- Definitional unfolding of `stinGpiBsStep`. -/
theorem stinGpiBsStep_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    stinGpiBsStep P_t σ_sq h_hat Φ_bs v_bar =
      stinGpiStep
        ((stinP3MatD P_t σ_sq h_hat Φ_bs v_bar)⁻¹ * stinP3MatC h_hat v_bar) v_bar := by rfl

/-- `t`-step iterated Stage-1 STIN-GPI trajectory from initial precoder `f₀`. -/
noncomputable def stinGpiSatIter {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f₀ : Fin (K_s + 1) × M → ℂ) (t : ℕ) : Fin (K_s + 1) × M → ℂ :=
  (stinGpiSatStep K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat)^[t] f₀

/-- Definitional unfolding of `stinGpiSatIter`. -/
theorem stinGpiSatIter_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f₀ : Fin (K_s + 1) × M → ℂ) (t : ℕ) :
    stinGpiSatIter K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f₀ t =
      (stinGpiSatStep K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat)^[t] f₀ := by
  rfl

/-- `t`-step iterated Stage-2 STIN-GPI trajectory from initial precoder `v₀`. -/
noncomputable def stinGpiBsIter {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v₀ : Fin K_t × N → ℂ) (t : ℕ) : Fin K_t × N → ℂ :=
  (stinGpiBsStep P_t σ_sq h_hat Φ_bs)^[t] v₀

/-- Definitional unfolding of `stinGpiBsIter`. -/
theorem stinGpiBsIter_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v₀ : Fin K_t × N → ℂ) (t : ℕ) :
    stinGpiBsIter P_t σ_sq h_hat Φ_bs v₀ t =
      (stinGpiBsStep P_t σ_sq h_hat Φ_bs)^[t] v₀ := by rfl

/-- Convergence criterion `‖x_next - x_prev‖ < ζ` in Algorithm 1 (lines 1012, 1016). -/
noncomputable def stinGpiConverged {ι : Type*} [Fintype ι] (ζ : ℝ)
    (x_prev x_next : ι → ℂ) : Prop :=
  Real.sqrt (normSqVec (x_next - x_prev)) < ζ

/-- Definitional unfolding of `stinGpiConverged`. -/
theorem stinGpiConverged_def {ι : Type*} [Fintype ι] (ζ : ℝ) (x_prev x_next : ι → ℂ) :
    stinGpiConverged ζ x_prev x_next ↔ Real.sqrt (normSqVec (x_next - x_prev)) < ζ := by rfl

/-- Blockwise matrix-vector multiplication on `streamBlockDiag B`. -/
theorem mulVec_streamBlockDiag {o m : Type*} [Fintype o] [Fintype m] [DecidableEq o]
    (B : o → Matrix m m ℂ) (x : o × m → ℂ) (p : o × m) :
    (streamBlockDiag B *ᵥ x) p = (B p.1 *ᵥ fun j ↦ x (p.1, j)) p.2 := by
  rcases p with ⟨k, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, streamBlockDiag_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hlk.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Blockwise Stage-1 update formula (Section IV-C, lines 1024–1031): multiplying by `B(f̄)⁻¹` acts
independently on each stream block `s : Fin (K_s + 1)` via the `M × M` inverse
`(stinP3MatBBlock ... s)⁻¹`. -/
theorem stinGpiSatStep_block_eq {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    ((stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ *
        stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar) *ᵥ f_bar =
      fun sm ↦ ((stinP3MatBBlock K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat
          f_bar sm.1)⁻¹ *ᵥ
        fun m ↦ (stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat
          f_bar *ᵥ f_bar) (sm.1, m)) sm.2 := by
  ext sm
  rw [← Matrix.mulVec_mulVec,
    inv_stinP3MatB_eq_streamBlockDiag hKs K_t_int hPs hPt hσ μ hε hω g_hat hΨ z_hat hΦ hf,
    mulVec_streamBlockDiag]

/-- Blockwise Stage-2 update formula (Section IV-C, lines 1024–1031): multiplying by `D(v̄)⁻¹` acts
independently on each user block `j : Fin K_t` via the `N × N` inverse
`(stinP3MatDBlock ... j)⁻¹`. -/
theorem stinGpiBsStep_block_eq {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0) :
    ((stinP3MatD P_t σ_sq h_hat Φ_bs v_bar)⁻¹ * stinP3MatC h_hat v_bar) *ᵥ v_bar =
      fun jn ↦ ((stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar jn.1)⁻¹ *ᵥ
        fun n ↦ (stinP3MatC h_hat v_bar *ᵥ v_bar) (jn.1, n)) jn.2 := by
  ext jn
  rw [← Matrix.mulVec_mulVec, inv_stinP3MatD_eq_streamBlockDiag hKt hPt hσ h_hat hΦ hv,
    mulVec_streamBlockDiag]

/-- For every nonzero `f_bar`, Stage-1 update `stinGpiSatStep` is well-defined (`B⁻¹ A f_bar ≠ 0`)
and lands strictly on the unit sphere `normSqVec = 1`. -/
theorem normSqVec_stinGpiSatStep {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    normSqVec (stinGpiSatStep K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar) =
      1 := by
  have hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty := by
    rw [commonDecoderFinset_def]
    exact ⟨Sum.inr ⟨0, hKs⟩, Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨⟨0, hKs⟩, Finset.mem_univ _, rfl⟩)⟩
  let A := stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar
  let B := stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar
  have hB : IsUnit B :=
    (posDef_stinP3MatB hKs K_t_int hPs hPt hσ μ hε hω g_hat hΨ z_hat hΦ hf).isUnit
  have hsumX : hermitianQuadForm
      (∑ k ∈ commonDecoderFinset (K_s := K_s) K_t_int,
        (stinSatCommonWeight (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ f_bar k *
          (hermitianQuadForm
            (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k) f_bar)⁻¹) •
          stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k) f_bar = 1 := by
    rw [hermitianQuadForm_sum]
    have hterm : ∀ k ∈ commonDecoderFinset (K_s := K_s) K_t_int, hermitianQuadForm
        ((stinSatCommonWeight (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ f_bar k *
          (hermitianQuadForm
            (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k) f_bar)⁻¹) •
          stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k) f_bar =
        stinSatCommonWeight (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ f_bar k := fun k _ ↦ by
      rw [hermitianQuadForm_real_smul]
      have hk := (hermitianQuadForm_pos_of_posDef
        (posDef_stinP3CommonNum hPs hPt hσ g_hat hΨ z_hat hΦ hω k) hf).ne'
      field_simp [hk]
    rw [Finset.sum_congr rfl hterm]
    simp only [stinSatCommonWeight_def]
    exact sum_lseWeight_eq_one hDec μ _
  have hsumP : hermitianQuadForm (∑ u : Fin K_s,
      (hermitianQuadForm (stinP3PrivNum P_s σ_sq g_hat Ψ_sat u) f_bar)⁻¹ •
        stinP3PrivNum P_s σ_sq g_hat Ψ_sat u) f_bar = (K_s : ℝ) := by
    rw [hermitianQuadForm_sum]
    have hterm : ∀ u : Fin K_s, hermitianQuadForm
        ((hermitianQuadForm (stinP3PrivNum P_s σ_sq g_hat Ψ_sat u) f_bar)⁻¹ •
          stinP3PrivNum P_s σ_sq g_hat Ψ_sat u) f_bar = 1 := fun u ↦ by
      rw [hermitianQuadForm_real_smul, inv_mul_cancel₀
        (hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf).ne']
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
  have hZ : 0 < (∑ k ∈ commonDecoderFinset (K_s := K_s) K_t_int,
      Real.exp (-logRayleighQuotient
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k) f_bar / μ)) /
      ((commonDecoderFinset (K_s := K_s) K_t_int).card : ℝ) :=
    div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hDec) (Nat.cast_pos.mpr hDec.card_pos)
  have hnum_pos : 0 < stinSatEigNum (commonDecoderFinset (K_s := K_s) K_t_int)
      (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
      (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
      (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) f_bar := by
    rw [stinSatEigNum_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two ε_hat) (Real.rpow_pos_of_pos hZ _))
      (Finset.prod_pos fun u _ ↦
        hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf)
  have hA_pos : 0 < hermitianQuadForm A f_bar := by
    dsimp [A]
    rw [stinP3MatA_def, stinSatMatA_def, hermitianQuadForm_real_smul, hermitianQuadForm_add,
      hermitianQuadForm_add, hermitianQuadForm_real_smul, hermitianQuadForm_one, hsumX, hsumP]
    have hnorm := normSqVec_nonneg f_bar
    exact mul_pos hnum_pos (by positivity)
  have hAf_ne : A *ᵥ f_bar ≠ 0 := fun h0 ↦ by
    have : hermitianQuadForm A f_bar = 0 := by
      rw [hermitianQuadForm_eq_re_dotProduct_mulVec, h0, dotProduct_zero, Complex.zero_re]
    linarith
  have hBAf_ne : (B⁻¹ * A) *ᵥ f_bar ≠ 0 := by
    intro h0
    rw [← Matrix.mulVec_mulVec] at h0
    have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
    have h0' := congrArg (B *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h0'
    exact hAf_ne h0'
  rw [stinGpiSatStep_def, stinGpiStep_def]
  exact normSqVec_rayNormalize hBAf_ne

/-- Iterated Stage-1 STIN-GPI steps preserve unit-sphere feasibility `normSqVec = 1`. -/
theorem normSqVec_stinGpiSatIter {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f₀ : Fin (K_s + 1) × M → ℂ} (hf₀ : normSqVec f₀ = 1) (t : ℕ) :
    normSqVec
        (stinGpiSatIter K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f₀ t) = 1 := by
  induction t with
  | zero => simpa [stinGpiSatIter_def] using hf₀
  | succ t ih =>
    have hne : stinGpiSatIter K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f₀ t ≠
        0 :=
      fun h0 ↦ by rw [h0, normSqVec_zero] at ih; norm_num at ih
    rw [stinGpiSatIter_def, Function.iterate_succ_apply']
    exact normSqVec_stinGpiSatStep hKs K_t_int hPs hPt hσ μ ε_hat hε hω g_hat hΨ z_hat hΦ hne

/-- Stage-2 update `stinGpiBsStep` lands on the unit sphere whenever all desired-signal quadratic
forms `v̄ᴴ S_{p,k}^{bs} v̄` are positive (in particular, `D⁻¹ C v̄ ≠ 0`). -/
theorem normSqVec_stinGpiBsStep {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0)
    (hvS : ∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k) v_bar) :
    normSqVec (stinGpiBsStep P_t σ_sq h_hat Φ_bs v_bar) = 1 := by
  let C := stinP3MatC h_hat v_bar
  let D := stinP3MatD P_t σ_sq h_hat Φ_bs v_bar
  have hD : IsUnit D := (posDef_stinP3MatD hKt hPt hσ h_hat hΦ hv).isUnit
  have hsumC : hermitianQuadForm
      (∑ k : Fin K_t, (hermitianQuadForm (stinP3BsNum h_hat k) v_bar)⁻¹ •
        stinP3BsNum h_hat k) v_bar = (K_t : ℝ) := by
    rw [hermitianQuadForm_sum]
    have hterm : ∀ k : Fin K_t, hermitianQuadForm
        ((hermitianQuadForm (stinP3BsNum h_hat k) v_bar)⁻¹ • stinP3BsNum h_hat k) v_bar = 1 :=
      fun k ↦ by rw [hermitianQuadForm_real_smul, inv_mul_cancel₀ (hvS k).ne']
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
  have hnum : 0 < sumLogRayleighEigNum Finset.univ (stinP3BsNum h_hat) v_bar := by
    rw [sumLogRayleighEigNum_def]
    exact Finset.prod_pos fun k _ ↦ hvS k
  have hC_pos : 0 < hermitianQuadForm C v_bar := by
    dsimp [C]
    rw [stinP3MatC_def, sumLogRayleighMatC_def, hermitianQuadForm_real_smul, hsumC]
    exact mul_pos hnum (Nat.cast_pos.mpr hKt)
  have hCv_ne : C *ᵥ v_bar ≠ 0 := fun h0 ↦ by
    have : hermitianQuadForm C v_bar = 0 := by
      rw [hermitianQuadForm_eq_re_dotProduct_mulVec, h0, dotProduct_zero, Complex.zero_re]
    linarith
  have hDCv_ne : (D⁻¹ * C) *ᵥ v_bar ≠ 0 := by
    intro h0
    rw [← Matrix.mulVec_mulVec] at h0
    have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
    have h0' := congrArg (D *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h0'
    exact hCv_ne h0'
  rw [stinGpiBsStep_def, stinGpiStep_def]
  exact normSqVec_rayNormalize hDCv_ne

/-- Positivity of desired-signal quadratic forms `v̄ᴴ S_{p,k}^{bs} v̄` is an invariant of Stage-2
`stinGpiBsStep` whenever `∀ k, h_hat k ≠ 0`. -/
theorem pos_bsNum_stinGpiBsStep {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    {h_hat : Fin K_t → N → ℂ} (hh : ∀ k, h_hat k ≠ 0) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0)
    (hvS : ∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k) v_bar) (k : Fin K_t) :
    0 < hermitianQuadForm (stinP3BsNum h_hat k) (stinGpiBsStep P_t σ_sq h_hat Φ_bs v_bar) := by
  let D := stinP3MatD P_t σ_sq h_hat Φ_bs v_bar
  let C := stinP3MatC h_hat v_bar
  have h1 : normSqVec (stinGpiBsStep P_t σ_sq h_hat Φ_bs v_bar) = 1 :=
    normSqVec_stinGpiBsStep hKt hPt hσ h_hat hΦ hv hvS
  have hy_ne : (D⁻¹ * C) *ᵥ v_bar ≠ 0 := by
    intro h0
    have h1' := h1
    rw [stinGpiBsStep_def, stinGpiStep_def] at h1'
    dsimp [D, C] at h0
    rw [h0, rayNormalize_def, normSqVec_zero, Real.sqrt_zero, Complex.ofReal_zero,
      _root_.inv_zero, zero_smul, normSqVec_zero] at h1'
    norm_num at h1'
  have hc_ray : ((Real.sqrt (normSqVec ((D⁻¹ * C) *ᵥ v_bar)))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (normSqVec_pos_of_ne_zero hy_ne)).ne')
  have hquad_eq : ∀ w : Fin K_t × N → ℂ,
      hermitianQuadForm (stinP3BsNum h_hat k) w =
        ‖star (h_hat k) ⬝ᵥ (fun n ↦ w (k, n))‖ ^ 2 := fun w ↦ by
    rw [stinP3BsNum_def, matSpBs_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag,
      Finset.sum_eq_single k]
    · simp [hermitianQuadForm_vecMulVec_self_star]
    · intro j _ hjk; simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hC_block : (fun n ↦ (C *ᵥ v_bar) (k, n)) =
      (((sumLogRayleighEigNum Finset.univ (stinP3BsNum h_hat) v_bar *
          (hermitianQuadForm (stinP3BsNum h_hat k) v_bar)⁻¹ : ℝ) : ℂ) *
        (star (h_hat k) ⬝ᵥ (fun n ↦ v_bar (k, n)))) • h_hat k := by
    ext n
    have hC_mat : C = streamBlockDiag (fun j ↦
        ((sumLogRayleighEigNum Finset.univ (stinP3BsNum h_hat) v_bar *
            (hermitianQuadForm (stinP3BsNum h_hat j) v_bar)⁻¹ : ℝ) : ℂ) •
          Matrix.vecMulVec (h_hat j) (star (h_hat j))) := by
      dsimp [C]
      rw [stinP3MatC_def, sumLogRayleighMatC_def]
      ext ⟨j₁, n₁⟩ ⟨j₂, n₂⟩
      simp only [Matrix.smul_apply, Matrix.sum_apply, stinP3BsNum_def,
        matSpBs_eq_streamBlockDiag, streamBlockDiag_apply, Complex.real_smul, Complex.ofReal_mul]
      rw [Finset.sum_eq_single j₁]
      · by_cases hj : j₁ = j₂
        · subst hj; simp [Matrix.vecMulVec_apply]; ring
        · simp [hj]
      · intro j _ hjj₁; simp [hjj₁.symm]
      · intro hj; exact (hj (Finset.mem_univ j₁)).elim
    rw [hC_mat, mulVec_streamBlockDiag, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, op_smul_eq_smul, dotProduct]
    ring
  have hDC_block : (fun n ↦ ((D⁻¹ * C) *ᵥ v_bar) (k, n)) =
      (((sumLogRayleighEigNum Finset.univ (stinP3BsNum h_hat) v_bar *
          (hermitianQuadForm (stinP3BsNum h_hat k) v_bar)⁻¹ : ℝ) : ℂ) *
        (star (h_hat k) ⬝ᵥ (fun n ↦ v_bar (k, n)))) •
        ((stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar k)⁻¹ *ᵥ h_hat k) := by
    have hblk : (fun n ↦ ((D⁻¹ * C) *ᵥ v_bar) (k, n)) =
        (stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar k)⁻¹ *ᵥ (fun n ↦ (C *ᵥ v_bar) (k, n)) := by
      ext n
      exact congrFun (stinGpiBsStep_block_eq hKt hPt hσ h_hat hΦ hv) (k, n)
    rw [hblk, hC_block, Matrix.mulVec_smul]
  have hD_inv_pd : ((stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar k)⁻¹).PosDef :=
    (posDef_stinP3MatDBlock hKt hPt hσ h_hat hΦ hv k).inv
  have hD_dot_ne : star (h_hat k) ⬝ᵥ
      ((stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar k)⁻¹ *ᵥ h_hat k) ≠ 0 := by
    intro h0
    have hpos := hermitianQuadForm_pos_of_posDef hD_inv_pd (hh k)
    rw [hermitianQuadForm_eq_re_dotProduct_mulVec, h0, Complex.zero_re] at hpos
    linarith
  have hv_dot_ne : star (h_hat k) ⬝ᵥ (fun n ↦ v_bar (k, n)) ≠ 0 := by
    have hpos := hvS k
    rw [hquad_eq] at hpos
    intro h0
    rw [h0, norm_zero] at hpos
    norm_num at hpos
  have hnum_pos : 0 < sumLogRayleighEigNum Finset.univ (stinP3BsNum h_hat) v_bar := by
    rw [sumLogRayleighEigNum_def]
    exact Finset.prod_pos fun j _ ↦ hvS j
  have hcoeff_ne :
      (((sumLogRayleighEigNum Finset.univ (stinP3BsNum h_hat) v_bar *
          (hermitianQuadForm (stinP3BsNum h_hat k) v_bar)⁻¹ : ℝ) : ℂ) *
        (star (h_hat k) ⬝ᵥ (fun n ↦ v_bar (k, n)))) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hnum_pos (inv_pos.mpr (hvS k))).ne') hv_dot_ne
  have hDC_quad_pos : 0 < hermitianQuadForm (stinP3BsNum h_hat k) ((D⁻¹ * C) *ᵥ v_bar) := by
    rw [hquad_eq, hDC_block, dotProduct_smul, smul_eq_mul]
    exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hcoeff_ne hD_dot_ne))
  rw [stinGpiBsStep_def, stinGpiStep_def, rayNormalize_def, hermitianQuadForm_smul]
  exact mul_pos (Complex.normSq_pos.mpr hc_ray) hDC_quad_pos

/-- Iterated Stage-2 STIN-GPI steps starting from `mrtBsPrecoder` preserve unit-sphere feasibility
`normSqVec = 1` and strictly positive desired-signal quadratic forms for all `t : ℕ` whenever
`∀ k, h_hat k ≠ 0`. -/
theorem normSqVec_stinGpiBsIter {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    {h_hat : Fin K_t → N → ℂ} (hh : ∀ k, h_hat k ≠ 0) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) (t : ℕ) :
    normSqVec (stinGpiBsIter P_t σ_sq h_hat Φ_bs (mrtBsPrecoder h_hat) t) = 1 ∧
      ∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k)
        (stinGpiBsIter P_t σ_sq h_hat Φ_bs (mrtBsPrecoder h_hat) t) := by
  induction t with
  | zero =>
    have h0 : ∃ k, h_hat k ≠ 0 := ⟨⟨0, hKt⟩, hh ⟨0, hKt⟩⟩
    exact ⟨by simpa [stinGpiBsIter_def] using normSqVec_mrtBsPrecoder h0,
      fun k ↦ by simpa [stinGpiBsIter_def] using pos_bsNum_mrtBsPrecoder (hh k)⟩
  | succ t ih =>
    rcases ih with ⟨ih_norm, ih_pos⟩
    have hne : stinGpiBsIter P_t σ_sq h_hat Φ_bs (mrtBsPrecoder h_hat) t ≠ 0 :=
      fun h0 ↦ by rw [h0, normSqVec_zero] at ih_norm; norm_num at ih_norm
    rw [stinGpiBsIter_def, Function.iterate_succ_apply']
    exact ⟨normSqVec_stinGpiBsStep hKt hPt hσ h_hat hΦ hne ih_pos,
      fun k ↦ pos_bsNum_stinGpiBsStep hKt hPt hσ hh hΦ hne ih_pos k⟩

private lemma real_smul_eq_ofReal_smul {ι : Type*} (r : ℝ) (x : ι → ℂ) :
    r • x = (r : ℂ) • x := by
  ext i
  exact Complex.real_smul

/-- Abstract fixed-point ↔ positive-eigenvalue eigenvector equivalence for generalized power
iteration `stinGpiStep (D⁻¹ * C) x = x` on the unit sphere `normSqVec x = 1`. -/
theorem stinGpiStep_fixed_iff_invMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C D : Matrix ι ι ℂ) (hD : D.PosDef) {x : ι → ℂ} (hx1 : normSqVec x = 1)
    {eig : ℝ} (heig : 0 < eig)
    (hRay : hermitianQuadForm C x / hermitianQuadForm D x = eig) :
    stinGpiStep (D⁻¹ * C) x = x ↔ D⁻¹ *ᵥ (C *ᵥ x) = eig • x := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hx1; norm_num at hx1
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hDx_pos : 0 < hermitianQuadForm D x := hermitianQuadForm_pos_of_posDef hD hx_ne
  refine ⟨fun hfix ↦ ?_, fun hinv ↦ ?_⟩
  · have hy_ne : (D⁻¹ * C) *ᵥ x ≠ 0 := by
      intro h0
      rw [stinGpiStep_def, h0, rayNormalize_def, normSqVec_zero, Real.sqrt_zero,
        Complex.ofReal_zero, _root_.inv_zero, zero_smul] at hfix
      exact hx_ne hfix.symm
    let r : ℝ := Real.sqrt (normSqVec ((D⁻¹ * C) *ᵥ x))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (normSqVec_pos_of_ne_zero hy_ne)
    have hscale : (D⁻¹ * C) *ᵥ x = r • x := by
      have h1 := congrArg (fun z : ι → ℂ ↦ (r : ℂ) • z) hfix
      rw [stinGpiStep_def, rayNormalize_def, smul_smul] at h1
      change ((r : ℂ) * (r : ℂ)⁻¹) • ((D⁻¹ * C) *ᵥ x) = (r : ℂ) • x at h1
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul] at h1
      rw [real_smul_eq_ofReal_smul]
      exact h1
    rw [← Matrix.mulVec_mulVec] at hscale
    have hgen : C *ᵥ x = r • (D *ᵥ x) := by
      calc C *ᵥ x = (D * D⁻¹) *ᵥ (C *ᵥ x) := by
            rw [Matrix.mul_nonsing_inv D hDdet, Matrix.one_mulVec]
        _ = D *ᵥ (D⁻¹ *ᵥ (C *ᵥ x)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = D *ᵥ (r • x) := by rw [hscale]
        _ = r • (D *ᵥ x) := Matrix.mulVec_smul D r x
    have hr_eq : r = eig := by
      have hq : hermitianQuadForm C x = r * hermitianQuadForm D x := by
        rw [hermitianQuadForm_eq_re_dotProduct_mulVec, hgen, real_smul_eq_ofReal_smul,
          dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
          hermitianQuadForm_eq_re_dotProduct_mulVec]
      rw [← hRay, hq, mul_div_cancel_right₀ _ hDx_pos.ne']
    rw [← hr_eq]
    exact hscale
  · have hnorm : normSqVec ((D⁻¹ * C) *ᵥ x) = eig ^ 2 := by
      rw [← Matrix.mulVec_mulVec, hinv, real_smul_eq_ofReal_smul, normSqVec_smul, hx1, mul_one,
        Complex.normSq_ofReal, sq]
    rw [stinGpiStep_def, rayNormalize_def, hnorm, Real.sqrt_sq heig.le, ← Matrix.mulVec_mulVec,
      hinv, real_smul_eq_ofReal_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      heig.ne'), one_smul]

/-- Concrete Stage-1 equivalence: on `normSqVec f_bar = 1`, `f_bar` is a fixed point of
Algorithm 1 Stage-1 step `stinGpiSatStep` if and only if `f_bar` satisfies unit-sphere KKT
stationarity of `stinSatObjP3` (Algorithm 1 & Eq. (45), lines 923, 987, 1014). -/
theorem stinGpiSatStep_fixed_iff_sphereKKT {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf1 : normSqVec f_bar = 1) :
    stinGpiSatStep K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar = f_bar ↔
      ∃ ν : ℝ, ∀ h,
        fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat)
          f_bar h = ν * fderiv ℝ normSqVec f_bar h := by
  have hf_ne : f_bar ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hf1; norm_num at hf1
  have hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty := by
    rw [commonDecoderFinset_def]
    exact ⟨Sum.inr ⟨0, hKs⟩, Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨⟨0, hKs⟩, Finset.mem_univ _, rfl⟩)⟩
  have heig_pos := stinP3EigSat_pos K_t_int hDec hPs hPt hσ μ ε_hat hε ω g_hat hΨ z_hat hΦ hf_ne
  have hB_pd := posDef_stinP3MatB hKs K_t_int hPs hPt hσ μ hε hω g_hat hΨ z_hat hΦ hf_ne
  have hRay : hermitianQuadForm
      (stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar) f_bar /
      hermitianQuadForm
        (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar) f_bar =
      stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar := by
    rw [stinP3MatA_def, stinP3MatB_def, stinP3EigSat_def]
    have heq := stinSatRayleigh_eq_eig hDec
      (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
      (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
      (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
      (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) hf1
      (fun x _ ↦ (hermitianQuadForm_pos_of_posDef
        (posDef_stinP3CommonNum hPs hPt hσ g_hat hΨ z_hat hΦ hω x) hf_ne).ne')
      (fun x _ ↦ by
        rcases x with k | u
        · exact (hermitianQuadForm_pos_of_posDef
            (posDef_stinP3CommonDen_inl hPs.le hPt.le g_hat Ψ_sat z_hat hΦ hω k) hf_ne).ne'
        · exact (hermitianQuadForm_pos_of_posDef
            (posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u) hf_ne).ne')
      (fun u _ ↦ (hermitianQuadForm_pos_of_posDef
        (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf_ne).ne')
      (fun u _ ↦ (hermitianQuadForm_pos_of_posDef
        (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf_ne).ne')
      (fun j _ ↦ (hermitianQuadForm_pos_of_posDef
        (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf_ne).ne')
    rwa [Finset.card_fin K_t] at heq
  rw [stinP3Sat_sphereKKT_iff_invMulVec hKs K_t_int hPs hPt hσ hμ ε_hat hε hω g_hat hΨ z_hat hΦ
    hf1, stinGpiSatStep_def]
  exact stinGpiStep_fixed_iff_invMulVec _ _ hB_pd hf1 heig_pos hRay

/-- Concrete Stage-2 equivalence: on `normSqVec v_bar = 1`, `v_bar` is a fixed point of
Algorithm 1 Stage-2 step `stinGpiBsStep` if and only if `v_bar` satisfies unit-sphere KKT
(and unconstrained) stationarity of `stinBsObjP3` (Algorithm 1 & Eq. (49),
lines 952, 989, 1018). -/
theorem stinGpiBsStep_fixed_iff_sphereKKT {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv1 : normSqVec v_bar = 1)
    (hvS : ∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k) v_bar) :
    stinGpiBsStep P_t σ_sq h_hat Φ_bs v_bar = v_bar ↔
      ∃ ν : ℝ, ∀ h, fderiv ℝ (stinBsObjP3 P_t σ_sq h_hat Φ_bs) v_bar h =
        ν * fderiv ℝ normSqVec v_bar h := by
  have hv_ne : v_bar ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hv1; norm_num at hv1
  have hDec : (Finset.univ : Finset (Fin K_t)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hKt⟩⟩
  have heig_pos := stinP3EigBs_pos hPt hσ h_hat hΦ hv_ne hvS
  have hD_pd := posDef_stinP3MatD hKt hPt hσ h_hat hΦ hv_ne
  have hRay : hermitianQuadForm (stinP3MatC h_hat v_bar) v_bar /
      hermitianQuadForm (stinP3MatD P_t σ_sq h_hat Φ_bs v_bar) v_bar =
      stinP3EigBs P_t σ_sq h_hat Φ_bs v_bar := by
    rw [stinP3MatC_def, stinP3MatD_def, stinP3EigBs_def]
    exact sumLogRayleigh_rayleigh_eq_eig hDec _ _ (fun k _ ↦ (hvS k).ne')
      (fun k _ ↦ (hermitianQuadForm_pos_of_posDef
        (posDef_stinP3BsDen hPt hσ h_hat hΦ k) hv_ne).ne')
  have hobj : stinBsObjP3 P_t σ_sq h_hat Φ_bs =
      sumLogRayleigh Finset.univ (stinP3BsNum h_hat) (stinP3BsDen P_t σ_sq h_hat Φ_bs) :=
    funext fun v ↦ stinBsObjP3_def P_t σ_sq h_hat Φ_bs v
  have hkkt := fderiv_sumLogRayleigh_eq_zero_iff_sphereKKT Finset.univ (stinP3BsNum h_hat)
    (stinP3BsDen P_t σ_sq h_hat Φ_bs)
    (fun k _ ↦ (posSemidef_stinP3BsNum h_hat k).isHermitian)
    (fun k _ ↦ (posDef_stinP3BsDen hPt hσ h_hat hΦ k).isHermitian)
    hv_ne (fun k _ ↦ (hvS k).ne')
    (fun k _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3BsDen hPt hσ h_hat hΦ k) hv_ne).ne')
  rw [← hobj] at hkkt
  rw [← hkkt, stinP3Bs_eq_zero_iff_invMulVec hKt hPt hσ h_hat hΦ hv_ne (fun k ↦ (hvS k).ne'),
    stinGpiBsStep_def]
  exact stinGpiStep_fixed_iff_invMulVec _ _ hD_pd hv1 heig_pos hRay

/-! ### 2. Remark 3 Multi-Layer Rate-Splitting Extension -/

/-- Stacked 2-common-stream satellite precoder `[f_{sc}ᵀ, f_cᵀ, f_{p,1}ᵀ, ...]ᵀ` on
`Fin (K_s + 2) × M → ℂ` for the 2-layer RS generalization in `arXiv:2309.06325v4` Remark 3
(lines 551–559). -/
def stackPrecoderSatTwoLayer {M : Type*} {K_s : ℕ} (f_sc f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) : Fin (K_s + 2) × M → ℂ :=
  fun sm ↦ Fin.cases f_sc (Fin.cases f_c f_p) sm.1 sm.2

/-- Definitional unfolding of `stackPrecoderSatTwoLayer`. -/
theorem stackPrecoderSatTwoLayer_def {M : Type*} {K_s : ℕ} (f_sc f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) :
    stackPrecoderSatTwoLayer f_sc f_c f_p =
      fun sm ↦ Fin.cases f_sc (Fin.cases f_c f_p) sm.1 sm.2 := by rfl

/-- Multi-layer RS satellite transmit signal
`x_m^{sat} = f_{sc} s_{sc} + f_c s_c + ∑_i f_{p,i} s_{p,i}`
(`arXiv:2309.06325v4` Remark 3, line 558). -/
def txSignalSatTwoLayer {M : Type*} {K_s : ℕ} (f_sc f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (s_sc s_c : ℂ) (s_p : Fin K_s → ℂ) : M → ℂ :=
  s_sc • f_sc + s_c • f_c + ∑ i : Fin K_s, s_p i • f_p i

/-- Definitional unfolding of `txSignalSatTwoLayer`. -/
theorem txSignalSatTwoLayer_def {M : Type*} {K_s : ℕ} (f_sc f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (s_sc s_c : ℂ) (s_p : Fin K_s → ℂ) :
    txSignalSatTwoLayer f_sc f_c f_p s_sc s_c s_p =
      s_sc • f_sc + s_c • f_c + ∑ i : Fin K_s, s_p i • f_p i := by rfl

/-- Two-layer RS stacked transmit-power norm identity
`‖f̄_{2L}‖² = ‖f_{sc}‖² + ‖f_c‖² + ∑ i, ‖f_{p,i}‖²`. -/
theorem normSqVec_stackPrecoderSatTwoLayer {M : Type*} [Fintype M] {K_s : ℕ}
    (f_sc f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    normSqVec (stackPrecoderSatTwoLayer f_sc f_c f_p) =
      normSqVec f_sc + normSqVec f_c + ∑ i : Fin K_s, normSqVec (f_p i) := by
  simp only [normSqVec_def, Fintype.sum_prod_type, Fin.sum_univ_succ,
    stackPrecoderSatTwoLayer_def, Fin.cases_zero, Fin.cases_succ]
  ring

/-- Specializing `arXiv:2309.06325v4` Remark 3 multi-layer RS to `f_{sc} = 0` recovers the
1-layer RS transmit signal `txSignalSat`. -/
theorem txSignalSatTwoLayer_zero_supercommon {M : Type*} {K_s : ℕ}
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (s_sc s_c : ℂ) (s_p : Fin K_s → ℂ) :
    txSignalSatTwoLayer 0 f_c f_p s_sc s_c s_p = txSignalSat f_c f_p s_c s_p := by
  simp [txSignalSatTwoLayer_def, txSignalSat_def]

/-- Specializing `arXiv:2309.06325v4` Remark 3 multi-layer RS to `f_{sc} = 0` preserves total
power `‖f̄_{2L}‖² = ‖f̄‖²`. -/
theorem normSqVec_stackPrecoderSatTwoLayer_zero_supercommon {M : Type*} [Fintype M] {K_s : ℕ}
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    normSqVec (stackPrecoderSatTwoLayer 0 f_c f_p) = normSqVec (stackPrecoderSat f_c f_p) := by
  rw [normSqVec_stackPrecoderSatTwoLayer, normSqVec_stackPrecoderSat, normSqVec_zero, zero_add]

/-- Higher-dimensional stacked satellite precoder
`[f_cᵀ, (f_c^{sat})ᵀ, (f_c^{bs})ᵀ, f_{p,1}ᵀ, ...]ᵀ` on `Fin (K_s + 3) × M → ℂ` for the
3-common-stream multi-layer RS extension (cf. `main.tex` commented extension at line 560 /
earlier-draft Remark 3). -/
def stackPrecoderSatMultiLayer {M : Type*} {K_s : ℕ}
    (f_c f_c_sat f_c_bs : M → ℂ) (f_p : Fin K_s → M → ℂ) : Fin (K_s + 3) × M → ℂ :=
  fun sm ↦ Fin.cases f_c (Fin.cases f_c_sat (Fin.cases f_c_bs f_p)) sm.1 sm.2

/-- Definitional unfolding of `stackPrecoderSatMultiLayer`. -/
theorem stackPrecoderSatMultiLayer_def {M : Type*} {K_s : ℕ}
    (f_c f_c_sat f_c_bs : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    stackPrecoderSatMultiLayer f_c f_c_sat f_c_bs f_p =
      fun sm ↦ Fin.cases f_c (Fin.cases f_c_sat (Fin.cases f_c_bs f_p)) sm.1 sm.2 := by rfl

/-- Three-common-stream RS satellite transmit signal
`f_c s_c + f_c^{sat} s_c^{sat} + f_c^{bs} s_c^{bs} + ∑_i f_{p,i} s_{p,i}`
(cf. `main.tex` line 560 / earlier-draft Remark 3). -/
def txSignalSatMultiLayer {M : Type*} {K_s : ℕ}
    (f_c f_c_sat f_c_bs : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (s_c s_c_sat s_c_bs : ℂ) (s_p : Fin K_s → ℂ) : M → ℂ :=
  s_c • f_c + s_c_sat • f_c_sat + s_c_bs • f_c_bs + ∑ i : Fin K_s, s_p i • f_p i

/-- Definitional unfolding of `txSignalSatMultiLayer`. -/
theorem txSignalSatMultiLayer_def {M : Type*} {K_s : ℕ}
    (f_c f_c_sat f_c_bs : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (s_c s_c_sat s_c_bs : ℂ) (s_p : Fin K_s → ℂ) :
    txSignalSatMultiLayer f_c f_c_sat f_c_bs f_p s_c s_c_sat s_c_bs s_p =
      s_c • f_c + s_c_sat • f_c_sat + s_c_bs • f_c_bs + ∑ i : Fin K_s, s_p i • f_p i := by rfl

/-- Three-common-stream RS stacked transmit-power norm identity
`‖f̄_{ML}‖² = ‖f_c‖² + ‖f_c^{sat}‖² + ‖f_c^{bs}‖² + ∑ i, ‖f_{p,i}‖²`. -/
theorem normSqVec_stackPrecoderSatMultiLayer {M : Type*} [Fintype M] {K_s : ℕ}
    (f_c f_c_sat f_c_bs : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    normSqVec (stackPrecoderSatMultiLayer f_c f_c_sat f_c_bs f_p) =
      normSqVec f_c + normSqVec f_c_sat + normSqVec f_c_bs + ∑ i : Fin K_s, normSqVec (f_p i) := by
  simp only [normSqVec_def, Fintype.sum_prod_type, Fin.sum_univ_succ,
    stackPrecoderSatMultiLayer_def, Fin.cases_zero, Fin.cases_succ]
  ring

/-- Specializing 3-common-stream RS to `f_c^{sat} = 0` and `f_c^{bs} = 0` recovers the 1-layer RS
transmit signal `txSignalSat`. -/
theorem txSignalSatMultiLayer_zero_subcommon {M : Type*} {K_s : ℕ}
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (s_c s_c_sat s_c_bs : ℂ) (s_p : Fin K_s → ℂ) :
    txSignalSatMultiLayer f_c 0 0 f_p s_c s_c_sat s_c_bs s_p = txSignalSat f_c f_p s_c s_p := by
  simp [txSignalSatMultiLayer_def, txSignalSat_def]

/-- Specializing 3-common-stream RS to `f_c^{sat} = 0` and `f_c^{bs} = 0` preserves total power
`‖f̄_{ML}‖² = ‖f̄‖²`. -/
theorem normSqVec_stackPrecoderSatMultiLayer_zero_subcommon {M : Type*} [Fintype M] {K_s : ℕ}
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    normSqVec (stackPrecoderSatMultiLayer f_c 0 0 f_p) =
      normSqVec (stackPrecoderSat f_c f_p) := by
  rw [normSqVec_stackPrecoderSatMultiLayer, normSqVec_stackPrecoderSat, normSqVec_zero]
  ring

/-! ### 3. Physical `rxSignalTu` Second Moment & Printed `P_s / P_t` Erratum Witnesses -/

private lemma integral_normSq_sum_mul {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : Measure Ω) (c : κ → ℂ) (X : κ → Ω → ℂ)
    (hInt_sq : ∀ a, Integrable (fun ω ↦ ‖X a ω‖ ^ 2) μ)
    (hInt_cross : ∀ a b, a ≠ b → Integrable (fun ω ↦ X a ω * star (X b ω)) μ)
    (hCross : ∀ a b, a ≠ b → ∫ ω, X a ω * star (X b ω) ∂μ = 0) :
    ∫ ω, ‖∑ a : κ, c a * X a ω‖ ^ 2 ∂μ =
      ∑ a : κ, ‖c a‖ ^ 2 * ∫ ω, ‖X a ω‖ ^ 2 ∂μ := by
  classical
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hpt : ∀ ω : Ω, ‖∑ a : κ, c a * X a ω‖ ^ 2 =
      ∑ a : κ, ∑ b : κ, ((X a ω * star (X b ω)) * (c a * star (c b))).re := fun ω ↦ by
    rw [hsq, star_sum, Finset.sum_mul]; simp only [Finset.mul_sum, star_mul, ← Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hdiag : ∀ a : κ, (fun ω ↦ ((X a ω * star (X a ω)) * (c a * star (c a))).re) =
      fun ω ↦ ‖X a ω‖ ^ 2 * ‖c a‖ ^ 2 := fun a ↦ by
    ext ω
    have hx : (X a ω * star (X a ω) : ℂ) = ((‖X a ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hc : (c a * star (c a) : ℂ) = ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hx, hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm_int : ∀ a b : κ,
      Integrable (fun ω ↦ ((X a ω * star (X b ω)) * (c a * star (c b))).re) μ := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [hdiag a]; exact (hInt_sq a).mul_const _
    · exact Complex.reCLM.integrable_comp ((hInt_cross a b hab).mul_const _)
  have hterm_val : ∀ a b : κ,
      ∫ ω, ((X a ω * star (X b ω)) * (c a * star (c b))).re ∂μ =
        if a = b then ‖c a‖ ^ 2 * ∫ ω, ‖X a ω‖ ^ 2 ∂μ else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; rw [hdiag a, integral_mul_const, mul_comm]
    · simp only [hab, ↓reduceIte]
      have hint := (hInt_cross a b hab).mul_const (c a * star (c b))
      change ∫ ω, Complex.reCLM ((X a ω * star (X b ω)) * (c a * star (c b))) ∂μ = 0
      rw [Complex.reCLM.integral_comp_comm hint, integral_mul_const, hCross a b hab, zero_mul,
        Complex.reCLM_apply, Complex.zero_re]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hterm_int a b]
  simp_rw [hterm_val a]; simp

/-- Exact received-signal second moment `𝔼[|y_k|²]` at TU `k` for Eq. (10) with uncorrelated
streams `s_c, s_{p,i}` (variance `P_s`), `m_j` (variance `P_t`), and AWGN `n_k` (variance `σ²`):
all satellite streams `s_c` and `s_{p,i}` enter with weight `P_s` relative to `P_t`, confirming
`P_s / P_t` in `sinrCommonTu` and `rateCommonTuLb` (and `P_t / P_s` in `v4` Eqs. (12), (20)). -/
theorem rxSignalTu_power_eq {Ω M N : Type*} [MeasurableSpace Ω] [Fintype M] [Fintype N]
    {K_s K_t : ℕ} (μ : Measure Ω) {P_s P_t σ_sq : ℝ}
    (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ)
    (s_c : Ω → ℂ) (s_p : Fin K_s → Ω → ℂ) (m : Fin K_t → Ω → ℂ) (n_k : Ω → ℂ)
    (hInt_sq :
      Integrable (fun ω ↦ ‖s_c ω‖ ^ 2) μ ∧
      (∀ i, Integrable (fun ω ↦ ‖s_p i ω‖ ^ 2) μ) ∧
      (∀ j, Integrable (fun ω ↦ ‖m j ω‖ ^ 2) μ) ∧
      Integrable (fun ω ↦ ‖n_k ω‖ ^ 2) μ)
    (hCross_int :
      let X : Unit ⊕ Fin K_s ⊕ Fin K_t ⊕ Unit → Ω → ℂ :=
        Sum.elim (fun _ ↦ s_c) (Sum.elim s_p (Sum.elim m (fun _ ↦ n_k)))
      ∀ a b, a ≠ b → Integrable (fun ω ↦ X a ω * star (X b ω)) μ)
    (hVar :
      ∫ ω, ‖s_c ω‖ ^ 2 ∂μ = P_s ∧
      (∀ i, ∫ ω, ‖s_p i ω‖ ^ 2 ∂μ = P_s) ∧
      (∀ j, ∫ ω, ‖m j ω‖ ^ 2 ∂μ = P_t) ∧
      ∫ ω, ‖n_k ω‖ ^ 2 ∂μ = σ_sq)
    (hCross :
      let X : Unit ⊕ Fin K_s ⊕ Fin K_t ⊕ Unit → Ω → ℂ :=
        Sum.elim (fun _ ↦ s_c) (Sum.elim s_p (Sum.elim m (fun _ ↦ n_k)))
      ∀ a b, a ≠ b → ∫ ω, X a ω * star (X b ω) ∂μ = 0) :
    ∫ ω, ‖rxSignalTu h_k z_k f_c f_p v (s_c ω) (fun i ↦ s_p i ω) (fun j ↦ m j ω) (n_k ω)‖ ^ 2
        ∂μ =
      P_s * ‖star z_k ⬝ᵥ f_c‖ ^ 2 + P_s * (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) +
        P_t * (∑ j : Fin K_t, ‖star h_k ⬝ᵥ v j‖ ^ 2) + σ_sq := by
  let c : Unit ⊕ Fin K_s ⊕ Fin K_t ⊕ Unit → ℂ := Sum.elim (fun _ ↦ star z_k ⬝ᵥ f_c)
    (Sum.elim (fun i ↦ star z_k ⬝ᵥ f_p i) (Sum.elim (fun j ↦ star h_k ⬝ᵥ v j) (fun _ ↦ 1)))
  let X : Unit ⊕ Fin K_s ⊕ Fin K_t ⊕ Unit → Ω → ℂ :=
    Sum.elim (fun _ ↦ s_c) (Sum.elim s_p (Sum.elim m (fun _ ↦ n_k)))
  have hrx : ∀ ω : Ω,
      rxSignalTu h_k z_k f_c f_p v (s_c ω) (fun i ↦ s_p i ω) (fun j ↦ m j ω) (n_k ω) =
        ∑ a : Unit ⊕ Fin K_s ⊕ Fin K_t ⊕ Unit, c a * X a ω := fun ω ↦ by
    rw [rxSignalTu_def, txSignalBs_def, txSignalSat_def, dotProduct_add, dotProduct_smul,
      dotProduct_sum, dotProduct_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [dotProduct_smul, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, c, X,
      Sum.elim_inl, Sum.elim_inr, mul_comm (s_c ω), mul_comm (s_p _ ω), mul_comm (m _ ω),
      one_mul]
    ring
  have hInt' : ∀ a : Unit ⊕ Fin K_s ⊕ Fin K_t ⊕ Unit, Integrable (fun ω ↦ ‖X a ω‖ ^ 2) μ := by
    rintro (_ | i | j | _)
    · exact hInt_sq.1
    · exact hInt_sq.2.1 i
    · exact hInt_sq.2.2.1 j
    · exact hInt_sq.2.2.2
  simp_rw [hrx]
  rw [integral_normSq_sum_mul μ c X hInt' hCross_int hCross, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, c, X, Sum.elim_inl, Sum.elim_inr,
    norm_one, one_pow, one_mul, hVar.1, hVar.2.1, hVar.2.2.1, hVar.2.2.2, ← Finset.sum_mul]
  ring

/-- Algebraic equivalence between `P_t`-normalized `sinrCommonTu` and `arXiv:2309.06325v4` Eq. (12)
(line 418), which divides numerator and denominator by `P_s`. -/
theorem sinrCommonTu_eq_v4 {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    {P_s P_t : ℝ} (hPs : P_s ≠ 0) (hPt : P_t ≠ 0) (σ_sq : ℝ)
    (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    sinrCommonTu P_s P_t σ_sq h_k z_k f_c f_p v =
      ‖star z_k ⬝ᵥ f_c‖ ^ 2 /
        ((P_t / P_s) * (∑ j : Fin K_t, ‖star h_k ⬝ᵥ v j‖ ^ 2) +
          (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_s) := by
  rw [sinrCommonTu_def]
  field_simp [hPs, hPt]

/-- Algebraic equivalence between `P_t`-normalized `rateCommonTuLb` and `arXiv:2309.06325v4`
Eq. (20) (line 464), which divides numerator and denominator by `P_s`. -/
theorem rateCommonTuLb_eq_v4 {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    {P_s P_t : ℝ} (hPs : P_s ≠ 0) (hPt : P_t ≠ 0) (σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    rateCommonTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_c f_p v =
      Real.logb 2 (1 + ‖star z_hat_k ⬝ᵥ f_c‖ ^ 2 /
        ((P_t / P_s) * (∑ j : Fin K_t,
            (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
          hermitianQuadForm Φ_sat_k f_c +
          (∑ i : Fin K_s, (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
          σ_sq / P_s)) := by
  rw [rateCommonTuLb_def]
  congr 2
  field_simp [hPs, hPt]

/-- Unnormalized `SINR_{c,k}^{bs}` formula from the earlier draft omitting `P_s / P_t` on
`|z_kᴴ f_c|²` (corrected in `arXiv:2309.06325v4` Eq. (12), line 418). -/
noncomputable def printedSinrCommonTu {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) : ℝ :=
  ‖star z_k ⬝ᵥ f_c‖ ^ 2 /
    ((∑ j : Fin K_t, ‖star h_k ⬝ᵥ v j‖ ^ 2) +
      (P_s / P_t) * (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_t)

/-- Definitional unfolding of `printedSinrCommonTu`. -/
theorem printedSinrCommonTu_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    printedSinrCommonTu P_s P_t σ_sq h_k z_k f_c f_p v =
      ‖star z_k ⬝ᵥ f_c‖ ^ 2 /
        ((∑ j : Fin K_t, ‖star h_k ⬝ᵥ v j‖ ^ 2) +
          (P_s / P_t) * (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_t) := by rfl

/-- Unnormalized `R̄_{c,k}^{bs}` lower bound from the earlier draft omitting `P_s / P_t` on the
`f_c` signal and error-covariance terms (corrected in `arXiv:2309.06325v4` Eq. (20), line 464). -/
noncomputable def printedRateCommonTuLb {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) : ℝ :=
  Real.logb 2 (1 + ‖star z_hat_k ⬝ᵥ f_c‖ ^ 2 /
    ((∑ j : Fin K_t, (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
      hermitianQuadForm Φ_sat_k f_c +
      (P_s / P_t) * (∑ i : Fin K_s,
        (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
      σ_sq / P_t))

/-- Definitional unfolding of `printedRateCommonTuLb`. -/
theorem printedRateCommonTuLb_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    printedRateCommonTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_c f_p v =
      Real.logb 2 (1 + ‖star z_hat_k ⬝ᵥ f_c‖ ^ 2 /
        ((∑ j : Fin K_t, (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
          hermitianQuadForm Φ_sat_k f_c +
          (P_s / P_t) * (∑ i : Fin K_s,
            (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
          σ_sq / P_t)) := by rfl

/-- Counterexample for unnormalized `SINR_{c,k}^{bs}` and `R̄_{c,k}^{bs}` omitting `P_s / P_t`
(whereas `arXiv:2309.06325v4` Eqs. (12) and (20) normalize by `P_s`):
(i) `printedSinrCommonTu = sinrCommonTu` and `printedRateCommonTuLb = rateCommonTuLb` whenever
`P_s = P_t ≠ 0`, and (ii) for `P_s = 2, P_t = 1, σ² = 1` on `K_s = K_t = 1, M = N = Fin 1`, the
unnormalized formulas underestimate the physical Eq. (10) signal-power SINR (`1 ≠ 2`) and rate
(`1 ≠ log₂ 3`). -/
theorem counterexample_printed_sinrCommonTu_and_rateCommonTuLb :
    (∀ {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ} {P σ_sq : ℝ} (_ : P ≠ 0)
        (h_k : N → ℂ) (z_k : M → ℂ) (Φ_bs : Matrix N N ℂ) (Φ_sat : Matrix M M ℂ)
        (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ),
      printedSinrCommonTu P P σ_sq h_k z_k f_c f_p v = sinrCommonTu P P σ_sq h_k z_k f_c f_p v ∧
      printedRateCommonTuLb P P σ_sq h_k Φ_bs z_k Φ_sat f_c f_p v =
        rateCommonTuLb P P σ_sq h_k Φ_bs z_k Φ_sat f_c f_p v) ∧
    (let z : Fin 1 → ℂ := ![1];
     let h : Fin 1 → ℂ := ![1];
     let f_c : Fin 1 → ℂ := ![1];
     let f_p : Fin 1 → Fin 1 → ℂ := fun _ ↦ 0;
     let v : Fin 1 → Fin 1 → ℂ := fun _ ↦ 0;
     printedSinrCommonTu 2 1 1 h z f_c f_p v = 1 ∧
     sinrCommonTu 2 1 1 h z f_c f_p v = 2 ∧
     printedSinrCommonTu 2 1 1 h z f_c f_p v ≠ sinrCommonTu 2 1 1 h z f_c f_p v ∧
     printedRateCommonTuLb 2 1 1 h 0 z 0 f_c f_p v = 1 ∧
     rateCommonTuLb 2 1 1 h 0 z 0 f_c f_p v = Real.logb 2 3 ∧
     printedRateCommonTuLb 2 1 1 h 0 z 0 f_c f_p v ≠
       rateCommonTuLb 2 1 1 h 0 z 0 f_c f_p v) := by
  refine ⟨fun {M N _ _ K_s K_t P σ_sq} hP h_k z_k Φ_bs Φ_sat f_c f_p v ↦ ?_, ?_⟩
  · simp [printedSinrCommonTu_def, sinrCommonTu_def, printedRateCommonTuLb_def, rateCommonTuLb_def,
      div_self hP]
  · dsimp only
    have hps : printedSinrCommonTu (K_s := 1) (K_t := 1) 2 1 1 ![1] ![1] ![1] (fun _ ↦ 0)
        (fun _ ↦ 0) = 1 := by
      simp [printedSinrCommonTu_def, dotProduct]
    have hrs : sinrCommonTu (K_s := 1) (K_t := 1) 2 1 1 ![1] ![1] ![1] (fun _ ↦ 0)
        (fun _ ↦ 0) = 2 := by
      simp [sinrCommonTu_def, dotProduct]
    have hpr : printedRateCommonTuLb (K_s := 1) (K_t := 1) 2 1 1 ![1] 0 ![1] 0 ![1] (fun _ ↦ 0)
        (fun _ ↦ 0) = 1 := by
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, printedRateCommonTuLb_def, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Pi.star_apply,
        Matrix.cons_val_fin_one, star_one, mul_one, Finset.sum_const, Finset.card_singleton,
        one_smul, norm_one, one_pow, Pi.zero_apply, mul_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hermitianQuadForm_apply_zero,
        add_zero, hermitianQuadForm_zero, div_one, one_ne_zero, div_self, zero_add]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    have hrr : rateCommonTuLb (K_s := 1) (K_t := 1) 2 1 1 ![1] 0 ![1] 0 ![1] (fun _ ↦ 0)
        (fun _ ↦ 0) = Real.logb 2 3 := by
      simp [rateCommonTuLb_def, dotProduct]
      norm_num
    have hne : (1 : ℝ) ≠ Real.logb 2 3 :=
      ((Real.logb_self_eq_one one_lt_two).symm.trans_lt
        (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num))).ne
    exact ⟨hps, hrs, by linarith, hpr, hrr, fun heq ↦ hne (hpr.symm.trans (heq.trans hrr))⟩

/-- Printed Eq. (27) inline `S_{c,k}^{bs}` matrix (`main.tex` line 596) omitting `P_s / P_t`
(under `P_t`-normalization). -/
def printedMatScBs {M : Type*} (K_s : ℕ) (z_hat_k : M → ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
      (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
    Matrix.vecMulVec z_hat_k (star z_hat_k)

/-- Definitional unfolding of `printedMatScBs`. -/
theorem printedMatScBs_def {M : Type*} (K_s : ℕ) (z_hat_k : M → ℂ) :
    printedMatScBs K_s z_hat_k =
      Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
          (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
        Matrix.vecMulVec z_hat_k (star z_hat_k) := by rfl

/-- Printed Eq. (27) inline `C_{c,k}^{bs}` matrix (`main.tex` line 596) omitting `P_s / P_t`
(under `P_t`-normalization). -/
def printedMatCcBs {M : Type*} (K_s : ℕ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  (1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
      (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k) -
    printedMatScBs K_s z_hat_k

/-- Definitional unfolding of `printedMatCcBs`. -/
theorem printedMatCcBs_def {M : Type*} (K_s : ℕ) (z_hat_k : M → ℂ)
    (Φ_sat_k : Matrix M M ℂ) :
    printedMatCcBs K_s z_hat_k Φ_sat_k =
      (1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
          (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k) -
        printedMatScBs K_s z_hat_k := by rfl

/-- Printed `U_{c,k}^{bs} = I_{K_t} ⊗ (ĥ_k ĥ_kᴴ + Φ_k^{bs}) + (σ² / P_s) I_{N K_t}` from
`arXiv:2309.06325v4` Eq. (27) (`main.tex` line 596), which puts `σ² / P_s` on noise while omitting
`P_t / P_s` on the terrestrial covariance `I_{K_t} ⊗ (ĥ_k ĥ_kᴴ + Φ_k^{bs})`. -/
noncomputable def printedMatUcBsV4 {N : Type*} [DecidableEq N] (K_t : ℕ) (P_s σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) : Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  (1 : Matrix (Fin K_t) (Fin K_t) ℂ) ⊗ₖ (Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k) +
    ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix (Fin K_t × N) (Fin K_t × N) ℂ)

/-- Definitional unfolding of `printedMatUcBsV4`. -/
theorem printedMatUcBsV4_def {N : Type*} [DecidableEq N] (K_t : ℕ) (P_s σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) :
    printedMatUcBsV4 K_t P_s σ_sq h_hat_k Φ_bs_k =
      (1 : Matrix (Fin K_t) (Fin K_t) ℂ) ⊗ₖ (Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k) +
        ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix (Fin K_t × N) (Fin K_t × N) ℂ) := by rfl

/-- Literally evaluated `arXiv:2309.06325v4` Eq. (27) (lines 594–596)
using the printed `v4` matrices `printedMatUcBsV4`, `printedMatScBs`, and `printedMatCcBs`. -/
noncomputable def printedStackedRateCommonTuV4 {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {K_s K_t : ℕ} (P_s σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) : ℝ :=
  Real.logb 2
    ((hermitianQuadForm (printedMatUcBsV4 K_t P_s σ_sq h_hat_k Φ_bs_k) v_bar +
        hermitianQuadForm
          (printedMatScBs K_s z_hat_k + printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar) /
      (hermitianQuadForm (printedMatUcBsV4 K_t P_s σ_sq h_hat_k Φ_bs_k) v_bar +
        hermitianQuadForm (printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar))

/-- Definitional unfolding of `printedStackedRateCommonTuV4`. -/
theorem printedStackedRateCommonTuV4_def {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {K_s K_t : ℕ} (P_s σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) :
    printedStackedRateCommonTuV4 P_s σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_bar v_bar =
      Real.logb 2
        ((hermitianQuadForm (printedMatUcBsV4 K_t P_s σ_sq h_hat_k Φ_bs_k) v_bar +
            hermitianQuadForm
              (printedMatScBs K_s z_hat_k + printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar) /
          (hermitianQuadForm (printedMatUcBsV4 K_t P_s σ_sq h_hat_k Φ_bs_k) v_bar +
            hermitianQuadForm (printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar)) := by rfl

/-- Exact errata counterexample for `arXiv:2309.06325v4` Eq. (27) (lines 594–596):
(i) `printedMatUcBsV4 = matUcBs`, `printedMatScBs = matScBs`, `printedMatCcBs = matCcBs`, and
`printedStackedRateCommonTuV4 = stackedRateCommonTu` whenever `P_s = P_t ≠ 0`, and
(ii) on `K_s = 1, K_t = 1, M = Fin 1, N = Fin 1, P_s = 2, P_t = 1, σ² = 1`, `h_hat = ![1]`,
`z_hat = ![1]`, `Φ_bs = 0`, `Φ_sat = 0`, `f_c = ![1/√2]`, `f_p = ![1/√2]`, `v = ![1]`, literal
`v4` Eq. (27) gives `log₂(5/4)`, differing from `v4` Eq. (20) (`rateCommonTuLb`, `log₂(4/3)`). -/
theorem counterexample_printed_v4_matUcBs_mismatch :
    (∀ {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N] {K_s K_t : ℕ} {P σ_sq : ℝ}
        (_ : P ≠ 0) (h_k : N → ℂ) (Φ_bs : Matrix N N ℂ) (z_k : M → ℂ) (Φ_sat : Matrix M M ℂ)
        (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ),
      printedMatUcBsV4 K_t P σ_sq h_k Φ_bs = matUcBs K_t P σ_sq h_k Φ_bs ∧
      printedMatScBs K_s z_k = matScBs K_s P P z_k ∧
      printedMatCcBs K_s z_k Φ_sat = matCcBs K_s P P z_k Φ_sat ∧
      printedStackedRateCommonTuV4 P σ_sq h_k Φ_bs z_k Φ_sat f_bar v_bar =
        stackedRateCommonTu P P σ_sq h_k Φ_bs z_k Φ_sat f_bar v_bar) ∧
    (let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ);
     let f_c : Fin 1 → ℂ := ![c];
     let f_p : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![c];
     let v : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![(1 : ℂ)];
     let f_bar : Fin (1 + 1) × Fin 1 → ℂ := stackPrecoderSat f_c f_p;
     let v_bar : Fin 1 × Fin 1 → ℂ := stackPrecoderBs v;
     normSqVec f_bar = 1 ∧
     normSqVec v_bar = 1 ∧
     printedStackedRateCommonTuV4 2 1 ![1] 0 ![1] 0 f_bar v_bar = Real.logb 2 (5 / 4) ∧
     rateCommonTuLb 2 1 1 ![1] 0 ![1] 0 f_c f_p v = Real.logb 2 (4 / 3) ∧
     printedStackedRateCommonTuV4 2 1 ![1] 0 ![1] 0 f_bar v_bar ≠
       rateCommonTuLb 2 1 1 ![1] 0 ![1] 0 f_c f_p v) := by
  refine ⟨fun {M N _ _ _ K_s K_t P σ_sq} hP h_k Φ_bs z_k Φ_sat f_bar v_bar ↦ ?_, ?_⟩
  · have hUc : printedMatUcBsV4 K_t P σ_sq h_k Φ_bs = matUcBs K_t P σ_sq h_k Φ_bs := by
      simp [printedMatUcBsV4_def, matUcBs_def]
    have hSc : printedMatScBs K_s z_k = matScBs K_s P P z_k := by
      simp [printedMatScBs_def, matScBs_def, div_self hP]
    have hCc : printedMatCcBs K_s z_k Φ_sat = matCcBs K_s P P z_k Φ_sat := by
      simp [printedMatCcBs_def, matCcBs_def, div_self hP, hSc]
    exact ⟨hUc, hSc, hCc, by
      simp [printedStackedRateCommonTuV4_def, stackedRateCommonTu_def, hUc, hSc, hCc]⟩
  · dsimp only
    let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let f_c : Fin 1 → ℂ := ![c]
    let f_p : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![c]
    let v : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![(1 : ℂ)]
    let f_bar : Fin (1 + 1) × Fin 1 → ℂ := stackPrecoderSat f_c f_p
    let v_bar : Fin 1 × Fin 1 → ℂ := stackPrecoderBs v
    have hc2 : ‖c‖ ^ 2 = 1 / 2 := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hf1 : normSqVec f_bar = 1 := by
      dsimp [f_bar, f_c, f_p]
      rw [normSqVec_stackPrecoderSat]
      simp only [Fin.sum_univ_one, normSqVec_def, Matrix.cons_val_fin_one, hc2]; norm_num
    have hv1 : normSqVec v_bar = 1 := by
      dsimp [v_bar, v]
      rw [normSqVec_stackPrecoderBs, Fin.sum_univ_one, normSqVec_def]; simp
    have hdot_v1 : ‖star (![(1 : ℂ)] : Fin 1 → ℂ) ⬝ᵥ v 0‖ ^ 2 = 1 := by simp [v, dotProduct]
    have hUc : hermitianQuadForm (printedMatUcBsV4 1 2 1 ![1] 0) v_bar = 3 / 2 := by
      dsimp [v_bar]
      rw [printedMatUcBsV4_def, one_kronecker_eq_streamBlockDiag, hermitianQuadForm_add,
        hermitianQuadForm_streamBlockDiag, Fin.sum_univ_one, hermitianQuadForm_ofReal_smul,
        hermitianQuadForm_one, hv1, hermitianQuadForm_add, hermitianQuadForm_vecMulVec_self_star,
        hermitianQuadForm_zero]
      have hv0 : (fun i ↦ stackPrecoderBs v (0, i)) = v 0 := funext (stackPrecoderBs_apply v 0)
      rw [hv0, hdot_v1]; norm_num
    have hdot_fc : ‖star (![(1 : ℂ)] : Fin 1 → ℂ) ⬝ᵥ f_c‖ ^ 2 = 1 / 2 := by
      simp [f_c, dotProduct, hc2]
    have hTot : hermitianQuadForm
        (printedMatScBs 1 ![1] + printedMatCcBs 1 ![1] 0) f_bar = 1 := by
      have hmat : printedMatScBs 1 (![(1 : ℂ)] : Fin 1 → ℂ) +
          printedMatCcBs 1 (![(1 : ℂ)] : Fin 1 → ℂ) 0 =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            Matrix.vecMulVec (![(1 : ℂ)] : Fin 1 → ℂ) (star ![1]) := by
        rw [printedMatCcBs_def, add_zero, add_sub_cancel]
      rw [hmat, one_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      have h0 : (fun m ↦ f_bar (0, m)) = f_c := funext (stackPrecoderSat_zero f_c f_p)
      have h1 : (fun m ↦ f_bar (Fin.succ 0, m)) = f_p 0 :=
        funext (stackPrecoderSat_succ f_c f_p 0)
      rw [h0, h1]; simp_rw [hermitianQuadForm_vecMulVec_self_star]
      rw [hdot_fc]; norm_num
    have hSc : hermitianQuadForm (printedMatScBs 1 ![1]) f_bar = 1 / 2 := by
      dsimp [f_bar]
      rw [printedMatScBs_def, single_vecMulVec_kronecker_eq_streamBlockDiag,
        hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [↓reduceIte, Fin.succ_ne_zero, hermitianQuadForm_zero, add_zero,
        stackPrecoderSat_zero, hermitianQuadForm_vecMulVec_self_star, hdot_fc]
    have hCc : hermitianQuadForm (printedMatCcBs 1 ![1] 0) f_bar = 1 / 2 := by
      have hadd := hermitianQuadForm_add (printedMatScBs 1 (![(1 : ℂ)] : Fin 1 → ℂ))
        (printedMatCcBs 1 (![(1 : ℂ)] : Fin 1 → ℂ) 0) f_bar
      linarith
    have hst :
        printedStackedRateCommonTuV4 2 1 ![1] 0 ![1] 0 f_bar v_bar = Real.logb 2 (5 / 4) := by
      rw [printedStackedRateCommonTuV4_def, hUc, hTot, hCc]; norm_num
    have htr : rateCommonTuLb 2 1 1 ![1] 0 ![1] 0 f_c f_p v = Real.logb 2 (4 / 3) := by
      rw [rateCommonTuLb_def, Fin.sum_univ_one, Fin.sum_univ_one, hdot_fc, hdot_v1,
        hermitianQuadForm_zero]
      simp only [hermitianQuadForm_zero, add_zero]; norm_num
    have hne : Real.logb 2 (5 / 4) ≠ Real.logb 2 (4 / 3) :=
      (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)).ne
    exact ⟨hf1, hv1, hst, htr, fun h ↦ hne (hst.symm.trans (h.trans htr))⟩

/-- Alternate stacked common-stream TU rate formula using unscaled `S_{c,k}^{bs}`, `C_{c,k}^{bs}`
with `P_t`-normalized `U_{c,k}^{bs}` (`v4` Eq. (27) uses `printedStackedRateCommonTuV4` with
`σ² / P_s` in `U_{c,k}^{bs}`). -/
noncomputable def printedStackedRateCommonTu {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {K_s K_t : ℕ} (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) : ℝ :=
  Real.logb 2
    ((hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
        hermitianQuadForm
          (printedMatScBs K_s z_hat_k + printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar) /
      (hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
        hermitianQuadForm (printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar))

/-- Definitional unfolding of `printedStackedRateCommonTu`. -/
theorem printedStackedRateCommonTu_def {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {K_s K_t : ℕ} (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) :
    printedStackedRateCommonTu P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_bar v_bar =
      Real.logb 2
        ((hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
            hermitianQuadForm
              (printedMatScBs K_s z_hat_k + printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar) /
          (hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
            hermitianQuadForm (printedMatCcBs K_s z_hat_k Φ_sat_k) f_bar)) := by rfl

/-- Errata counterexample for unscaled `S_{c,k}^{bs}` and `C_{c,k}^{bs}` paired with
`P_t`-normalized `U_{c,k}^{bs}` (see `counterexample_printed_v4_matUcBs_mismatch` for `v4` Eq.
(27)):
(i) `printedMatScBs = matScBs`, `printedMatCcBs = matCcBs`, and `printedStackedRateCommonTu =
stackedRateCommonTu` whenever `P_s = P_t ≠ 0`, and
(ii) on `K_s = 1, K_t = 1, M = Fin 1, N = Fin 1, P_s = 2, P_t = 1, σ² = 1`, `h_hat = ![0]`,
`z_hat = ![1]`, `Φ_bs = 0`, `Φ_sat = 0`, `f_c = ![1/√2]`, `f_p = ![1/√2]`, `v = ![1]`,
`printedStackedRateCommonTu` gives `log₂(4/3)`, disagreeing with both repaired `rateCommonTuLb`
(`log₂(3/2)`) and unnormalized `printedRateCommonTuLb` (`log₂(5/4)`). -/
theorem counterexample_printed_matScBs_matCcBs_mismatch :
    (∀ {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N] {K_s K_t : ℕ} {P σ_sq : ℝ}
        (_ : P ≠ 0) (h_k : N → ℂ) (Φ_bs : Matrix N N ℂ) (z_k : M → ℂ) (Φ_sat : Matrix M M ℂ)
        (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ),
      printedMatScBs K_s z_k = matScBs K_s P P z_k ∧
      printedMatCcBs K_s z_k Φ_sat = matCcBs K_s P P z_k Φ_sat ∧
      printedStackedRateCommonTu P σ_sq h_k Φ_bs z_k Φ_sat f_bar v_bar =
        stackedRateCommonTu P P σ_sq h_k Φ_bs z_k Φ_sat f_bar v_bar) ∧
    (let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ);
     let f_c : Fin 1 → ℂ := ![c];
     let f_p : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![c];
     let v : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![(1 : ℂ)];
     let f_bar : Fin (1 + 1) × Fin 1 → ℂ := stackPrecoderSat f_c f_p;
     let v_bar : Fin 1 × Fin 1 → ℂ := stackPrecoderBs v;
     normSqVec f_bar = 1 ∧
     normSqVec v_bar = 1 ∧
     printedStackedRateCommonTu 1 1 ![0] 0 ![1] 0 f_bar v_bar = Real.logb 2 (4 / 3) ∧
     rateCommonTuLb 2 1 1 ![0] 0 ![1] 0 f_c f_p v = Real.logb 2 (3 / 2) ∧
     printedRateCommonTuLb 2 1 1 ![0] 0 ![1] 0 f_c f_p v = Real.logb 2 (5 / 4) ∧
     printedStackedRateCommonTu 1 1 ![0] 0 ![1] 0 f_bar v_bar ≠
       rateCommonTuLb 2 1 1 ![0] 0 ![1] 0 f_c f_p v ∧
     printedStackedRateCommonTu 1 1 ![0] 0 ![1] 0 f_bar v_bar ≠
       printedRateCommonTuLb 2 1 1 ![0] 0 ![1] 0 f_c f_p v) := by
  refine ⟨fun {M N _ _ _ K_s K_t P σ_sq} hP h_k Φ_bs z_k Φ_sat f_bar v_bar ↦ ?_, ?_⟩
  · have hSc : printedMatScBs K_s z_k = matScBs K_s P P z_k := by
      simp [printedMatScBs_def, matScBs_def, div_self hP]
    have hCc : printedMatCcBs K_s z_k Φ_sat = matCcBs K_s P P z_k Φ_sat := by
      simp [printedMatCcBs_def, matCcBs_def, div_self hP, hSc]
    exact ⟨hSc, hCc, by simp [printedStackedRateCommonTu_def, stackedRateCommonTu_def, hSc, hCc]⟩
  · dsimp only
    let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let f_c : Fin 1 → ℂ := ![c]
    let f_p : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![c]
    let v : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![(1 : ℂ)]
    let f_bar : Fin (1 + 1) × Fin 1 → ℂ := stackPrecoderSat f_c f_p
    let v_bar : Fin 1 × Fin 1 → ℂ := stackPrecoderBs v
    have hc2 : ‖c‖ ^ 2 = 1 / 2 := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hf1 : normSqVec f_bar = 1 := by
      dsimp [f_bar, f_c, f_p]
      rw [normSqVec_stackPrecoderSat]
      simp only [Fin.sum_univ_one, normSqVec_def, Matrix.cons_val_fin_one, hc2]
      norm_num
    have hv1 : normSqVec v_bar = 1 := by
      dsimp [v_bar, v]
      rw [normSqVec_stackPrecoderBs]
      simp [normSqVec_def]
    have hUc : hermitianQuadForm (matUcBs 1 1 1 ![0] 0) v_bar = 1 := by
      dsimp [v_bar, v]
      rw [matUcBs_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_one]
      rw [hermitianQuadForm_add, hermitianQuadForm_add, hermitianQuadForm_vecMulVec_self_star,
        hermitianQuadForm_zero, hermitianQuadForm_ofReal_smul, hermitianQuadForm_one]
      simp [normSqVec_def, dotProduct]
    have hdot_fc : ‖star (![(1 : ℂ)] : Fin 1 → ℂ) ⬝ᵥ f_c‖ ^ 2 = 1 / 2 := by
      simp [f_c, dotProduct, hc2]
    have hdot_fp : ‖star (![(1 : ℂ)] : Fin 1 → ℂ) ⬝ᵥ f_p 0‖ ^ 2 = 1 / 2 := by
      simp [f_p, dotProduct, hc2]
    have hSc : hermitianQuadForm (printedMatScBs 1 ![1]) f_bar = 1 / 2 := by
      dsimp [f_bar]
      rw [printedMatScBs_def, single_vecMulVec_kronecker_eq_streamBlockDiag,
        hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [↓reduceIte, Fin.succ_ne_zero, hermitianQuadForm_zero, add_zero,
        stackPrecoderSat_zero]
      rw [hermitianQuadForm_vecMulVec_self_star, hdot_fc]
    have hTot : hermitianQuadForm
        (printedMatScBs 1 ![1] + printedMatCcBs 1 ![1] 0) f_bar = 1 := by
      have hmat : printedMatScBs 1 (![(1 : ℂ)] : Fin 1 → ℂ) +
          printedMatCcBs 1 (![(1 : ℂ)] : Fin 1 → ℂ) 0 =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            Matrix.vecMulVec (![(1 : ℂ)] : Fin 1 → ℂ) (star ![1]) := by
        rw [printedMatCcBs_def, add_zero, add_sub_cancel]
      rw [hmat, one_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      dsimp [f_bar]
      have h0 : (fun m ↦ stackPrecoderSat f_c f_p (0, m)) = f_c := by
        funext m; exact stackPrecoderSat_zero f_c f_p m
      have h1 : (fun m ↦ stackPrecoderSat f_c f_p (1, m)) = f_p 0 := by
        funext m; exact stackPrecoderSat_succ f_c f_p 0 m
      rw [h0, h1, hermitianQuadForm_vecMulVec_self_star, hdot_fc]
      norm_num
    have hCc : hermitianQuadForm (printedMatCcBs 1 ![1] 0) f_bar = 1 / 2 := by
      have hadd := hermitianQuadForm_add (printedMatScBs 1 (![(1 : ℂ)] : Fin 1 → ℂ))
        (printedMatCcBs 1 (![(1 : ℂ)] : Fin 1 → ℂ) 0) f_bar
      linarith
    have hst : printedStackedRateCommonTu 1 1 ![0] 0 ![1] 0 f_bar v_bar = Real.logb 2 (4 / 3) := by
      rw [printedStackedRateCommonTu_def, hUc, hTot, hCc]
      norm_num
    have hdot_v0 : ‖star (![(0 : ℂ)] : Fin 1 → ℂ) ⬝ᵥ v 0‖ ^ 2 = 0 := by simp [dotProduct]
    have htr : rateCommonTuLb 2 1 1 ![0] 0 ![1] 0 f_c f_p v = Real.logb 2 (3 / 2) := by
      rw [rateCommonTuLb_def, Fin.sum_univ_one, Fin.sum_univ_one, hdot_fc, hdot_v0,
        hermitianQuadForm_zero]
      norm_num
    have hpr : printedRateCommonTuLb 2 1 1 ![0] 0 ![1] 0 f_c f_p v = Real.logb 2 (5 / 4) := by
      rw [printedRateCommonTuLb_def, Fin.sum_univ_one, Fin.sum_univ_one, hdot_fc, hdot_v0,
        hermitianQuadForm_zero]
      norm_num
    have hne1 : Real.logb 2 (4 / 3) ≠ Real.logb 2 (3 / 2) :=
      (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)).ne
    have hne2 : Real.logb 2 (4 / 3) ≠ Real.logb 2 (5 / 4) :=
      (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)).ne'
    exact ⟨hf1, hv1, hst, htr, hpr, fun h ↦ hne1 (hst.symm.trans (h.trans htr)),
      fun h ↦ hne2 (hst.symm.trans (h.trans hpr))⟩

/-! ### 4. Joint Non-Degenerate Witness (`K_s = 2, K_t = 2, M = Fin 2, N = Fin 2`) -/

/-- Joint non-degenerate intended-domain witness verifying simultaneous satisfiability across the
full STIN Rate-Splitting pipeline (`P₁`, `P₂`, `P₃`, Lemma 1, Section IV-C blockwise inversion,
and `STIN-GPI`) on a 2-SU / 2-TU STIN with partial satellite interference (`K_t^{int} = {0}` so
`K^{sat} = 3 < 4`), 2-element antenna arrays (`M = Fin 2`, `N = Fin 2`), asymmetric powers
(`P_s = 4 ≠ 2 = P_t`), strictly positive CSIT error covariances (`(1 / 4 : ℂ) • 1`), and
iterated `STIN-GPI` trajectories remaining on the unit sphere with positive desired-signal quadratic
forms. -/
theorem stin_joint_nondegenerate_witness :
    let K_t_int : Finset (Fin 2) := {0};
    let hDec : (commonDecoderFinset (K_s := 2) K_t_int).Nonempty :=
      ⟨Sum.inr 0, by simp [commonDecoderFinset_def]⟩;
    let P_s : ℝ := 4;
    let P_t : ℝ := 2;
    let σ_sq : ℝ := 1;
    let μ : ℝ := 1;
    let ε_hat : ℝ := 1;
    let ε : Fin 2 → ℝ := ![1, 1];
    let ω : Fin 2 → ℝ := ![1, 1];
    let g_hat : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ];
    let z_hat : Fin 2 → Fin 2 → ℂ := ![ ![1, 1], 0 ];
    let h_hat : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ];
    let cov2 : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ);
    let Ψ_sat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ cov2;
    let Φ_sat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![cov2, 0];
    let Φ_bs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ cov2;
    let f₀ := mrtSatPrecoder K_t_int g_hat z_hat;
    let v₀ := mrtBsPrecoder h_hat;
    satCoverageUsers K_t_int 2 = 3 ∧
      totalUsers 2 2 = 4 ∧
      (∀ u, (Ψ_sat u).PosSemidef) ∧
      (∀ j, (Φ_sat j).PosSemidef) ∧
      (∀ k, (Φ_bs k).PosSemidef) ∧
      normSqVec f₀ = 1 ∧
      normSqVec v₀ = 1 ∧
      (∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k) v₀) ∧
      (∀ t : ℕ, normSqVec
        (stinGpiSatIter K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f₀ t) = 1) ∧
      (∀ t : ℕ, normSqVec (stinGpiBsIter P_t σ_sq h_hat Φ_bs v₀ t) = 1) ∧
      distributedSatObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f₀ ≤
        stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f₀ ∧
      |stinProblemP3Obj K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
            f₀ v₀ -
          distributedObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
            f₀ v₀| ≤
        μ * Real.log 3 ∧
      (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f₀).PosDef ∧
      (stinP3MatD P_t σ_sq h_hat Φ_bs v₀).PosDef ∧
      (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f₀)⁻¹ =
        streamBlockDiag (fun s ↦
          (stinP3MatBBlock K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f₀ s)⁻¹) ∧
      (stinP3MatD P_t σ_sq h_hat Φ_bs v₀)⁻¹ =
        streamBlockDiag (fun j ↦ (stinP3MatDBlock P_t σ_sq h_hat Φ_bs v₀ j)⁻¹) ∧
      (stinGpiSatStep K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f₀ = f₀ ↔
        ∃ ν : ℝ, ∀ h,
          fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat)
            f₀ h = ν * fderiv ℝ normSqVec f₀ h) ∧
      (stinGpiBsStep P_t σ_sq h_hat Φ_bs v₀ = v₀ ↔
        ∃ ν : ℝ, ∀ h, fderiv ℝ (stinBsObjP3 P_t σ_sq h_hat Φ_bs) v₀ h =
          ν * fderiv ℝ normSqVec v₀ h) ∧
      stackedSumRate K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f₀ v₀ =
        sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
          (fun m ↦ f₀ (0, m)) (fun u m ↦ f₀ (u.succ, m)) (fun k n ↦ v₀ (k, n)) := by
  intro K_t_int hDec P_s P_t σ_sq μ ε_hat ε ω g_hat z_hat h_hat cov2 Ψ_sat Φ_sat Φ_bs f₀ v₀
  have hcov_psd : cov2.PosSemidef :=
    (Matrix.PosDef.one (R := ℂ) (n := Fin 2)).posSemidef.smul
      (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hΨ : ∀ u, (Ψ_sat u).PosSemidef := fun _ ↦ hcov_psd
  have hΦ_sat : ∀ j, (Φ_sat j).PosSemidef := fun j ↦ by
    fin_cases j <;> [exact hcov_psd; exact Matrix.PosSemidef.zero]
  have hΦ_bs : ∀ k, (Φ_bs k).PosSemidef := fun _ ↦ hcov_psd
  have hg_ne : ∀ u, g_hat u ≠ 0 := fun u h0 ↦ by
    fin_cases u <;> [simpa [g_hat] using congrFun h0 0; simpa [g_hat] using congrFun h0 1]
  have hh_ne : ∀ k, h_hat k ≠ 0 := fun k h0 ↦ by
    fin_cases k <;> [simpa [h_hat] using congrFun h0 0; simpa [h_hat] using congrFun h0 1]
  have hf₀_norm : normSqVec f₀ = 1 := normSqVec_mrtSatPrecoder K_t_int z_hat ⟨0, hg_ne 0⟩
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hf₀_norm; norm_num at hf₀_norm
  have hv₀_norm : normSqVec v₀ = 1 := normSqVec_mrtBsPrecoder ⟨0, hh_ne 0⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hv₀_norm; norm_num at hv₀_norm
  have hvS : ∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k) v₀ :=
    fun k ↦ pos_bsNum_mrtBsPrecoder (hh_ne k)
  have hε : ∀ j, 0 < ε j := fun j ↦ by fin_cases j <;> norm_num [ε]
  have hω : ∀ k, 0 < ω k := fun k ↦ by fin_cases k <;> norm_num [ω]
  have hcov_card : satCoverageUsers K_t_int 2 = 3 := by simp [K_t_int]
  have hf_stack : stackPrecoderSat (fun m ↦ f₀ (0, m)) (fun u m ↦ f₀ (u.succ, m)) = f₀ := by
    ext ⟨s, m⟩
    exact Fin.cases (stackPrecoderSat_zero _ _ m) (fun u ↦ stackPrecoderSat_succ _ _ u m) s
  have hv_stack : stackPrecoderBs (fun k n ↦ v₀ (k, n)) = v₀ := by
    ext ⟨k, n⟩; exact stackPrecoderBs_apply _ k n
  refine ⟨hcov_card, totalUsers_def 2 2, hΨ, hΦ_sat, hΦ_bs, hf₀_norm, hv₀_norm, hvS, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact normSqVec_stinGpiSatIter (by decide) K_t_int (by norm_num) (by norm_num) (by norm_num)
      μ ε_hat hε hω g_hat hΨ z_hat hΦ_sat hf₀_norm
  · exact fun t ↦ (normSqVec_stinGpiBsIter (by decide) (by norm_num) (by norm_num) hh_ne hΦ_bs
      t).1
  · exact distributedSatObjP2_le_stinSatObjP3 (by decide) K_t_int hDec (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ε_hat hε ω g_hat hΨ z_hat hΦ_sat hf₀_ne
  · have hcov_real : (satCoverageUsers K_t_int 2 : ℝ) = 3 := by rw [hcov_card]; norm_num
    rw [← hcov_real]
    exact abs_stinProblemP3Obj_sub_distributedObjP2_le (by decide) K_t_int hDec (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ε_hat hε ω g_hat hΨ z_hat hΦ_sat h_hat Φ_bs
      hf₀_ne v₀
  · exact posDef_stinP3MatB (by decide) K_t_int (by norm_num) (by norm_num) (by norm_num) μ hε
      hω g_hat hΨ z_hat hΦ_sat hf₀_ne
  · exact posDef_stinP3MatD (by decide) (by norm_num) (by norm_num) h_hat hΦ_bs hv₀_ne
  · exact inv_stinP3MatB_eq_streamBlockDiag (by decide) K_t_int (by norm_num) (by norm_num)
      (by norm_num) μ hε hω g_hat hΨ z_hat hΦ_sat hf₀_ne
  · exact inv_stinP3MatD_eq_streamBlockDiag (by decide) (by norm_num) (by norm_num) h_hat hΦ_bs
      hv₀_ne
  · exact stinGpiSatStep_fixed_iff_sphereKKT (by decide) K_t_int (by norm_num) (by norm_num)
      (by norm_num) one_ne_zero ε_hat hε hω g_hat hΨ z_hat hΦ_sat hf₀_norm
  · exact stinGpiBsStep_fixed_iff_sphereKKT (by decide) (by norm_num) (by norm_num) h_hat hΦ_bs
      hv₀_norm hvS
  · conv_lhs => rw [← hf_stack, ← hv_stack]
    exact stackedSumRate_eq_sumRateLbP1 K_t_int hDec (by norm_num) (by norm_num) (by norm_num)
      g_hat hΨ z_hat hΦ_sat h_hat hΦ_bs _ _ _ (by rw [hf_stack]; exact hf₀_norm)
      (by rw [hv_stack]; exact hv₀_norm)

end Papers.arxiv_2309_06325
