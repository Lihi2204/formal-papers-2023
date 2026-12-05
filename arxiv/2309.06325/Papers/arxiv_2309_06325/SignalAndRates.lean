module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v1),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2309_06325.BlockDiagonal
public import Papers.arxiv_2309_06325.StackedDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transmit Power, Jensen Spectral Efficiency Bounds, and Stacked Rayleigh Equivalence

Mathematical properties of the 1-layer Rate-Splitting (RS) transmit/receive signal model,
MeasureTheory Jensen proofs of all four imperfect-CSIT spectral efficiency lower bounds, joint
radial monotonicity of Problem `P₁`, `streamBlockDiag` representations and positive-(semi)definite
structure of all ten constituent Rayleigh matrices, exact unit-sphere equivalence between Problem
`P₁` and Section III-A stacked Rayleigh rates, and compiling counterexamples for the printed Eq.
(41) and Eq. (44) matrix discrepancies in `arXiv:2309.06325v1` under standard Lean axioms.

## Main declarations

- **Transmit power & signal decomposition**: `normSqVec_stackPrecoderSat`,
  `normSqVec_stackPrecoderBs`, `txPower_sat_eq`, `txPower_sat_le_iff`, `txPower_bs_eq`,
  `txPower_bs_le_iff`, `rxSignalTu_imperfect_decomp`, `rxSignalSu_imperfect_decomp`,
  `commonDecoderFinset_card`
- **Convexity & Jensen bounds**: `convexOn_logb_one_add_div`,
  `integral_norm_sq_dotProduct_add_error`, `rateCommonTuLb_le_expectation`,
  `rateCommonSuLb_le_expectation`, `ratePrivateTuLb_le_expectation`,
  `ratePrivateSuLb_le_expectation`
- **Radial monotonicity & block-diagonal matrices**: `sumRateLbP1_mono_joint_scale`,
  `hermitianQuadForm_streamBlockDiag`, `*_eq_streamBlockDiag` / `isHermitian_*` / `posSemidef_*`
  for all ten `mat*`, and `posDef_matUcBs`, `posDef_matUcSat`, `posDef_matUpBs`, `posDef_matUpSat`
- **Rayleigh equivalence & errata**: `stackedRateCommonTu_eq_rateCommonTuLb`,
  `stackedRateCommonSu_eq_rateCommonSuLb`, `stackedRatePrivateTu_eq_ratePrivateTuLb`,
  `stackedRatePrivateSu_eq_ratePrivateSuLb`, `stackedSumRate_eq_sumRateLbP1`, `printedMatCpBs`,
  `counterexample_printed_matCpBs_not_posSemidef_and_mismatch`, `printedMatUpSat`,
  `counterexample_printed_matUpSat_singular_and_mismatch`

## Source correspondence

- `main.tex` (`arXiv:2309.06325v1`), Sections II-C, II-D, and III-A
  (lines 337–516).

## Formalization Notes

1. In printed Eq. (41) (`\label{ICI_pri_TU}`, line 494), omitting `P_s / P_t` on the subtracted
   `w₀ w₀ᴴ` block leaves `(P_s / P_t - 1)(ẑ_k ẑ_kᴴ + Φ_k^{sat})` in the SIC-cancelled common block,
   which is non-PSD and nonzero on `f_p = 0` when `P_s < P_t`
   (`counterexample_printed_matCpBs_not_posSemidef_and_mismatch`).
2. In printed Eq. (44) (`\label{IUI_pri_SU}`, lines 503–504), multiplying `(σ² / P_s)` by
   `Blkd[0_M, I_{M K_s}]` zeroes the common-stream noise block, making `U_{p,u}^{sat}` singular and
   mismatching Eq. (27) whenever `f_c ≠ 0`
   (`counterexample_printed_matUpSat_singular_and_mismatch`).
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix MeasureTheory
open scoped ComplexOrder Kronecker Topology

/-! ### 1. Transmit Power, Stacked Norms & Imperfect-CSIT Signal Decomposition -/

/-- Stacked satellite norm identity `‖f̄‖² = ‖f_c‖² + ∑ i, ‖f_{p,i}‖²`
(line 445, Eqs. (28)–(30)). -/
@[simp] theorem normSqVec_stackPrecoderSat {M : Type*} [Fintype M] {K_s : ℕ}
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    normSqVec (stackPrecoderSat f_c f_p) = normSqVec f_c + ∑ i : Fin K_s, normSqVec (f_p i) := by
  simp only [normSqVec_def, Fintype.sum_prod_type, Fin.sum_univ_succ, stackPrecoderSat_zero,
    stackPrecoderSat_succ]

/-- Stacked terrestrial BS norm identity `‖v̄‖² = ∑ j, ‖v_j‖²` (Eq. (29), line 446). -/
@[simp] theorem normSqVec_stackPrecoderBs {N : Type*} [Fintype N] {K_t : ℕ}
    (v : Fin K_t → N → ℂ) :
    normSqVec (stackPrecoderBs v) = ∑ j : Fin K_t, normSqVec (v j) := by
  simp only [normSqVec_def, Fintype.sum_prod_type, stackPrecoderBs_apply]

private lemma integral_normSqVec_sum_smul {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ]
    [Fintype ι] (μ : Measure Ω) {P : ℝ} (w : κ → ι → ℂ) (s : κ → Ω → ℂ)
    (hInt_sq : ∀ a, Integrable (fun ω ↦ ‖s a ω‖ ^ 2) μ)
    (hInt_cross : ∀ a b, a ≠ b → Integrable (fun ω ↦ s a ω * star (s b ω)) μ)
    (hVar : ∀ a, ∫ ω, ‖s a ω‖ ^ 2 ∂μ = P)
    (hCross : ∀ a b, a ≠ b → ∫ ω, s a ω * star (s b ω) ∂μ = 0) :
    ∫ ω, normSqVec (fun m ↦ ∑ a : κ, s a ω * w a m) ∂μ = P * ∑ a : κ, normSqVec (w a) := by
  classical
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hpt : ∀ m : ι, ∀ ω : Ω, ‖∑ a : κ, s a ω * w a m‖ ^ 2 =
      ∑ a : κ, ∑ b : κ, ((s a ω * star (s b ω)) * (w a m * star (w b m))).re := fun m ω ↦ by
    rw [hsq, star_sum, Finset.sum_mul]; simp only [Finset.mul_sum, star_mul, ← Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hdiag : ∀ (m : ι) (a : κ), (fun ω ↦ ((s a ω * star (s a ω)) * (w a m * star (w a m))).re) =
      fun ω ↦ ‖s a ω‖ ^ 2 * ‖w a m‖ ^ 2 := fun m a ↦ by
    ext ω
    have hx : (s a ω * star (s a ω) : ℂ) = ((‖s a ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hy : (w a m * star (w a m) : ℂ) = ((‖w a m‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hx, hy, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm_int : ∀ m : ι, ∀ a b : κ,
      Integrable (fun ω ↦ ((s a ω * star (s b ω)) * (w a m * star (w b m))).re) μ := fun m a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [hdiag m a]; exact (hInt_sq a).mul_const _
    · exact Complex.reCLM.integrable_comp ((hInt_cross a b hab).mul_const _)
  have hterm_val : ∀ m : ι, ∀ a b : κ,
      ∫ ω, ((s a ω * star (s b ω)) * (w a m * star (w b m))).re ∂μ =
        if a = b then P * ‖w a m‖ ^ 2 else 0 := fun m a b ↦ by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; rw [hdiag m a, integral_mul_const, hVar a]
    · simp only [hab, ↓reduceIte]
      have hint := (hInt_cross a b hab).mul_const (w a m * star (w b m))
      change ∫ ω, Complex.reCLM ((s a ω * star (s b ω)) * (w a m * star (w b m))) ∂μ = 0
      rw [Complex.reCLM.integral_comp_comm hint, integral_mul_const, hCross a b hab, zero_mul,
        Complex.reCLM_apply, Complex.zero_re]
  simp_rw [normSqVec_def, hpt]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ hterm_int m a b]
  have hinner : ∀ m : ι,
      ∫ ω, (∑ a : κ, ∑ b : κ, ((s a ω * star (s b ω)) * (w a m * star (w b m))).re) ∂μ =
        ∑ a : κ, P * ‖w a m‖ ^ 2 := fun m ↦ by
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int m a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hterm_int m a b]
    simp_rw [hterm_val m a]; simp
  simp_rw [hinner, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- Average LEO satellite transmit power identity: for uncorrelated streams of power `P_s`,
`𝔼[‖x^{sat}‖²] = P_s ‖f̄‖²` (Section II-C, line 344). -/
theorem txPower_sat_eq {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] {K_s : ℕ}
    (μ : Measure Ω) {P_s : ℝ} (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (s_c : Ω → ℂ) (s_p : Fin K_s → Ω → ℂ)
    (hs_c_int : Integrable (fun ω ↦ ‖s_c ω‖ ^ 2) μ)
    (hs_p_int : ∀ i, Integrable (fun ω ↦ ‖s_p i ω‖ ^ 2) μ)
    (hcross_cp_int : ∀ i, Integrable (fun ω ↦ s_c ω * star (s_p i ω)) μ)
    (hcross_pp_int : ∀ i j, i ≠ j → Integrable (fun ω ↦ s_p i ω * star (s_p j ω)) μ)
    (hs_c_var : ∫ ω, ‖s_c ω‖ ^ 2 ∂μ = P_s) (hs_p_var : ∀ i, ∫ ω, ‖s_p i ω‖ ^ 2 ∂μ = P_s)
    (hcross_cp : ∀ i, ∫ ω, s_c ω * star (s_p i ω) ∂μ = 0)
    (hcross_pp : ∀ i j, i ≠ j → ∫ ω, s_p i ω * star (s_p j ω) ∂μ = 0) :
    ∫ ω, normSqVec (txSignalSat f_c f_p (s_c ω) (fun i ↦ s_p i ω)) ∂μ =
      P_s * normSqVec (stackPrecoderSat f_c f_p) := by
  let w : Fin (K_s + 1) → M → ℂ := Fin.cases f_c f_p
  let s : Fin (K_s + 1) → Ω → ℂ := Fin.cases s_c s_p
  have htx : ∀ ω : Ω, txSignalSat f_c f_p (s_c ω) (fun i ↦ s_p i ω) =
      fun m ↦ ∑ a : Fin (K_s + 1), s a ω * w a m := fun ω ↦ by
    ext m; simp [txSignalSat_def, Fin.sum_univ_succ, w, s]
  have hconj : ∀ i : Fin K_s, (fun ω ↦ s_p i ω * star (s_c ω)) =
      fun ω ↦ (starRingEnd ℂ) (s_c ω * star (s_p i ω)) := fun i ↦ by
    ext ω
    simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  simp_rw [htx]
  rw [integral_normSqVec_sum_smul μ w s, normSqVec_stackPrecoderSat, Fin.sum_univ_succ]
  · rfl
  · exact Fin.cases hs_c_int hs_p_int
  · intro a b hab; induction a using Fin.cases <;> induction b using Fin.cases with
    | zero => first | exact (hab rfl).elim | exact (by
        change Integrable (fun ω ↦ s_p _ ω * star (s_c ω)) μ; rw [hconj]
        exact RCLike.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
          (hcross_cp_int _))
    | succ j => first | exact hcross_cp_int j | exact hcross_pp_int _ j (hab <| congrArg Fin.succ ·)
  · exact Fin.cases hs_c_var hs_p_var
  · intro a b hab; induction a using Fin.cases <;> induction b using Fin.cases with
    | zero => first | exact (hab rfl).elim | exact (by
        change ∫ ω, s_p _ ω * star (s_c ω) ∂μ = 0
        rw [hconj, integral_conj, hcross_cp _, map_zero])
    | succ j => first | exact hcross_cp j | exact hcross_pp _ j (hab <| congrArg Fin.succ ·)

/-- Satellite average power constraint equivalence: for `0 < P_s`, `𝔼[‖x^{sat}‖²] ≤ P_s` iff
`‖f̄‖² ≤ 1` (Section II-C, line 344). -/
theorem txPower_sat_le_iff {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] {K_s : ℕ}
    (μ : Measure Ω) {P_s : ℝ} (hPs : 0 < P_s) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (s_c : Ω → ℂ) (s_p : Fin K_s → Ω → ℂ)
    (hPow : ∫ ω, normSqVec (txSignalSat f_c f_p (s_c ω) (fun i ↦ s_p i ω)) ∂μ =
      P_s * normSqVec (stackPrecoderSat f_c f_p)) :
    ∫ ω, normSqVec (txSignalSat f_c f_p (s_c ω) (fun i ↦ s_p i ω)) ∂μ ≤ P_s ↔
      normSqVec (stackPrecoderSat f_c f_p) ≤ 1 := by rw [hPow, mul_le_iff_le_one_right hPs]

/-- Average terrestrial BS transmit power identity: for uncorrelated unicast streams of power
`P_t`, `𝔼[‖x^{bs}‖²] = P_t ‖v̄‖²` (Section II-C, line 353). -/
theorem txPower_bs_eq {Ω N : Type*} [MeasurableSpace Ω] [Fintype N] {K_t : ℕ}
    (μ : Measure Ω) {P_t : ℝ} (v : Fin K_t → N → ℂ) (m : Fin K_t → Ω → ℂ)
    (hm_int : ∀ j, Integrable (fun ω ↦ ‖m j ω‖ ^ 2) μ)
    (hcross_int : ∀ i j, i ≠ j → Integrable (fun ω ↦ m i ω * star (m j ω)) μ)
    (hm_var : ∀ j, ∫ ω, ‖m j ω‖ ^ 2 ∂μ = P_t)
    (hcross : ∀ i j, i ≠ j → ∫ ω, m i ω * star (m j ω) ∂μ = 0) :
    ∫ ω, normSqVec (txSignalBs v (fun j ↦ m j ω)) ∂μ = P_t * normSqVec (stackPrecoderBs v) := by
  have htx : ∀ ω : Ω, txSignalBs v (fun j ↦ m j ω) =
      fun n ↦ ∑ j : Fin K_t, m j ω * v j n := fun ω ↦ by ext n; simp [txSignalBs_def]
  simp_rw [htx]
  rw [integral_normSqVec_sum_smul μ v m hm_int hcross_int hm_var hcross, normSqVec_stackPrecoderBs]

/-- Terrestrial BS average power constraint equivalence: for `0 < P_t`, `𝔼[‖x^{bs}‖²] ≤ P_t` iff
`‖v̄‖² ≤ 1` (Section II-C, line 353). -/
theorem txPower_bs_le_iff {Ω N : Type*} [MeasurableSpace Ω] [Fintype N] {K_t : ℕ}
    (μ : Measure Ω) {P_t : ℝ} (hPt : 0 < P_t) (v : Fin K_t → N → ℂ) (m : Fin K_t → Ω → ℂ)
    (hPow : ∫ ω, normSqVec (txSignalBs v (fun j ↦ m j ω)) ∂μ =
      P_t * normSqVec (stackPrecoderBs v)) :
    ∫ ω, normSqVec (txSignalBs v (fun j ↦ m j ω)) ∂μ ≤ P_t ↔
      normSqVec (stackPrecoderBs v) ≤ 1 := by rw [hPow, mul_le_iff_le_one_right hPt]

/-- Imperfect-CSIT decomposition of the received signal at TU `k` into estimated-channel common,
desired private, IUI, ICI, CSIT-error, and thermal noise terms (Eq. `\label{rx_bs_low}`,
lines 399–400). -/
theorem rxSignalTu_imperfect_decomp {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (h_hat_k e_bs_k : N → ℂ) (z_hat_k e_sat_k : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) (s_c : ℂ) (s_p : Fin K_s → ℂ)
    (m : Fin K_t → ℂ) (n_k : ℂ) (k : Fin K_t) :
    rxSignalTu (h_hat_k + e_bs_k) (z_hat_k + e_sat_k) f_c f_p v s_c s_p m n_k =
      (star z_hat_k ⬝ᵥ f_c) * s_c + (star h_hat_k ⬝ᵥ v k) * m k +
      (∑ j ∈ Finset.univ.erase k, (star h_hat_k ⬝ᵥ v j) * m j) +
      (∑ i : Fin K_s, (star z_hat_k ⬝ᵥ f_p i) * s_p i) +
      ((∑ j : Fin K_t, (star e_bs_k ⬝ᵥ v j) * m j) + (star e_sat_k ⬝ᵥ f_c) * s_c +
        (∑ i : Fin K_s, (star e_sat_k ⬝ᵥ f_p i) * s_p i)) + n_k := by
  rw [rxSignalTu_def, txSignalBs_def, txSignalSat_def, star_add, star_add, add_dotProduct,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_sum, dotProduct_sum, dotProduct_sum, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, mul_comm (m _), mul_comm (s_p _)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring

/-- Imperfect-CSIT decomposition of the received signal at SU `u` into estimated-channel common,
desired private, IUI, CSIT-error, and thermal noise terms (Eq. `\label{rx_sat_low}`, line 401). -/
theorem rxSignalSu_imperfect_decomp {M : Type*} [Fintype M] {K_s : ℕ}
    (g_hat_u q_sat_u : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (s_c : ℂ) (s_p : Fin K_s → ℂ) (n_u : ℂ) (u : Fin K_s) :
    rxSignalSu (g_hat_u + q_sat_u) f_c f_p s_c s_p n_u =
      (star g_hat_u ⬝ᵥ f_c) * s_c + (star g_hat_u ⬝ᵥ f_p u) * s_p u +
      (∑ i ∈ Finset.univ.erase u, (star g_hat_u ⬝ᵥ f_p i) * s_p i) +
      ((star q_sat_u ⬝ᵥ f_c) * s_c + ∑ i : Fin K_s, (star q_sat_u ⬝ᵥ f_p i) * s_p i) + n_u := by
  rw [rxSignalSu_def, txSignalSat_def, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_sum, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, mul_comm (s_p _)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; ring

/-- The common-stream decoder index set `commonDecoderFinset K_t_int` has cardinality
`satCoverageUsers K_t_int K_s = |K_t^{int}| + K_s` (Section II-D.1, line 383). -/
@[simp] theorem commonDecoderFinset_card {K_t K_s : ℕ} (K_t_int : Finset (Fin K_t)) :
    (commonDecoderFinset (K_s := K_s) K_t_int).card = satCoverageUsers K_t_int K_s := by
  rw [commonDecoderFinset_def, satCoverageUsers_def, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]; rintro _ h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨k, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨u, _, hu⟩; exact Sum.inl_ne_inr hu.symm

/-! ### 2. MeasureTheory Jensen Proofs for Imperfect-CSIT Spectral Efficiency Lower Bounds -/

/-- Continuity of `x ↦ Real.logb 2 (1 + A / x)` on `[c, ∞)` for `0 < c` and `0 ≤ A`. -/
theorem continuousOn_logb_one_add_div {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ContinuousOn (fun x : ℝ ↦ Real.logb 2 (1 + A / x)) (Set.Ici c) := by
  have hinner : ContinuousOn (fun x : ℝ ↦ 1 + A / x) (Set.Ici c) :=
    continuousOn_const.add
      (continuousOn_const.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le hc hx).ne')
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    fun x hx ↦ (Real.continuousAt_log (Set.mem_Ioi.mp hx).ne').continuousWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ ↦ 1 + A / x) (Set.Ici c) (Set.Ioi 0) := fun x hx ↦
    Set.mem_Ioi.mpr (by have hxpos : 0 < x := lt_of_lt_of_le hc hx; positivity)
  simpa only [Real.logb, Function.comp_def] using (hlog.comp hinner hmaps).div_const (Real.log 2)

/-- Convexity of `x ↦ Real.logb 2 (1 + A / x)` on `[c, ∞)` for `0 < c` and `0 ≤ A`, used in the
MeasureTheory Jensen lower bounds of Eqs. (23)–(27). -/
theorem convexOn_logb_one_add_div {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ConvexOn ℝ (Set.Ici c) (fun x : ℝ ↦ Real.logb 2 (1 + A / x)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici c) (continuousOn_logb_one_add_div hc hA)
    (f' := fun x ↦ ((x + A)⁻¹ - x⁻¹) * (Real.log 2)⁻¹)
    (f'' := fun x ↦ ((x ^ 2)⁻¹ - ((x + A) ^ 2)⁻¹) * (Real.log 2)⁻¹) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans hc hx
    have hxA : 0 < x + A := by linarith
    have hev : (fun y : ℝ ↦ Real.logb 2 (1 + A / y)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (Real.log (y + A) - Real.log y) * (Real.log 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hxpos] with y hy
      have hyA : 0 < y + A := by linarith [Set.mem_Ioi.mp hy]
      rw [Real.logb, div_eq_mul_inv, one_add_div (Set.mem_Ioi.mp hy).ne',
        Real.log_div hyA.ne' (Set.mem_Ioi.mp hy).ne', add_comm y A]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (y + A)) (x + A)⁻¹ x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hxA.ne').comp x ((hasDerivAt_id x).add_const A)
    exact (((hd1.sub (Real.hasDerivAt_log hxpos.ne')).mul_const
      (Real.log 2)⁻¹).congr_of_eventuallyEq hev).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans hc hx
    have hxA : 0 < x + A := by linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y + A)⁻¹) (-((x + A) ^ 2)⁻¹) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_inv hxA.ne').comp x ((hasDerivAt_id x).add_const A)
    refine (((hd1.sub (hasDerivAt_inv hxpos.ne')).mul_const
      (Real.log 2)⁻¹).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans hc hx
    exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ (sq_pos_of_pos hxpos) (by nlinarith)))
      (inv_nonneg.mpr (Real.log_pos one_lt_two).le)

private lemma jensen_logb_one_add_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) {D : Ω → ℝ}
    (hD_int : Integrable D μ) (hD_ge : ∀ ω, c ≤ D ω) :
    Real.logb 2 (1 + A / (∫ ω, D ω ∂μ)) ≤ ∫ ω, Real.logb 2 (1 + A / D ω) ∂μ := by
  let g : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + A / x)
  have hg_meas : Measurable g :=
    (Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id))).div
      measurable_const
  have hgi : Integrable (g ∘ D) μ := by
    refine (integrable_const (Real.logb 2 (1 + A / c))).mono'
      (hg_meas.comp_aemeasurable hD_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    have hDω : 0 < D ω := lt_of_lt_of_le hc (hD_ge ω)
    rw [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.logb_nonneg one_lt_two (by linarith [div_nonneg hA hDω.le]))]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [div_le_div_of_nonneg_left hA hc (hD_ge ω)])
  exact (convexOn_logb_one_add_div hc hA).map_integral_le (continuousOn_logb_one_add_div hc hA)
    isClosed_Ici (ae_of_all μ hD_ge) hD_int hgi

private lemma normSq_add_decomp (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (star u * v).re + ‖v‖ ^ 2 := by
  have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hconj : (star v * u).re = (star u * v).re := by
    have hc : star (star u * v) = star v * u := by simp [mul_comm]
    rw [← hc, RCLike.star_def, Complex.conj_re]
  rw [h1, h1, h1, star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re,
    Complex.add_re, hconj]; ring

private lemma normSq_dotProduct_error_eq {ι : Type*} [Fintype ι] (e w : ι → ℂ) :
    ‖star e ⬝ᵥ w‖ ^ 2 = ∑ i : ι, ∑ j : ι, (star (w i) * (e i * star (e j)) * w j).re := by
  have hz : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hz, dotProduct, star_sum, Finset.sum_mul]
  simp only [Pi.star_apply, star_mul, star_star, Finset.mul_sum, ← Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Integrability of `ω ↦ ‖star (h_hat + e ω) ⬝ᵥ w‖ ^ 2` for a random CSIT error vector with
integrable first and second moments. -/
theorem integrable_norm_sq_dotProduct_add_error {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (h_hat w : ι → ℂ) {e : Ω → ι → ℂ}
    (he_int : ∀ i, Integrable (fun ω ↦ e ω i) μ)
    (he2_int : ∀ i j, Integrable (fun ω ↦ e ω i * star (e ω j)) μ) :
    Integrable (fun ω ↦ ‖star (h_hat + e ω) ⬝ᵥ w‖ ^ 2) μ := by
  let a : ℂ := star h_hat ⬝ᵥ w
  have hb_int : Integrable (fun ω ↦ star (e ω) ⬝ᵥ w) μ := by
    simp only [dotProduct, Pi.star_apply]
    exact integrable_finsetSum _ fun j _ ↦
      (RCLike.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
        (he_int j)).mul_const (w j)
  have hb2_int : Integrable (fun ω ↦ ‖star (e ω) ⬝ᵥ w‖ ^ 2) μ := by
    simp_rw [normSq_dotProduct_error_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      Complex.reCLM.integrable_comp (((he2_int i j).const_mul (star (w i))).mul_const (w j))
  have hexp : (fun ω ↦ ‖star (h_hat + e ω) ⬝ᵥ w‖ ^ 2) =
      fun ω ↦ ‖a‖ ^ 2 + 2 * (star a * (star (e ω) ⬝ᵥ w)).re + ‖star (e ω) ⬝ᵥ w‖ ^ 2 := by
    ext ω; rw [star_add, add_dotProduct, normSq_add_decomp]
  rw [hexp]
  exact ((integrable_const _).add
    ((Complex.reCLM.integrable_comp (hb_int.const_mul (star a))).const_mul 2)).add hb2_int

/-- Error-averaged second-moment identity: for a zero-mean error vector `e` with covariance `Φ`,
`∫ ω, ‖(ĥ + e ω)ᴴ w‖² ∂μ = ‖ĥᴴ w‖² + wᴴ Φ w` (used in Eqs. (23)–(27), lines 412–435). -/
theorem integral_norm_sq_dotProduct_add_error {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (h_hat w : ι → ℂ) {e : Ω → ι → ℂ} {Φ : Matrix ι ι ℂ}
    (he_int : ∀ i, Integrable (fun ω ↦ e ω i) μ)
    (he2_int : ∀ i j, Integrable (fun ω ↦ e ω i * star (e ω j)) μ)
    (he_mean : ∀ i, ∫ ω, e ω i ∂μ = 0)
    (hΦ : ∀ i j, Φ i j = ∫ ω, e ω i * star (e ω j) ∂μ) :
    ∫ ω, ‖star (h_hat + e ω) ⬝ᵥ w‖ ^ 2 ∂μ = ‖star h_hat ⬝ᵥ w‖ ^ 2 + hermitianQuadForm Φ w := by
  let a : ℂ := star h_hat ⬝ᵥ w
  have hb_int : Integrable (fun ω ↦ star (e ω) ⬝ᵥ w) μ := by
    simp only [dotProduct, Pi.star_apply]
    exact integrable_finsetSum _ fun j _ ↦
      (RCLike.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
        (he_int j)).mul_const (w j)
  have hb_zero : ∫ ω, (star (e ω) ⬝ᵥ w) ∂μ = 0 := by
    have hint : ∀ j : ι, Integrable (fun ω ↦ RCLike.conjLIE (e ω j) * w j) μ := fun j ↦
      (RCLike.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
        (he_int j)).mul_const (w j)
    change ∫ ω, ∑ j : ι, RCLike.conjLIE (e ω j) * w j ∂μ = 0
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_mul_const, RCLike.conjLIE_apply, integral_conj, he_mean j, map_zero, zero_mul]
  have hb2_int : ∀ i j : ι,
      Integrable (fun ω ↦ (star (w i) * (e ω i * star (e ω j)) * w j).re) μ := fun i j ↦
    Complex.reCLM.integrable_comp (((he2_int i j).const_mul (star (w i))).mul_const (w j))
  have hb2_val : ∫ ω, ‖star (e ω) ⬝ᵥ w‖ ^ 2 ∂μ = hermitianQuadForm Φ w := by
    simp_rw [normSq_dotProduct_error_eq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hb2_int i j,
      hermitianQuadForm_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hb2_int i j, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint := ((he2_int i j).const_mul (star (w i))).mul_const (w j)
    change ∫ ω, Complex.reCLM (star (w i) * (e ω i * star (e ω j)) * w j) ∂μ = _
    rw [Complex.reCLM.integral_comp_comm hint, integral_mul_const, integral_const_mul, ← hΦ i j,
      Complex.reCLM_apply]
  have hcross_int : Integrable (fun ω ↦ 2 * (star a * (star (e ω) ⬝ᵥ w)).re) μ :=
    (Complex.reCLM.integrable_comp (hb_int.const_mul (star a))).const_mul 2
  have hb2_int_tot : Integrable (fun ω ↦ ‖star (e ω) ⬝ᵥ w‖ ^ 2) μ := by
    simp_rw [normSq_dotProduct_error_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hb2_int i j
  have hcross_zero : ∫ ω, (star a * (star (e ω) ⬝ᵥ w)).re ∂μ = 0 := by
    change ∫ ω, Complex.reCLM (star a * (star (e ω) ⬝ᵥ w)) ∂μ = 0
    rw [Complex.reCLM.integral_comp_comm (hb_int.const_mul (star a)), integral_const_mul, hb_zero,
      mul_zero, Complex.reCLM_apply, Complex.zero_re]
  have hexp : (fun ω ↦ ‖star (h_hat + e ω) ⬝ᵥ w‖ ^ 2) =
      fun ω ↦ (‖a‖ ^ 2 + 2 * (star a * (star (e ω) ⬝ᵥ w)).re) + ‖star (e ω) ⬝ᵥ w‖ ^ 2 := by
    ext ω; rw [star_add, add_dotProduct, normSq_add_decomp]
  have ha := integral_add (f := fun _ ↦ ‖a‖ ^ 2) (g := fun ω ↦ 2 * (star a * (star (e ω) ⬝ᵥ w)).re)
    (integrable_const _) hcross_int
  have htot := integral_add (f := fun ω ↦ ‖a‖ ^ 2 + 2 * (star a * (star (e ω) ⬝ᵥ w)).re)
    (g := fun ω ↦ ‖star (e ω) ⬝ᵥ w‖ ^ 2) ((integrable_const _).add hcross_int) hb2_int_tot
  change ∫ ω, (‖a‖ ^ 2 + 2 * (star a * (star (e ω) ⬝ᵥ w)).re) ∂μ = _ at ha
  change ∫ ω, ((‖a‖ ^ 2 + 2 * (star a * (star (e ω) ⬝ᵥ w)).re) +
    ‖star (e ω) ⬝ᵥ w‖ ^ 2) ∂μ = _ at htot
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, hcross_zero, mul_zero,
    add_zero] at ha
  rw [hexp, htot, ha, hb2_val]

private lemma integrable_sum_norm_sq_dotProduct_add_error {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (s : Finset κ) (h_hat : ι → ℂ) (w : κ → ι → ℂ) {e : Ω → ι → ℂ}
    (he_int : ∀ i, Integrable (fun ω ↦ e ω i) μ)
    (he2_int : ∀ i j, Integrable (fun ω ↦ e ω i * star (e ω j)) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, ‖star (h_hat + e ω) ⬝ᵥ w a‖ ^ 2) μ :=
  integrable_finsetSum s fun a _ ↦
    integrable_norm_sq_dotProduct_add_error h_hat (w a) he_int he2_int

private lemma integral_sum_norm_sq_dotProduct_add_error {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (s : Finset κ) (h_hat : ι → ℂ) (w : κ → ι → ℂ) {e : Ω → ι → ℂ} {Φ : Matrix ι ι ℂ}
    (he_int : ∀ i, Integrable (fun ω ↦ e ω i) μ)
    (he2_int : ∀ i j, Integrable (fun ω ↦ e ω i * star (e ω j)) μ)
    (he_mean : ∀ i, ∫ ω, e ω i ∂μ = 0)
    (hΦ : ∀ i j, Φ i j = ∫ ω, e ω i * star (e ω j) ∂μ) :
    ∫ ω, (∑ a ∈ s, ‖star (h_hat + e ω) ⬝ᵥ w a‖ ^ 2) ∂μ =
      ∑ a ∈ s, (‖star h_hat ⬝ᵥ w a‖ ^ 2 + hermitianQuadForm Φ (w a)) := by
  rw [integral_finsetSum s fun a _ ↦
    integrable_norm_sq_dotProduct_add_error h_hat (w a) he_int he2_int]
  exact Finset.sum_congr rfl fun a _ ↦
    integral_norm_sq_dotProduct_add_error h_hat (w a) he_int he2_int he_mean hΦ

private lemma integrable_norm_sq_dotProduct_error_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (w : ι → ℂ) {e : Ω → ι → ℂ}
    (he_int : ∀ i, Integrable (fun ω ↦ e ω i) μ)
    (he2_int : ∀ i j, Integrable (fun ω ↦ e ω i * star (e ω j)) μ) :
    Integrable (fun ω ↦ ‖star (e ω) ⬝ᵥ w‖ ^ 2) μ := by
  simpa using integrable_norm_sq_dotProduct_add_error (0 : ι → ℂ) w he_int he2_int

private lemma integral_norm_sq_dotProduct_error_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (w : ι → ℂ) {e : Ω → ι → ℂ} {Φ : Matrix ι ι ℂ}
    (he_int : ∀ i, Integrable (fun ω ↦ e ω i) μ)
    (he2_int : ∀ i j, Integrable (fun ω ↦ e ω i * star (e ω j)) μ)
    (he_mean : ∀ i, ∫ ω, e ω i ∂μ = 0)
    (hΦ : ∀ i j, Φ i j = ∫ ω, e ω i * star (e ω j) ∂μ) :
    ∫ ω, ‖star (e ω) ⬝ᵥ w‖ ^ 2 ∂μ = hermitianQuadForm Φ w := by
  simpa using integral_norm_sq_dotProduct_add_error (0 : ι → ℂ) w he_int he2_int he_mean hΦ

private lemma integral_add3_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ f₃ : Ω → ℝ} (c : ℝ)
    (h1 : Integrable f₁ μ) (h2 : Integrable f₂ μ) (h3 : Integrable f₃ μ) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + c) ∂μ = (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (∫ ω, f₃ ω ∂μ) + c := by
  have ha := integral_add (f := fun ω ↦ f₁ ω + f₂ ω + f₃ ω) (g := fun _ ↦ c)
    ((h1.add h2).add h3) (integrable_const c)
  have hb := integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (g := f₃) (h1.add h2) h3
  have hc := integral_add h1 h2
  change ∫ ω, (f₁ ω + f₂ ω + f₃ ω + c) ∂μ = _ at ha
  change ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ∂μ = _ at hb
  change ∫ ω, (f₁ ω + f₂ ω) ∂μ = _ at hc
  rw [ha, hb, hc, integral_const, probReal_univ, one_smul]

private lemma integral_add2_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ : Ω → ℝ} (c : ℝ) (h1 : Integrable f₁ μ)
    (h2 : Integrable f₂ μ) :
    ∫ ω, (f₁ ω + f₂ ω + c) ∂μ = (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + c := by
  simpa [add_zero] using integral_add3_const c h1 h2 (integrable_const 0)

/-- Imperfect-CSIT Jensen lower bound for common stream at TU `k` (`R̄_{c,k} ≤ 𝔼[...]`,
step `(a)` → Eq. (23) → Eq. (24) `\label{R_com_TU_lower}`, lines 408–418). -/
theorem rateCommonTuLb_le_expectation {Ω M N : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype M] [Fintype N] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 ≤ P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat_k : N → ℂ) {e_bs : Ω → N → ℂ} {Φ_bs_k : Matrix N N ℂ}
    (z_hat_k : M → ℂ) {e_sat : Ω → M → ℂ} {Φ_sat_k : Matrix M M ℂ}
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ)
    (he_bs_int : ∀ n, Integrable (fun ω ↦ e_bs ω n) μ)
    (he_bs2_int : ∀ n₁ n₂, Integrable (fun ω ↦ e_bs ω n₁ * star (e_bs ω n₂)) μ)
    (he_bs_mean : ∀ n, ∫ ω, e_bs ω n ∂μ = 0)
    (hΦ_bs : ∀ n₁ n₂, Φ_bs_k n₁ n₂ = ∫ ω, e_bs ω n₁ * star (e_bs ω n₂) ∂μ)
    (he_sat_int : ∀ m, Integrable (fun ω ↦ e_sat ω m) μ)
    (he_sat2_int : ∀ m₁ m₂, Integrable (fun ω ↦ e_sat ω m₁ * star (e_sat ω m₂)) μ)
    (he_sat_mean : ∀ m, ∫ ω, e_sat ω m ∂μ = 0)
    (hΦ_sat : ∀ m₁ m₂, Φ_sat_k m₁ m₂ = ∫ ω, e_sat ω m₁ * star (e_sat ω m₂) ∂μ) :
    rateCommonTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_c f_p v ≤
      ∫ ω, Real.logb 2 (1 + ((P_s / P_t) * ‖star z_hat_k ⬝ᵥ f_c‖ ^ 2) /
        ((∑ j : Fin K_t, ‖star (h_hat_k + e_bs ω) ⬝ᵥ v j‖ ^ 2) +
          (P_s / P_t) * ‖star (e_sat ω) ⬝ᵥ f_c‖ ^ 2 +
          (P_s / P_t) * (∑ i : Fin K_s, ‖star (z_hat_k + e_sat ω) ⬝ᵥ f_p i‖ ^ 2) +
          σ_sq / P_t)) ∂μ := by
  have hP : 0 ≤ P_s / P_t := div_nonneg hPs hPt.le
  let f₁ : Ω → ℝ := fun ω ↦ ∑ j : Fin K_t, ‖star (h_hat_k + e_bs ω) ⬝ᵥ v j‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ (P_s / P_t) * ‖star (e_sat ω) ⬝ᵥ f_c‖ ^ 2
  let f₃ : Ω → ℝ := fun ω ↦ (P_s / P_t) * ∑ i : Fin K_s, ‖star (z_hat_k + e_sat ω) ⬝ᵥ f_p i‖ ^ 2
  have h1 : Integrable f₁ μ :=
    integrable_sum_norm_sq_dotProduct_add_error Finset.univ h_hat_k v he_bs_int he_bs2_int
  have h2 : Integrable f₂ μ :=
    (integrable_norm_sq_dotProduct_error_zero f_c he_sat_int he_sat2_int).const_mul (P_s / P_t)
  have h3 : Integrable f₃ μ :=
    (integrable_sum_norm_sq_dotProduct_add_error Finset.univ z_hat_k f_p he_sat_int
      he_sat2_int).const_mul (P_s / P_t)
  have hD_exp : ∫ ω, (f₁ ω + f₂ ω + f₃ ω + σ_sq / P_t) ∂μ =
      (∑ j : Fin K_t, (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
        (P_s / P_t) * hermitianQuadForm Φ_sat_k f_c +
        (P_s / P_t) * (∑ i : Fin K_s,
          (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
        σ_sq / P_t := by
    rw [integral_add3_const (σ_sq / P_t) h1 h2 h3]
    simp only [f₁, f₂, f₃, integral_const_mul]
    rw [integral_sum_norm_sq_dotProduct_add_error Finset.univ h_hat_k v he_bs_int he_bs2_int
        he_bs_mean hΦ_bs,
      integral_norm_sq_dotProduct_error_zero f_c he_sat_int he_sat2_int he_sat_mean hΦ_sat,
      integral_sum_norm_sq_dotProduct_add_error Finset.univ z_hat_k f_p he_sat_int he_sat2_int
        he_sat_mean hΦ_sat]
  rw [rateCommonTuLb_def, ← hD_exp]
  refine jensen_logb_one_add_div (div_pos hσ hPt) (by positivity)
    (((h1.add h2).add h3).add (integrable_const _)) fun ω ↦ ?_
  have h1n : 0 ≤ f₁ ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2n : 0 ≤ f₂ ω := mul_nonneg hP (sq_nonneg _)
  have h3n : 0 ≤ f₃ ω := mul_nonneg hP (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Imperfect-CSIT Jensen lower bound for common stream at SU `u` (`R̄_{c,u} ≤ 𝔼[...]`,
Eq. `\label{R_com_SU_lower}`, lines 422–424). -/
theorem rateCommonSuLb_le_expectation {Ω M : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype M] {K_s : ℕ}
    {P_s σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq)
    (g_hat_u : M → ℂ) {e_sat_u : Ω → M → ℂ} {Ψ_sat_u : Matrix M M ℂ}
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (he_int : ∀ m, Integrable (fun ω ↦ e_sat_u ω m) μ)
    (he2_int : ∀ m₁ m₂, Integrable (fun ω ↦ e_sat_u ω m₁ * star (e_sat_u ω m₂)) μ)
    (he_mean : ∀ m, ∫ ω, e_sat_u ω m ∂μ = 0)
    (hΨ : ∀ m₁ m₂, Ψ_sat_u m₁ m₂ = ∫ ω, e_sat_u ω m₁ * star (e_sat_u ω m₂) ∂μ) :
    rateCommonSuLb P_s σ_sq g_hat_u Ψ_sat_u f_c f_p ≤
      ∫ ω, Real.logb 2 (1 + ‖star g_hat_u ⬝ᵥ f_c‖ ^ 2 /
        ((∑ i : Fin K_s, ‖star (g_hat_u + e_sat_u ω) ⬝ᵥ f_p i‖ ^ 2) +
          ‖star (e_sat_u ω) ⬝ᵥ f_c‖ ^ 2 + σ_sq / P_s)) ∂μ := by
  let f₁ : Ω → ℝ := fun ω ↦ ∑ i : Fin K_s, ‖star (g_hat_u + e_sat_u ω) ⬝ᵥ f_p i‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ ‖star (e_sat_u ω) ⬝ᵥ f_c‖ ^ 2
  have h1 : Integrable f₁ μ :=
    integrable_sum_norm_sq_dotProduct_add_error Finset.univ g_hat_u f_p he_int he2_int
  have h2 : Integrable f₂ μ := integrable_norm_sq_dotProduct_error_zero f_c he_int he2_int
  have hD_exp : ∫ ω, (f₁ ω + f₂ ω + σ_sq / P_s) ∂μ =
      (∑ i : Fin K_s, (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
        hermitianQuadForm Ψ_sat_u f_c + σ_sq / P_s := by
    rw [integral_add2_const (σ_sq / P_s) h1 h2]
    simp only [f₁, f₂]
    rw [integral_sum_norm_sq_dotProduct_add_error Finset.univ g_hat_u f_p he_int he2_int he_mean hΨ,
      integral_norm_sq_dotProduct_error_zero f_c he_int he2_int he_mean hΨ]
  rw [rateCommonSuLb_def, ← hD_exp]
  refine jensen_logb_one_add_div (div_pos hσ hPs) (sq_nonneg _)
    ((h1.add h2).add (integrable_const _)) fun ω ↦ ?_
  have h1n : 0 ≤ f₁ ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sq_nonneg ‖star (e_sat_u ω) ⬝ᵥ f_c‖]

/-- Imperfect-CSIT Jensen lower bound for private stream `m_k` at TU `k` (`R̄_{p,k} ≤ 𝔼[...]`,
Eq. `\label{R_pri_TU_lower}`, lines 428–430). -/
theorem ratePrivateTuLb_le_expectation {Ω M N : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype M] [Fintype N] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 ≤ P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat_k : N → ℂ) {e_bs : Ω → N → ℂ} {Φ_bs_k : Matrix N N ℂ}
    (z_hat_k : M → ℂ) {e_sat : Ω → M → ℂ} {Φ_sat_k : Matrix M M ℂ}
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) (k : Fin K_t)
    (he_bs_int : ∀ n, Integrable (fun ω ↦ e_bs ω n) μ)
    (he_bs2_int : ∀ n₁ n₂, Integrable (fun ω ↦ e_bs ω n₁ * star (e_bs ω n₂)) μ)
    (he_bs_mean : ∀ n, ∫ ω, e_bs ω n ∂μ = 0)
    (hΦ_bs : ∀ n₁ n₂, Φ_bs_k n₁ n₂ = ∫ ω, e_bs ω n₁ * star (e_bs ω n₂) ∂μ)
    (he_sat_int : ∀ m, Integrable (fun ω ↦ e_sat ω m) μ)
    (he_sat2_int : ∀ m₁ m₂, Integrable (fun ω ↦ e_sat ω m₁ * star (e_sat ω m₂)) μ)
    (he_sat_mean : ∀ m, ∫ ω, e_sat ω m ∂μ = 0)
    (hΦ_sat : ∀ m₁ m₂, Φ_sat_k m₁ m₂ = ∫ ω, e_sat ω m₁ * star (e_sat ω m₂) ∂μ) :
    ratePrivateTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_p v k ≤
      ∫ ω, Real.logb 2 (1 + ‖star h_hat_k ⬝ᵥ v k‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, ‖star (h_hat_k + e_bs ω) ⬝ᵥ v j‖ ^ 2) +
          (P_s / P_t) * (∑ i : Fin K_s, ‖star (z_hat_k + e_sat ω) ⬝ᵥ f_p i‖ ^ 2) +
          ‖star (e_bs ω) ⬝ᵥ v k‖ ^ 2 + σ_sq / P_t)) ∂μ := by
  have hP : 0 ≤ P_s / P_t := div_nonneg hPs hPt.le
  let f₁ : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase k, ‖star (h_hat_k + e_bs ω) ⬝ᵥ v j‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ (P_s / P_t) * ∑ i : Fin K_s, ‖star (z_hat_k + e_sat ω) ⬝ᵥ f_p i‖ ^ 2
  let f₃ : Ω → ℝ := fun ω ↦ ‖star (e_bs ω) ⬝ᵥ v k‖ ^ 2
  have h1 : Integrable f₁ μ := integrable_sum_norm_sq_dotProduct_add_error (Finset.univ.erase k)
    h_hat_k v he_bs_int he_bs2_int
  have h2 : Integrable f₂ μ := (integrable_sum_norm_sq_dotProduct_add_error Finset.univ z_hat_k f_p
    he_sat_int he_sat2_int).const_mul (P_s / P_t)
  have h3 : Integrable f₃ μ := integrable_norm_sq_dotProduct_error_zero (v k) he_bs_int he_bs2_int
  have hD_exp : ∫ ω, (f₁ ω + f₂ ω + f₃ ω + σ_sq / P_t) ∂μ =
      (∑ j ∈ Finset.univ.erase k,
        (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
        (P_s / P_t) * (∑ i : Fin K_s,
          (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
        hermitianQuadForm Φ_bs_k (v k) + σ_sq / P_t := by
    rw [integral_add3_const (σ_sq / P_t) h1 h2 h3]
    simp only [f₁, f₂, f₃, integral_const_mul]
    rw [integral_sum_norm_sq_dotProduct_add_error (Finset.univ.erase k) h_hat_k v he_bs_int
        he_bs2_int he_bs_mean hΦ_bs,
      integral_sum_norm_sq_dotProduct_add_error Finset.univ z_hat_k f_p he_sat_int he_sat2_int
        he_sat_mean hΦ_sat,
      integral_norm_sq_dotProduct_error_zero (v k) he_bs_int he_bs2_int he_bs_mean hΦ_bs]
  rw [ratePrivateTuLb_def, ← hD_exp]
  refine jensen_logb_one_add_div (div_pos hσ hPt) (sq_nonneg _)
    (((h1.add h2).add h3).add (integrable_const _)) fun ω ↦ ?_
  have h1n : 0 ≤ f₁ ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2n : 0 ≤ f₂ ω := mul_nonneg hP (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [sq_nonneg ‖star (e_bs ω) ⬝ᵥ v k‖]

/-- Imperfect-CSIT Jensen lower bound for private stream `s_{p,u}` at SU `u` (`R̄_{p,u} ≤ 𝔼[...]`,
Eq. `\label{R_pri_SU_lower}`, lines 431–433). -/
theorem ratePrivateSuLb_le_expectation {Ω M : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype M] {K_s : ℕ}
    {P_s σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq)
    (g_hat_u : M → ℂ) {e_sat_u : Ω → M → ℂ} {Ψ_sat_u : Matrix M M ℂ}
    (f_p : Fin K_s → M → ℂ) (u : Fin K_s)
    (he_int : ∀ m, Integrable (fun ω ↦ e_sat_u ω m) μ)
    (he2_int : ∀ m₁ m₂, Integrable (fun ω ↦ e_sat_u ω m₁ * star (e_sat_u ω m₂)) μ)
    (he_mean : ∀ m, ∫ ω, e_sat_u ω m ∂μ = 0)
    (hΨ : ∀ m₁ m₂, Ψ_sat_u m₁ m₂ = ∫ ω, e_sat_u ω m₁ * star (e_sat_u ω m₂) ∂μ) :
    ratePrivateSuLb P_s σ_sq g_hat_u Ψ_sat_u f_p u ≤
      ∫ ω, Real.logb 2 (1 + ‖star g_hat_u ⬝ᵥ f_p u‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase u, ‖star (g_hat_u + e_sat_u ω) ⬝ᵥ f_p i‖ ^ 2) +
          ‖star (e_sat_u ω) ⬝ᵥ f_p u‖ ^ 2 + σ_sq / P_s)) ∂μ := by
  let f₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.univ.erase u, ‖star (g_hat_u + e_sat_u ω) ⬝ᵥ f_p i‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ ‖star (e_sat_u ω) ⬝ᵥ f_p u‖ ^ 2
  have h1 : Integrable f₁ μ :=
    integrable_sum_norm_sq_dotProduct_add_error (Finset.univ.erase u) g_hat_u f_p he_int he2_int
  have h2 : Integrable f₂ μ := integrable_norm_sq_dotProduct_error_zero (f_p u) he_int he2_int
  have hD_exp : ∫ ω, (f₁ ω + f₂ ω + σ_sq / P_s) ∂μ =
      (∑ i ∈ Finset.univ.erase u,
        (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
        hermitianQuadForm Ψ_sat_u (f_p u) + σ_sq / P_s := by
    rw [integral_add2_const (σ_sq / P_s) h1 h2]
    simp only [f₁, f₂]
    rw [integral_sum_norm_sq_dotProduct_add_error (Finset.univ.erase u) g_hat_u f_p he_int he2_int
        he_mean hΨ,
      integral_norm_sq_dotProduct_error_zero (f_p u) he_int he2_int he_mean hΨ]
  rw [ratePrivateSuLb_def, ← hD_exp]
  refine jensen_logb_one_add_div (div_pos hσ hPs) (sq_nonneg _)
    ((h1.add h2).add (integrable_const _)) fun ω ↦ ?_
  have h1n : 0 ≤ f₁ ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sq_nonneg ‖star (e_sat_u ω) ⬝ᵥ f_p u‖]

/-! ### 3. Problem `P₁` Radial Monotonicity & Constituent `streamBlockDiag` Matrices -/

private lemma logb_sinr_mono_scale {S I N₀ r : ℝ} (hr : 1 ≤ r) (hS : 0 ≤ S) (hI : 0 ≤ I)
    (hN₀ : 0 < N₀) :
    Real.logb 2 (1 + S / (I + N₀)) ≤ Real.logb 2 (1 + (r ^ 2 * S) / (r ^ 2 * I + N₀)) := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hr2_pos : 0 < r ^ 2 := by positivity
  have hdiv : (r ^ 2 * S) / (r ^ 2 * I + N₀) = S / (I + N₀ / r ^ 2) := by
    have hden : r ^ 2 * I + N₀ = r ^ 2 * (I + N₀ / r ^ 2) := by field_simp
    rw [hden, mul_div_mul_left _ _ hr2_pos.ne']
  rw [hdiv]
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  have hden_le : I + N₀ / r ^ 2 ≤ I + N₀ := by linarith [div_le_self hN₀.le hr2]
  have hfrac := div_le_div_of_nonneg_left hS (by positivity : 0 < I + N₀ / r ^ 2) hden_le
  linarith

private lemma norm_sq_dot_smul {ι : Type*} [Fintype ι] (r : ℝ) (a w : ι → ℂ) :
    ‖star a ⬝ᵥ ((r : ℂ) • w)‖ ^ 2 = r ^ 2 * ‖star a ⬝ᵥ w‖ ^ 2 := by
  rw [dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma quadForm_ofReal_vec_smul {ι : Type*} [Fintype ι] (r : ℝ) (Φ : Matrix ι ι ℂ)
    (w : ι → ℂ) : hermitianQuadForm Φ ((r : ℂ) • w) = r ^ 2 * hermitianQuadForm Φ w := by
  rw [hermitianQuadForm_smul, Complex.normSq_ofReal, sq]

private lemma sum_dot_quad_nonneg {ι κ : Type*} [Fintype ι] (s : Finset κ) (a : ι → ℂ)
    {Φ : Matrix ι ι ℂ} (hΦ : Φ.PosSemidef) (w : κ → ι → ℂ) :
    0 ≤ ∑ j ∈ s, (‖star a ⬝ᵥ w j‖ ^ 2 + hermitianQuadForm Φ (w j)) :=
  Finset.sum_nonneg fun _ _ ↦
    add_nonneg (sq_nonneg _) (hermitianQuadForm_nonneg_of_posSemidef hΦ _)

/-- Joint radial monotonicity of `sumRateLbP1` for `1 ≤ r` (Section III-A, line 507): scaling all
precoders `(f_c, f_p, v)` by `r ≥ 1` monotonically increases every term of Problem `P₁`. Joint
scaling justifies `max(‖f̄‖², ‖v̄‖²) = 1` (`sumRateLbP1_exists_max_normSq_eq_one`), whereas
`main.tex:507`'s claim of simultaneous equality `‖f̄‖² = 1 ∧ ‖v̄‖² = 1` does not preserve optimality
and is refuted by `counterexample_p1_equality_constraints_not_optimal`. -/
theorem sumRateLbP1_mono_joint_scale {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq r : ℝ} (hr : 1 ≤ r) (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef)
    (z_hat : Fin K_t → M → ℂ) {Φ_sat : Fin K_t → Matrix M M ℂ}
    (hΦ_sat : ∀ k, (Φ_sat k).PosSemidef)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ_bs : ∀ k, (Φ_bs k).PosSemidef)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c f_p v ≤
      sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
        ((r : ℂ) • f_c) (fun i ↦ (r : ℂ) • f_p i) (fun j ↦ (r : ℂ) • v j) := by
  have hP : 0 ≤ P_s / P_t := div_nonneg hPs.le hPt.le
  have hc_tu : ∀ k : Fin K_t,
      rateCommonTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k) f_c f_p v ≤
        rateCommonTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
          ((r : ℂ) • f_c) (fun i ↦ (r : ℂ) • f_p i) (fun j ↦ (r : ℂ) • v j) := fun k ↦ by
    simp only [rateCommonTuLb_def, norm_sq_dot_smul, quadForm_ofReal_vec_smul, ← mul_add,
      ← Finset.mul_sum]
    rw [show (P_s / P_t) * (r ^ 2 * ‖star (z_hat k) ⬝ᵥ f_c‖ ^ 2) =
        r ^ 2 * ((P_s / P_t) * ‖star (z_hat k) ⬝ᵥ f_c‖ ^ 2) by ring,
      show (r ^ 2 * ∑ j : Fin K_t, (‖star (h_hat k) ⬝ᵥ v j‖ ^ 2 +
          hermitianQuadForm (Φ_bs k) (v j))) +
        (P_s / P_t) * (r ^ 2 * hermitianQuadForm (Φ_sat k) f_c) +
        (P_s / P_t) * (r ^ 2 * ∑ i : Fin K_s, (‖star (z_hat k) ⬝ᵥ f_p i‖ ^ 2 +
          hermitianQuadForm (Φ_sat k) (f_p i))) =
        r ^ 2 * ((∑ j : Fin K_t, (‖star (h_hat k) ⬝ᵥ v j‖ ^ 2 +
          hermitianQuadForm (Φ_bs k) (v j))) + (P_s / P_t) * hermitianQuadForm (Φ_sat k) f_c +
          (P_s / P_t) * ∑ i : Fin K_s, (‖star (z_hat k) ⬝ᵥ f_p i‖ ^ 2 +
            hermitianQuadForm (Φ_sat k) (f_p i))) by ring]
    exact logb_sinr_mono_scale hr (by positivity)
      (add_nonneg (add_nonneg (sum_dot_quad_nonneg Finset.univ (h_hat k) (hΦ_bs k) v)
        (mul_nonneg hP (hermitianQuadForm_nonneg_of_posSemidef (hΦ_sat k) _)))
        (mul_nonneg hP (sum_dot_quad_nonneg Finset.univ (z_hat k) (hΦ_sat k) f_p)))
      (div_pos hσ hPt)
  have hc_su : ∀ u : Fin K_s, rateCommonSuLb P_s σ_sq (g_hat u) (Ψ_sat u) f_c f_p ≤
      rateCommonSuLb P_s σ_sq (g_hat u) (Ψ_sat u) ((r : ℂ) • f_c) (fun i ↦ (r : ℂ) • f_p i) :=
    fun u ↦ by
      simp only [rateCommonSuLb_def, norm_sq_dot_smul, quadForm_ofReal_vec_smul, ← mul_add,
        ← Finset.mul_sum]
      exact logb_sinr_mono_scale hr (sq_nonneg _)
        (add_nonneg (sum_dot_quad_nonneg Finset.univ (g_hat u) (hΨ u) f_p)
          (hermitianQuadForm_nonneg_of_posSemidef (hΨ u) _)) (div_pos hσ hPs)
  have hp_su : ∀ u : Fin K_s, ratePrivateSuLb P_s σ_sq (g_hat u) (Ψ_sat u) f_p u ≤
      ratePrivateSuLb P_s σ_sq (g_hat u) (Ψ_sat u) (fun i ↦ (r : ℂ) • f_p i) u := fun u ↦ by
    simp only [ratePrivateSuLb_def, norm_sq_dot_smul, quadForm_ofReal_vec_smul, ← mul_add,
      ← Finset.mul_sum]
    exact logb_sinr_mono_scale hr (sq_nonneg _)
      (add_nonneg (sum_dot_quad_nonneg (Finset.univ.erase u) (g_hat u) (hΨ u) f_p)
        (hermitianQuadForm_nonneg_of_posSemidef (hΨ u) _)) (div_pos hσ hPs)
  have hp_tu : ∀ k : Fin K_t,
      ratePrivateTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k) f_p v k ≤
        ratePrivateTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
          (fun i ↦ (r : ℂ) • f_p i) (fun j ↦ (r : ℂ) • v j) k := fun k ↦ by
    simp only [ratePrivateTuLb_def, norm_sq_dot_smul, quadForm_ofReal_vec_smul, ← mul_add,
      ← Finset.mul_sum]
    rw [show (r ^ 2 * ∑ j ∈ Finset.univ.erase k, (‖star (h_hat k) ⬝ᵥ v j‖ ^ 2 +
          hermitianQuadForm (Φ_bs k) (v j))) +
        (P_s / P_t) * (r ^ 2 * ∑ i : Fin K_s, (‖star (z_hat k) ⬝ᵥ f_p i‖ ^ 2 +
          hermitianQuadForm (Φ_sat k) (f_p i))) +
        r ^ 2 * hermitianQuadForm (Φ_bs k) (v k) =
        r ^ 2 * ((∑ j ∈ Finset.univ.erase k, (‖star (h_hat k) ⬝ᵥ v j‖ ^ 2 +
          hermitianQuadForm (Φ_bs k) (v j))) +
          (P_s / P_t) * (∑ i : Fin K_s, (‖star (z_hat k) ⬝ᵥ f_p i‖ ^ 2 +
            hermitianQuadForm (Φ_sat k) (f_p i))) +
          hermitianQuadForm (Φ_bs k) (v k)) by ring]
    exact logb_sinr_mono_scale hr (sq_nonneg _)
      (add_nonneg (add_nonneg (sum_dot_quad_nonneg (Finset.univ.erase k) (h_hat k) (hΦ_bs k) v)
        (mul_nonneg hP (sum_dot_quad_nonneg Finset.univ (z_hat k) (hΦ_sat k) f_p)))
        (hermitianQuadForm_nonneg_of_posSemidef (hΦ_bs k) _))
      (div_pos hσ hPt)
  rw [sumRateLbP1_def, sumRateLbP1_def]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun u _ ↦ hp_su u))
    (Finset.sum_le_sum fun k _ ↦ hp_tu k)
  exact Finset.le_inf' hDec _ fun x hx ↦
    (Finset.inf'_le _ hx).trans (match x with | .inl k => hc_tu k | .inr u => hc_su u)

/-- Blockwise decomposition of `hermitianQuadForm (streamBlockDiag B) x`. -/
theorem hermitianQuadForm_streamBlockDiag {o m : Type*} [Fintype o] [Fintype m] [DecidableEq o]
    (B : o → Matrix m m ℂ) (x : o × m → ℂ) :
    hermitianQuadForm (streamBlockDiag B) x =
      ∑ k : o, hermitianQuadForm (B k) (fun i : m ↦ x (k, i)) := by
  simp only [hermitianQuadForm_def, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single k (fun l _ hlk ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hlk.symm])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
  simp

private lemma posSemidef_ofReal_smul {ι : Type*} {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (((r : ℝ) : ℂ) • A).PosSemidef := by
  simpa [Complex.real_smul] using hA.smul hr

private lemma isHermitian_ofReal_smul {ι : Type*} {r : ℝ} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (((r : ℝ) : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma posDef_of_posSemidef_add_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (A + (c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  let _ := Fintype.ofFinite ι
  have hc1 : ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    simpa [Complex.real_smul] using Matrix.PosDef.one.smul hc
  rw [add_comm]
  exact hc1.add_posSemidef hA

private lemma posDef_ofReal_smul_one {ι : Type*} [Finite ι] [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  let _ := Fintype.ofFinite ι
  simpa [Complex.real_smul] using (Matrix.PosDef.one (R := ℂ) (n := ι)).smul hc

/-- `streamBlockDiag` representation of `matScBs`. -/
theorem matScBs_eq_streamBlockDiag {M : Type*} (K_s : ℕ) (P_s P_t : ℝ) (z_hat_k : M → ℂ) :
    matScBs K_s P_s P_t z_hat_k = streamBlockDiag (Fin.cases
      (((P_s / P_t : ℝ) : ℂ) • Matrix.vecMulVec z_hat_k (star z_hat_k)) (fun _ : Fin K_s ↦ 0)) := by
  rw [matScBs_def, single_vecMulVec_kronecker_eq_streamBlockDiag, ← streamBlockDiag_smul]
  congr 1; funext s; exact Fin.cases (by simp) (fun _ ↦ by simp [Fin.succ_ne_zero]) s

/-- `matScBs` is Hermitian. -/
theorem isHermitian_matScBs {M : Type*} [Finite M] (K_s : ℕ) (P_s P_t : ℝ) (z_hat_k : M → ℂ) :
    (matScBs K_s P_s P_t z_hat_k).IsHermitian := by
  rw [matScBs_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  exact Fin.cases
    (isHermitian_ofReal_smul (Matrix.posSemidef_vecMulVec_self_star z_hat_k).isHermitian)
    (fun _ ↦ Matrix.isHermitian_zero)

/-- `matScBs` is positive semidefinite when `0 ≤ P_s` and `0 ≤ P_t`. -/
theorem posSemidef_matScBs {M : Type*} [Finite M] (K_s : ℕ) {P_s P_t : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t) (z_hat_k : M → ℂ) :
    (matScBs K_s P_s P_t z_hat_k).PosSemidef := by
  rw [matScBs_eq_streamBlockDiag, posSemidef_streamBlockDiag_iff]
  exact Fin.cases (posSemidef_ofReal_smul (div_nonneg hPs hPt)
    (Matrix.posSemidef_vecMulVec_self_star z_hat_k)) (fun _ ↦ Matrix.PosSemidef.zero)

/-- `streamBlockDiag` representation of `matUcBs`. -/
theorem matUcBs_eq_streamBlockDiag {N : Type*} [DecidableEq N] (K_t : ℕ) (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) :
    matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k = streamBlockDiag (fun _ : Fin K_t ↦
      Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k +
        ((σ_sq / P_t : ℝ) : ℂ) • (1 : Matrix N N ℂ)) := by
  rw [matUcBs_def, one_kronecker_eq_streamBlockDiag, ← streamBlockDiag_one,
    ← streamBlockDiag_smul, ← streamBlockDiag_add]; rfl

/-- `matUcBs` is Hermitian whenever `Φ_bs_k` is Hermitian. -/
theorem isHermitian_matUcBs {N : Type*} [Finite N] [DecidableEq N] (K_t : ℕ) (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ} (hΦ : Φ_bs_k.IsHermitian) :
    (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k).IsHermitian := by
  rw [matUcBs_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  exact fun _ ↦ ((Matrix.posSemidef_vecMulVec_self_star h_hat_k).isHermitian.add hΦ).add
    (isHermitian_ofReal_smul Matrix.isHermitian_one)

/-- `matUcBs` is strictly positive definite when `0 < P_t`, `0 < σ_sq`, and `Φ_bs_k` is PSD. -/
theorem posDef_matUcBs {N : Type*} [Finite N] [DecidableEq N] (K_t : ℕ) {P_t σ_sq : ℝ}
    (hPt : 0 < P_t) (hσ : 0 < σ_sq) (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ}
    (hΦ : Φ_bs_k.PosSemidef) : (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k).PosDef := by
  rw [matUcBs_eq_streamBlockDiag, posDef_streamBlockDiag_iff]
  exact fun _ ↦ posDef_of_posSemidef_add_smul_one
    ((Matrix.posSemidef_vecMulVec_self_star h_hat_k).add hΦ) (div_pos hσ hPt)

/-- `matUcBs` is positive semidefinite when `0 < P_t`, `0 < σ_sq`, and `Φ_bs_k` is PSD. -/
theorem posSemidef_matUcBs {N : Type*} [Finite N] [DecidableEq N] (K_t : ℕ) {P_t σ_sq : ℝ}
    (hPt : 0 < P_t) (hσ : 0 < σ_sq) (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ}
    (hΦ : Φ_bs_k.PosSemidef) : (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k).PosSemidef :=
  (posDef_matUcBs K_t hPt hσ h_hat_k hΦ).posSemidef

/-- `streamBlockDiag` representation of `matCcBs`. -/
theorem matCcBs_eq_streamBlockDiag {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    matCcBs K_s P_s P_t z_hat_k Φ_sat_k = streamBlockDiag (Fin.cases
      (((P_s / P_t : ℝ) : ℂ) • Φ_sat_k) (fun _ : Fin K_s ↦
        ((P_s / P_t : ℝ) : ℂ) • (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k))) := by
  rw [matCcBs_def, one_kronecker_eq_streamBlockDiag, ← streamBlockDiag_smul,
    matScBs_eq_streamBlockDiag]
  ext ⟨s, m₁⟩ ⟨t, m₂⟩
  by_cases hst : s = t
  · subst hst; refine Fin.cases ?_ (fun _ ↦ ?_) s <;> simp [sub_eq_add_neg]
  · simp [hst]

/-- `matCcBs` is Hermitian whenever `Φ_sat_k` is Hermitian. -/
theorem isHermitian_matCcBs {M : Type*} [Finite M] (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ} (hΦ : Φ_sat_k.IsHermitian) :
    (matCcBs K_s P_s P_t z_hat_k Φ_sat_k).IsHermitian := by
  rw [matCcBs_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  exact Fin.cases (isHermitian_ofReal_smul hΦ) (fun _ ↦ isHermitian_ofReal_smul
    ((Matrix.posSemidef_vecMulVec_self_star z_hat_k).isHermitian.add hΦ))

/-- `matCcBs` is positive semidefinite when `0 ≤ P_s`, `0 ≤ P_t`, and `Φ_sat_k` is PSD. -/
theorem posSemidef_matCcBs {M : Type*} [Finite M] (K_s : ℕ) {P_s P_t : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t) (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ}
    (hΦ : Φ_sat_k.PosSemidef) : (matCcBs K_s P_s P_t z_hat_k Φ_sat_k).PosSemidef := by
  rw [matCcBs_eq_streamBlockDiag, posSemidef_streamBlockDiag_iff]
  exact Fin.cases (posSemidef_ofReal_smul (div_nonneg hPs hPt) hΦ) (fun _ ↦
    posSemidef_ofReal_smul (div_nonneg hPs hPt)
      ((Matrix.posSemidef_vecMulVec_self_star z_hat_k).add hΦ))

/-- `streamBlockDiag` representation of `matScSat`. -/
theorem matScSat_eq_streamBlockDiag {M : Type*} (K_s : ℕ) (g_hat_u : M → ℂ) :
    matScSat K_s g_hat_u = streamBlockDiag (Fin.cases
      (Matrix.vecMulVec g_hat_u (star g_hat_u)) (fun _ : Fin K_s ↦ 0)) := by
  rw [matScSat_def, single_vecMulVec_kronecker_eq_streamBlockDiag]
  congr 1; funext s; exact Fin.cases (by simp) (fun _ ↦ by simp [Fin.succ_ne_zero]) s

/-- `matScSat` is Hermitian. -/
theorem isHermitian_matScSat {M : Type*} [Finite M] (K_s : ℕ) (g_hat_u : M → ℂ) :
    (matScSat K_s g_hat_u).IsHermitian := by
  rw [matScSat_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  exact Fin.cases (Matrix.posSemidef_vecMulVec_self_star g_hat_u).isHermitian
    (fun _ ↦ Matrix.isHermitian_zero)

/-- `matScSat` is positive semidefinite. -/
theorem posSemidef_matScSat {M : Type*} [Finite M] (K_s : ℕ) (g_hat_u : M → ℂ) :
    (matScSat K_s g_hat_u).PosSemidef := by
  rw [matScSat_eq_streamBlockDiag, posSemidef_streamBlockDiag_iff]
  exact Fin.cases (Matrix.posSemidef_vecMulVec_self_star g_hat_u) (fun _ ↦ Matrix.PosSemidef.zero)

/-- `streamBlockDiag` representation of `matUcSat`. -/
theorem matUcSat_eq_streamBlockDiag {M : Type*} [DecidableEq M] (K_s : ℕ) (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) :
    matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u = streamBlockDiag (Fin.cases
      (Ψ_sat_u + ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix M M ℂ)) (fun _ : Fin K_s ↦
        Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u +
          ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix M M ℂ))) := by
  rw [matUcSat_def, one_kronecker_eq_streamBlockDiag, ← streamBlockDiag_one,
    ← streamBlockDiag_smul, matScSat_eq_streamBlockDiag]
  ext ⟨s, m₁⟩ ⟨t, m₂⟩
  by_cases hst : s = t
  · subst hst
    refine Fin.cases ?_ (fun _ ↦ ?_) s <;> [simp [Matrix.one_apply]; simp [Matrix.one_apply]]
    ring
  · simp [hst]

/-- `matUcSat` is Hermitian whenever `Ψ_sat_u` is Hermitian. -/
theorem isHermitian_matUcSat {M : Type*} [Finite M] [DecidableEq M] (K_s : ℕ) (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ} (hΨ : Ψ_sat_u.IsHermitian) :
    (matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u).IsHermitian := by
  rw [matUcSat_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  have h1 := isHermitian_ofReal_smul (r := σ_sq / P_s) (Matrix.isHermitian_one (n := M))
  exact Fin.cases (hΨ.add h1)
    (fun _ ↦ ((Matrix.posSemidef_vecMulVec_self_star g_hat_u).isHermitian.add hΨ).add h1)

/-- `matUcSat` is strictly positive definite when `0 < P_s`, `0 < σ_sq`, and `Ψ_sat_u` is PSD. -/
theorem posDef_matUcSat {M : Type*} [Finite M] [DecidableEq M] (K_s : ℕ) {P_s σ_sq : ℝ}
    (hPs : 0 < P_s) (hσ : 0 < σ_sq) (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ}
    (hΨ : Ψ_sat_u.PosSemidef) : (matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u).PosDef := by
  rw [matUcSat_eq_streamBlockDiag, posDef_streamBlockDiag_iff]
  exact Fin.cases (posDef_of_posSemidef_add_smul_one hΨ (div_pos hσ hPs)) (fun _ ↦
    posDef_of_posSemidef_add_smul_one
      ((Matrix.posSemidef_vecMulVec_self_star g_hat_u).add hΨ) (div_pos hσ hPs))

/-- `matUcSat` is positive semidefinite when `0 < P_s`, `0 < σ_sq`, and `Ψ_sat_u` is PSD. -/
theorem posSemidef_matUcSat {M : Type*} [Finite M] [DecidableEq M] (K_s : ℕ) {P_s σ_sq : ℝ}
    (hPs : 0 < P_s) (hσ : 0 < σ_sq) (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ}
    (hΨ : Ψ_sat_u.PosSemidef) : (matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u).PosSemidef :=
  (posDef_matUcSat K_s hPs hσ g_hat_u hΨ).posSemidef

/-- `streamBlockDiag` representation of `matSpBs`. -/
theorem matSpBs_eq_streamBlockDiag {N : Type*} {K_t : ℕ} (h_hat_k : N → ℂ) (k : Fin K_t) :
    matSpBs h_hat_k k = streamBlockDiag (fun j : Fin K_t ↦
      if j = k then Matrix.vecMulVec h_hat_k (star h_hat_k) else 0) := by
  rw [matSpBs_def, single_vecMulVec_kronecker_eq_streamBlockDiag]

/-- `matSpBs` is Hermitian. -/
theorem isHermitian_matSpBs {N : Type*} [Finite N] {K_t : ℕ} (h_hat_k : N → ℂ) (k : Fin K_t) :
    (matSpBs h_hat_k k).IsHermitian := by
  rw [matSpBs_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  intro j; split_ifs
  · exact (Matrix.posSemidef_vecMulVec_self_star h_hat_k).isHermitian
  · exact Matrix.isHermitian_zero

/-- `matSpBs` is positive semidefinite. -/
theorem posSemidef_matSpBs {N : Type*} [Finite N] {K_t : ℕ} (h_hat_k : N → ℂ) (k : Fin K_t) :
    (matSpBs h_hat_k k).PosSemidef := by
  rw [matSpBs_eq_streamBlockDiag, posSemidef_streamBlockDiag_iff]
  intro j; split_ifs
  · exact Matrix.posSemidef_vecMulVec_self_star h_hat_k
  · exact Matrix.PosSemidef.zero

/-- `streamBlockDiag` representation of `matUpBs`. -/
theorem matUpBs_eq_streamBlockDiag {N : Type*} [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (k : Fin K_t) :
    matUpBs P_t σ_sq h_hat_k Φ_bs_k k = streamBlockDiag (fun j : Fin K_t ↦
      if j = k then Φ_bs_k + ((σ_sq / P_t : ℝ) : ℂ) • (1 : Matrix N N ℂ)
      else Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k +
        ((σ_sq / P_t : ℝ) : ℂ) • (1 : Matrix N N ℂ)) := by
  rw [matUpBs_def, matUcBs_eq_streamBlockDiag, matSpBs_eq_streamBlockDiag]
  ext ⟨j₁, n₁⟩ ⟨j₂, n₂⟩
  by_cases hj : j₁ = j₂
  · subst hj; by_cases hjk : j₁ = k
    · simp only [hjk, streamBlockDiag_apply, ↓reduceIte, Matrix.sub_apply, Matrix.add_apply]; ring
    · simp [hjk]
  · simp [hj]

/-- `matUpBs` is Hermitian whenever `Φ_bs_k` is Hermitian. -/
theorem isHermitian_matUpBs {N : Type*} [Finite N] [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ} (hΦ : Φ_bs_k.IsHermitian) (k : Fin K_t) :
    (matUpBs P_t σ_sq h_hat_k Φ_bs_k k).IsHermitian := by
  rw [matUpBs_def]
  exact (isHermitian_matUcBs K_t P_t σ_sq h_hat_k hΦ).sub (isHermitian_matSpBs h_hat_k k)

/-- `matUpBs` is strictly positive definite when `0 < P_t`, `0 < σ_sq`, and `Φ_bs_k` is PSD. -/
theorem posDef_matUpBs {N : Type*} [Finite N] [DecidableEq N] {K_t : ℕ} {P_t σ_sq : ℝ}
    (hPt : 0 < P_t) (hσ : 0 < σ_sq) (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ}
    (hΦ : Φ_bs_k.PosSemidef) (k : Fin K_t) : (matUpBs P_t σ_sq h_hat_k Φ_bs_k k).PosDef := by
  rw [matUpBs_eq_streamBlockDiag, posDef_streamBlockDiag_iff]
  intro j; split_ifs
  · exact posDef_of_posSemidef_add_smul_one hΦ (div_pos hσ hPt)
  · exact posDef_of_posSemidef_add_smul_one
      ((Matrix.posSemidef_vecMulVec_self_star h_hat_k).add hΦ) (div_pos hσ hPt)

/-- `matUpBs` is positive semidefinite when `0 < P_t`, `0 < σ_sq`, and `Φ_bs_k` is PSD. -/
theorem posSemidef_matUpBs {N : Type*} [Finite N] [DecidableEq N] {K_t : ℕ} {P_t σ_sq : ℝ}
    (hPt : 0 < P_t) (hσ : 0 < σ_sq) (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ}
    (hΦ : Φ_bs_k.PosSemidef) (k : Fin K_t) : (matUpBs P_t σ_sq h_hat_k Φ_bs_k k).PosSemidef :=
  (posDef_matUpBs hPt hσ h_hat_k hΦ k).posSemidef

/-- `streamBlockDiag` representation of `matCpBs`. -/
theorem matCpBs_eq_streamBlockDiag {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    matCpBs K_s P_s P_t z_hat_k Φ_sat_k = streamBlockDiag (Fin.cases 0 (fun _ : Fin K_s ↦
      ((P_s / P_t : ℝ) : ℂ) • (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k))) := by
  rw [matCpBs_def, privStreamProj_def, diagonal_kronecker_eq_streamBlockDiag,
    ← streamBlockDiag_smul]
  congr 1; funext s; exact Fin.cases (by simp) (fun _ ↦ by simp) s

/-- `matCpBs` is Hermitian whenever `Φ_sat_k` is Hermitian. -/
theorem isHermitian_matCpBs {M : Type*} [Finite M] (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ} (hΦ : Φ_sat_k.IsHermitian) :
    (matCpBs K_s P_s P_t z_hat_k Φ_sat_k).IsHermitian := by
  rw [matCpBs_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  exact Fin.cases Matrix.isHermitian_zero (fun _ ↦ isHermitian_ofReal_smul
    ((Matrix.posSemidef_vecMulVec_self_star z_hat_k).isHermitian.add hΦ))

/-- `matCpBs` is positive semidefinite when `0 ≤ P_s`, `0 ≤ P_t`, and `Φ_sat_k` is PSD. -/
theorem posSemidef_matCpBs {M : Type*} [Finite M] (K_s : ℕ) {P_s P_t : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t) (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ}
    (hΦ : Φ_sat_k.PosSemidef) : (matCpBs K_s P_s P_t z_hat_k Φ_sat_k).PosSemidef := by
  rw [matCpBs_eq_streamBlockDiag, posSemidef_streamBlockDiag_iff]
  exact Fin.cases Matrix.PosSemidef.zero (fun _ ↦ posSemidef_ofReal_smul (div_nonneg hPs hPt)
    ((Matrix.posSemidef_vecMulVec_self_star z_hat_k).add hΦ))

/-- `streamBlockDiag` representation of `matSpSat`. -/
theorem matSpSat_eq_streamBlockDiag {M : Type*} {K_s : ℕ} (g_hat_u : M → ℂ) (u : Fin K_s) :
    matSpSat g_hat_u u = streamBlockDiag (Fin.cases 0 (fun i : Fin K_s ↦
      if i = u then Matrix.vecMulVec g_hat_u (star g_hat_u) else 0)) := by
  rw [matSpSat_def, single_vecMulVec_kronecker_eq_streamBlockDiag]
  congr 1; funext s
  exact Fin.cases (by simp [(Fin.succ_ne_zero u).symm]) (fun i ↦ by simp [Fin.succ_inj]) s

/-- `matSpSat` is Hermitian. -/
theorem isHermitian_matSpSat {M : Type*} [Finite M] {K_s : ℕ} (g_hat_u : M → ℂ) (u : Fin K_s) :
    (matSpSat g_hat_u u).IsHermitian := by
  rw [matSpSat_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  exact Fin.cases Matrix.isHermitian_zero fun i ↦ by
    simp only [Fin.cases_succ]; split_ifs
    · exact (Matrix.posSemidef_vecMulVec_self_star g_hat_u).isHermitian
    · exact Matrix.isHermitian_zero

/-- `matSpSat` is positive semidefinite. -/
theorem posSemidef_matSpSat {M : Type*} [Finite M] {K_s : ℕ} (g_hat_u : M → ℂ) (u : Fin K_s) :
    (matSpSat g_hat_u u).PosSemidef := by
  rw [matSpSat_eq_streamBlockDiag, posSemidef_streamBlockDiag_iff]
  exact Fin.cases Matrix.PosSemidef.zero fun i ↦ by
    simp only [Fin.cases_succ]; split_ifs
    · exact Matrix.posSemidef_vecMulVec_self_star g_hat_u
    · exact Matrix.PosSemidef.zero

/-- `streamBlockDiag` representation of `matUpSat`. -/
theorem matUpSat_eq_streamBlockDiag {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) (u : Fin K_s) :
    matUpSat P_s σ_sq g_hat_u Ψ_sat_u u = streamBlockDiag (Fin.cases
      (((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix M M ℂ))
      (fun i : Fin K_s ↦
        if i = u then Ψ_sat_u + ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix M M ℂ)
        else Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u +
          ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix M M ℂ))) := by
  rw [matUpSat_def, privStreamProj_def, diagonal_kronecker_eq_streamBlockDiag,
    ← streamBlockDiag_one, ← streamBlockDiag_smul, matSpSat_eq_streamBlockDiag]
  ext ⟨s, m₁⟩ ⟨t, m₂⟩
  by_cases hst : s = t
  · subst hst; induction s using Fin.cases with
    | zero => simp [Matrix.one_apply]
    | succ i =>
      by_cases hiu : i = u
      · simp only [hiu, streamBlockDiag_apply, ↓reduceIte, Matrix.sub_apply, Matrix.add_apply,
          Fin.cases_succ, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; ring
      · simp [hiu, Matrix.one_apply]
  · simp [hst]

/-- `matUpSat` is Hermitian whenever `Ψ_sat_u` is Hermitian. -/
theorem isHermitian_matUpSat {M : Type*} [Finite M] [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ} (hΨ : Ψ_sat_u.IsHermitian) (u : Fin K_s) :
    (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u).IsHermitian := by
  rw [matUpSat_eq_streamBlockDiag, isHermitian_streamBlockDiag_iff]
  have h1 := isHermitian_ofReal_smul (r := σ_sq / P_s) (Matrix.isHermitian_one (n := M))
  exact Fin.cases (h1) fun i ↦ by
    simp only [Fin.cases_succ]; split_ifs
    · exact hΨ.add h1
    · exact ((Matrix.posSemidef_vecMulVec_self_star g_hat_u).isHermitian.add hΨ).add h1

/-- `matUpSat` is strictly positive definite when `0 < P_s`, `0 < σ_sq`, and `Ψ_sat_u` is PSD. -/
theorem posDef_matUpSat {M : Type*} [Finite M] [DecidableEq M] {K_s : ℕ} {P_s σ_sq : ℝ}
    (hPs : 0 < P_s) (hσ : 0 < σ_sq) (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ}
    (hΨ : Ψ_sat_u.PosSemidef) (u : Fin K_s) : (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u).PosDef := by
  rw [matUpSat_eq_streamBlockDiag, posDef_streamBlockDiag_iff]
  exact Fin.cases (posDef_ofReal_smul_one (div_pos hσ hPs)) fun i ↦ by
    simp only [Fin.cases_succ]; split_ifs
    · exact posDef_of_posSemidef_add_smul_one hΨ (div_pos hσ hPs)
    · exact posDef_of_posSemidef_add_smul_one
        ((Matrix.posSemidef_vecMulVec_self_star g_hat_u).add hΨ) (div_pos hσ hPs)

/-- `matUpSat` is positive semidefinite when `0 < P_s`, `0 < σ_sq`, and `Ψ_sat_u` is PSD. -/
theorem posSemidef_matUpSat {M : Type*} [Finite M] [DecidableEq M] {K_s : ℕ} {P_s σ_sq : ℝ}
    (hPs : 0 < P_s) (hσ : 0 < σ_sq) (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ}
    (hΨ : Ψ_sat_u.PosSemidef) (u : Fin K_s) : (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u).PosSemidef :=
  (posDef_matUpSat hPs hσ g_hat_u hΨ u).posSemidef

/-! ### 4. Unit-Sphere Equivalence & Source Discrepancy Counterexamples -/

private lemma ne_zero_of_normSqVec_eq_one {ι : Type*} [Fintype ι] {x : ι → ℂ}
    (hx : normSqVec x = 1) : x ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hx; norm_num at hx

private lemma div_add_div_self {a b : ℝ} (hb : b ≠ 0) : (a + b) / b = 1 + a / b := by
  field_simp; ring

private lemma quadForm_matUcBs {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (v : Fin K_t → N → ℂ)
    (hv : normSqVec (stackPrecoderBs v) = 1) :
    hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) (stackPrecoderBs v) =
      (∑ j : Fin K_t, (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
        σ_sq / P_t := by
  rw [matUcBs_def, one_kronecker_eq_streamBlockDiag, hermitianQuadForm_add,
    hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hv, mul_one,
    hermitianQuadForm_streamBlockDiag]
  simp [hermitianQuadForm_add, hermitianQuadForm_vecMulVec_self_star]

private lemma quadForm_matScBs {M : Type*} [Fintype M] {K_s : ℕ} (P_s P_t : ℝ)
    (z_hat_k f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    hermitianQuadForm (matScBs K_s P_s P_t z_hat_k) (stackPrecoderSat f_c f_p) =
      (P_s / P_t) * ‖star z_hat_k ⬝ᵥ f_c‖ ^ 2 := by
  rw [matScBs_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, hermitianQuadForm_zero, Finset.sum_const_zero,
    add_zero, hermitianQuadForm_ofReal_smul, stackPrecoderSat_zero,
    hermitianQuadForm_vecMulVec_self_star]

private lemma quadForm_matCcBs {M : Type*} [Fintype M] {K_s : ℕ} (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) (stackPrecoderSat f_c f_p) =
      (P_s / P_t) * hermitianQuadForm Φ_sat_k f_c +
        (P_s / P_t) * ∑ i : Fin K_s,
          (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i)) := by
  rw [matCcBs_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ,
    Finset.mul_sum]
  simp only [Fin.cases_zero, Fin.cases_succ, hermitianQuadForm_ofReal_smul, hermitianQuadForm_add,
    stackPrecoderSat_zero, stackPrecoderSat_succ, hermitianQuadForm_vecMulVec_self_star]

private lemma quadForm_matCpBs {M : Type*} [Fintype M] {K_s : ℕ} (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    hermitianQuadForm (matCpBs K_s P_s P_t z_hat_k Φ_sat_k) (stackPrecoderSat f_c f_p) =
      (P_s / P_t) * ∑ i : Fin K_s,
        (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i)) := by
  rw [matCpBs_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ,
    Finset.mul_sum]
  simp only [Fin.cases_zero, Fin.cases_succ, hermitianQuadForm_zero, zero_add,
    hermitianQuadForm_ofReal_smul, hermitianQuadForm_add, stackPrecoderSat_succ,
    hermitianQuadForm_vecMulVec_self_star]

/-- Unit-sphere equivalence `stackedRateCommonTu = rateCommonTuLb` (Eq. `\label{re_R_com_TU}`,
line 468). -/
theorem stackedRateCommonTu_eq_rateCommonTuLb {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {K_s K_t : ℕ} {P_s P_t σ_sq : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ} (hΦ_bs : Φ_bs_k.PosSemidef)
    (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ} (hΦ_sat : Φ_sat_k.PosSemidef)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ)
    (hv : normSqVec (stackPrecoderBs v) = 1) :
    stackedRateCommonTu P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k
        (stackPrecoderSat f_c f_p) (stackPrecoderBs v) =
      rateCommonTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_c f_p v := by
  have hden_pos : 0 < hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) (stackPrecoderBs v) +
      hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) (stackPrecoderSat f_c f_p) :=
    add_pos_of_pos_of_nonneg (hermitianQuadForm_pos_of_posDef
      (posDef_matUcBs K_t hPt hσ h_hat_k hΦ_bs) (ne_zero_of_normSqVec_eq_one hv))
      (hermitianQuadForm_nonneg_of_posSemidef (posSemidef_matCcBs K_s hPs hPt.le z_hat_k hΦ_sat) _)
  rw [stackedRateCommonTu_def, rateCommonTuLb_def, hermitianQuadForm_add,
    show ∀ a b c : ℝ, b + c ≠ 0 → (b + (a + c)) / (b + c) = 1 + a / (b + c) from
      fun a b c h ↦ by field_simp; ring,
    quadForm_matScBs, quadForm_matUcBs P_t σ_sq h_hat_k Φ_bs_k v hv, quadForm_matCcBs]
  · congr 2; congr 1; ring
  · exact hden_pos.ne'

/-- Unit-sphere equivalence `stackedRateCommonSu = rateCommonSuLb` (Eq. `\label{re_R_com_SU}`,
line 478). -/
theorem stackedRateCommonSu_eq_rateCommonSuLb {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    {P_s σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq)
    (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ} (hΨ : Ψ_sat_u.PosSemidef)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (hf : normSqVec (stackPrecoderSat f_c f_p) = 1) :
    stackedRateCommonSu P_s σ_sq g_hat_u Ψ_sat_u (stackPrecoderSat f_c f_p) =
      rateCommonSuLb P_s σ_sq g_hat_u Ψ_sat_u f_c f_p := by
  have hden_pos := hermitianQuadForm_pos_of_posDef (posDef_matUcSat K_s hPs hσ g_hat_u hΨ)
    (ne_zero_of_normSqVec_eq_one hf)
  have hSc : hermitianQuadForm (matScSat K_s g_hat_u) (stackPrecoderSat f_c f_p) =
      ‖star g_hat_u ⬝ᵥ f_c‖ ^ 2 := by
    rw [matScSat_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ]
    simp [hermitianQuadForm_vecMulVec_self_star]
  have hUc : hermitianQuadForm (matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u)
      (stackPrecoderSat f_c f_p) =
      (∑ i : Fin K_s, (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
        hermitianQuadForm Ψ_sat_u f_c + σ_sq / P_s := by
    rw [matUcSat_def, hermitianQuadForm_sub, hermitianQuadForm_add,
      one_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ,
      hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf, mul_one, hSc]
    simp only [stackPrecoderSat_zero, stackPrecoderSat_succ, hermitianQuadForm_add,
      hermitianQuadForm_vecMulVec_self_star]; ring
  rw [stackedRateCommonSu_def, logRayleighQuotient_def, rateCommonSuLb_def, hermitianQuadForm_add,
    div_add_div_self hden_pos.ne', hSc, hUc]

/-- Unit-sphere equivalence `stackedRatePrivateTu = ratePrivateTuLb` (Eq. `\label{re_R_pri_TU}`,
line 487). -/
theorem stackedRatePrivateTu_eq_ratePrivateTuLb {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {K_s K_t : ℕ} {P_s P_t σ_sq : ℝ}
    (hPs : 0 ≤ P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat_k : N → ℂ) {Φ_bs_k : Matrix N N ℂ} (hΦ_bs : Φ_bs_k.PosSemidef)
    (z_hat_k : M → ℂ) {Φ_sat_k : Matrix M M ℂ} (hΦ_sat : Φ_sat_k.PosSemidef)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) (k : Fin K_t)
    (hv : normSqVec (stackPrecoderBs v) = 1) :
    stackedRatePrivateTu P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k
        (stackPrecoderSat f_c f_p) (stackPrecoderBs v) k =
      ratePrivateTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_p v k := by
  have hden_pos : 0 < hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) (stackPrecoderBs v) +
      hermitianQuadForm (matCpBs K_s P_s P_t z_hat_k Φ_sat_k) (stackPrecoderSat f_c f_p) :=
    add_pos_of_pos_of_nonneg (hermitianQuadForm_pos_of_posDef
      (posDef_matUpBs hPt hσ h_hat_k hΦ_bs k) (ne_zero_of_normSqVec_eq_one hv))
      (hermitianQuadForm_nonneg_of_posSemidef (posSemidef_matCpBs K_s hPs hPt.le z_hat_k hΦ_sat) _)
  have hSp : hermitianQuadForm (matSpBs h_hat_k k) (stackPrecoderBs v) =
      ‖star h_hat_k ⬝ᵥ v k‖ ^ 2 := by
    rw [matSpBs_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Finset.sum_eq_single k]
    · simp [hermitianQuadForm_vecMulVec_self_star]
    · intro j _ hjk; simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hUp : hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) (stackPrecoderBs v) =
      (∑ j ∈ Finset.univ.erase k,
        (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
        hermitianQuadForm Φ_bs_k (v k) + σ_sq / P_t := by
    rw [matUpBs_def, hermitianQuadForm_sub, quadForm_matUcBs P_t σ_sq h_hat_k Φ_bs_k v hv, hSp,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
  rw [stackedRatePrivateTu_def, ratePrivateTuLb_def, hermitianQuadForm_add,
    show ∀ a b c : ℝ, b + c ≠ 0 → (a + b + c) / (b + c) = 1 + a / (b + c) from
      fun a b c h ↦ by field_simp; ring,
    hSp, hUp, quadForm_matCpBs]
  · congr 2; congr 1; ring
  · exact hden_pos.ne'

/-- Unit-sphere equivalence `stackedRatePrivateSu = ratePrivateSuLb` (Eq. `\label{re_R_pri_SU}`,
line 498). -/
theorem stackedRatePrivateSu_eq_ratePrivateSuLb {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    {P_s σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq)
    (g_hat_u : M → ℂ) {Ψ_sat_u : Matrix M M ℂ} (hΨ : Ψ_sat_u.PosSemidef)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (u : Fin K_s)
    (hf : normSqVec (stackPrecoderSat f_c f_p) = 1) :
    stackedRatePrivateSu P_s σ_sq g_hat_u Ψ_sat_u (stackPrecoderSat f_c f_p) u =
      ratePrivateSuLb P_s σ_sq g_hat_u Ψ_sat_u f_p u := by
  have hden_pos := hermitianQuadForm_pos_of_posDef (posDef_matUpSat hPs hσ g_hat_u hΨ u)
    (ne_zero_of_normSqVec_eq_one hf)
  have hSp : hermitianQuadForm (matSpSat g_hat_u u) (stackPrecoderSat f_c f_p) =
      ‖star g_hat_u ⬝ᵥ f_p u‖ ^ 2 := by
    rw [matSpSat_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, hermitianQuadForm_zero, zero_add, Fin.cases_succ,
      stackPrecoderSat_succ]
    rw [Finset.sum_eq_single u]
    · simp [hermitianQuadForm_vecMulVec_self_star]
    · intro i _ hiu; simp [hiu]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have hUp : hermitianQuadForm (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) (stackPrecoderSat f_c f_p) =
      (∑ i ∈ Finset.univ.erase u,
        (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
        hermitianQuadForm Ψ_sat_u (f_p u) + σ_sq / P_s := by
    rw [matUpSat_def, hermitianQuadForm_sub, hermitianQuadForm_add, privStreamProj_def,
      diagonal_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ,
      hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, hf, mul_one, hSp]
    simp only [Fin.cases_zero, zero_smul, hermitianQuadForm_zero, zero_add, Fin.cases_succ,
      one_smul, stackPrecoderSat_succ, hermitianQuadForm_add, hermitianQuadForm_vecMulVec_self_star]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; ring
  rw [stackedRatePrivateSu_def, logRayleighQuotient_def, ratePrivateSuLb_def,
    hermitianQuadForm_add, div_add_div_self hden_pos.ne', hSp, hUp]

/-- Unit-sphere equivalence `stackedSumRate = sumRateLbP1` (Eq. `\label{R_sum}`, line 510). -/
theorem stackedSumRate_eq_sumRateLbP1 {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef)
    (z_hat : Fin K_t → M → ℂ) {Φ_sat : Fin K_t → Matrix M M ℂ}
    (hΦ_sat : ∀ k, (Φ_sat k).PosSemidef)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ_bs : ∀ k, (Φ_bs k).PosSemidef)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ)
    (hf : normSqVec (stackPrecoderSat f_c f_p) = 1)
    (hv : normSqVec (stackPrecoderBs v) = 1) :
    stackedSumRate K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
        (stackPrecoderSat f_c f_p) (stackPrecoderBs v) =
      sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c f_p v := by
  rw [stackedSumRate_def, sumRateLbP1_def]
  congr 1
  · congr 1
    · refine Finset.inf'_congr hDec rfl fun x _ ↦ ?_
      rcases x with k | u
      · exact stackedRateCommonTu_eq_rateCommonTuLb hPs.le hPt hσ (h_hat k) (hΦ_bs k) (z_hat k)
          (hΦ_sat k) f_c f_p v hv
      · exact stackedRateCommonSu_eq_rateCommonSuLb hPs hσ (g_hat u) (hΨ u) f_c f_p hf
    · exact Finset.sum_congr rfl fun u _ ↦
        stackedRatePrivateSu_eq_ratePrivateSuLb hPs hσ (g_hat u) (hΨ u) f_c f_p u hf
  · exact Finset.sum_congr rfl fun k _ ↦
      stackedRatePrivateTu_eq_ratePrivateTuLb hPs.le hPt hσ (h_hat k) (hΦ_bs k) (z_hat k)
        (hΦ_sat k) f_c f_p v k hv

/-- Printed Eq. (41) matrix (`\label{ICI_pri_TU}`, line 494) omitting `P_s / P_t` on the
subtracted `w₀ w₀ᴴ` common-stream block. -/
noncomputable def printedMatCpBs {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  (1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
      (((P_s / P_t : ℝ) : ℂ) • (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k)) -
    Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
        (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
      (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k)

/-- Definitional unfolding of `printedMatCpBs`. -/
theorem printedMatCpBs_def {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    printedMatCpBs K_s P_s P_t z_hat_k Φ_sat_k =
      (1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
          (((P_s / P_t : ℝ) : ℂ) • (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k)) -
        Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
            (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
          (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k) := by rfl

/-- Errata counterexample for printed Eq. (41): (i) `printedMatCpBs = matCpBs` when
`P_s = P_t ≠ 0`, and (ii) for `P_s = 1, P_t = 2` on `K_s = 1, M = Fin 1`, `printedMatCpBs` takes
value `-1/2 < 0` on a unit common-only precoder (`f_p = 0`), violating PSD and Eq. (26). -/
theorem counterexample_printed_matCpBs_not_posSemidef_and_mismatch :
    (∀ {M : Type*} (K_s : ℕ) {P : ℝ} (_ : P ≠ 0) (z : M → ℂ) (Φ : Matrix M M ℂ),
      printedMatCpBs K_s P P z Φ = matCpBs K_s P P z Φ) ∧
    (let f_bar : Fin (1 + 1) × Fin 1 → ℂ :=
        stackPrecoderSat (![(1 : ℂ)] : Fin 1 → ℂ) (fun _ : Fin 1 ↦ (0 : Fin 1 → ℂ));
      normSqVec f_bar = 1 ∧
      hermitianQuadForm (printedMatCpBs 1 1 2 (![(1 : ℂ)]) 0) f_bar = -(1 / 2 : ℝ) ∧
      ¬ (printedMatCpBs 1 1 2 (![(1 : ℂ)]) 0).PosSemidef ∧
      hermitianQuadForm (matCpBs 1 1 2 (![(1 : ℂ)]) 0) f_bar = 0) := by
  refine ⟨fun {M} K_s {P} hP z Φ ↦ ?_, ?_⟩
  · rw [printedMatCpBs_def, div_self hP, Complex.ofReal_one, one_smul,
      one_kronecker_eq_streamBlockDiag, single_vecMulVec_kronecker_eq_streamBlockDiag,
      matCpBs_eq_streamBlockDiag, div_self hP, Complex.ofReal_one]
    ext ⟨s, m₁⟩ ⟨t, m₂⟩
    by_cases hst : s = t
    · subst hst; exact Fin.cases (by simp) (fun _ ↦ by simp [Fin.succ_ne_zero]) s
    · simp [hst]
  · dsimp only
    let f_bar := stackPrecoderSat (![(1 : ℂ)] : Fin 1 → ℂ) (fun _ : Fin 1 ↦ (0 : Fin 1 → ℂ))
    have hf : normSqVec f_bar = 1 := by
      dsimp [f_bar]; rw [normSqVec_stackPrecoderSat]; simp [normSqVec_def]
    have hq : hermitianQuadForm (printedMatCpBs 1 1 2 (![(1 : ℂ)]) 0) f_bar = -(1 / 2 : ℝ) := by
      dsimp [f_bar]
      rw [printedMatCpBs_def, hermitianQuadForm_sub, one_kronecker_eq_streamBlockDiag,
        single_vecMulVec_kronecker_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag,
        hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ, Fin.sum_univ_one,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [Fin.succ_ne_zero, ↓reduceIte, stackPrecoderSat_zero, stackPrecoderSat_succ,
        hermitianQuadForm_apply_zero, add_zero, hermitianQuadForm_ofReal_smul,
        hermitianQuadForm_vecMulVec_self_star]
      simp [dotProduct]; norm_num
    exact ⟨hf, hq, fun hpsd ↦ by linarith [hermitianQuadForm_nonneg_of_posSemidef hpsd f_bar],
      by dsimp [f_bar]; rw [quadForm_matCpBs]; simp⟩

/-- Printed Eq. (44) matrix (`\label{IUI_pri_SU}`, lines 503–504) using
`(σ² / P_s) Blkd[0_M, I_{M K_s}]` in place of `(σ² / P_s) I_{M(K_s+1)}`. -/
noncomputable def printedMatUpSat {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) (u : Fin K_s) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  privStreamProj K_s ⊗ₖ (Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u) +
    ((σ_sq / P_s : ℝ) : ℂ) • (privStreamProj K_s ⊗ₖ (1 : Matrix M M ℂ)) -
    matSpSat g_hat_u u

/-- Definitional unfolding of `printedMatUpSat`. -/
theorem printedMatUpSat_def {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) (u : Fin K_s) :
    printedMatUpSat P_s σ_sq g_hat_u Ψ_sat_u u =
      privStreamProj K_s ⊗ₖ (Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u) +
        ((σ_sq / P_s : ℝ) : ℂ) • (privStreamProj K_s ⊗ₖ (1 : Matrix M M ℂ)) -
        matSpSat g_hat_u u := by rfl

/-- Errata counterexample for printed Eq. (44): on `K_s = 1, M = Fin 1, P_s = 1, σ² = 1`,
(i) `printedMatUpSat` vanishes on the unit common-only vector (`¬ PosDef`), and (ii) at equal
common/private power split `1 / √2`, the resulting Rayleigh rate equals `1 ≠ log₂(3/2)`. -/
theorem counterexample_printed_matUpSat_singular_and_mismatch :
    (let f_c0 : Fin 1 → ℂ := ![(1 : ℂ)];
      let f_bar0 := stackPrecoderSat f_c0 (fun _ : Fin 1 ↦ (0 : Fin 1 → ℂ));
      normSqVec f_bar0 = 1 ∧
      hermitianQuadForm (printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1)) f_bar0 = 0 ∧
      ¬ (printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1)).PosDef) ∧
    (let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ);
      let f_eq : Fin 1 → ℂ := ![c];
      let f_bar := stackPrecoderSat f_eq (fun _ : Fin 1 ↦ f_eq);
      normSqVec f_bar = 1 ∧
      logRayleighQuotient (matSpSat (![(1 : ℂ)]) (0 : Fin 1) +
          printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1))
        (printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1)) f_bar = 1 ∧
      ratePrivateSuLb 1 1 (![(1 : ℂ)]) 0 (fun _ : Fin 1 ↦ f_eq) (0 : Fin 1) =
        Real.logb 2 (3 / 2) ∧
      (1 : ℝ) ≠ Real.logb 2 (3 / 2)) := by
  constructor
  · dsimp only
    let f_bar0 := stackPrecoderSat (![(1 : ℂ)] : Fin 1 → ℂ) (fun _ : Fin 1 ↦ (0 : Fin 1 → ℂ))
    have hf0 : normSqVec f_bar0 = 1 := by
      dsimp [f_bar0]; rw [normSqVec_stackPrecoderSat]; simp [normSqVec_def]
    have hq0 : hermitianQuadForm (printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1)) f_bar0 = 0 := by
      dsimp [f_bar0]
      rw [printedMatUpSat_def, hermitianQuadForm_sub, hermitianQuadForm_add, privStreamProj_def,
        diagonal_kronecker_eq_streamBlockDiag, diagonal_kronecker_eq_streamBlockDiag,
        hermitianQuadForm_ofReal_smul, matSpSat_eq_streamBlockDiag,
        hermitianQuadForm_streamBlockDiag, hermitianQuadForm_streamBlockDiag,
        hermitianQuadForm_streamBlockDiag]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.cases_zero, Fin.cases_succ,
        zero_smul, one_smul, hermitianQuadForm_zero, stackPrecoderSat_succ,
        hermitianQuadForm_apply_zero, mul_zero, sub_zero]
    exact ⟨hf0, hq0, fun hpd ↦ by
      linarith [hermitianQuadForm_pos_of_posDef hpd (ne_zero_of_normSqVec_eq_one hf0)]⟩
  · dsimp only
    let f_eq : Fin 1 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ)]
    let f_bar := stackPrecoderSat f_eq (fun _ : Fin 1 ↦ f_eq)
    have hc2 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hf1 : normSqVec f_bar = 1 := by
      dsimp [f_bar, f_eq]; rw [normSqVec_stackPrecoderSat]
      simp only [Fin.sum_univ_one, normSqVec_def, Matrix.cons_val_fin_one, hc2]; norm_num
    have hSp : hermitianQuadForm (matSpSat (![(1 : ℂ)]) (0 : Fin 1)) f_bar = 1 / 2 := by
      dsimp [f_bar, f_eq]
      rw [matSpSat_eq_streamBlockDiag, hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ,
        Fin.sum_univ_one]
      simp only [Fin.cases_zero, Fin.cases_succ, hermitianQuadForm_zero, zero_add, ↓reduceIte,
        stackPrecoderSat_succ, hermitianQuadForm_vecMulVec_self_star]
      simp [dotProduct]
    have hUp : hermitianQuadForm (printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1)) f_bar =
        1 / 2 := by
      dsimp [f_bar, f_eq]
      rw [printedMatUpSat_def, hermitianQuadForm_sub, hermitianQuadForm_add, privStreamProj_def,
        diagonal_kronecker_eq_streamBlockDiag, diagonal_kronecker_eq_streamBlockDiag,
        hermitianQuadForm_ofReal_smul, hermitianQuadForm_streamBlockDiag,
        hermitianQuadForm_streamBlockDiag, Fin.sum_univ_succ, Fin.sum_univ_one,
        Fin.sum_univ_succ, Fin.sum_univ_one, hSp]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_smul, one_smul, hermitianQuadForm_zero,
        zero_add, stackPrecoderSat_succ, hermitianQuadForm_add,
        hermitianQuadForm_vecMulVec_self_star, hermitianQuadForm_one, div_self one_ne_zero]
      simp [normSqVec_def, dotProduct]
    have hray : logRayleighQuotient
        (matSpSat (![(1 : ℂ)]) (0 : Fin 1) + printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1))
        (printedMatUpSat 1 1 (![(1 : ℂ)]) 0 (0 : Fin 1)) f_bar = 1 := by
      rw [logRayleighQuotient_def, hermitianQuadForm_add, hSp, hUp,
        show ((1 / 2 : ℝ) + 1 / 2) / (1 / 2) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    have hlb : ratePrivateSuLb 1 1 (![(1 : ℂ)]) 0 (fun _ : Fin 1 ↦ f_eq) (0 : Fin 1) =
        Real.logb 2 (3 / 2) := by
      rw [ratePrivateSuLb_def, show Finset.univ.erase (0 : Fin 1) = ∅ by decide]
      simp only [Finset.sum_empty, zero_add, hermitianQuadForm_zero, div_self one_ne_zero]
      simp [f_eq, dotProduct]; norm_num
    have hne : (1 : ℝ) ≠ Real.logb 2 (3 / 2) :=
      ((Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)).trans_eq
        (Real.logb_self_eq_one one_lt_two)).ne'
    exact ⟨hf1, hray, hlb, hne⟩

end Papers.arxiv_2309_06325
