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

public import PaperLib.Optimization.Waterfilling
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2302_03656.ChannelModel

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Sensing Rate Water-Filling Optimization and High-SNR Asymptotics

This module formalizes the sensing rate optimization, exact water-filling power allocation,
waveform achievability, and high-SNR asymptotic characterization for communications-centric
successive interference cancellation (C-SIC) and sensing-centric successive interference
cancellation (S-SIC) in uplink NOMA-ISAC, following Chongjun Ouyang, Yuanwei Liu, and
Hongwen Yang, *Revealing the Impact of SIC in NOMA-ISAC* (`arXiv:2302.03656v1`).

## Main declarations

* `Papers.arxiv_2302_03656.det_one_add_conjTranspose_mul_mul_self`: Weinstein–Aronszajn
  determinant identity `det (1 + c • Sᴴ R S) = det (I + c • R S Sᴴ)`.
* `Papers.arxiv_2302_03656.det_one_add_smul_conjTranspose_mul_mul_le`: spectral diagonal
  upper bound on `Re (det (I + σ⁻² Sᴴ R S))` with diagonal power sum `Re (tr (S Sᴴ))`.
* `Papers.arxiv_2302_03656.waterfillingTotalPower`,
  `Papers.arxiv_2302_03656.waterfillingLevel`,
  `Papers.arxiv_2302_03656.waterfillingAlloc`: water-filling power equation, unique water
  level in `[min_n (σ² / λ_n), ∞)`, optimal allocation, and KKT optimality inequality via
  `Optimization.waterfillingAlloc`.
* `Papers.arxiv_2302_03656.exists_waveform_with_gram_diagonal`: explicit construction of a
  sensing waveform `S ∈ ℂ^{N × L}` (`L ≥ N`) realizing `S Sᴴ = Uᴴ diag(s) U` and the diagonal
  sum-of-logarithms sensing rate.
* `Papers.arxiv_2302_03656.maxSensingRateCSIC`,
  `Papers.arxiv_2302_03656.maxSensingRateCSIC_eq_waterfilling`,
  `Papers.arxiv_2302_03656.maxSensingRateCSIC_attained`: exact water-filling characterization
  and achievability for the maximum C-SIC sensing rate.
* `Papers.arxiv_2302_03656.maxSensingRateSSIC`,
  `Papers.arxiv_2302_03656.maxSensingRateSSIC_eq_waterfilling`,
  `Papers.arxiv_2302_03656.maxSensingRateSSIC_attained`: exact water-filling characterization
  and achievability for the maximum S-SIC sensing rate.
* `Papers.arxiv_2302_03656.sensingHighSNRSlopeCSIC`,
  `Papers.arxiv_2302_03656.sensingPowerOffsetCSIC`,
  `Papers.arxiv_2302_03656.tendsto_maxSensingRateCSIC_sub_asymptotic`,
  `Papers.arxiv_2302_03656.sensingHighSNRSlopeSSIC`,
  `Papers.arxiv_2302_03656.sensingPowerOffsetSSIC`,
  `Papers.arxiv_2302_03656.tendsto_maxSensingRateSSIC_sub_asymptotic`: high-SNR slopes,
  high-SNR power offsets, and asymptotic limits as `p_s → ∞`.

## Source correspondence

* Section III-A1, Eqs. (3)–(5), Theorem 1:
  `maxSensingRateCSIC`, `maxSensingRateCSIC_eq_waterfilling`,
  `maxSensingRateCSIC_attained`, `sensingHighSNRSlopeCSIC`, `sensingPowerOffsetCSIC`,
  `tendsto_maxSensingRateCSIC_sub_asymptotic`.
* Section III-B2, Eqs. (10)–(12), Theorem 6:
  `maxSensingRateSSIC`, `maxSensingRateSSIC_eq_waterfilling`, `maxSensingRateSSIC_attained`,
  `sensingHighSNRSlopeSSIC`, `sensingPowerOffsetSSIC`,
  `tendsto_maxSensingRateSSIC_sub_asymptotic`.

## Formalization Notes

None for Sections III-A1 and III-B2 (`arXiv:2302.03656v1`).
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2302_03656

/-! ### Determinant and Hadamard Diagonal Bounds -/

/-- Weinstein–Aronszajn determinant identity for complex rectangular matrices:
`det (1 + c • (Sᴴ * R * S)) = det (1 + c • (R * (S * Sᴴ)))`. -/
theorem det_one_add_conjTranspose_mul_mul_self {N L : ℕ}
    (R : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin L) ℂ) (c : ℂ) :
    (1 + c • (Sᴴ * R * S)).det = (1 + c • (R * (S * Sᴴ))).det := by
  have h1 : c • (Sᴴ * R * S) = (c • Sᴴ) * (R * S) := by
    rw [Matrix.mul_assoc, Matrix.smul_mul]
  have h2 : (R * S) * (c • Sᴴ) = c • (R * (S * Sᴴ)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [h1, Matrix.det_one_add_mul_comm, h2]

private theorem complex_re_le_of_le {z w : ℂ} (h : z ≤ w) : z.re ≤ w.re :=
  (Complex.le_def.mp h).1

/-- Every diagonal eigenvalue entry in a unitary eigendecomposition `R = Uᴴ * diag(λ) * U` of a
positive-definite Hermitian matrix `R` is strictly positive. -/
theorem pos_eigenvalues_of_unitary_diag {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) (n : Fin N) :
    0 < lam n := by
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hdiag : Matrix.diagonal (Complex.ofReal ∘ lam) = U * R * Uᴴ := by
    rw [hR_ed]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul, Matrix.mul_one]
  have hinj : Function.Injective (fun v : Fin N → ℂ ↦ v ᵥ* U) := by
    intro v w hvw
    dsimp only at hvw
    calc
      v = v ᵥ* (1 : Matrix (Fin N) (Fin N) ℂ) := (Matrix.vecMul_one v).symm
      _ = (v ᵥ* U) ᵥ* Uᴴ := by rw [← hUU, Matrix.vecMul_vecMul]
      _ = (w ᵥ* U) ᵥ* Uᴴ := by rw [hvw]
      _ = w := by rw [Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
  have hD_pos : (Matrix.diagonal (Complex.ofReal ∘ lam)).PosDef := by
    rw [hdiag]
    exact hR.mul_mul_conjTranspose_same hinj
  have h_entry : (0 : ℂ) < ((lam n : ℝ) : ℂ) := by
    simpa using (hD_pos.diag_pos (i := n))
  have h_nonneg : 0 ≤ lam n := by
    simpa using complex_re_le_of_le (le_of_lt h_entry)
  have h_ne : lam n ≠ 0 := Complex.ofReal_ne_zero.mp (ne_of_gt h_entry)
  exact lt_of_le_of_ne h_nonneg (Ne.symm h_ne)

/-- Diagonal spectral upper bound on `Re (det (1 + σ⁻² Sᴴ R S))` for any sensing waveform `S`,
with diagonal powers summing to `Re (tr (S Sᴴ))`. -/
theorem det_one_add_smul_conjTranspose_mul_mul_le {N L : ℕ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin N) (Fin L) ℂ) :
    let s : Fin N → ℝ := fun n ↦ ((U * (S * Sᴴ) * Uᴴ) n n).re
    (∀ n, 0 ≤ s n) ∧ (∑ n, s n = ((S * Sᴴ).trace).re) ∧
      ((1 + (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det).re ≤
        ∏ n : Fin N, (1 + σ_sq⁻¹ * lam n * s n) := by
  intro s
  have hlam : ∀ n, 0 < lam n := pos_eigenvalues_of_unitary_diag hR hU hR_ed
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hU_adj_U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  let W : Matrix (Fin N) (Fin N) ℂ := U * (S * Sᴴ) * Uᴴ
  have hW_eq : W = (U * S)ᴴᴴ * (U * S)ᴴ := by
    simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hW_psd : W.PosSemidef := by
    rw [hW_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self (U * S)ᴴ
  refine ⟨fun n ↦ complex_re_le_of_le (hW_psd.diag_nonneg (i := n)), ?_, ?_⟩
  · have htr : W.trace = (S * Sᴴ).trace := by
      calc
        (U * (S * Sᴴ) * Uᴴ).trace = (Uᴴ * (U * (S * Sᴴ))).trace := by
          rw [Matrix.trace_mul_comm]
        _ = ((Uᴴ * U) * (S * Sᴴ)).trace := by rw [Matrix.mul_assoc]
        _ = (S * Sᴴ).trace := by rw [hU_adj_U, Matrix.one_mul]
    have hsum : ∑ n : Fin N, s n = (W.trace).re := by
      simp [s, W, Matrix.trace]
    rw [hsum, htr]
  · let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Complex.ofReal ∘ lam)
    let Dhalf : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun n ↦ (Real.sqrt (lam n) : ℂ)
    have hDhalf_herm : Dhalfᴴ = Dhalf := by
      ext i j
      by_cases hij : i = j <;> simp [Dhalf, hij, eq_comm]
    have hDhalf_sq : Dhalf * Dhalf = D := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Dhalf, D, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlam i))]
      · simp [Dhalf, D, hij]
    have hdet1 :
        (1 + (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det = (1 + (σ_sq⁻¹ : ℂ) • (D * W)).det := by
      rw [det_one_add_conjTranspose_mul_mul_self, hR_ed]
      have hconj :
          1 + (σ_sq⁻¹ : ℂ) • (Uᴴ * D * U * (S * Sᴴ)) =
            Uᴴ * (1 + (σ_sq⁻¹ : ℂ) • (D * W)) * U := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_adj_U,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, W, D]
      rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        hU_adj_U, Matrix.det_one, one_mul]
    let A : Matrix (Fin N) (Fin N) ℂ := 1 + (σ_sq⁻¹ : ℂ) • (Dhalf * W * Dhalf)
    have hdet2 : (1 + (σ_sq⁻¹ : ℂ) • (D * W)).det = A.det := by
      have hl : (σ_sq⁻¹ : ℂ) • (D * W) = ((σ_sq⁻¹ : ℂ) • Dhalf) * (Dhalf * W) := by
        rw [← hDhalf_sq, Matrix.smul_mul, Matrix.mul_assoc]
      have hr : (Dhalf * W) * ((σ_sq⁻¹ : ℂ) • Dhalf) = (σ_sq⁻¹ : ℂ) • (Dhalf * W * Dhalf) := by
        rw [Matrix.mul_smul, Matrix.mul_assoc]
      rw [hl, Matrix.det_one_add_mul_comm, hr]
    have hA_psd : A.PosSemidef := by
      have hDWD : (Dhalf * W * Dhalf).PosSemidef := by
        simpa only [hDhalf_herm] using hW_psd.mul_mul_conjTranspose_same Dhalf
      have hsmul : ((σ_sq⁻¹ : ℂ) • (Dhalf * W * Dhalf)).PosSemidef := by
        have h' := hDWD.smul (inv_nonneg.mpr (le_of_lt hσ))
        have heq : ((σ_sq⁻¹ : ℂ) • (Dhalf * W * Dhalf)) = (σ_sq⁻¹ : ℝ) • (Dhalf * W * Dhalf) := by
          ext i j
          simp [Complex.real_smul]
        rwa [heq]
      exact Matrix.PosSemidef.one.add hsmul
    have hdiag_re (n : Fin N) : (A n n).re = 1 + σ_sq⁻¹ * lam n * s n := by
      have hsq : Real.sqrt (lam n) * Real.sqrt (lam n) = lam n :=
        Real.mul_self_sqrt (le_of_lt (hlam n))
      have hentry : A n n = 1 + ((σ_sq⁻¹ * lam n : ℝ) : ℂ) * W n n := by
        calc
          A n n =
              1 + (σ_sq⁻¹ : ℂ) * ((Real.sqrt (lam n) : ℂ) * W n n * (Real.sqrt (lam n) : ℂ)) := by
            simp [A, Dhalf]
          _ = 1 + (σ_sq⁻¹ : ℂ) * (((Real.sqrt (lam n) * Real.sqrt (lam n) : ℝ) : ℂ) * W n n) := by
            push_cast
            ring
          _ = 1 + ((σ_sq⁻¹ * lam n : ℝ) : ℂ) * W n n := by
            rw [hsq]
            push_cast
            ring
      rw [hentry, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      simp [s, W]
    rw [hdet1, hdet2]
    calc
      A.det.re ≤ ∏ n : Fin N, (A n n).re := by
        simpa using hA_psd.re_det_le_prod_re_diag
      _ = ∏ n : Fin N, (1 + σ_sq⁻¹ * lam n * s n) := by simp_rw [hdiag_re]

/-! ### Water-Filling Power Allocation and KKT Optimality -/

/-- Total allocated sensing power `∑_{n=1}^N max(0, μ - σ² / λ_n)` as a function of the
water-filling level `μ = ν⁻¹`. -/
noncomputable def waterfillingTotalPower (N : ℕ) (σ_sq : ℝ) (lam : Fin N → ℝ) (μ : ℝ) : ℝ :=
  ∑ n : Fin N, max 0 (μ - σ_sq * (lam n)⁻¹)

/-- Minimum noise-to-gain ratio `min_n (σ² / λ_n)` across the `N` eigenchannels. -/
noncomputable def minNoiseToGainRatio {N : ℕ} (hN : 0 < N) (σ_sq : ℝ)
    (lam : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun n ↦ σ_sq * (lam n)⁻¹)

theorem exists_waterfillingLevel {N : ℕ} (hN : 0 < N) (σ_sq : ℝ)
    (lam : Fin N → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∃ μ ∈ Set.Ici (minNoiseToGainRatio hN σ_sq lam),
      waterfillingTotalPower N σ_sq lam μ = P := by
  let μ_min := minNoiseToGainRatio hN σ_sq lam
  have h_lo : waterfillingTotalPower N σ_sq lam μ_min ≤ P := by
    have hzero : waterfillingTotalPower N σ_sq lam μ_min = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      exact max_eq_left (sub_nonpos.mpr (Finset.inf'_le _ (Finset.mem_univ n)))
    rw [hzero]
    exact hP
  have h_hi : P ≤ waterfillingTotalPower N σ_sq lam (μ_min + P) := by
    obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun n ↦ σ_sq * (lam n)⁻¹)
    have hterm : max 0 (μ_min + P - σ_sq * (lam n₀)⁻¹) = P := by
      dsimp only [μ_min, minNoiseToGainRatio]
      rw [← hn₀, add_sub_cancel_left, max_eq_right hP]
    calc
      P = max 0 (μ_min + P - σ_sq * (lam n₀)⁻¹) := hterm.symm
      _ ≤ ∑ n : Fin N, max 0 (μ_min + P - σ_sq * (lam n)⁻¹) :=
          Finset.single_le_sum (f := fun n ↦ max 0 (μ_min + P - σ_sq * (lam n)⁻¹))
            (fun n _ ↦ le_max_left 0 _) (Finset.mem_univ n₀)
  have hcont : Continuous (waterfillingTotalPower N σ_sq lam) := by
    unfold waterfillingTotalPower
    fun_prop
  obtain ⟨μ, hμ_mem, hμ_eq⟩ :=
    intermediate_value_Icc (le_add_of_nonneg_right hP) hcont.continuousOn ⟨h_lo, h_hi⟩
  exact ⟨μ, hμ_mem.1, hμ_eq⟩

/-- Unique water-filling level `μ = ν⁻¹ ≥ min_n (σ² / λ_n)` solving
`∑_{n=1}^N max(0, μ - σ² / λ_n) = P` when `0 < N`, `0 < σ_sq`, `∀ n, 0 < λ n`, and `0 ≤ P`. -/
noncomputable def waterfillingLevel (N : ℕ) (σ_sq : ℝ) (lam : Fin N → ℝ) (P : ℝ) : ℝ :=
  if h : 0 < N ∧ 0 < σ_sq ∧ (∀ n, 0 < lam n) ∧ 0 ≤ P then
    Classical.choose (exists_waterfillingLevel h.1 σ_sq lam h.2.2.2)
  else
    0

/-- Optimal water-filling power allocation `s_n^\star = max(0, μ - σ² / λ_n)` for mode `n`,
expressed via `Optimization.waterfillingAlloc`. -/
noncomputable def waterfillingAlloc (N : ℕ) (σ_sq : ℝ) (lam : Fin N → ℝ) (P : ℝ)
    (n : Fin N) : ℝ :=
  Optimization.waterfillingAlloc (fun _ : Fin N ↦ 1) (fun k ↦ lam k / σ_sq)
    (waterfillingLevel N σ_sq lam P)⁻¹ n

/-- Definitional unfolding of `waterfillingAlloc`. -/
theorem waterfillingAlloc_def (N : ℕ) (σ_sq : ℝ) (lam : Fin N → ℝ) (P : ℝ) (n : Fin N) :
    waterfillingAlloc N σ_sq lam P n =
      max 0 (waterfillingLevel N σ_sq lam P - σ_sq * (lam n)⁻¹) := by
  simp [waterfillingAlloc, Optimization.waterfillingAlloc_apply, div_eq_mul_inv, mul_comm]

theorem waterfillingLevel_mem_Ici {N : ℕ} (hN : 0 < N) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) {P : ℝ} (hP : 0 ≤ P) :
    minNoiseToGainRatio hN σ_sq lam ≤ waterfillingLevel N σ_sq lam P := by
  have h : 0 < N ∧ 0 < σ_sq ∧ (∀ n, 0 < lam n) ∧ 0 ≤ P := ⟨hN, hσ, hlam, hP⟩
  unfold waterfillingLevel
  split_ifs
  exact (Classical.choose_spec (exists_waterfillingLevel hN σ_sq lam hP)).1

theorem waterfillingLevel_pos {N : ℕ} (hN : 0 < N) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) {P : ℝ} (hP : 0 ≤ P) :
    0 < waterfillingLevel N σ_sq lam P := by
  have hmin_pos : 0 < minNoiseToGainRatio hN σ_sq lam := by
    unfold minNoiseToGainRatio
    rw [Finset.lt_inf'_iff]
    exact fun n _ ↦ mul_pos hσ (inv_pos.mpr (hlam n))
  exact lt_of_lt_of_le hmin_pos (waterfillingLevel_mem_Ici hN hσ hlam hP)

theorem waterfillingTotalPower_waterfillingLevel {N : ℕ} (hN : 0 < N) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) {P : ℝ} (hP : 0 ≤ P) :
    waterfillingTotalPower N σ_sq lam (waterfillingLevel N σ_sq lam P) = P := by
  have h : 0 < N ∧ 0 < σ_sq ∧ (∀ n, 0 < lam n) ∧ 0 ≤ P := ⟨hN, hσ, hlam, hP⟩
  unfold waterfillingLevel
  split_ifs
  exact (Classical.choose_spec (exists_waterfillingLevel hN σ_sq lam hP)).2

theorem waterfillingTotalPower_strictMonoOn {N : ℕ} (hN : 0 < N) (σ_sq : ℝ) (lam : Fin N → ℝ) :
    StrictMonoOn (waterfillingTotalPower N σ_sq lam)
      (Set.Ici (minNoiseToGainRatio hN σ_sq lam)) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun n ↦ σ_sq * (lam n)⁻¹)
  refine Finset.sum_lt_sum (fun n _ ↦ max_le_max_left 0 (sub_le_sub_right (le_of_lt hlt) _))
    ⟨n₀, Finset.mem_univ n₀, ?_⟩
  have hle₀ : 0 ≤ μ₁ - σ_sq * (lam n₀)⁻¹ := sub_nonneg.mpr (hn₀ ▸ hμ₁)
  have hlt₀ : μ₁ - σ_sq * (lam n₀)⁻¹ < μ₂ - σ_sq * (lam n₀)⁻¹ := sub_lt_sub_right hlt _
  rw [max_eq_right hle₀, max_eq_right (le_of_lt (lt_of_le_of_lt hle₀ hlt₀))]
  exact hlt₀

theorem waterfillingLevel_unique {N : ℕ} (hN : 0 < N) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) {P μ : ℝ} (hP : 0 ≤ P)
    (hμ_ge : minNoiseToGainRatio hN σ_sq lam ≤ μ)
    (hμ_eq : waterfillingTotalPower N σ_sq lam μ = P) :
    μ = waterfillingLevel N σ_sq lam P :=
  (waterfillingTotalPower_strictMonoOn hN σ_sq lam).injOn hμ_ge
    (waterfillingLevel_mem_Ici hN hσ hlam hP)
    (hμ_eq.trans (waterfillingTotalPower_waterfillingLevel hN hσ hlam hP).symm)

theorem waterfillingAlloc_nonneg (N : ℕ) (σ_sq : ℝ) (lam : Fin N → ℝ) (P : ℝ) (n : Fin N) :
    0 ≤ waterfillingAlloc N σ_sq lam P n :=
  Optimization.waterfillingAlloc_nonneg _ _ _ _

theorem sum_waterfillingAlloc {N : ℕ} (hN : 0 < N) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) {P : ℝ} (hP : 0 ≤ P) :
    ∑ n : Fin N, waterfillingAlloc N σ_sq lam P n = P := by
  simp_rw [waterfillingAlloc_def]
  exact waterfillingTotalPower_waterfillingLevel hN hσ hlam hP

/-- KKT global optimality of the water-filling power allocation over the simplex
`{s : Fin N → ℝ | (∀ n, 0 ≤ s n) ∧ ∑ n, s n ≤ P}` via
`Optimization.isMaxOn_waterfillingAlloc_logb`. -/
theorem waterfillingAlloc_optimal {N : ℕ} (hN : 0 < N) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n) {P : ℝ} (hP : 0 ≤ P)
    {s : Fin N → ℝ} (hs : ∀ n, 0 ≤ s n) (hsum : ∑ n : Fin N, s n ≤ P) :
    ∑ n : Fin N, Real.logb 2 (1 + σ_sq⁻¹ * lam n * s n) ≤
      ∑ n : Fin N, Real.logb 2 (1 + σ_sq⁻¹ * lam n * waterfillingAlloc N σ_sq lam P n) := by
  have hμ_pos : 0 < waterfillingLevel N σ_sq lam P := waterfillingLevel_pos hN hσ hlam hP
  have htot : Optimization.waterLevelTotal (fun _ : Fin N ↦ 1) (fun n ↦ lam n / σ_sq) Finset.univ
      (waterfillingLevel N σ_sq lam P)⁻¹ = P := by
    rw [← Optimization.sum_waterfillingAlloc]
    exact sum_waterfillingAlloc hN hσ hlam hP
  have hmax := Optimization.isMaxOn_waterfillingAlloc_logb
    (w := fun _ : Fin N ↦ 1) (g := fun n ↦ lam n / σ_sq) (s := Finset.univ)
    (fun _ _ ↦ zero_lt_one) (fun n _ ↦ div_pos (hlam n) hσ) (inv_pos.mpr hμ_pos) htot
    ⟨fun n _ ↦ hs n, hsum⟩
  simpa [waterfillingAlloc, div_eq_mul_inv, mul_comm, mul_left_comm] using hmax

/-! ### Explicit Waveform Achievability for `L ≥ N` -/

/-- Explicit construction of a complex `N × L` sensing waveform `S` (`N ≤ L`) realizing
`S * Sᴴ = Uᴴ * diag(s) * U`, trace `∑ n, s n`, and the diagonal log-det sensing rate. -/
theorem exists_waveform_with_gram_diagonal {N M L : ℕ} (hNL : N ≤ L)
    {R : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℝ} (hlam : ∀ n, 0 < lam n)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {s : Fin N → ℝ} (hs : ∀ n, 0 ≤ s n) :
    ∃ S : Matrix (Fin N) (Fin L) ℂ,
      S * Sᴴ = Uᴴ * Matrix.diagonal (fun n ↦ (s n : ℂ)) * U ∧
      ((S * Sᴴ).trace).re = ∑ n : Fin N, s n ∧
      (M : ℝ) / L * Real.logb 2
        (((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det.re) =
        (M : ℝ) / L * ∑ n : Fin N, Real.logb 2 (1 + σ_sq⁻¹ * lam n * s n) := by
  let A : Matrix (Fin N) (Fin L) ℂ :=
    Matrix.of fun n l ↦
      if h : l.val < N then
        if n.val = l.val then (Real.sqrt (s n) : ℂ) else 0
      else
        0
  let S : Matrix (Fin N) (Fin L) ℂ := Uᴴ * A
  have hAA : A * Aᴴ = Matrix.diagonal (fun n ↦ (s n : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ite_true]
      let l₀ : Fin L := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hNL⟩
      rw [Finset.sum_eq_single l₀]
      · simp [A, l₀, ← Complex.ofReal_mul, Real.mul_self_sqrt (hs i)]
      · intro l _ hl
        have hne : i.val ≠ l.val := fun hval ↦ hl (Fin.ext hval.symm)
        by_cases hlt : l.val < N <;> simp [A, hlt, hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ l₀))
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij,
        ite_false]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlt : l.val < N
      · by_cases hil : i.val = l.val
        · have hjl : j.val ≠ l.val := fun hval ↦ hij (Fin.ext (hil.trans hval.symm))
          simp [A, hlt, hil, hjl]
        · simp [A, hlt, hil]
      · simp [A, hlt]
  have hSS : S * Sᴴ = Uᴴ * Matrix.diagonal (fun n ↦ (s n : ℂ)) * U := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      Uᴴ * A * (Aᴴ * U) = Uᴴ * (A * Aᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * Matrix.diagonal (fun n ↦ (s n : ℂ)) * U := by rw [hAA]
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hU_adj_U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have htr : ((S * Sᴴ).trace).re = ∑ n : Fin N, s n := by
    rw [hSS]
    have htr_c : (Uᴴ * Matrix.diagonal (fun n ↦ (s n : ℂ)) * U).trace = ∑ n : Fin N, (s n : ℂ) := by
      calc
        (Uᴴ * Matrix.diagonal (fun n ↦ (s n : ℂ)) * U).trace =
            (U * (Uᴴ * Matrix.diagonal (fun n ↦ (s n : ℂ)))).trace := by
          rw [Matrix.trace_mul_comm]
        _ = ((U * Uᴴ) * Matrix.diagonal (fun n ↦ (s n : ℂ))).trace := by
          rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun n ↦ (s n : ℂ))).trace := by rw [hUU, Matrix.one_mul]
        _ = ∑ n : Fin N, (s n : ℂ) := by simp [Matrix.trace]
    rw [htr_c, ← Complex.ofReal_sum, Complex.ofReal_re]
  let D_lam : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Complex.ofReal ∘ lam)
  let D_s : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun n ↦ (s n : ℂ))
  have hdet_eq :
      ((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det =
        ((∏ n : Fin N, (1 + σ_sq⁻¹ * lam n * s n) : ℝ) : ℂ) := by
    rw [det_one_add_conjTranspose_mul_mul_self, hR_ed, hSS]
    have hprod_mat : (Uᴴ * D_lam * U) * (Uᴴ * D_s * U) = Uᴴ * (D_lam * D_s) * U := by
      calc
        (Uᴴ * D_lam * U) * (Uᴴ * D_s * U) = Uᴴ * D_lam * (U * Uᴴ) * D_s * U := by
          simp only [Matrix.mul_assoc]
        _ = Uᴴ * (D_lam * D_s) * U := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    rw [hprod_mat]
    have hconj :
        1 + (σ_sq⁻¹ : ℂ) • (Uᴴ * (D_lam * D_s) * U) =
          Uᴴ * (1 + (σ_sq⁻¹ : ℂ) • (D_lam * D_s)) * U := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_adj_U,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      hU_adj_U, Matrix.det_one, one_mul]
    have hdiag_eq :
        1 + (σ_sq⁻¹ : ℂ) • (D_lam * D_s) =
          Matrix.diagonal fun n : Fin N ↦ ((1 + σ_sq⁻¹ * lam n * s n : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D_lam, D_s]
        ring
      · simp [D_lam, D_s, hij]
    rw [hdiag_eq, Matrix.det_diagonal, Complex.ofReal_prod]
  have hdet_re :
      (((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det).re =
        ∏ n : Fin N, (1 + σ_sq⁻¹ * lam n * s n) := by
    rw [hdet_eq, Complex.ofReal_re]
  have hlog_prod :
      Real.logb 2 (∏ n : Fin N, (1 + σ_sq⁻¹ * lam n * s n)) =
        ∑ n : Fin N, Real.logb 2 (1 + σ_sq⁻¹ * lam n * s n) := by
    have hpos (n : Fin N) : 1 + σ_sq⁻¹ * lam n * s n ≠ 0 := by
      have : 0 ≤ σ_sq⁻¹ * lam n * s n :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hσ)) (le_of_lt (hlam n))) (hs n)
      linarith
    simp only [Real.logb, Real.log_prod fun n _ ↦ hpos n, Finset.sum_div]
  refine ⟨S, hSS, htr, ?_⟩
  rw [hdet_re, hlog_prod]

/-! ### Maximum Sensing Rate Under C-SIC and S-SIC -/

/-- Maximum sensing rate `max_{tr(S Sᴴ) ≤ L p_s} (M / L) log₂ det(I + σ⁻² Sᴴ R S)` for effective
noise variance `σ²`. -/
noncomputable def maxSensingRateOfNoiseVar (N M L : ℕ) (σ_sq p_s : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ S : Matrix (Fin N) (Fin L) ℂ,
    ((S * Sᴴ).trace).re ≤ L * p_s ∧ r = sensingRateCSIC M σ_sq R S }

/-- Definitional unfolding of `maxSensingRateOfNoiseVar`. -/
theorem maxSensingRateOfNoiseVar_def (N M L : ℕ) (σ_sq p_s : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    maxSensingRateOfNoiseVar N M L σ_sq p_s R =
      sSup { r : ℝ | ∃ S : Matrix (Fin N) (Fin L) ℂ,
        ((S * Sᴴ).trace).re ≤ L * p_s ∧ r = sensingRateCSIC M σ_sq R S } := (rfl)

/-- Maximum sensing rate `R_s^c` achieved by C-SIC under trace power budget `tr(S Sᴴ) ≤ L p_s`. -/
noncomputable def maxSensingRateCSIC (N M L K : ℕ) (p_s p_c : ℝ) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  maxSensingRateOfNoiseVar N M L (csicInterfNoiseVar p_c α) p_s R

/-- Definitional unfolding of `maxSensingRateCSIC`. -/
theorem maxSensingRateCSIC_def (N M L K : ℕ) (p_s p_c : ℝ) (α : Fin K → ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    maxSensingRateCSIC N M L K p_s p_c α R =
      maxSensingRateOfNoiseVar N M L (csicInterfNoiseVar p_c α) p_s R := (rfl)

/-- Maximum sensing rate `R_s^s` achieved by S-SIC under trace power budget `tr(S Sᴴ) ≤ L p_s`. -/
noncomputable def maxSensingRateSSIC (N M L : ℕ) (p_s : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  maxSensingRateOfNoiseVar N M L 1 p_s R

/-- Definitional unfolding of `maxSensingRateSSIC`. -/
theorem maxSensingRateSSIC_def (N M L : ℕ) (p_s : ℝ)
    (R : Matrix (Fin N) (Fin N) ℂ) :
    maxSensingRateSSIC N M L p_s R = maxSensingRateOfNoiseVar N M L 1 p_s R := (rfl)

private theorem maxSensingRateOfNoiseVar_eq_and_attained {N M L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {σ_sq p_s : ℝ} (hσ : 0 < σ_sq) (hps : 0 ≤ p_s)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    let s_opt := waterfillingAlloc N σ_sq lam (L * p_s)
    let optVal := (M : ℝ) / L * ∑ n : Fin N, Real.logb 2 (1 + σ_sq⁻¹ * lam n * s_opt n)
    maxSensingRateOfNoiseVar N M L σ_sq p_s R = optVal ∧
    ∃ S : Matrix (Fin N) (Fin L) ℂ,
      ((S * Sᴴ).trace).re ≤ L * p_s ∧
      S * Sᴴ = Uᴴ * Matrix.diagonal (fun n ↦ (s_opt n : ℂ)) * U ∧
      sensingRateCSIC M σ_sq R S = optVal := by
  intro s_opt optVal
  have hN_pos : 0 < N := hN
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (lt_of_lt_of_le hN hNL)
  have hP : 0 ≤ (L : ℝ) * p_s := mul_nonneg (le_of_lt hL_pos) hps
  have hlam : ∀ n, 0 < lam n := pos_eigenvalues_of_unitary_diag hR hU hR_ed
  let Ω : Set ℝ := { r : ℝ | ∃ S : Matrix (Fin N) (Fin L) ℂ,
    ((S * Sᴴ).trace).re ≤ L * p_s ∧ r = sensingRateCSIC M σ_sq R S }
  have hub : ∀ r ∈ Ω, r ≤ optVal := by
    rintro r ⟨S, htr, rfl⟩
    rw [sensingRateCSIC_def]
    obtain ⟨hs_nonneg, hs_sum_eq, hdet_le⟩ :=
      det_one_add_smul_conjTranspose_mul_mul_le hR hU hR_ed hσ S
    have hs_sum : ∑ n, ((U * (S * Sᴴ) * Uᴴ) n n).re ≤ L * p_s := hs_sum_eq.trans_le htr
    have hpsd : ((σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).PosSemidef := by
      have h1 : (Sᴴ * R * S).PosSemidef := by
        simpa [Matrix.mul_assoc] using hR.posSemidef.conjTranspose_mul_mul_same S
      have h2 : ((σ_sq⁻¹ : ℝ) • (Sᴴ * R * S)).PosSemidef :=
        h1.smul (inv_nonneg.mpr (le_of_lt hσ))
      have heq : ((σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)) = (σ_sq⁻¹ : ℝ) • (Sᴴ * R * S) := by
        ext i j
        simp [Complex.real_smul]
      rwa [heq]
    have hdet_pos :
        0 < (((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det).re :=
      lt_of_lt_of_le zero_lt_one (complex_re_le_of_le hpsd.one_le_det_one_add)
    have hprod_pos :
        0 < ∏ n : Fin N, (1 + σ_sq⁻¹ * lam n * ((U * (S * Sᴴ) * Uᴴ) n n).re) :=
      lt_of_lt_of_le hdet_pos hdet_le
    have hlog_le1 :
        Real.logb 2 (((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det.re) ≤
          Real.logb 2 (∏ n : Fin N, (1 + σ_sq⁻¹ * lam n *
            ((U * (S * Sᴴ) * Uᴴ) n n).re)) :=
      (Real.logb_le_logb one_lt_two hdet_pos hprod_pos).mpr hdet_le
    have hprod_eq :
        Real.logb 2 (∏ n : Fin N, (1 + σ_sq⁻¹ * lam n * ((U * (S * Sᴴ) * Uᴴ) n n).re)) =
          ∑ n : Fin N, Real.logb 2 (1 + σ_sq⁻¹ * lam n * ((U * (S * Sᴴ) * Uᴴ) n n).re) := by
      have hpos (n : Fin N) : 1 + σ_sq⁻¹ * lam n * ((U * (S * Sᴴ) * Uᴴ) n n).re ≠ 0 := by
        have : 0 ≤ σ_sq⁻¹ * lam n * ((U * (S * Sᴴ) * Uᴴ) n n).re :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hσ)) (le_of_lt (hlam n))) (hs_nonneg n)
        linarith
      simp only [Real.logb, Real.log_prod fun n _ ↦ hpos n, Finset.sum_div]
    have hlog_le2 := waterfillingAlloc_optimal hN_pos hσ hlam hP hs_nonneg hs_sum
    have hML : 0 ≤ (M : ℝ) / L := div_nonneg (Nat.cast_nonneg M) (le_of_lt hL_pos)
    exact mul_le_mul_of_nonneg_left (hlog_le1.trans (hprod_eq ▸ hlog_le2)) hML
  obtain ⟨S_opt, hSS_opt, htr_opt, hobj_opt⟩ :=
    exists_waveform_with_gram_diagonal hNL hlam hU hR_ed hσ
      (waterfillingAlloc_nonneg N σ_sq lam (L * p_s))
  have htr_opt' : ((S_opt * S_optᴴ).trace).re ≤ L * p_s := by
    rw [htr_opt, sum_waterfillingAlloc hN_pos hσ hlam hP]
  have hobj_opt' : sensingRateCSIC M σ_sq R S_opt = optVal := by
    rw [sensingRateCSIC_def]; exact hobj_opt
  have hmem : optVal ∈ Ω := ⟨S_opt, htr_opt', hobj_opt'.symm⟩
  have hsup : maxSensingRateOfNoiseVar N M L σ_sq p_s R = optVal :=
    le_antisymm (csSup_le ⟨optVal, hmem⟩ hub) (le_csSup ⟨optVal, hub⟩ hmem)
  exact ⟨hsup, S_opt, htr_opt', hSS_opt, hobj_opt'⟩

/-- Exact water-filling formula for the maximum sensing rate achieved by C-SIC. -/
theorem maxSensingRateCSIC_eq_waterfilling {N M L K : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {p_s p_c : ℝ} (hps : 0 ≤ p_s) (hpc : 0 ≤ p_c)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    maxSensingRateCSIC N M L K p_s p_c α R =
      (M : ℝ) / L * ∑ n : Fin N,
        Real.logb 2 (1 + (csicInterfNoiseVar p_c α)⁻¹ * lam n *
          waterfillingAlloc N (csicInterfNoiseVar p_c α) lam (L * p_s) n) :=
  (maxSensingRateOfNoiseVar_eq_and_attained hN hNL
    (csicInterfNoiseVar_pos hpc hα) hps hR hU hR_ed).1

/-- Existence of an optimal sensing waveform `S` attaining `maxSensingRateCSIC` with
`S * Sᴴ = Uᴴ * diag(s^\star) * U`. -/
theorem maxSensingRateCSIC_attained {N M L K : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {p_s p_c : ℝ} (hps : 0 ≤ p_s) (hpc : 0 ≤ p_c)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    ∃ S : Matrix (Fin N) (Fin L) ℂ,
      ((S * Sᴴ).trace).re ≤ L * p_s ∧
      S * Sᴴ = Uᴴ * Matrix.diagonal (fun n ↦
        (waterfillingAlloc N (csicInterfNoiseVar p_c α) lam (L * p_s) n : ℂ)) * U ∧
      sensingRateCSIC M (csicInterfNoiseVar p_c α) R S =
        maxSensingRateCSIC N M L K p_s p_c α R := by
  obtain ⟨heq, S, htr, hSS, hobj⟩ :=
    maxSensingRateOfNoiseVar_eq_and_attained hN hNL
      (csicInterfNoiseVar_pos hpc hα) hps hR hU hR_ed
  exact ⟨S, htr, hSS, hobj.trans heq.symm⟩

/-- Exact water-filling formula for the maximum sensing rate achieved by S-SIC. -/
theorem maxSensingRateSSIC_eq_waterfilling {N M L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {p_s : ℝ} (hps : 0 ≤ p_s)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    maxSensingRateSSIC N M L p_s R =
      (M : ℝ) / L * ∑ n : Fin N,
        Real.logb 2 (1 + (1 : ℝ)⁻¹ * lam n *
          waterfillingAlloc N 1 lam (L * p_s) n) :=
  (maxSensingRateOfNoiseVar_eq_and_attained hN hNL zero_lt_one hps hR hU hR_ed).1

/-- Existence of an optimal sensing waveform `S` attaining `maxSensingRateSSIC` with
`S * Sᴴ = Uᴴ * diag(a^\star) * U`. -/
theorem maxSensingRateSSIC_attained {N M L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {p_s : ℝ} (hps : 0 ≤ p_s)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    ∃ S : Matrix (Fin N) (Fin L) ℂ,
      ((S * Sᴴ).trace).re ≤ L * p_s ∧
      S * Sᴴ = Uᴴ * Matrix.diagonal (fun n ↦
        (waterfillingAlloc N 1 lam (L * p_s) n : ℂ)) * U ∧
      sensingRateCSIC M 1 R S = maxSensingRateSSIC N M L p_s R := by
  obtain ⟨heq, S, htr, hSS, hobj⟩ :=
    maxSensingRateOfNoiseVar_eq_and_attained hN hNL zero_lt_one hps hR hU hR_ed
  exact ⟨S, htr, hSS, hobj.trans heq.symm⟩

/-! ### High-SNR Slopes, Power Offsets, and Asymptotic Limits -/

/-- High-SNR sensing rate slope `S_s^c = N M / L` for C-SIC. -/
noncomputable def sensingHighSNRSlopeCSIC (N M L : ℕ) : ℝ :=
  (N * M : ℝ) / L

/-- Definitional unfolding of `sensingHighSNRSlopeCSIC`. -/
theorem sensingHighSNRSlopeCSIC_def (N M L : ℕ) :
    sensingHighSNRSlopeCSIC N M L = (N * M : ℝ) / L := (rfl)

/-- High-SNR sensing rate power offset `L_s^c = (1 / N) ∑_{n=1}^N log₂(N σ_c² / (L λ_n))`
for C-SIC. -/
noncomputable def sensingPowerOffsetCSIC (N L K : ℕ) (p_c : ℝ) (α : Fin K → ℝ)
    (lam : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, Real.logb 2 (N * csicInterfNoiseVar p_c α / (L * lam n))

/-- Definitional unfolding of `sensingPowerOffsetCSIC`. -/
theorem sensingPowerOffsetCSIC_def (N L K : ℕ) (p_c : ℝ) (α : Fin K → ℝ)
    (lam : Fin N → ℝ) :
    sensingPowerOffsetCSIC N L K p_c α lam =
      (1 / (N : ℝ)) * ∑ n : Fin N, Real.logb 2 (N * csicInterfNoiseVar p_c α / (L * lam n)) := (rfl)

/-- High-SNR sensing rate slope `S_s^s = N M / L` for S-SIC. -/
noncomputable def sensingHighSNRSlopeSSIC (N M L : ℕ) : ℝ :=
  (N * M : ℝ) / L

/-- Definitional unfolding of `sensingHighSNRSlopeSSIC`. -/
theorem sensingHighSNRSlopeSSIC_def (N M L : ℕ) :
    sensingHighSNRSlopeSSIC N M L = (N * M : ℝ) / L := (rfl)

/-- High-SNR sensing rate power offset `L_s^s = (1 / N) ∑_{n=1}^N log₂(N / (L λ_n))`
for S-SIC. -/
noncomputable def sensingPowerOffsetSSIC (N L : ℕ) (lam : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, Real.logb 2 (N / (L * lam n))

/-- Definitional unfolding of `sensingPowerOffsetSSIC`. -/
theorem sensingPowerOffsetSSIC_def (N L : ℕ) (lam : Fin N → ℝ) :
    sensingPowerOffsetSSIC N L lam =
      (1 / (N : ℝ)) * ∑ n : Fin N, Real.logb 2 (N / (L * lam n)) := (rfl)

private theorem tendsto_waterfilling_sub_asymptotic {N M L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    Filter.Tendsto
      (fun p_s : ℝ ↦
        maxSensingRateOfNoiseVar N M L σ_sq p_s R -
          ((N * M : ℝ) / L) * (Real.logb 2 p_s -
            (1 / (N : ℝ)) * ∑ n : Fin N, Real.logb 2 (N * σ_sq / (L * lam n))))
      Filter.atTop (nhds 0) := by
  have hN_pos : 0 < N := hN
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr (lt_of_lt_of_le hN hNL)
  have hlam : ∀ n, 0 < lam n := pos_eigenvalues_of_unitary_diag hR hU hR_ed
  let a : Fin N → ℝ := fun n ↦ σ_sq * (lam n)⁻¹
  let C : ℝ := ∑ j : Fin N, a j
  have ha_pos (n : Fin N) : 0 < a n := mul_pos hσ (inv_pos.mpr (hlam n))
  have hC_pos : 0 < C := Finset.sum_pos (fun j _ ↦ ha_pos j) ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let P₀ : ℝ := (N : ℝ) * (Finset.univ.sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ a) + 1
  have hev :
      ∀ᶠ p_s : ℝ in Filter.atTop,
        maxSensingRateOfNoiseVar N M L σ_sq p_s R -
          ((N * M : ℝ) / L) * (Real.logb 2 p_s -
            (1 / (N : ℝ)) * ∑ n : Fin N, Real.logb 2 (N * σ_sq / (L * lam n))) =
          ((N * M : ℝ) / L) * Real.logb 2 (1 + C / (L * p_s)) := by
    refine Filter.eventually_atTop.mpr ⟨P₀ / L, fun p_s hp_s ↦ ?_⟩
    have hLp_ge : P₀ ≤ L * p_s := by
      have := mul_le_mul_of_nonneg_left hp_s (le_of_lt hL_real)
      rwa [mul_div_cancel₀ _ (ne_of_gt hL_real)] at this
    have hP₀_pos : 0 < P₀ := by
      have hsup_pos : 0 < Finset.univ.sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ a :=
        lt_of_lt_of_le (ha_pos ⟨0, hN_pos⟩) (Finset.le_sup' a (Finset.mem_univ _))
      positivity
    have hps_pos : 0 < p_s :=
      pos_of_mul_pos_right (lt_of_lt_of_le hP₀_pos hLp_ge) (le_of_lt hL_real)
    let μ_cand : ℝ := (L * p_s + C) / N
    have h_pos_gap (n : Fin N) : 0 < μ_cand - a n := by
      have han_le : a n ≤ Finset.univ.sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ a :=
        Finset.le_sup' a (Finset.mem_univ n)
      have h1 : (N : ℝ) * a n < L * p_s := by nlinarith
      have h2 : a n < μ_cand := by
        rw [lt_div_iff₀ hN_real]
        linarith
      linarith
    have hμ_ge : minNoiseToGainRatio hN_pos σ_sq lam ≤ μ_cand := by
      have hle : minNoiseToGainRatio hN_pos σ_sq lam ≤ a ⟨0, hN_pos⟩ :=
        Finset.inf'_le a (Finset.mem_univ _)
      linarith [h_pos_gap ⟨0, hN_pos⟩]
    have hμ_tot : waterfillingTotalPower N σ_sq lam μ_cand = L * p_s := by
      unfold waterfillingTotalPower
      have hterm (n : Fin N) : max 0 (μ_cand - a n) = μ_cand - a n :=
        max_eq_right (le_of_lt (h_pos_gap n))
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_real
      simp only [μ_cand, C]
      field_simp
      ring
    have hlevel : waterfillingLevel N σ_sq lam (L * p_s) = μ_cand :=
      (waterfillingLevel_unique hN_pos hσ hlam (by positivity) hμ_ge hμ_tot).symm
    have halloc (n : Fin N) :
        1 + σ_sq⁻¹ * lam n * waterfillingAlloc N σ_sq lam (L * p_s) n =
          p_s * (L * lam n / (N * σ_sq)) * (1 + C / (L * p_s)) := by
      have halloc_n : waterfillingAlloc N σ_sq lam (L * p_s) n = μ_cand - a n := by
        rw [waterfillingAlloc_def, hlevel]
        exact max_eq_right (le_of_lt (h_pos_gap n))
      rw [halloc_n]
      have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_real
      have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hL_real
      have hσ0 : σ_sq ≠ 0 := ne_of_gt hσ
      have hlam0 : lam n ≠ 0 := ne_of_gt (hlam n)
      have hps0 : p_s ≠ 0 := ne_of_gt hps_pos
      simp only [μ_cand, a]
      field_simp
      ring
    rw [(maxSensingRateOfNoiseVar_eq_and_attained hN hNL hσ
      (le_of_lt hps_pos) hR hU hR_ed).1]
    have hlog_term (n : Fin N) :
        Real.logb 2 (1 + σ_sq⁻¹ * lam n * waterfillingAlloc N σ_sq lam (L * p_s) n) =
          Real.logb 2 p_s - Real.logb 2 (N * σ_sq / (L * lam n)) +
            Real.logb 2 (1 + C / (L * p_s)) := by
      rw [halloc n]
      have hq_pos : 0 < L * lam n / (N * σ_sq) :=
        div_pos (mul_pos hL_real (hlam n)) (mul_pos hN_real hσ)
      have hr_pos : 0 < 1 + C / (L * p_s) := by
        have : 0 < C / (L * p_s) := div_pos hC_pos (mul_pos hL_real hps_pos)
        linarith
      rw [Real.logb_mul (ne_of_gt (mul_pos hps_pos hq_pos)) (ne_of_gt hr_pos),
        Real.logb_mul (ne_of_gt hps_pos) (ne_of_gt hq_pos)]
      have hinv_eq : L * lam n / (N * σ_sq) = (N * σ_sq / (L * lam n))⁻¹ := by
        rw [inv_div]
      rw [hinv_eq, Real.logb_inv, sub_eq_add_neg]
    simp_rw [hlog_term]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_real
    have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hL_real
    field_simp
    ring
  rw [Filter.tendsto_congr' hev]
  have hdiv : Filter.Tendsto (fun p_s : ℝ ↦ C / (L * p_s)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop hL_real Filter.tendsto_id)
  have hone : Filter.Tendsto (fun p_s : ℝ ↦ 1 + C / (L * p_s)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have hlog :
      Filter.Tendsto (fun p_s : ℝ ↦ Real.logb 2 (1 + C / (L * p_s))) Filter.atTop (nhds 0) := by
    have hc : ContinuousAt (Real.logb 2) 1 :=
      Real.continuousOn_logb.continuousAt (isOpen_compl_singleton.mem_nhds one_ne_zero)
    have hcomp :
        Filter.Tendsto (fun p_s : ℝ ↦ Real.logb 2 (1 + C / (L * p_s)))
          Filter.atTop (nhds (Real.logb 2 1)) :=
      hc.tendsto.comp hone
    simpa [Real.logb_one] using hcomp
  simpa using tendsto_const_nhds.mul hlog

/-- High-SNR asymptotic limit of the maximum C-SIC sensing rate as `p_s → ∞`:
`lim_{p_s → ∞} (R_s^c(p_s) - S_s^c (log₂ p_s - L_s^c)) = 0`. -/
theorem tendsto_maxSensingRateCSIC_sub_asymptotic {N M L K : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) {p_c : ℝ} (hpc : 0 ≤ p_c)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    Filter.Tendsto
      (fun p_s : ℝ ↦
        maxSensingRateCSIC N M L K p_s p_c α R -
          sensingHighSNRSlopeCSIC N M L *
            (Real.logb 2 p_s - sensingPowerOffsetCSIC N L K p_c α lam))
      Filter.atTop (nhds 0) :=
  tendsto_waterfilling_sub_asymptotic hN hNL (csicInterfNoiseVar_pos hpc hα) hR hU hR_ed

/-- High-SNR asymptotic limit of the maximum S-SIC sensing rate as `p_s → ∞`:
`lim_{p_s → ∞} (R_s^s(p_s) - S_s^s (log₂ p_s - L_s^s)) = 0`. -/
theorem tendsto_maxSensingRateSSIC_sub_asymptotic {N M L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {lam : Fin N → ℝ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hR_ed : R = Uᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * U) :
    Filter.Tendsto
      (fun p_s : ℝ ↦
        maxSensingRateSSIC N M L p_s R -
          sensingHighSNRSlopeSSIC N M L *
            (Real.logb 2 p_s - sensingPowerOffsetSSIC N L lam))
      Filter.atTop (nhds 0) := by
  have h := tendsto_waterfilling_sub_asymptotic (M := M) hN hNL zero_lt_one hR hU hR_ed
  simpa [maxSensingRateSSIC, sensingHighSNRSlopeSSIC, sensingPowerOffsetSSIC] using h

end Papers.arxiv_2302_03656
