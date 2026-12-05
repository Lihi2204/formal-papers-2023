module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_04183.AsymptoticOrthogonality
public import Papers.arxiv_2312_04183.ConstellationAndReceivers
public import Papers.arxiv_2312_04183.MrcExpectation
public import Papers.arxiv_2312_04183.SystemModel

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Conventional ZF and MMSE Receiver Approximations and Rank-One Decomposition

Formalizes Section III-B (`\label{sec:EX_B}`, Eqs. `\eqref{eq:Ex ZF}`–`\eqref{eq:Ex MMSE app.}`)
of Amin Radbord, Italo Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO
with 1-Bit ADCs: Analysis and Joint Detection"* (`arXiv:2312.04183v3`) under standard Lean axioms.

## Main declarations & Source correspondence

* `\eqref{eq:Ex ZF}`–`\eqref{eq:Ex MMSE}`: `expectedSoftSymbolZF`, `expectedSoftSymbolMMSE`,
  `integrable_softEstimatedUE_zfReceiver`, `integrable_softEstimatedUE_mmseReceiver`.
* `\eqref{eq:Ex ZF app.}`–`\eqref{eq:Eh_hat}`: `col_zfReceiver_of_col_orthogonal`,
  `softEstimatedUE_zfReceiver_of_col_orthogonal`, `expectedChannelEstNormSq_re_pos`,
  `integral_normSq_blmmseChannelEstUE_eq_expectedChannelEstNormSq`, `zfClosedFormApprox`,
  `zfClosedFormApprox_eq_formula`, `zfClosedFormApprox_iidRayleigh`.
* `\eqref{eq:x_1 MMSE}`–`\eqref{eq:Ex MMSE app.}`: `interferingChannelMat`,
  `mmseInterferenceGram`, `mmseGram_inv_eq_sherman_morrison`,
  `softEstimatedUE_mmseReceiver_eq_sherman_morrison`, `softEstimatedUE_mmseReceiver_fin_two`,
  `star_col_mul_mmseInterferenceGram_inv_fin_two`, `softEstimatedUE_mmseReceiver_of_col_orthogonal`,
  `mmseClosedFormApprox`, `mmseClosedFormApprox_eq_scale_mul_zfClosedFormApprox`,
  `mmseClosedFormApprox_eq_formula`, `mmseClosedFormApprox_iidRayleigh`, and
  `conventionalApprox_nonvacuity_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real ComplexOrder
open Matrix Complex Real MeasureTheory

/-! ### Exact Expectations and Bochner Integrability for ZF and MMSE -/

section ExactIntegrals
private def realSignCode (r : ℝ) : Fin 3 := if r < 0 then 0 else if r = 0 then 1 else 2
private def codeToSign (c : Fin 3) : ℝ := if c = 0 then -1 else if c = 1 then 0 else 1
private lemma codeToSign_realSignCode (r : ℝ) : codeToSign (realSignCode r) = Real.sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · simp [realSignCode, codeToSign, h, Real.sign_of_neg]
  · simp [realSignCode, codeToSign]
  · simp [realSignCode, codeToSign, h.not_gt, h.ne', Real.sign_of_pos h]
private def codeToQuant (ρ : ℝ) (K : ℕ) (c : Fin 3 × Fin 3) : ℂ :=
  (oneBitScale ρ K : ℂ) * ⟨codeToSign c.1, codeToSign c.2⟩

private lemma integrable_of_quantizedPilotData {M_idx K_idx τ_idx E : Type*} [Fintype K_idx]
    [Fintype M_idx] [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ρ : ℝ) (K : ℕ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) (F : (τ_idx × M_idx → ℂ) → (M_idx → ℂ) → E) :
    Integrable (fun ω ↦ F (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))
      (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2))) (channelNoiseLaw C_h) := by
  classical
  let Ω := (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ)
  let sgn2 (z : ℂ) : Fin 3 × Fin 3 := (realSignCode z.re, realSignCode z.im)
  have hm_s2 : Measurable sgn2 :=
    let hm_sc : Measurable realSignCode := .ite (measurableSet_Iio (a := (0 : ℝ)))
      measurable_const (.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const)
    (hm_sc.comp continuous_re.measurable).prodMk (hm_sc.comp continuous_im.measurable)
  let φ : Ω → (τ_idx × M_idx → Fin 3 × Fin 3) × (M_idx → Fin 3 × Fin 3) := fun ω ↦
    (fun p ↦ sgn2 (receivedPilotVec ρ P ω.1 ω.2.1 p),
     fun m ↦ sgn2 (receivedDataVec ρ (vecInv ω.1) x ω.2.2 m))
  have hm_φ : Measurable φ := (measurable_pi_iff.mpr fun p ↦ hm_s2.comp (by
    simp_rw [receivedPilotVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact (measurable_const.mul (Finset.measurable_sum _ fun q _ ↦ measurable_const.mul
      ((measurable_pi_apply q).comp measurable_fst))).add
      ((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd)))).prodMk
    (measurable_pi_iff.mpr fun m ↦ hm_s2.comp (by
      simp_rw [receivedDataVec_apply, mulVec, dotProduct, vecInv_apply]
      exact (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply (k, m)).comp measurable_fst).mul measurable_const)).add
        ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd))))
  let g : (τ_idx × M_idx → Fin 3 × Fin 3) × (M_idx → Fin 3 × Fin 3) → E := fun c ↦
    F (fun p ↦ codeToQuant ρ K (c.1 p)) (fun m ↦ codeToQuant ρ K (c.2 m))
  have hq (z : ℂ) : oneBitQuantizeScalar ρ K z = codeToQuant ρ K (sgn2 z) := by
    dsimp only [sgn2]; simp_rw [oneBitQuantizeScalar_def, codeToQuant, codeToSign_realSignCode]
  rw [show (fun ω : Ω ↦ F (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))
      (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2))) = fun ω ↦ g (φ ω) from
    funext fun ω ↦ by dsimp only [g, φ]; congr 1 <;> ext _ <;> simp [hq]]
  exact Integrable.of_bound ((show Measurable g from fun _ _ ↦ (Set.toFinite _).measurableSet).comp
    hm_φ).aestronglyMeasurable (∑ c, ‖g c‖) (Filter.Eventually.of_forall fun ω ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (φ ω)))

variable {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
  [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx] (ρ : ℝ) (K : ℕ)
  (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
  (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (x : K_idx → ℂ) (k : K_idx)
/-- Expected value $\mathsf{E}_k^{(\mathrm{ZF})}(\mathbf{x}, \mathbf{P})$ under ZF + BLMMSE. -/
def expectedSoftSymbolZF : ℂ := ∫ ω, softEstimatedUE (zfReceiver (blmmseChannelEstMat ρ C_h P
    A_p C_rp (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
  (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k ∂channelNoiseLaw C_h
theorem expectedSoftSymbolZF_def : expectedSoftSymbolZF ρ K C_h P A_p C_rp x k = ∫ ω,
    softEstimatedUE (zfReceiver (blmmseChannelEstMat ρ C_h P A_p C_rp (quantizedPilotVec ρ K
        (receivedPilotVec ρ P ω.1 ω.2.1))))
      (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k
      ∂channelNoiseLaw C_h := (rfl)
/-- Expected value $\mathsf{E}_k^{(\mathrm{MMSE})}(\mathbf{x}, \mathbf{P})$ under MMSE. -/
def expectedSoftSymbolMMSE : ℂ := ∫ ω, softEstimatedUE (mmseReceiver ρ (blmmseChannelEstMat ρ C_h P
    A_p C_rp (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
  (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k ∂channelNoiseLaw C_h
theorem expectedSoftSymbolMMSE_def : expectedSoftSymbolMMSE ρ K C_h P A_p C_rp x k = ∫ ω,
    softEstimatedUE (mmseReceiver ρ (blmmseChannelEstMat ρ C_h P A_p C_rp (quantizedPilotVec ρ K
        (receivedPilotVec ρ P ω.1 ω.2.1))))
      (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k
      ∂channelNoiseLaw C_h := (rfl)
/-- Bochner integrability of $\hat{x}_k^{(\mathrm{ZF})}$ on `channelNoiseLaw C_h`. -/
theorem integrable_softEstimatedUE_zfReceiver : Integrable (fun ω ↦ softEstimatedUE (zfReceiver
      (blmmseChannelEstMat ρ C_h P A_p C_rp (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1
        ω.2.1)))) (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k)
    (channelNoiseLaw C_h) := integrable_of_quantizedPilotData ρ K C_h P x fun r_p r ↦
  softEstimatedUE (zfReceiver (blmmseChannelEstMat ρ C_h P A_p C_rp r_p)) r k
/-- Bochner integrability of $\hat{x}_k^{(\mathrm{MMSE})}$ on `channelNoiseLaw C_h`. -/
theorem integrable_softEstimatedUE_mmseReceiver : Integrable (fun ω ↦ softEstimatedUE
    (mmseReceiver ρ (blmmseChannelEstMat ρ C_h P A_p C_rp (quantizedPilotVec ρ K
      (receivedPilotVec ρ P ω.1 ω.2.1))))
    (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k) (channelNoiseLaw C_h) :=
  integrable_of_quantizedPilotData ρ K C_h P x fun r_p r ↦
    softEstimatedUE (mmseReceiver ρ (blmmseChannelEstMat ρ C_h P A_p C_rp r_p)) r k
end ExactIntegrals

/-! ### Exact ZF Column Reduction and Closed-Form ZF Scaling Approximation -/

section ZfApprox
private lemma dotProduct_star_self_eq_sum_normSq {M_idx : Type*} [Fintype M_idx] (v : M_idx → ℂ) :
    star v ⬝ᵥ v = ((∑ m : M_idx, Complex.normSq (v m) : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
private lemma conjTranspose_mul_self_apply {M_idx K_idx : Type*} [Fintype M_idx]
    (H_hat : Matrix M_idx K_idx ℂ) (i j : K_idx) :
    (H_hatᴴ * H_hat) i j = star (fun m ↦ H_hat m i) ⬝ᵥ (fun m ↦ H_hat m j) := by
  rw [Matrix.mul_apply, dotProduct]; exact Finset.sum_congr rfl fun m _ ↦ by simp
private lemma sum_normSq_pos {M_idx : Type*} [Fintype M_idx] {v : M_idx → ℂ} (hv : ∃ m, v m ≠ 0) :
    0 < ∑ m : M_idx, Complex.normSq (v m) := let ⟨m₀, hm₀⟩ := hv
  Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨m₀, Finset.mem_univ m₀, normSq_pos.mpr hm₀⟩
/-- Exact ZF $k$-th column reduction when $\hat{\mathbf{H}}^{\mathrm{H}}\hat{\mathbf{H}}$ is
invertible and column $k$ is nonzero and orthogonal to all others. -/
theorem col_zfReceiver_of_col_orthogonal {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
    [DecidableEq K_idx] (H_hat : Matrix M_idx K_idx ℂ) {k : K_idx}
    (hG : IsUnit (H_hatᴴ * H_hat).det) (hne : ∃ m : M_idx, H_hat m k ≠ 0)
    (horth : ∀ j : K_idx, j ≠ k → star (fun m ↦ H_hat m j) ⬝ᵥ (fun m ↦ H_hat m k) = 0) :
    (fun m ↦ zfReceiver H_hat m k) =
      ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ)⁻¹ • (fun m ↦ H_hat m k) := by
  have hc_ne : ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sum_normSq_pos hne).ne'
  have heig : (H_hatᴴ * H_hat) *ᵥ Pi.single k (1 : ℂ) =
      ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ) • Pi.single k (1 : ℂ) := by
    ext j; rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_eq_single k
      (fun _ _ hik ↦ by simp [hik]) (by simp), Pi.single_eq_same, mul_one,
      conjTranspose_mul_self_apply]
    by_cases hjk : j = k <;> simp [hjk, dotProduct_star_self_eq_sum_normSq, horth]
  have hcol (A : Matrix M_idx K_idx ℂ) (m : M_idx) : A m k = (A *ᵥ Pi.single k (1 : ℂ)) m := by
    rw [mulVec, dotProduct, Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk]) (by simp),
      Pi.single_eq_same, mul_one]
  ext m; rw [hcol (zfReceiver H_hat) m, zfReceiver_def, ← mulVec_mulVec,
    inv_mulVec_of_mulVec_eq_smul hG hc_ne heig, mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]; rw [← hcol H_hat m]
/-- Exact ZF $k$-th column reduction for diagonal $\hat{\mathbf{H}}^{\mathrm{H}}\hat{\mathbf{H}}$
with nonzero columns. -/
theorem col_zfReceiver_of_conjTranspose_mul_self_eq_diagonal {M_idx K_idx : Type*} [Fintype M_idx]
    [Fintype K_idx] [DecidableEq K_idx] (H_hat : Matrix M_idx K_idx ℂ)
    (hdiag : H_hatᴴ * H_hat =
      Matrix.diagonal (fun j ↦ ((∑ m, Complex.normSq (H_hat m j) : ℝ) : ℂ)))
    (hne : ∀ j : K_idx, ∃ m : M_idx, H_hat m j ≠ 0) (k : K_idx) :
    (fun m ↦ zfReceiver H_hat m k) =
      ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ)⁻¹ • (fun m ↦ H_hat m k) := by
  refine col_zfReceiver_of_col_orthogonal H_hat (by
    rw [hdiag, det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ ofReal_ne_zero.mpr (sum_normSq_pos (hne j)).ne')) (hne k) fun j hjk ↦ ?_
  have he := congrFun (congrFun hdiag j) k
  rwa [conjTranspose_mul_self_apply, diagonal_apply_ne _ hjk] at he
private lemma softEstimatedUE_zf_of_col_eq {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
    [DecidableEq K_idx] (H_hat : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) {k : K_idx}
    (hcol : (fun m ↦ zfReceiver H_hat m k) =
      ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ)⁻¹ • (fun m ↦ H_hat m k)) :
    softEstimatedUE (zfReceiver H_hat) r k = softEstimatedUE (mrcReceiver H_hat) r k /
      ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ) := by
  rw [softEstimatedUE_eq_dotProduct, hcol, star_smul, star_inv₀, Complex.star_def, conj_ofReal,
    smul_dotProduct, smul_eq_mul, softEstimatedUE_mrcReceiver, div_eq_inv_mul]
/-- Exact reduction of `softEstimatedUE (zfReceiver H_hat) r k` under orthogonal column $k$. -/
theorem softEstimatedUE_zfReceiver_of_col_orthogonal {M_idx K_idx : Type*} [Fintype M_idx]
    [Fintype K_idx] [DecidableEq K_idx] (H_hat : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) {k : K_idx}
    (hG : IsUnit (H_hatᴴ * H_hat).det) (hne : ∃ m : M_idx, H_hat m k ≠ 0)
    (horth : ∀ j : K_idx, j ≠ k → star (fun m ↦ H_hat m j) ⬝ᵥ (fun m ↦ H_hat m k) = 0) :
    softEstimatedUE (zfReceiver H_hat) r k = softEstimatedUE (mrcReceiver H_hat) r k /
      ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ) :=
  softEstimatedUE_zf_of_col_eq H_hat r (col_zfReceiver_of_col_orthogonal H_hat hG hne horth)
/-- Exact reduction of `softEstimatedUE (zfReceiver H_hat) r k` for diagonal Gram matrix. -/
theorem softEstimatedUE_zfReceiver_of_conjTranspose_mul_self_eq_diagonal {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx] (H_hat : Matrix M_idx K_idx ℂ)
    (r : M_idx → ℂ) (hdiag : H_hatᴴ * H_hat =
      Matrix.diagonal (fun j ↦ ((∑ m, Complex.normSq (H_hat m j) : ℝ) : ℂ)))
    (hne : ∀ j : K_idx, ∃ m : M_idx, H_hat m j ≠ 0) (k : K_idx) :
    softEstimatedUE (zfReceiver H_hat) r k = softEstimatedUE (mrcReceiver H_hat) r k /
      ((∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ) :=
  softEstimatedUE_zf_of_col_eq H_hat r
    (col_zfReceiver_of_conjTranspose_mul_self_eq_diagonal H_hat hdiag hne k)

section ExpectedNormSq
variable {M_idx K_idx τ_idx : Type*} [Fintype M_idx] [Fintype τ_idx]
  [DecidableEq M_idx] [DecidableEq τ_idx]
private lemma blmmseTraceMatrix_eq_conjTranspose_mul {C_hk : Matrix M_idx M_idx ℂ}
    (hChk : C_hk.IsHermitian) (P : Matrix τ_idx K_idx ℂ) (k : K_idx)
    {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ} (hAp : A_p.IsHermitian) :
    C_hk * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹ * A_p *
        (kroneckerPilotUE M_idx P k).map star * C_hk =
      (A_p * (kroneckerPilotUE M_idx P k).map star * C_hk)ᴴ * C_rp⁻¹ *
        (A_p * (kroneckerPilotUE M_idx P k).map star * C_hk) := by
  have hPT : ((kroneckerPilotUE M_idx P k).map star)ᴴ = (kroneckerPilotUE M_idx P k)ᵀ := by
    ext m p; simp [conjTranspose_apply, transpose_apply]
  rw [conjTranspose_mul, conjTranspose_mul, hChk.eq, hAp.eq, hPT]; simp only [Matrix.mul_assoc]
/-- Nonnegativity and realness of `expectedChannelEstNormSq`. -/
theorem expectedChannelEstNormSq_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {C_h : K_idx → Matrix M_idx M_idx ℂ}
    (P : Matrix τ_idx K_idx ℂ) {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ} (k : K_idx)
    (hChk : (C_h k).IsHermitian) (hAp : A_p.IsHermitian) (hCrp : C_rp.PosDef) :
    0 ≤ (expectedChannelEstNormSq ρ C_h P A_p C_rp k).re ∧
      (expectedChannelEstNormSq ρ C_h P A_p C_rp k).im = 0 := by
  have hpsd : (C_h k * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹ * A_p *
      (kroneckerPilotUE M_idx P k).map star * C_h k).PosSemidef := by
    rw [blmmseTraceMatrix_eq_conjTranspose_mul hChk P k hAp]
    exact hCrp.inv.posSemidef.conjTranspose_mul_mul_same _
  rw [expectedChannelEstNormSq_eq_trace, Matrix.trace]; simp only [Matrix.diag_apply,
    Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, re_sum,
    im_sum]
  exact ⟨mul_nonneg hρ (Finset.sum_nonneg fun m _ ↦ (Complex.nonneg_iff.mp hpsd.diag_nonneg).1),
    by rw [Finset.sum_eq_zero fun m _ ↦ (Complex.nonneg_iff.mp hpsd.diag_nonneg).2.symm, mul_zero]⟩
/-- Positivity of `(expectedChannelEstNormSq ...).re` for positive SNR and full-rank covariance. -/
theorem expectedChannelEstNormSq_re_pos [Nonempty M_idx] {ρ : ℝ} (hρ : 0 < ρ)
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (P : Matrix τ_idx K_idx ℂ)
    {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ} (k : K_idx)
    (hChk : (C_h k).PosDef) (hAp : A_p.IsHermitian) (hAp_unit : IsUnit A_p)
    (hCrp : C_rp.PosDef) (hPk : ∃ u : τ_idx, P u k ≠ 0) :
    0 < (expectedChannelEstNormSq ρ C_h P A_p C_rp k).re := by
  let T : Matrix (τ_idx × M_idx) M_idx ℂ := A_p * (kroneckerPilotUE M_idx P k).map star * C_h k
  have hT_ne : T ≠ 0 := fun hT0 ↦ by
    rcases hPk with ⟨u₀, hu₀⟩; obtain ⟨m₀⟩ := ‹Nonempty M_idx›
    have hmul0 : (kroneckerPilotUE M_idx P k).map star = 0 := by
      calc (kroneckerPilotUE M_idx P k).map star = A_p⁻¹ * T * (C_h k)⁻¹ := by
            dsimp only [T]; simp only [← Matrix.mul_assoc,
              nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hAp_unit), Matrix.one_mul]
            rw [Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hChk.isUnit),
              Matrix.mul_one]
        _ = 0 := by rw [hT0, Matrix.mul_zero, Matrix.zero_mul]
    have he := congrFun (congrFun hmul0 (u₀, m₀)) m₀
    simp only [Matrix.map_apply, kroneckerPilotUE_apply, ↓reduceIte, Matrix.zero_apply,
      star_eq_zero] at he; exact hu₀ he
  obtain ⟨p₀, m₀, hm₀⟩ : ∃ p₀ m₀, T p₀ m₀ ≠ 0 := by_contra fun h ↦
    hT_ne (by ext p m; push Not at h; exact h p m)
  have hpsd := hCrp.inv.posSemidef.conjTranspose_mul_mul_same T
  have hquad : (Tᴴ * C_rp⁻¹ * T) m₀ m₀ = star (fun p ↦ T p m₀) ⬝ᵥ (C_rp⁻¹ *ᵥ fun p ↦ T p m₀) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [expectedChannelEstNormSq_eq_trace, blmmseTraceMatrix_eq_conjTranspose_mul hChk.isHermitian P k
    hAp (C_rp := C_rp)]; change (0 : ℝ) < ((ρ : ℂ) * (Tᴴ * C_rp⁻¹ * T).trace).re
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Complex.mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, re_sum]
  exact mul_pos hρ (Finset.sum_pos' (fun m _ ↦ (Complex.nonneg_iff.mp hpsd.diag_nonneg).1)
    ⟨m₀, Finset.mem_univ m₀, hquad ▸ hCrp.inv.re_dotProduct_pos fun h ↦ hm₀ (congrFun h p₀)⟩)

section WithPilotFintype
variable [Fintype K_idx] [DecidableEq K_idx]
/-- Bochner integrability of $\|\hat{\mathbf{h}}_k\|^2$ on `channelNoiseLaw C_h`. -/
theorem integrable_normSq_blmmseChannelEstUE (ρ : ℝ) (K : ℕ)
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (k : K_idx) :
    Integrable (fun ω ↦ ∑ m : M_idx, Complex.normSq (blmmseChannelEstUE ρ (C_h k) P k A_p C_rp
        (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1)) m)) (channelNoiseLaw C_h) :=
  integrable_of_quantizedPilotData ρ K C_h P (fun _ ↦ 0) fun r_p _ ↦
    ∑ m : M_idx, Complex.normSq (blmmseChannelEstUE ρ (C_h k) P k A_p C_rp r_p m)
/-- Specialization of `expectedChannelEstNormSq_re_pos` for `pilotBussgangGain ρ K C_h P`. -/
theorem expectedChannelEstNormSq_pilotBussgangGain_re_pos [Nonempty M_idx] {ρ : ℝ} (hρ : 0 < ρ)
    (K : ℕ) {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ j, (C_h j).PosSemidef)
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx) (hChk : (C_h k).PosDef)
    (hCrp : (quantizedPilotCovClosedForm ρ K C_h P).PosDef) (hPk : ∃ u : τ_idx, P u k ≠ 0) :
    0 < (expectedChannelEstNormSq ρ C_h P (pilotBussgangGain ρ K C_h P)
      (quantizedPilotCovClosedForm ρ K C_h P) k).re := by
  have hAp_unit : IsUnit (pilotBussgangGain ρ K C_h P) := by
    rw [pilotBussgangGain_def, isUnit_diagonal]
    exact Pi.isUnit_iff.mpr fun p ↦ isUnit_iff_ne_zero.mpr (ofReal_ne_zero.mpr (div_ne_zero
      (Real.sqrt_pos.mpr (by positivity)).ne' (Real.sqrt_pos.mpr (pilotSignalCov_diag_re_pos hρ.le P
        p.1 fun j ↦ (Complex.nonneg_iff.mp (hC j).diag_nonneg).1)).ne'))
  exact expectedChannelEstNormSq_re_pos hρ P k hChk
    (isHermitian_pilotBussgangGain ρ K C_h P) hAp_unit hCrp hPk

section ClosedFormNormSq
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {C_h : K_idx → Matrix M_idx M_idx ℂ}
  (hC : ∀ j, (C_h j).PosSemidef) {P : Matrix τ_idx K_idx ℂ}
  (hP : ∀ u j, Complex.normSq (P u j) = 1) {A_p : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ}
  (hAp : A_p.IsHermitian) (hCrp_inv : IsUnit (quantizedPilotCovClosedForm ρ K C_h P).det)
  (k : K_idx)
include hρ hC hP hAp hCrp_inv
private lemma integral_ofReal_normSq_blmmseChannelEstUE_eq :
    ((∫ ω, ∑ m : M_idx, Complex.normSq (blmmseChannelEstUE ρ (C_h k) P k A_p
        (quantizedPilotCovClosedForm ρ K C_h P) (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1
          ω.2.1)) m) ∂channelNoiseLaw C_h : ℝ) : ℂ) =
      expectedChannelEstNormSq ρ C_h P A_p (quantizedPilotCovClosedForm ρ K C_h P) k := by
  have hinner := integral_dotProduct_star_blmmseChannelEstUE_eq_expectedChannelEstInner
    (channelNoiseLaw C_h) hρ C_h P k k A_p (quantizedPilotCovClosedForm ρ K C_h P)
    (fun ω ↦ quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1)) (hC k).isHermitian hAp
    (isHermitian_quantizedPilotCovClosedForm ρ K (fun j ↦ (hC j).isHermitian) P) hCrp_inv
    (integrable_quantizedPilotVec_mul_star ρ K C_h P)
    (integral_quantizedPilotVec_mul_star_eq_closedForm hρ K hC hP)
  simp_rw [dotProduct_star_self_eq_sum_normSq] at hinner
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    (integrable_normSq_blmmseChannelEstUE ρ K C_h P A_p (quantizedPilotCovClosedForm ρ K C_h P) k)
  simp only [Complex.ofRealCLM_apply] at hcomm; rw [← hcomm, hinner, ← expectedChannelEstNormSq_def]
/-- Exact expected squared norm $\mathbb{E}[\|\hat{\mathbf{h}}_k\|^2] =
\Re(\mathsf{E}[\|\hat{\mathbf{h}}_k\|^2])$ under `channelNoiseLaw C_h`. -/
theorem integral_normSq_blmmseChannelEstUE_eq_expectedChannelEstNormSq :
    ∫ ω, ∑ m : M_idx, Complex.normSq (blmmseChannelEstUE ρ (C_h k) P k A_p
        (quantizedPilotCovClosedForm ρ K C_h P) (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1
          ω.2.1)) m) ∂channelNoiseLaw C_h =
      (expectedChannelEstNormSq ρ C_h P A_p (quantizedPilotCovClosedForm ρ K C_h P) k).re :=
  congrArg Complex.re (integral_ofReal_normSq_blmmseChannelEstUE_eq hρ K hC hP hAp hCrp_inv k)
/-- Complex trace form of $\mathbb{E}[\|\hat{\mathbf{h}}_k\|^2]$. -/
theorem integral_ofReal_normSq_blmmseChannelEstUE_eq_trace :
    ((∫ ω, ∑ m : M_idx, Complex.normSq (blmmseChannelEstUE ρ (C_h k) P k A_p
        (quantizedPilotCovClosedForm ρ K C_h P) (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1
          ω.2.1)) m) ∂channelNoiseLaw C_h : ℝ) : ℂ) =
      (ρ : ℂ) * (C_h k * (kroneckerPilotUE M_idx P k)ᵀ * A_p *
        (quantizedPilotCovClosedForm ρ K C_h P)⁻¹ * A_p *
        (kroneckerPilotUE M_idx P k).map star * C_h k).trace := by
  rw [integral_ofReal_normSq_blmmseChannelEstUE_eq hρ K hC hP hAp hCrp_inv k,
    expectedChannelEstNormSq_eq_trace]
end ClosedFormNormSq
end WithPilotFintype
end ExpectedNormSq

section ZfApproxFormula
variable {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
  [DecidableEq M_idx] [DecidableEq τ_idx]
private lemma trace_iidRayleigh_crossCov {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) (hK : Fintype.card K_idx = K)
    (P : Matrix τ_idx K_idx ℂ) (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det)
    (x : K_idx → ℂ) (k : K_idx) :
    let C_id : K_idx → Matrix M_idx M_idx ℂ := fun _ ↦ 1
    ((quantizedPilotCovClosedForm ρ K C_id P)⁻¹ * (kroneckerPilotUE M_idx P k).map star *
        quantizedCrossCovClosedForm ρ K C_id P x).trace =
      (Fintype.card M_idx : ℂ) * ∑ u : τ_idx, ∑ v : τ_idx,
        (pilotQuantizedCorrMat ρ K P)⁻¹ u v * star (P v k) *
          ⟨omegaArcsin ((ρ / √((ρ * (K : ℝ) + 1) * (ρ * ∑ j, Complex.normSq (x j) + 1))) *
              (∑ j, x j * P u j).re),
           omegaArcsin ((ρ / √((ρ * (K : ℝ) + 1) * (ρ * ∑ j, Complex.normSq (x j) + 1))) *
              (∑ j, x j * P u j).im)⟩ := by
  intro C_id
  have hinv := inv_quantizedPilotCovClosedForm_iidRayleigh hρ K (M_idx := M_idx) hK P hΦ
  have hc_ne : (((ρ * (K : ℝ) + 1 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  let s : ℝ := ρ / √((ρ * (K : ℝ) + 1) * (ρ * ∑ j, Complex.normSq (x j) + 1))
  let q (u : τ_idx) : ℂ := ⟨omegaArcsin (s * (∑ j, x j * P u j).re),
    omegaArcsin (s * (∑ j, x j * P u j).im)⟩
  have hcross (m m₁ : M_idx) (u : τ_idx) : quantizedCrossCovClosedForm ρ K C_id P x m (u, m₁) =
      if m = m₁ then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * q u else 0 := by
    rw [quantizedCrossCovClosedForm_apply]; split_ifs with h
    · subst h; rw [show etaParam ρ C_id P x m m u = (s : ℂ) * ∑ j, x j * P u j by
        rw [etaParam_def, alphaParam_iidRayleigh ρ K hK m, betaParam_def]; simp [C_id, s]]
      simp [q, Complex.mul_re, Complex.mul_im]
    · rw [show etaParam ρ C_id P x m m₁ u = 0 by rw [etaParam_def]; simp [C_id, h]]
      simp [Complex.ext_iff]
  have hterm (u : τ_idx) (m : M_idx) : ((quantizedPilotCovClosedForm ρ K C_id P)⁻¹ *
      (kroneckerPilotUE M_idx P k).map star * quantizedCrossCovClosedForm ρ K C_id P x) (u, m)
      (u, m) = ∑ v : τ_idx, (pilotQuantizedCorrMat ρ K P)⁻¹ u v * star (P v k) * q u := by
    rw [Matrix.mul_apply, Finset.sum_eq_single m (fun m₁ _ hm₁ ↦ by
      rw [hcross m₁ m u, ite_eq_right hm₁, mul_zero]) (by simp), Matrix.mul_apply,
      Fintype.sum_prod_type, hcross m m u, ite_eq_left rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single m (fun m₂ _ hm₂ ↦ by simp [kroneckerPilotUE_apply, hm₂]) (by simp),
      hinv.2 u v m m, ite_eq_left rfl, Matrix.map_apply, kroneckerPilotUE_apply, ite_eq_left rfl]
    calc _ = ((pilotQuantizedCorrMat ρ K P)⁻¹ u v * star (P v k)) *
            ((((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * ((ρ * (K : ℝ) + 1 : ℝ) : ℂ)) * q u := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc_ne, mul_one]
  rw [Matrix.trace, Fintype.sum_prod_type]; simp_rw [diag_apply, hterm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; dsimp only [q, s]

variable [DecidableEq K_idx]
/-- Closed-form ZF approximation $\mathsf{E}_k^{(\mathrm{MRC})} /
\mathbb{E}[\|\hat{\mathbf{h}}_k\|^2]$. -/
def zfClosedFormApprox (ρ : ℝ) (K : ℕ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (x : K_idx → ℂ) (k : K_idx) : ℂ :=
  expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k / expectedChannelEstNormSq ρ C_h P A_p C_rp k
theorem zfClosedFormApprox_def (ρ : ℝ) (K : ℕ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (x : K_idx → ℂ) (k : K_idx) : zfClosedFormApprox ρ K C_h P A_p C_rp x k =
      expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k /
        expectedChannelEstNormSq ρ C_h P A_p C_rp k := (rfl)
/-- Closed-form trace expansion of `zfClosedFormApprox`. -/
theorem zfClosedFormApprox_eq_formula {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ j, (C_h j).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u j, Complex.normSq (P u j) = 1)
    (x : K_idx → ℂ) (k : K_idx) :
    let A_p := pilotBussgangGain ρ K C_h P; let C_rp := quantizedPilotCovClosedForm ρ K C_h P
    zfClosedFormApprox ρ K C_h P A_p C_rp x k =
      ((√ρ : ℂ) * Matrix.trace (C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k *
          quantizedCrossCovClosedForm ρ K C_h P x)) /
      ((ρ : ℂ) * Matrix.trace (C_h k * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹ * A_p *
          (kroneckerPilotUE M_idx P k).map star * C_h k)) := by
  dsimp only; rw [zfClosedFormApprox_def, expectedSoftSymbolMRC_canonical_eq_formula hρ K hC hP x k,
    expectedChannelEstNormSq_eq_trace]
/-- Closed-form i.i.d. Rayleigh reduction of `expectedSoftSymbolMRC`, factoring out $M$. -/
theorem expectedSoftSymbolMRC_iidRayleigh {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (hK : Fintype.card K_idx = K) {P : Matrix τ_idx K_idx ℂ}
    (hP : ∀ u j, Complex.normSq (P u j) = 1)
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) (x : K_idx → ℂ) (k : K_idx) :
    let C_id : K_idx → Matrix M_idx M_idx ℂ := fun _ ↦ 1
    let A_p := pilotBussgangGain ρ K C_id P; let C_rp := quantizedPilotCovClosedForm ρ K C_id P
    let Φ_inv := (pilotQuantizedCorrMat ρ K P)⁻¹
    let s : ℝ := ρ / √((ρ * (K : ℝ) + 1) * (ρ * (∑ j : K_idx, Complex.normSq (x j)) + 1))
    expectedSoftSymbolMRC ρ K C_id P A_p C_rp x k =
      (Fintype.card M_idx : ℂ) * (((√(2 * ρ / π) : ℝ) : ℂ) *
        ∑ u : τ_idx, ∑ v : τ_idx, Φ_inv u v * star (P v k) *
          ⟨omegaArcsin (s * (∑ j : K_idx, x j * P u j).re),
           omegaArcsin (s * (∑ j : K_idx, x j * P u j).im)⟩) := by
  dsimp only
  rw [expectedSoftSymbolMRC_canonical_eq_formula hρ K (fun _ ↦ Matrix.PosSemidef.one) hP x k,
    pilotBussgangGain_iidRayleigh_of_normSq_eq_one hρ K hK P hP]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]
  rw [trace_iidRayleigh_crossCov hρ K hK P hΦ x k, ← mul_assoc,
    show (√ρ : ℂ) * ((√(2 / π) : ℝ) : ℂ) = ((√(2 * ρ / π) : ℝ) : ℂ) from mod_cast (by
      rw [← Real.sqrt_mul hρ, show ρ * (2 / π) = 2 * ρ / π by ring])]; ring
/-- Under i.i.d. Rayleigh fading with nonempty array, $M$ cancels in `zfClosedFormApprox`. -/
theorem zfClosedFormApprox_iidRayleigh [Nonempty M_idx] {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (hK : Fintype.card K_idx = K) {P : Matrix τ_idx K_idx ℂ}
    (hP : ∀ u j, Complex.normSq (P u j) = 1)
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) (x : K_idx → ℂ) (k : K_idx) :
    let C_id : K_idx → Matrix M_idx M_idx ℂ := fun _ ↦ 1
    let A_p := pilotBussgangGain ρ K C_id P; let C_rp := quantizedPilotCovClosedForm ρ K C_id P
    let Φ_inv := (pilotQuantizedCorrMat ρ K P)⁻¹
    let s : ℝ := ρ / √((ρ * (K : ℝ) + 1) * (ρ * (∑ j : K_idx, Complex.normSq (x j)) + 1))
    zfClosedFormApprox ρ K C_id P A_p C_rp x k =
      (((√(2 * ρ / π) : ℝ) : ℂ) * ∑ u : τ_idx, ∑ v : τ_idx, Φ_inv u v * star (P v k) *
        ⟨omegaArcsin (s * (∑ j : K_idx, x j * P u j).re),
         omegaArcsin (s * (∑ j : K_idx, x j * P u j).im)⟩) /
      (((2 * ρ / (π * (ρ * (K : ℝ) + 1)) : ℝ) : ℂ) * pilotCorrBilin Φ_inv P k k) := by
  dsimp only; have hinv := inv_quantizedPilotCovClosedForm_iidRayleigh hρ K (M_idx := M_idx) hK P hΦ
  rw [zfClosedFormApprox_def, expectedSoftSymbolMRC_iidRayleigh hρ K hK hP hΦ x k,
    expectedChannelEstNormSq_iidRayleigh hρ K P (fun u ↦ by simp [hP u, hK]) _ _ hinv.2 k,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
end ZfApproxFormula
end ZfApprox

/-! ### Interfering-UE Gram Matrix, Rank-One Woodbury Inversion, and MMSE Approximation -/

section MmseDecomposition
variable {M_idx K_idx : Type*}
/-- Interfering-UE channel matrix $\hat{\mathbf{H}}_{-k}$ obtained by deleting column $k$. -/
def interferingChannelMat (H_hat : Matrix M_idx K_idx ℂ) (k : K_idx) :
    Matrix M_idx {j : K_idx // j ≠ k} ℂ := H_hat.submatrix id Subtype.val
theorem interferingChannelMat_def (H_hat : Matrix M_idx K_idx ℂ) (k : K_idx) :
    interferingChannelMat H_hat k = H_hat.submatrix id Subtype.val := (rfl)
@[simp] theorem interferingChannelMat_apply (H_hat : Matrix M_idx K_idx ℂ) (k : K_idx) (m : M_idx)
    (j : {j : K_idx // j ≠ k}) : interferingChannelMat H_hat k m j = H_hat m j.1 := (rfl)
/-- Rank-one split $\hat{\mathbf{H}}\hat{\mathbf{H}}^{\mathrm{H}} =
\hat{\mathbf{H}}_{-k}\hat{\mathbf{H}}_{-k}^{\mathrm{H}} +
\hat{\mathbf{h}}_k\hat{\mathbf{h}}_k^{\mathrm{H}}$. -/
theorem mul_conjTranspose_eq_interferingChannelMat_add_vecMulVec [Fintype K_idx] [DecidableEq K_idx]
    (H_hat : Matrix M_idx K_idx ℂ) (k : K_idx) :
    H_hat * H_hatᴴ = interferingChannelMat H_hat k * (interferingChannelMat H_hat k)ᴴ +
      Matrix.vecMulVec (fun m ↦ H_hat m k) (star (fun m ↦ H_hat m k)) := by
  ext m n; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  simp_rw [conjTranspose_apply, interferingChannelMat_apply]
  rw [← Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ by simp)
    (fun j ↦ H_hat m j * star (H_hat n j)), add_comm]
  exact (Finset.add_sum_erase Finset.univ (fun j ↦ H_hat m j * star (H_hat n j))
    (Finset.mem_univ k)).symm
/-- Interfering-UE MMSE Gram matrix
$\mathbf{B}_k = \rho\,\hat{\mathbf{H}}_{-k}\hat{\mathbf{H}}_{-k}^{\mathrm{H}} + \mathbf{I}_M$. -/
def mmseInterferenceGram (ρ : ℝ) [Fintype K_idx] [DecidableEq M_idx] [DecidableEq K_idx]
    (H_hat : Matrix M_idx K_idx ℂ) (k : K_idx) : Matrix M_idx M_idx ℂ :=
  (ρ : ℂ) • (interferingChannelMat H_hat k * (interferingChannelMat H_hat k)ᴴ) + 1
theorem mmseInterferenceGram_def (ρ : ℝ) [Fintype K_idx] [DecidableEq M_idx] [DecidableEq K_idx]
    (H_hat : Matrix M_idx K_idx ℂ) (k : K_idx) : mmseInterferenceGram ρ H_hat k = (ρ : ℂ) •
      (interferingChannelMat H_hat k * (interferingChannelMat H_hat k)ᴴ) + 1 := (rfl)
/-- For $\rho \ge 0$, $\mathbf{B}_k$ is positive definite. -/
theorem posDef_mmseInterferenceGram [Finite M_idx] [Fintype K_idx] [DecidableEq M_idx]
    [DecidableEq K_idx] {ρ : ℝ} (hρ : 0 ≤ ρ) (H_hat : Matrix M_idx K_idx ℂ) (k : K_idx) :
    (mmseInterferenceGram ρ H_hat k).PosDef := by
  have := Fintype.ofFinite M_idx; rw [mmseInterferenceGram_def]; exact PosDef.posSemidef_add
    ((posSemidef_self_mul_conjTranspose _).smul (Complex.nonneg_iff.mpr ⟨hρ, rfl⟩)) PosDef.one
/-- For $\rho \ge 0$, $\rho\,\hat{\mathbf{H}}\hat{\mathbf{H}}^{\mathrm{H}} + \mathbf{I}_M$ is
positive definite. -/
theorem posDef_mmseGram [Finite M_idx] [Fintype K_idx] [DecidableEq M_idx] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_hat : Matrix M_idx K_idx ℂ) : ((ρ : ℂ) • (H_hat * H_hatᴴ) + 1).PosDef := by
  have := Fintype.ofFinite M_idx; exact PosDef.posSemidef_add
    ((posSemidef_self_mul_conjTranspose _).smul (Complex.nonneg_iff.mpr ⟨hρ, rfl⟩)) PosDef.one

section ShermanMorrison
variable [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx] [DecidableEq K_idx]
  {ρ : ℝ} (hρ : 0 ≤ ρ) (H_hat : Matrix M_idx K_idx ℂ)
include hρ
/-- Positivity and realness of $1 + \rho\,\hat{\mathbf{h}}_k^{\mathrm{H}}\mathbf{B}_k^{-1}
\hat{\mathbf{h}}_k$. -/
theorem re_one_add_mul_dotProduct_mmseInterferenceGram_inv_pos (k : K_idx) :
    let h_k : M_idx → ℂ := fun m ↦ H_hat m k; let B_k := mmseInterferenceGram ρ H_hat k
    0 < (1 + (ρ : ℂ) * (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ h_k))).re ∧
      (1 + (ρ : ℂ) * (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ h_k))).im = 0 := by
  dsimp only; rcases Complex.nonneg_iff.mp ((posDef_mmseInterferenceGram hρ H_hat k).inv.posSemidef
    |>.dotProduct_mulVec_nonneg (fun m ↦ H_hat m k)) with ⟨hq_re, hq_im⟩
  rw [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, one_im, mul_im,
    ofReal_re, ofReal_im, zero_mul, ← hq_im, mul_zero, add_zero, zero_add]
  exact ⟨by linarith [mul_nonneg hρ hq_re], rfl⟩
private lemma shermanMorrison_denom_ne_zero (k : K_idx) :
    1 + (ρ : ℂ) * (star (fun m ↦ H_hat m k) ⬝ᵥ
      ((mmseInterferenceGram ρ H_hat k)⁻¹ *ᵥ fun m ↦ H_hat m k)) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; rw [zero_re] at hre
  linarith [(re_one_add_mul_dotProduct_mmseInterferenceGram_inv_pos hρ H_hat k).1]
/-- Rank-one Sherman–Morrison inversion of
$(\rho\,\hat{\mathbf{H}}\hat{\mathbf{H}}^{\mathrm{H}} + \mathbf{I}_M)^{-1}$ around
$\mathbf{B}_k$. -/
theorem mmseGram_inv_eq_sherman_morrison (k : K_idx) :
    let h_k : M_idx → ℂ := fun m ↦ H_hat m k; let B_k := mmseInterferenceGram ρ H_hat k
    ((ρ : ℂ) • (H_hat * H_hatᴴ) + 1)⁻¹ =
      B_k⁻¹ - ((ρ : ℂ) / (1 + (ρ : ℂ) * (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ h_k)))) •
        Matrix.vecMulVec (B_k⁻¹ *ᵥ h_k) (star h_k ᵥ* B_k⁻¹) := by
  dsimp only; rw [show (ρ : ℂ) • (H_hat * H_hatᴴ) + 1 = mmseInterferenceGram ρ H_hat k +
      (ρ : ℂ) • Matrix.vecMulVec (fun m ↦ H_hat m k) (star (fun m ↦ H_hat m k)) by
    rw [mul_conjTranspose_eq_interferingChannelMat_add_vecMulVec H_hat k, smul_add,
      mmseInterferenceGram_def]; abel]
  exact Matrix.sherman_morrison_inv_add_smul_vecMulVec
    (posDef_mmseInterferenceGram hρ H_hat k).isUnit (ρ : ℂ)
    (shermanMorrison_denom_ne_zero hρ H_hat k)
/-- General-$K$ Sherman–Morrison decomposition of $\hat{x}_k^{(\mathrm{MMSE})}$. -/
theorem softEstimatedUE_mmseReceiver_eq_sherman_morrison (r : M_idx → ℂ) (k : K_idx) :
    let h_k : M_idx → ℂ := fun m ↦ H_hat m k; let B_k := mmseInterferenceGram ρ H_hat k
    softEstimatedUE (mmseReceiver ρ H_hat) r k = (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ r)) -
      (ρ : ℂ) * ((star h_k ⬝ᵥ (B_k⁻¹ *ᵥ h_k)) * (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ r))) /
        (1 + (ρ : ℂ) * (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ h_k))) := by
  dsimp only
  have hdot : softEstimatedUE (mmseReceiver ρ H_hat) r k =
      star (fun m ↦ H_hat m k) ⬝ᵥ (((ρ : ℂ) • (H_hat * H_hatᴴ) + 1)⁻¹ *ᵥ r) := by
    rw [softEstimatedUE_def, softEstimatedVec_def, mmseReceiver_def, conjTranspose_mul,
      (posDef_mmseGram hρ H_hat).inv.isHermitian.eq, ← mulVec_mulVec]; rfl
  rw [hdot, mmseGram_inv_eq_sherman_morrison hρ H_hat k, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    ← dotProduct_mulVec]; ring
/-- Scalar-factorized form of $\hat{x}_k^{(\mathrm{MMSE})}$ for arbitrary $K$. -/
theorem softEstimatedUE_mmseReceiver_eq_div (r : M_idx → ℂ) (k : K_idx) :
    let h_k : M_idx → ℂ := fun m ↦ H_hat m k; let B_k := mmseInterferenceGram ρ H_hat k
    softEstimatedUE (mmseReceiver ρ H_hat) r k =
      (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ r)) / (1 + (ρ : ℂ) * (star h_k ⬝ᵥ (B_k⁻¹ *ᵥ h_k))) := by
  dsimp only; rw [softEstimatedUE_mmseReceiver_eq_sherman_morrison hρ H_hat r k]
  field_simp [shermanMorrison_denom_ne_zero hρ H_hat k]; ring
end ShermanMorrison

section TwoUser
/-- Two-UE (`Fin 2`, index `0`) specialization of the MMSE soft-estimated symbol decomposition. -/
theorem softEstimatedUE_mmseReceiver_fin_two [Fintype M_idx] [DecidableEq M_idx] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (H_hat : Matrix M_idx (Fin 2) ℂ) (r : M_idx → ℂ) :
    let h₁ : M_idx → ℂ := fun m ↦ H_hat m 0; let B₀ := mmseInterferenceGram ρ H_hat 0
    softEstimatedUE (mmseReceiver ρ H_hat) r 0 = (star h₁ ⬝ᵥ (B₀⁻¹ *ᵥ r)) -
      (ρ : ℂ) * ((star h₁ ⬝ᵥ (B₀⁻¹ *ᵥ h₁)) * (star h₁ ⬝ᵥ (B₀⁻¹ *ᵥ r))) /
        (1 + (ρ : ℂ) * (star h₁ ⬝ᵥ (B₀⁻¹ *ᵥ h₁))) :=
  softEstimatedUE_mmseReceiver_eq_sherman_morrison hρ H_hat r 0
/-- For two UEs (`Fin 2`), $\mathbf{B}_1 = \rho\,\hat{\mathbf{h}}_2\hat{\mathbf{h}}_2^{\mathrm{H}}
+ \mathbf{I}_M$. -/
theorem mmseInterferenceGram_fin_two_zero [DecidableEq M_idx] (ρ : ℝ)
    (H_hat : Matrix M_idx (Fin 2) ℂ) : mmseInterferenceGram ρ H_hat 0 =
      (ρ : ℂ) • Matrix.vecMulVec (fun m ↦ H_hat m 1) (star (fun m ↦ H_hat m 1)) + 1 := by
  rw [mmseInterferenceGram_def]; congr 2; ext m n; rw [Matrix.mul_apply]
  have h1 : ∀ j : {j : Fin 2 // j ≠ 0}, j = ⟨1, by decide⟩ := fun ⟨j, hj⟩ ↦ by
    fin_cases j; exacts [(hj rfl).elim, rfl]
  rw [Finset.sum_eq_single ⟨1, by decide⟩ (fun j _ hj ↦ (hj (h1 j)).elim) (by simp)]
  simp [conjTranspose_apply, vecMulVec_apply]
/-- Two-UE rank-one inversion identity for $\hat{\mathbf{h}}_1^{\mathrm{H}}\mathbf{B}_1^{-1}$. -/
theorem star_col_mul_mmseInterferenceGram_inv_fin_two [Fintype M_idx] [DecidableEq M_idx] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (H_hat : Matrix M_idx (Fin 2) ℂ) :
    let h₁ : M_idx → ℂ := fun m ↦ H_hat m 0; let h₂ : M_idx → ℂ := fun m ↦ H_hat m 1
    let B₀ := mmseInterferenceGram ρ H_hat 0
    star h₁ ᵥ* B₀⁻¹ = star h₁ - ((ρ : ℂ) * (star h₁ ⬝ᵥ h₂) /
      (1 + (ρ : ℂ) * ((∑ m : M_idx, Complex.normSq (h₂ m) : ℝ) : ℂ))) • star h₂ := by
  dsimp only; have hsum : 0 ≤ ∑ m : M_idx, Complex.normSq (H_hat m 1) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hd_ne : 1 + (ρ : ℂ) * (star (fun m ↦ H_hat m 1) ⬝ᵥ
      ((1 : Matrix M_idx M_idx ℂ)⁻¹ *ᵥ fun m ↦ H_hat m 1)) ≠ 0 := by
    rw [inv_one, one_mulVec, dotProduct_star_self_eq_sum_normSq]
    exact_mod_cast (by nlinarith : 1 + ρ * ∑ m : M_idx, Complex.normSq (H_hat m 1) ≠ 0)
  have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec
    (isUnit_one (M := Matrix M_idx M_idx ℂ)) (ρ : ℂ) hd_ne
    (u := fun m ↦ H_hat m 1) (v := star fun m ↦ H_hat m 1)
  rw [add_comm 1, ← mmseInterferenceGram_fin_two_zero ρ H_hat, inv_one, one_mulVec,
    dotProduct_star_self_eq_sum_normSq] at hsm
  rw [hsm, vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, vecMul_one, smul_smul]
  congr 2; ring
end TwoUser

section OrthogonalMmse
variable [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
/-- When column $k$ of $\hat{\mathbf{H}}$ is orthogonal to all other columns,
$\mathbf{B}_k\hat{\mathbf{h}}_k = \hat{\mathbf{h}}_k$. -/
theorem mmseInterferenceGram_mulVec_of_orthogonal [DecidableEq K_idx] (ρ : ℝ)
    (H_hat : Matrix M_idx K_idx ℂ) {k : K_idx}
    (horth : ∀ j : K_idx, j ≠ k → star (fun m ↦ H_hat m k) ⬝ᵥ (fun m ↦ H_hat m j) = 0) :
    mmseInterferenceGram ρ H_hat k *ᵥ (fun m ↦ H_hat m k) = (fun m ↦ H_hat m k) := by
  have hH_mul : (interferingChannelMat H_hat k)ᴴ *ᵥ (fun m ↦ H_hat m k) = 0 := by
    ext ⟨j, hj⟩; rw [mulVec, dotProduct]
    simpa [dotProduct, star_sum, star_mul, mul_comm] using congrArg star (horth j hj)
  rw [mmseInterferenceGram_def, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hH_mul,
    mulVec_zero, smul_zero, zero_add]
/-- When $\rho \ge 0$ and column $k$ is orthogonal to all others,
$\mathbf{B}_k^{-1}\hat{\mathbf{h}}_k = \hat{\mathbf{h}}_k$. -/
theorem mmseInterferenceGram_inv_mulVec_of_orthogonal [DecidableEq K_idx] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_hat : Matrix M_idx K_idx ℂ) {k : K_idx}
    (horth : ∀ j : K_idx, j ≠ k → star (fun m ↦ H_hat m k) ⬝ᵥ (fun m ↦ H_hat m j) = 0) :
    (mmseInterferenceGram ρ H_hat k)⁻¹ *ᵥ (fun m ↦ H_hat m k) = (fun m ↦ H_hat m k) := by
  have hBk := (isUnit_iff_isUnit_det _).mp (posDef_mmseInterferenceGram hρ H_hat k).isUnit
  have hB := mmseInterferenceGram_mulVec_of_orthogonal ρ H_hat horth
  nth_rw 1 [← hB]; rw [mulVec_mulVec, nonsing_inv_mul _ hBk, one_mulVec]
/-- When $\rho \ge 0$ and column $k$ is orthogonal to all others,
$\hat{\mathbf{h}}_k^{\mathrm{H}}\mathbf{B}_k^{-1} = \hat{\mathbf{h}}_k^{\mathrm{H}}$. -/
theorem star_col_vecMul_mmseInterferenceGram_inv_of_orthogonal [DecidableEq K_idx] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (H_hat : Matrix M_idx K_idx ℂ) {k : K_idx}
    (horth : ∀ j : K_idx, j ≠ k → star (fun m ↦ H_hat m k) ⬝ᵥ (fun m ↦ H_hat m j) = 0) :
    star (fun m ↦ H_hat m k) ᵥ* (mmseInterferenceGram ρ H_hat k)⁻¹ = star (fun m ↦ H_hat m k) := by
  have hH := (posDef_mmseInterferenceGram hρ H_hat k).inv.isHermitian
  rw [← hH.eq, ← star_mulVec, mmseInterferenceGram_inv_mulVec_of_orthogonal hρ H_hat horth]
/-- Exact reduction $\hat{x}_k^{(\mathrm{MMSE})} = \hat{x}_k^{(\mathrm{MRC})} /
(1 + \rho\|\hat{\mathbf{h}}_k\|^2)$ under orthogonal columns. -/
theorem softEstimatedUE_mmseReceiver_of_col_orthogonal {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H_hat : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) {k : K_idx}
    (horth : ∀ j : K_idx, j ≠ k → star (fun m ↦ H_hat m k) ⬝ᵥ (fun m ↦ H_hat m j) = 0) :
    softEstimatedUE (mmseReceiver ρ H_hat) r k = softEstimatedUE (mrcReceiver H_hat) r k /
      ((1 + ρ * ∑ m : M_idx, Complex.normSq (H_hat m k) : ℝ) : ℂ) := by
  classical
  have hdiv := softEstimatedUE_mmseReceiver_eq_div hρ H_hat r k; dsimp only at hdiv
  rw [hdiv, dotProduct_mulVec,
    star_col_vecMul_mmseInterferenceGram_inv_of_orthogonal hρ H_hat horth,
    mmseInterferenceGram_inv_mulVec_of_orthogonal hρ H_hat horth,
    dotProduct_star_self_eq_sum_normSq, softEstimatedUE_mrcReceiver]; push_cast; rfl
end OrthogonalMmse

section MmseClosedForm
variable {M_idx K_idx τ_idx : Type*} [Fintype M_idx] [Fintype τ_idx]
  [DecidableEq M_idx] [DecidableEq τ_idx]

section MmseDefs
variable [Fintype K_idx] [DecidableEq K_idx] (ρ : ℝ) (K : ℕ)
  (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
  (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (x : K_idx → ℂ) (k : K_idx)
/-- Closed-form MMSE expected symbol approximation
$\mathsf{E}_k^{(\mathrm{MRC})} / (1 + \rho\,\mathbb{E}[\|\hat{\mathbf{h}}_k\|^2])$. -/
def mmseClosedFormApprox : ℂ := expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k /
  (1 + (ρ : ℂ) * expectedChannelEstNormSq ρ C_h P A_p C_rp k)
theorem mmseClosedFormApprox_def : mmseClosedFormApprox ρ K C_h P A_p C_rp x k =
    expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k /
      (1 + (ρ : ℂ) * expectedChannelEstNormSq ρ C_h P A_p C_rp k) := (rfl)
/-- Scaling relation expressing `zfClosedFormApprox` as a multiple of `expectedSoftSymbolMRC`. -/
theorem zfClosedFormApprox_eq_inv_mul_mrc : zfClosedFormApprox ρ K C_h P A_p C_rp x k =
    (expectedChannelEstNormSq ρ C_h P A_p C_rp k)⁻¹ *
      expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k := by rw [zfClosedFormApprox_def, div_eq_inv_mul]
/-- Scaling relation expressing `mmseClosedFormApprox` via `expectedSoftSymbolMRC`. -/
theorem mmseClosedFormApprox_eq_inv_mul_mrc : mmseClosedFormApprox ρ K C_h P A_p C_rp x k =
    (1 + (ρ : ℂ) * expectedChannelEstNormSq ρ C_h P A_p C_rp k)⁻¹ *
      expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k := by
  rw [mmseClosedFormApprox_def, div_eq_inv_mul]
/-- Scaling relation connecting `mmseClosedFormApprox` and `zfClosedFormApprox`. -/
theorem mmseClosedFormApprox_eq_scale_mul_zfClosedFormApprox
    (hE : expectedChannelEstNormSq ρ C_h P A_p C_rp k ≠ 0) :
    mmseClosedFormApprox ρ K C_h P A_p C_rp x k = (expectedChannelEstNormSq ρ C_h P A_p C_rp k /
      (1 + (ρ : ℂ) * expectedChannelEstNormSq ρ C_h P A_p C_rp k)) *
      zfClosedFormApprox ρ K C_h P A_p C_rp x k := by
  rw [mmseClosedFormApprox_def, zfClosedFormApprox_def]; field_simp [hE]
end MmseDefs

/-- Nonvanishing and positivity of the `mmseClosedFormApprox` denominator. -/
theorem mmseClosedFormApprox_denom_re_pos {ρ : ℝ} (hρ : 0 ≤ ρ)
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (P : Matrix τ_idx K_idx ℂ)
    {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ} (k : K_idx)
    (hChk : (C_h k).PosSemidef) (hAp : A_p.IsHermitian) (hCrp : C_rp.PosDef) :
    0 < (1 + (ρ : ℂ) * expectedChannelEstNormSq ρ C_h P A_p C_rp k).re ∧
      1 + (ρ : ℂ) * expectedChannelEstNormSq ρ C_h P A_p C_rp k ≠ 0 := by
  have hre := (expectedChannelEstNormSq_nonneg hρ P k hChk.isHermitian hAp hCrp).1
  have hpos : 0 < (1 + (ρ : ℂ) * expectedChannelEstNormSq ρ C_h P A_p C_rp k).re := by
    rw [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith [mul_nonneg hρ hre]
  exact ⟨hpos, fun h ↦ by have := congrArg Complex.re h; rw [zero_re] at this; linarith⟩

variable [Fintype K_idx] [DecidableEq K_idx]
/-- Closed-form trace expansion of `mmseClosedFormApprox`. -/
theorem mmseClosedFormApprox_eq_formula {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ j, (C_h j).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u j, Complex.normSq (P u j) = 1)
    (x : K_idx → ℂ) (k : K_idx) :
    let A_p := pilotBussgangGain ρ K C_h P; let C_rp := quantizedPilotCovClosedForm ρ K C_h P
    mmseClosedFormApprox ρ K C_h P A_p C_rp x k =
      ((√ρ : ℂ) * Matrix.trace (C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k *
          quantizedCrossCovClosedForm ρ K C_h P x)) /
      (1 + (ρ : ℂ) * ((ρ : ℂ) * Matrix.trace (C_h k * (kroneckerPilotUE M_idx P k)ᵀ * A_p *
          C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k))) := by
  dsimp only; rw [mmseClosedFormApprox_def,
    expectedSoftSymbolMRC_canonical_eq_formula hρ K hC hP x k, expectedChannelEstNormSq_eq_trace]
/-- Closed-form i.i.d. Rayleigh formula for `mmseClosedFormApprox`. -/
theorem mmseClosedFormApprox_iidRayleigh {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (hK : Fintype.card K_idx = K) {P : Matrix τ_idx K_idx ℂ}
    (hP : ∀ u j, Complex.normSq (P u j) = 1)
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) (x : K_idx → ℂ) (k : K_idx) :
    let C_id : K_idx → Matrix M_idx M_idx ℂ := fun _ ↦ 1
    let A_p := pilotBussgangGain ρ K C_id P; let C_rp := quantizedPilotCovClosedForm ρ K C_id P
    let Φ_inv := (pilotQuantizedCorrMat ρ K P)⁻¹
    let s : ℝ := ρ / √((ρ * (K : ℝ) + 1) * (ρ * (∑ j : K_idx, Complex.normSq (x j)) + 1))
    mmseClosedFormApprox ρ K C_id P A_p C_rp x k =
      ((Fintype.card M_idx : ℂ) * (((√(2 * ρ / π) : ℝ) : ℂ) *
        ∑ u : τ_idx, ∑ v : τ_idx, Φ_inv u v * star (P v k) *
          ⟨omegaArcsin (s * (∑ j : K_idx, x j * P u j).re),
           omegaArcsin (s * (∑ j : K_idx, x j * P u j).im)⟩)) /
      (1 + (ρ : ℂ) * ((Fintype.card M_idx : ℂ) *
        (((2 * ρ / (π * (ρ * (K : ℝ) + 1)) : ℝ) : ℂ) * pilotCorrBilin Φ_inv P k k))) := by
  dsimp only; have hinv := inv_quantizedPilotCovClosedForm_iidRayleigh hρ K (M_idx := M_idx) hK P hΦ
  rw [mmseClosedFormApprox_def, expectedSoftSymbolMRC_iidRayleigh hρ K hK hP hΦ x k,
    expectedChannelEstNormSq_iidRayleigh hρ K P (fun u ↦ by simp [hP u, hK]) _ _ hinv.2 k]
end MmseClosedForm
end MmseDecomposition

/-! ### Intended-Domain Non-Vacuity Witness ($K = M = \tau = 2$, $\rho = 1$, 16-QAM) -/

/-- Intended-domain non-vacuity witness on `witnessChannelCov`, `witnessPilotMat`, and
`witnessTransmitVec` ($K = M = \tau = 2$, $\rho = 1$, 16-QAM). -/
theorem conventionalApprox_nonvacuity_witness :
    let A_p := pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat
    let C_rp := quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat
    let H_hat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then ⟨0, 1⟩
      else if i = 0 ∧ j = 1 then ⟨1, 1⟩ else 2
    let h₁ : Fin 2 → ℂ := fun m ↦ H_hat m 0; let h₂ : Fin 2 → ℂ := fun m ↦ H_hat m 1
    let B₀ := mmseInterferenceGram 1 H_hat 0
    let H_est (ω : (Fin 2 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
      blmmseChannelEstMat 1 witnessChannelCov witnessPilotMat A_p C_rp
        (quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1))
    let r_d (ω : (Fin 2 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
      quantizedDataVec 1 2 (receivedDataVec 1 (vecInv ω.1) witnessTransmitVec ω.2.2)
    C_rp.PosDef ∧
      (∀ k : Fin 2, 0 < (expectedChannelEstNormSq 1 witnessChannelCov witnessPilotMat A_p C_rp k).re
        ∧ expectedChannelEstNormSq 1 witnessChannelCov witnessPilotMat A_p C_rp k ≠ 0) ∧
      (∀ k : Fin 2, 0 < (1 + (1 : ℂ) * expectedChannelEstNormSq 1
            witnessChannelCov witnessPilotMat A_p C_rp k).re ∧
        1 + (1 : ℂ) * expectedChannelEstNormSq 1
          witnessChannelCov witnessPilotMat A_p C_rp k ≠ 0) ∧
      (∀ k : Fin 2, ∫ ω, ∑ m : Fin 2, Complex.normSq (blmmseChannelEstUE 1 (witnessChannelCov k)
          witnessPilotMat k A_p C_rp
          (quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1)) m)
          ∂channelNoiseLaw witnessChannelCov =
        (expectedChannelEstNormSq 1 witnessChannelCov witnessPilotMat A_p C_rp k).re) ∧
      (∀ k : Fin 2, Integrable (fun ω ↦ softEstimatedUE (zfReceiver (H_est ω)) (r_d ω) k)
          (channelNoiseLaw witnessChannelCov) ∧
        Integrable (fun ω ↦ softEstimatedUE (mmseReceiver 1 (H_est ω)) (r_d ω) k)
          (channelNoiseLaw witnessChannelCov)) ∧
      ((H_hat 1 0).im ≠ 0 ∧ star h₁ ⬝ᵥ h₂ ≠ 0 ∧
        ((1 : ℂ) • (H_hat * H_hatᴴ) + 1)⁻¹ = B₀⁻¹ - ((1 : ℂ) / (1 + (1 : ℂ) *
            (star h₁ ⬝ᵥ (B₀⁻¹ *ᵥ h₁)))) • Matrix.vecMulVec (B₀⁻¹ *ᵥ h₁) (star h₁ ᵥ* B₀⁻¹) ∧
        star h₁ ᵥ* B₀⁻¹ = star h₁ - ((1 : ℂ) * (star h₁ ⬝ᵥ h₂) /
          (1 + (1 : ℂ) * ((∑ m : Fin 2, Complex.normSq (h₂ m) : ℝ) : ℂ))) • star h₂) := by
  intro A_p C_rp H_hat h₁ h₂ B₀ H_est r_d
  have hC := witnessChannelCov_posDef; have hCrp := posDef_quantizedPilotCovClosedForm_witness
  have hAp := isHermitian_pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat
  have hnorm_pos : ∀ k : Fin 2,
      0 < (expectedChannelEstNormSq 1 witnessChannelCov witnessPilotMat A_p C_rp k).re := fun k ↦
    expectedChannelEstNormSq_pilotBussgangGain_re_pos (by norm_num) 2
      (fun j ↦ (hC j).posSemidef) witnessPilotMat k (hC k) hCrp ⟨0, by simp [witnessPilotMat_apply]⟩
  refine ⟨hCrp, fun k ↦ ⟨hnorm_pos k, fun h ↦ by
      have := congrArg Complex.re h; rw [zero_re] at this; linarith [hnorm_pos k]⟩,
    fun k ↦ mmseClosedFormApprox_denom_re_pos (by norm_num) witnessPilotMat k (hC k).posSemidef
      hAp hCrp,
    fun k ↦ integral_normSq_blmmseChannelEstUE_eq_expectedChannelEstNormSq (by norm_num) 2
      (fun j ↦ (hC j).posSemidef) witnessPilotMat_normSq_eq_one hAp
      ((isUnit_iff_isUnit_det _).mp hCrp.isUnit) k,
    fun k ↦ ⟨integrable_softEstimatedUE_zfReceiver 1 2 witnessChannelCov witnessPilotMat A_p C_rp
        witnessTransmitVec k,
      integrable_softEstimatedUE_mmseReceiver 1 2 witnessChannelCov witnessPilotMat A_p C_rp
        witnessTransmitVec k⟩,
    by simp [H_hat], by simp [H_hat, h₁, h₂, dotProduct, Fin.sum_univ_two, Complex.ext_iff],
    mmseGram_inv_eq_sherman_morrison (by norm_num) H_hat 0,
    star_col_mul_mmseInterferenceGram_inv_fin_two (by norm_num) H_hat⟩

end Papers.arxiv_2312_04183
end
