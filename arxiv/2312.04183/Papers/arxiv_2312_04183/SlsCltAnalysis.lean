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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_04183.AsymptoticOrthogonality
public import Papers.arxiv_2312_04183.MrcExpectation
public import Papers.arxiv_2312_04183.PilotCounterexamples
public import Papers.arxiv_2312_04183.SerAnalysis

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Probability.CentralLimitTheorem.FiniteDimConvergence
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# SLS Channel Estimator Simplification, MRC Expectation, and Asymptotic Gaussianity (Appendix E)

This module formalizes the scaled least-squares (SLS) estimator portion and asymptotic
Gaussianity proofs in Appendix E and Appendix E-A of Amin Radbord, Italo Atzeni, and Antti Tölli,
*"Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint Detection"*
(`arXiv:2312.04183v3`):

* **Appendix E (Eq. (86))**:
  `slsChannelEstUE`, `slsChannelEstMat`, `slsScale`, `blmmseChannelEstUE_iidRayleigh_eq_sls`,
  `blmmseChannelEstUE_iidRayleigh_eq_sls_dft`, and `exists_blmmseChannelEstUE_ne_sls` (showing
  that under i.i.d. Rayleigh fading, BLMMSE reduces to SLS $\sqrt{\Psi_k}\mathbf{R}_{\mathrm{p}}
  \mathbf{p}_k$ when $\mathbf{p}_k^*$ is an eigenvector of $\boldsymbol{\Phi}$, such as DFT
  pilots, whereas for general orthogonal pilots with circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$
  such as `circulantGramPilot`, BLMMSE does not reduce to SLS).
* **Appendix E (Eq. (93))**:
  `expectedSoftSymbolMRCSls` and `expectedSoftSymbolMRCSls_eq_formula`.
* **Appendix E-A (Eqs. (87)–(92))**:
  `antChannelDataNoiseLaw`, `iidRayleighDataAntennaProductLaw`, `slsSoftSymbolAnt`,
  `slsSoftSymbolMRCSeq`, `slsSoftSymbolMRC_re_eq_sum_centered`, `slsSoftSymbolMRC_re_linearComb`,
  `tendstoInDistribution_slsSoftSymbolMRC_re`,
  `tendstoInDistribution_slsSoftSymbolMRC_realImag`, and
  `tendstoInDistribution_jdErrorVec_of_sls`.
* **Non-vacuity witness**: `slsCltAnalysis_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real ENNReal NNReal RealInnerProductSpace Topology
  ComplexOrder MatrixOrder
open Matrix Complex Real MeasureTheory ProbabilityTheory Filter

/-! ### Appendix E: Scaled Least-Squares (SLS) Channel Estimator (Eq. (86)) -/

section SlsChannelEst

/-- **Eq. (86)**: per-UE scaled least-squares (SLS) channel estimate
$\hat{\mathbf{h}}_k = \sqrt{\Psi}\,\mathbf{R}_{\mathrm{p}}\mathbf{p}_k \in \mathbb{C}^M$, where
$[\mathbf{R}_{\mathrm{p}}]_{m,u} = r_{\mathrm{p},(u,m)}$. -/
def slsChannelEstUE {M_idx K_idx τ_idx : Type*} [Fintype τ_idx]
    (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ) (k : K_idx)
    (r_p : τ_idx × M_idx → ℂ) (m : M_idx) : ℂ :=
  (√Ψ : ℂ) * ∑ u : τ_idx, r_p (u, m) * P u k

/-- Unfolding lemma for `slsChannelEstUE`. -/
theorem slsChannelEstUE_def {M_idx K_idx τ_idx : Type*} [Fintype τ_idx]
    (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ) (k : K_idx)
    (r_p : τ_idx × M_idx → ℂ) (m : M_idx) :
    slsChannelEstUE Ψ P k r_p m = (√Ψ : ℂ) * ∑ u : τ_idx, r_p (u, m) * P u k := (rfl)

/-- Stacked $M \times K$ SLS channel estimate matrix
$\hat{\mathbf{H}}^{(\mathrm{SLS})} = [\hat{\mathbf{h}}_1, \ldots, \hat{\mathbf{h}}_K]$. -/
def slsChannelEstMat {M_idx K_idx τ_idx : Type*} [Fintype τ_idx]
    (Ψ : K_idx → ℝ) (P : Matrix τ_idx K_idx ℂ)
    (r_p : τ_idx × M_idx → ℂ) : Matrix M_idx K_idx ℂ :=
  Matrix.of fun m k ↦ slsChannelEstUE (Ψ k) P k r_p m

/-- Unfolding lemma for `slsChannelEstMat`. -/
theorem slsChannelEstMat_def {M_idx K_idx τ_idx : Type*} [Fintype τ_idx]
    (Ψ : K_idx → ℝ) (P : Matrix τ_idx K_idx ℂ)
    (r_p : τ_idx × M_idx → ℂ) :
    slsChannelEstMat Ψ P r_p = Matrix.of fun m k ↦ slsChannelEstUE (Ψ k) P k r_p m := (rfl)

@[simp]
theorem slsChannelEstMat_apply {M_idx K_idx τ_idx : Type*} [Fintype τ_idx]
    (Ψ : K_idx → ℝ) (P : Matrix τ_idx K_idx ℂ)
    (r_p : τ_idx × M_idx → ℂ) (m : M_idx) (k : K_idx) :
    slsChannelEstMat Ψ P r_p m k = slsChannelEstUE (Ψ k) P k r_p m := (rfl)

/-- SLS scaling parameter $\Psi_k = \frac{2\rho}{\pi (\rho K + 1)^2 \lambda_k^2}$ associated to
an eigenvalue $\lambda_k > 0$ of $\boldsymbol{\Phi}$. -/
def slsScale (ρ : ℝ) (K : ℕ) (lam_k : ℝ) : ℝ :=
  2 * ρ / (π * (ρ * (K : ℝ) + 1) ^ 2 * lam_k ^ 2)

theorem slsScale_def (ρ : ℝ) (K : ℕ) (lam_k : ℝ) :
    slsScale ρ K lam_k = 2 * ρ / (π * (ρ * (K : ℝ) + 1) ^ 2 * lam_k ^ 2) := (rfl)

/-- **Appendix E (Eq. (86))** eigenvector reduction: under i.i.d. Rayleigh fading
and constant pilot row power, whenever $\mathbf{p}_k^*$ is an eigenvector of $\boldsymbol{\Phi}$
with eigenvalue $\lambda_k > 0$, the BLMMSE channel estimate `blmmseChannelEstUE` equals
`slsChannelEstUE (slsScale ρ K lam_k) P k`. -/
theorem blmmseChannelEstUE_iidRayleigh_eq_sls {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det)
    (hCrp_inv : ∀ u v m n, C_rp⁻¹ (u, m) (v, n) =
      if m = n then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
        (pilotQuantizedCorrMat ρ K P)⁻¹ u v else 0)
    (k : K_idx) {lam_k : ℝ} (hlam : 0 < lam_k)
    (heig : (pilotQuantizedCorrMat ρ K P) *ᵥ (fun u ↦ star (P u k)) =
      (lam_k : ℂ) • (fun u ↦ star (P u k)))
    (r_p : τ_idx × M_idx → ℂ) (m : M_idx) :
    blmmseChannelEstUE ρ (1 : Matrix M_idx M_idx ℂ) P k
        (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp r_p m =
      slsChannelEstUE (slsScale ρ K lam_k) P k r_p m := by
  set Φ := pilotQuantizedCorrMat ρ K P
  have hΦH : Φ.IsHermitian := isHermitian_pilotQuantizedCorrMat ρ K P
  have hΦinvH : Φ⁻¹.IsHermitian := hΦH.inv
  have hinv_eig : Φ⁻¹ *ᵥ (fun u ↦ star (P u k)) = ((lam_k⁻¹ : ℝ) : ℂ) • (fun u ↦ star (P u k)) := by
    have hlamC : (lam_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    simpa only [Complex.ofReal_inv] using inv_mulVec_of_mulVec_eq_smul hΦ hlamC heig
  have hrow_eig : ∀ v : τ_idx, ∑ u : τ_idx, P u k * Φ⁻¹ u v = ((lam_k⁻¹ : ℝ) : ℂ) * P v k := by
    intro v
    have hconj := congrArg star (congrFun hinv_eig v)
    have hconj_real : ∀ r : ℝ, star (r : ℂ) = r := fun r ↦ Complex.conj_ofReal r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, star_sum, star_mul,
      star_star, hconj_real] at hconj
    calc ∑ u : τ_idx, P u k * Φ⁻¹ u v
        = ∑ u : τ_idx, P u k * star (Φ⁻¹ v u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [(hΦinvH.apply u v).symm]
      _ = ((lam_k⁻¹ : ℝ) : ℂ) * P v k := by
            simpa only [mul_comm] using hconj
  have hα : ∀ q : τ_idx × M_idx, (pilotSignalCov ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P
      q q).re = ρ * (K : ℝ) + 1 := by
    intro q; rw [pilotSignalCov_diag_re]; simp [hP q.1]
  have hAp : ∀ q : τ_idx × M_idx,
      pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P q q =
        ((√(2 / π) : ℝ) : ℂ) := by
    intro q
    rw [pilotBussgangGain_apply_same, hα q]
    have hden : 0 < ρ * (K : ℝ) + 1 := by positivity
    rw [Real.sqrt_mul (by positivity), mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hden)]
  have hAp_off : ∀ p q : τ_idx × M_idx, p ≠ q →
      pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P p q = 0 :=
    fun p q hpq ↦ pilotBussgangGain_apply_ne _ _ _ _ hpq
  have hblm : blmmseChannelEstUE ρ (1 : Matrix M_idx M_idx ℂ) P k
      (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp r_p m =
      ((√(2 * ρ / π) / (ρ * (K : ℝ) + 1) : ℝ) : ℂ) *
        ∑ u : τ_idx, ∑ v : τ_idx, P u k * Φ⁻¹ u v * r_p (v, m) := by
    rw [blmmseChannelEstUE_def, Matrix.one_mul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    have hinner : ∀ (u : τ_idx) (q : τ_idx × M_idx),
        (∑ x : τ_idx × M_idx, (kroneckerPilotUE M_idx P k) x m *
            pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P x q) =
          if q.2 = m then ((√(2 / π) : ℝ) : ℂ) * P q.1 k else 0 := by
      intro _ q
      rw [Finset.sum_eq_single q]
      · simp only [kroneckerPilotUE_apply, hAp q]
        split_ifs
        · exact mul_comm _ _
        · ring
      · intro x _ hxq; rw [hAp_off x q hxq, mul_zero]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    have hsum_q : ∀ p : τ_idx × M_idx,
        (∑ q : τ_idx × M_idx, (∑ x : τ_idx × M_idx,
          kroneckerPilotUE M_idx P k x m *
            pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P x q) *
            C_rp⁻¹ q p) =
          ((√(2 / π) : ℝ) : ℂ) * (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
            (if p.2 = m then ∑ u : τ_idx, P u k * Φ⁻¹ u p.1 else 0) := by
      intro p
      have hterm : ∀ q : τ_idx × M_idx,
          (∑ x : τ_idx × M_idx, kroneckerPilotUE M_idx P k x m *
            pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P x q) *
            C_rp⁻¹ q p =
            if q.2 = m ∧ p.2 = m then
              ((√(2 / π) : ℝ) : ℂ) * P q.1 k *
                ((((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * Φ⁻¹ q.1 p.1)
            else 0 := by
        intro q
        rw [hinner q.1 q, hCrp_inv q.1 p.1 q.2 p.2]
        split_ifs with hqm hqp hm2 <;> simp_all [mul_comm, mul_left_comm, mul_assoc]
      simp_rw [hterm, Fintype.sum_prod_type]
      split_ifs with hpm
      · simp only [hpm]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [hnm])
          (fun hm ↦ absurd (Finset.mem_univ m) hm)]
        simp only [and_self, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      · simp [hpm]
    have hsum_q' : ∀ p : τ_idx × M_idx,
        (∑ q : τ_idx × M_idx, (∑ x : τ_idx × M_idx,
          kroneckerPilotUE M_idx P k x m *
            pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P x q) *
            C_rp⁻¹ q p) * r_p p =
          (((√(2 / π) : ℝ) : ℂ) * (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
            (if p.2 = m then ∑ u : τ_idx, P u k * Φ⁻¹ u p.1 else 0)) * r_p p := fun p ↦ by
      rw [hsum_q p]
    simp_rw [hsum_q', Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [hnm])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp only [ite_true]
    have hsq : (√ρ : ℂ) * ((√(2 / π) : ℝ) : ℂ) = ((√(2 * ρ / π) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul hρ]; congr 2; ring
    have hcoeff : (√ρ : ℂ) * (((√(2 / π) : ℝ) : ℂ) * (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹) =
        ((√(2 * ρ / π) / (ρ * (K : ℝ) + 1) : ℝ) : ℂ) := by
      rw [← mul_assoc, hsq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← div_eq_mul_inv]
    have hpull : ∀ i : τ_idx, (((√(2 / π) : ℝ) : ℂ) * (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
        ∑ u : τ_idx, P u k * Φ⁻¹ u i) * r_p (i, m) =
        (((√(2 / π) : ℝ) : ℂ) * (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹) *
          ((∑ u : τ_idx, P u k * Φ⁻¹ u i) * r_p (i, m)) := fun i ↦ mul_assoc _ _ _
    simp_rw [hpull]
    rw [← Finset.mul_sum, ← mul_assoc, hcoeff]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hblm, slsChannelEstUE_def]
  have hsum_eq : ∑ u : τ_idx, ∑ v : τ_idx, P u k * Φ⁻¹ u v * r_p (v, m) =
      ((lam_k⁻¹ : ℝ) : ℂ) * ∑ v : τ_idx, r_p (v, m) * P v k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hrow_eig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum_eq, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, Complex.ofReal_inj, slsScale_def]
  have hden1 : 0 < ρ * (K : ℝ) + 1 := by positivity
  have hpi : 0 < π := Real.pi_pos
  have hsqrt : √(2 * ρ / (π * (ρ * (K : ℝ) + 1) ^ 2 * lam_k ^ 2)) =
      √(2 * ρ / π) / ((ρ * (K : ℝ) + 1) * lam_k) := by
    rw [show 2 * ρ / (π * (ρ * (K : ℝ) + 1) ^ 2 * lam_k ^ 2) =
        (2 * ρ / π) / ((ρ * (K : ℝ) + 1) * lam_k) ^ 2 by rw [div_div]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt, ← div_eq_mul_inv, div_div]

/-- Specialization of `blmmseChannelEstUE_iidRayleigh_eq_sls` to DFT pilots: for every DFT column
$\mathbf{p}_k$, $\mathbf{p}_k^*$ is an eigenvector of the circulant matrix $\boldsymbol{\Phi}$,
so the BLMMSE estimate reduces to `slsChannelEstUE` (with eigenvalue $\lambda_k > 0$). -/
theorem blmmseChannelEstUE_iidRayleigh_eq_sls_dft {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {τ : ℕ} [NeZero τ] {M_idx K_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx]
    (hK : Fintype.card K_idx = K) (mode : K_idx → Fin τ)
    (P : Matrix (Fin τ) K_idx ℂ) (hP : ∀ u j, P u j = dftPilotVec τ (mode j) u)
    (C_rp : Matrix (Fin τ × M_idx) (Fin τ × M_idx) ℂ)
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det)
    (hCrp_inv : ∀ u v m n, C_rp⁻¹ (u, m) (v, n) =
      if m = n then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
        (pilotQuantizedCorrMat ρ K P)⁻¹ u v else 0)
    (k : K_idx) :
    ∃ lam_k : ℝ, 0 < lam_k ∧
      ∀ (r_p : Fin τ × M_idx → ℂ) (m : M_idx),
        blmmseChannelEstUE ρ (1 : Matrix M_idx M_idx ℂ) P k
            (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp r_p m =
          slsChannelEstUE (slsScale ρ K lam_k) P k r_p m := by
  set Φ := pilotQuantizedCorrMat ρ K P
  have hP_norm : ∀ u, ∑ j : K_idx, Complex.normSq (P u j) = (K : ℝ) := by
    intro u; simp [hP, normSq_dftPilotVec, hK]
  have hΦ_pd : Φ.PosDef := posDef_pilotQuantizedCorrMat hρ K P hP_norm hΦ
  have hP_circ : IsCirculant (P * Pᴴ) := isCirculant_mul_conjTranspose_of_dftPilotVec mode P hP
  have hΦ_circ : IsCirculant Φ := isCirculant_pilotQuantizedCorrMat_of_isCirculant ρ K P hP_circ
  let w : Fin τ → ℂ := fun u ↦ star (P u k)
  have hw_eq : w = fun u ↦ star (dftPilotVec τ (mode k) u) := funext fun u ↦ by simp [w, hP]
  have heigC : Φ *ᵥ w =
      ((Matrix.circulantPoly (Φ 0)).eval (star (dftPilotVec τ (mode k) 1))) • w := by
    rw [hw_eq]
    exact mulVec_of_isCirculant_of_add_hom hΦ_circ (star_dftPilotVec_zero (mode k))
      (star_dftPilotVec_add (mode k))
  set μC := (Matrix.circulantPoly (Φ 0)).eval (star (dftPilotVec τ (mode k) 1))
  have hw_ne : w ≠ 0 := by
    intro h0; have h00 := congrFun h0 0; simp [w, hP] at h00
  have hpos_qf : 0 < (star w ⬝ᵥ (Φ *ᵥ w)).re := by
    have h := hΦ_pd.re_dotProduct_pos hw_ne; simpa [Matrix.mulVec] using h
  have hww : star w ⬝ᵥ w = (τ : ℂ) := by
    calc star w ⬝ᵥ w = ∑ _u : Fin τ, (1 : ℂ) := by
          rw [dotProduct]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [Pi.star_apply, w]
          rw [star_star, hP, Complex.star_def, Complex.mul_conj, normSq_dftPilotVec,
            Complex.ofReal_one]
      _ = (τ : ℂ) := by simp
  have hquad_eq : star w ⬝ᵥ (Φ *ᵥ w) = μC * (τ : ℂ) := by
    rw [heigC, dotProduct_smul, smul_eq_mul, hww]
  have him_zero : (star w ⬝ᵥ (Φ *ᵥ w)).im = 0 := by
    have hherm : star (star w ⬝ᵥ (Φ *ᵥ w)) = star w ⬝ᵥ (Φ *ᵥ w) := by
      have hH := hΦ_pd.isHermitian
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star (Φ j i) = Φ i j := hH.apply i j
      simp only [w, Pi.star_apply, star_star, hij]; ring
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hherm)
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (NeZero.pos τ)
  have hμC_im : μC.im = 0 := by
    have h1 := congrArg Complex.im hquad_eq
    rw [him_zero, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hτ_pos.ne'
  have hμC_re_pos : 0 < μC.re := by
    have h1 := congrArg Complex.re hquad_eq
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at h1
    nlinarith
  refine ⟨μC.re, hμC_re_pos, fun r_p m ↦ ?_⟩
  have heigR : Φ *ᵥ w = (μC.re : ℂ) • w := by
    rw [heigC]; congr 1; apply Complex.ext <;> simp [hμC_im]
  exact blmmseChannelEstUE_iidRayleigh_eq_sls hρ K P hP_norm C_rp hΦ hCrp_inv k hμC_re_pos
    heigR r_p m

/-- **Appendix E (Eq. (86)) counterexample**: for general orthogonal pilots with
circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ and constant row power (`circulantGramPilot` from
`PilotCounterexamples`), the BLMMSE channel estimate $\hat{\mathbf{h}}_0$ is NOT in general equal
to $\sqrt{\Psi}\,\mathbf{R}_{\mathrm{p}}\mathbf{p}_0$ for any $\Psi \in \mathbb{R}$. -/
theorem exists_blmmseChannelEstUE_ne_sls :
    let Φ := pilotQuantizedCorrMat 1 2 circulantGramPilot
    let A_p := pilotBussgangGain 1 2 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      circulantGramPilot
    let C_rp := quantizedPilotCovClosedForm 1 2 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      circulantGramPilot
    IsUnit Φ.det ∧
      (∀ Ψ : ℝ, ∃ z_p : Fin 3 × Fin 1 → ℂ,
        blmmseChannelEstUE 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) circulantGramPilot 0 A_p C_rp
            (quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z_p)) 0 ≠
          slsChannelEstUE Ψ circulantGramPilot 0
            (quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z_p)) 0) := by
  intro Φ A_p C_rp
  have hΦ : IsUnit Φ.det :=
    (Matrix.isUnit_iff_isUnit_det Φ).mp posDef_pilotQuantizedCorrMat_circulantGramPilot.isUnit
  refine ⟨hΦ, fun Ψ ↦ ?_⟩
  by_contra h_all; push Not at h_all
  have hinv := inv_quantizedPilotCovClosedForm_iidRayleigh zero_le_one 2 (M_idx := Fin 1)
    rfl circulantGramPilot hΦ
  have hblm : ∀ r_p : Fin 3 × Fin 1 → ℂ,
      blmmseChannelEstUE 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) circulantGramPilot 0 A_p C_rp r_p 0 =
        ((√(2 / π) / 3 : ℝ) : ℂ) *
          ∑ u : Fin 3, ∑ v : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u v * r_p (v, 0) := by
    intro r_p
    rw [blmmseChannelEstUE_def, Matrix.one_mul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    have hα : ∀ q : Fin 3 × Fin 1,
        (pilotSignalCov 1 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
          circulantGramPilot q q).re = 3 := by
      intro q; rw [pilotSignalCov_diag_re]
      have hn := circulantGramPilot_row_normSq q.1
      simpa only [Matrix.one_apply_eq, Complex.one_re, mul_one, one_mul] using
        show 1 * ∑ k : Fin 2, Complex.normSq (circulantGramPilot q.1 k) + 1 = 3 by linarith
    have hAp : ∀ q : Fin 3 × Fin 1, A_p q q = ((√(2 / π) : ℝ) : ℂ) := by
      intro q; dsimp only [A_p]; rw [pilotBussgangGain_apply_same, hα q]
      simp only [Nat.cast_ofNat, one_mul]
      rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.sqrt_div (by positivity),
        show (2 / π * 3) = (2 / π) * 3 by ring, Real.sqrt_mul (by positivity),
        mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr (by positivity)),
        ← Real.sqrt_div (by positivity)]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    have hsum_q : ∀ p : Fin 3 × Fin 1,
        (∑ x : Fin 3 × Fin 1, (∑ y : Fin 3 × Fin 1,
          kroneckerPilotUE (Fin 1) circulantGramPilot 0 y 0 * A_p y x) * C_rp⁻¹ x p) =
          ((√(2 / π) : ℝ) : ℂ) * ((3 : ℂ)⁻¹) *
            ∑ u : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u p.1 := by
      intro p
      have hx : ∀ x : Fin 3 × Fin 1,
          (∑ y : Fin 3 × Fin 1,
            kroneckerPilotUE (Fin 1) circulantGramPilot 0 y 0 * A_p y x) * C_rp⁻¹ x p =
            ((√(2 / π) : ℝ) : ℂ) * circulantGramPilot x.1 0 *
              ((3 : ℂ)⁻¹ * Φ⁻¹ x.1 p.1) := by
        intro x
        rw [Finset.sum_eq_single x]
        · have hx2 : x.2 = 0 := Subsingleton.elim _ _
          have hp2 : p.2 = 0 := Subsingleton.elim _ _
          rw [kroneckerPilotUE_apply, hAp x, hinv.2 x.1 p.1 x.2 p.2]
          simp only [hx2, hp2, ↓reduceIte]
          rw [show (((1 : ℝ) * (2 : ℕ) + 1 : ℝ) : ℂ) = 3 by norm_num]
          dsimp only [Φ]; ring
        · intro y _ hyx; dsimp only [A_p]
          rw [pilotBussgangGain_apply_ne _ _ _ _ hyx, mul_zero]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      simp_rw [hx, Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have hsum_q' : ∀ p : Fin 3 × Fin 1,
        (∑ x : Fin 3 × Fin 1, (∑ y : Fin 3 × Fin 1,
          kroneckerPilotUE (Fin 1) circulantGramPilot 0 y 0 * A_p y x) * C_rp⁻¹ x p) * r_p p =
          (((√(2 / π) : ℝ) : ℂ) * ((3 : ℂ)⁻¹) *
            ∑ u : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u p.1) * r_p p := fun p ↦ by
      rw [hsum_q p]
    simp_rw [hsum_q']
    have hp2 : ∀ p : Fin 3 × Fin 1, p = (p.1, 0) := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hc : (√(1 : ℝ) : ℂ) * (((√(2 / π) : ℝ) : ℂ) * (3 : ℂ)⁻¹) =
        ((√(2 / π) / 3 : ℝ) : ℂ) := by simp [div_eq_mul_inv]
    have hpull : ∀ i : Fin 3,
        (((√(2 / π) : ℝ) : ℂ) * (3 : ℂ)⁻¹ * ∑ u : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u i) *
          r_p (i, 0) =
        (((√(2 / π) : ℝ) : ℂ) * (3 : ℂ)⁻¹) *
          ((∑ u : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u i) * r_p (i, 0)) := fun i ↦ mul_assoc _ _ _
    simp_rw [hpull]
    rw [← Finset.mul_sum, ← mul_assoc, hc, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [Finset.sum_mul]
  let b : ℝ := oneBitScale 1 2
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (oneBitScale_pos zero_le_one 2).ne'
  have hcol_eq : ∀ v : Fin 3,
      ((√(2 / π) / 3 : ℝ) : ℂ) * (∑ u : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u v) =
        (√Ψ : ℂ) * circulantGramPilot v 0 := by
    intro v
    let z₁ : Fin 3 × Fin 1 → ℂ := fun p ↦ if p.1 = v then (1 + Complex.I) else (-1 + Complex.I)
    let z₂ : Fin 3 × Fin 1 → ℂ := fun _ ↦ (-1 + Complex.I)
    have hz1 := h_all z₁; have hz2 := h_all z₂
    rw [hblm] at hz1 hz2; rw [slsChannelEstUE_def] at hz1 hz2
    have hsub := congrArg₂ (· - ·) hz1 hz2
    have hq_diff : ∀ u : Fin 3,
        quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₁) (u, 0) -
          quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₂) (u, 0) =
          if u = v then ((2 * b : ℝ) : ℂ) else 0 := by
      intro u
      simp only [quantizedPilotVec_apply, receivedPilotVec_def, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, zero_add,
        oneBitQuantizeScalar_def]
      split_ifs with huv
      · subst huv
        simp only [z₁, z₂, ite_true, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
          Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.neg_re]
        norm_num [Real.sign_one, Real.sign_neg]; apply Complex.ext <;> simp [b]; ring
      · simp [z₁, z₂, huv]
    have hlhs :
        ((√(2 / π) / 3 : ℝ) : ℂ) *
            ∑ u : Fin 3, ∑ w : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u w *
              quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₁) (w, 0) -
          ((√(2 / π) / 3 : ℝ) : ℂ) *
            ∑ u : Fin 3, ∑ w : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u w *
              quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₂) (w, 0) =
          ((2 * b : ℝ) : ℂ) * (((√(2 / π) / 3 : ℝ) : ℂ) *
            ∑ u : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u v) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have h1 : ∀ u : Fin 3,
          (∑ w : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u w *
              quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₁) (w, 0)) -
            (∑ w : Fin 3, circulantGramPilot u 0 * Φ⁻¹ u w *
              quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₂) (w, 0)) =
            circulantGramPilot u 0 * Φ⁻¹ u v * ((2 * b : ℝ) : ℂ) := fun u ↦ by
        rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub, hq_diff]
        rw [Finset.sum_eq_single v (fun w _ hwv ↦ by simp [hwv])
          (fun hv ↦ absurd (Finset.mem_univ v) hv)]; simp
      simp_rw [h1, ← Finset.sum_mul]; ring
    have hrhs :
        (√Ψ : ℂ) * ∑ u : Fin 3,
            quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₁) (u, 0) *
              circulantGramPilot u 0 -
          (√Ψ : ℂ) * ∑ u : Fin 3,
            quantizedPilotVec 1 2 (receivedPilotVec 1 circulantGramPilot 0 z₂) (u, 0) *
              circulantGramPilot u 0 =
          ((2 * b : ℝ) : ℂ) * ((√Ψ : ℂ) * circulantGramPilot v 0) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul, hq_diff]
      rw [Finset.sum_eq_single v (fun u _ huv ↦ by simp [huv])
        (fun hv ↦ absurd (Finset.mem_univ v) hv)]; simp; ring
    rw [hlhs, hrhs] at hsub; exact mul_left_cancel₀ (by simp [hb_ne]) hsub
  have hbilin : pilotCorrBilin Φ⁻¹ circulantGramPilot 1 0 = 0 := by
    have hΦinvH : Φ⁻¹.IsHermitian := (isHermitian_pilotQuantizedCorrMat 1 2 circulantGramPilot).inv
    have hrow : ∀ v : Fin 3,
        ((√(2 / π) / 3 : ℝ) : ℂ) * ((Φ⁻¹ *ᵥ fun u ↦ star (circulantGramPilot u 0)) v) =
          (√Ψ : ℂ) * star (circulantGramPilot v 0) := by
      intro v
      have h1 := congrArg star (hcol_eq v)
      have hconj_real : ∀ r : ℝ, star (r : ℂ) = r := fun r ↦ Complex.conj_ofReal r
      simp only [star_mul, hconj_real, star_sum] at h1
      have hsum_star : (Φ⁻¹ *ᵥ fun u ↦ star (circulantGramPilot u 0)) v =
          ∑ u : Fin 3, star (circulantGramPilot u 0) * star (Φ⁻¹ u v) := by
        simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [(hΦinvH.apply v u).symm, mul_comm]
      simpa only [hsum_star, mul_comm] using h1
    have hc_ne : ((√(2 / π) / 3 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact div_ne_zero (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne' (by norm_num)
    have heig : Φ⁻¹ *ᵥ (fun u ↦ star (circulantGramPilot u 0)) =
        ((√Ψ : ℂ) / ((√(2 / π) / 3 : ℝ) : ℂ)) • (fun v ↦ star (circulantGramPilot v 0)) := by
      ext v; have hv := hrow v; rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
      exact (eq_div_iff hc_ne).mpr (by rw [mul_comm, hv])
    have horth : (fun u ↦ circulantGramPilot u 1) ⬝ᵥ (fun v ↦ star (circulantGramPilot v 0)) =
        0 := by
      have h01 := congrFun (congrFun circulantGramPilot_conjTranspose_mul 0) 1
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, dotProduct,
        mul_comm] using h01
    exact pilotCorrBilin_eq_zero_of_mulVec_eq_smul Φ⁻¹ circulantGramPilot 1 0 heig horth
  exact pilotCorrBilin_circulantGramPilot_ne_zero hbilin

end SlsChannelEst

/-! ### Appendix E: Expected Soft-Estimated Symbols with SLS (Eq. (93)) -/

section SlsExpectation

/-- Expected value $\mathsf{E}_k^{(\mathrm{MRC, SLS})}(\mathbf{x}, \mathbf{P}) =
\mathbb{E}_{\mathbf{H},\mathbf{z},\mathbf{z}_{\mathrm{p}}}[\hat{x}_k^{(\mathrm{MRC})}]$
under i.i.d. Rayleigh fading and the SLS channel estimator (Eq. (86)). -/
def expectedSoftSymbolMRCSls (ρ : ℝ) (K : ℕ) (M_idx : Type*) {K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) (k : K_idx) : ℂ :=
  ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
    softEstimatedUE
      (mrcReceiver (slsChannelEstMat (fun _ ↦ Ψ) P
        (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
      (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k
    ∂channelNoiseLaw (τ_idx := τ_idx) (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ))

theorem expectedSoftSymbolMRCSls_def (ρ : ℝ) (K : ℕ) (M_idx : Type*) {K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) (k : K_idx) :
    expectedSoftSymbolMRCSls ρ K M_idx Ψ P x k =
      ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        softEstimatedUE
          (mrcReceiver (slsChannelEstMat (fun _ ↦ Ψ) P
            (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
          (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k
        ∂channelNoiseLaw (τ_idx := τ_idx) (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) := (rfl)

/-- **Appendix E, Eq. (93)**: closed-form expectation of the SLS-MRC soft-estimated
symbol under i.i.d. Rayleigh fading and unit-modulus pilots $|P_{u,k}|^2 = 1$. -/
theorem expectedSoftSymbolMRCSls_eq_formula {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (M_idx : Type*) {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (hK : Fintype.card K_idx = K) (Ψ : ℝ)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u k, Complex.normSq (P u k) = 1)
    (x : K_idx → ℂ) (k : K_idx) :
    expectedSoftSymbolMRCSls ρ K M_idx Ψ P x k =
      (Fintype.card M_idx : ℂ) * ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * (√Ψ : ℂ) *
        ∑ u : τ_idx, star (P u k) *
          ⟨omegaArcsin (ρ * (∑ k' : K_idx, (P u k' * x k').re) /
              √((ρ * (K : ℝ) + 1) * (ρ * (∑ k' : K_idx, Complex.normSq (x k')) + 1))),
            omegaArcsin (ρ * (∑ k' : K_idx, (P u k' * x k').im) /
              √((ρ * (K : ℝ) + 1) * (ρ * (∑ k' : K_idx, Complex.normSq (x k')) + 1)))⟩ := by
  let C_h : K_idx → Matrix M_idx M_idx ℂ := fun _ ↦ 1
  have hC : ∀ j, (C_h j).PosSemidef := fun _ ↦ Matrix.PosDef.one.posSemidef
  have hexpand : ∀ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
      softEstimatedUE
          (mrcReceiver (slsChannelEstMat (fun _ ↦ Ψ) P
            (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
          (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k =
        ∑ m : M_idx, ∑ u : τ_idx, ((√Ψ : ℂ) * star (P u k)) *
          (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
            star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) (u, m))) := by
    intro ω; rw [softEstimatedUE_mrcReceiver, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.star_apply, slsChannelEstMat_apply, slsChannelEstUE_def, star_mul, star_sum,
      Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [expectedSoftSymbolMRCSls_def]; simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ]
  · have hsum_m : ∀ m : M_idx,
        ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
            ∑ u : τ_idx, ((√Ψ : ℂ) * star (P u k)) *
              (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
                star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) (u, m)))
            ∂channelNoiseLaw C_h =
          ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * (√Ψ : ℂ) * ∑ u : τ_idx, star (P u k) *
            ⟨omegaArcsin (ρ * (∑ k' : K_idx, (P u k' * x k').re) /
                √((ρ * (K : ℝ) + 1) * (ρ * (∑ k' : K_idx, Complex.normSq (x k')) + 1))),
              omegaArcsin (ρ * (∑ k' : K_idx, (P u k' * x k').im) /
                √((ρ * (K : ℝ) + 1) * (ρ * (∑ k' : K_idx, Complex.normSq (x k')) + 1)))⟩ := by
      intro m; rw [integral_finsetSum Finset.univ]
      · simp_rw [integral_const_mul]
        have hcross : ∀ u : τ_idx,
            ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
                quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
                  star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) (u, m))
                ∂channelNoiseLaw C_h =
              ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
                ⟨omegaArcsin (ρ * (∑ k' : K_idx, (P u k' * x k').re) /
                    √((ρ * (K : ℝ) + 1) * (ρ * (∑ k' : K_idx, Complex.normSq (x k')) + 1))),
                  omegaArcsin (ρ * (∑ k' : K_idx, (P u k' * x k').im) /
                    √((ρ * (K : ℝ) + 1) *
                      (ρ * (∑ k' : K_idx, Complex.normSq (x k')) + 1)))⟩ := by
          intro u
          rw [integral_quantizedDataVec_mul_star_quantizedPilotVec_eq_closedForm hρ K hC hP x m
            (u, m), quantizedCrossCovClosedForm_apply]
          congr 1
          have heta : etaParam ρ C_h P x m m u =
              ((ρ / √((ρ * (K : ℝ) + 1) *
                  (ρ * (∑ k' : K_idx, Complex.normSq (x k')) + 1)) : ℝ) : ℂ) *
                ∑ k' : K_idx, P u k' * x k' := by
            simp only [etaParam_def, alphaParam_def, betaParam_def, C_h, Matrix.one_apply_eq,
              Complex.one_re, Finset.sum_const, Finset.card_univ, hK, nsmul_eq_mul, mul_one,
              one_mul]
            congr 1; refine Finset.sum_congr rfl fun k' _ ↦ mul_comm _ _
          apply Complex.ext <;> simp only [heta, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
            Complex.re_sum, Complex.im_sum] <;> congr 1 <;> ring
        simp_rw [hcross]; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      · intro u _
        exact (integrable_quantizedDataVec_mul_star_quantizedPilotVec ρ K C_h P x m
          (u, m)).const_mul _
    rw [Finset.sum_congr rfl fun m _ ↦ hsum_m m, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  · intro m _; refine integrable_finsetSum _ fun u _ ↦ ?_
    exact (integrable_quantizedDataVec_mul_star_quantizedPilotVec ρ K C_h P x m (u, m)).const_mul _

end SlsExpectation

/-! ### Appendix E-A: Univariate and Multivariate CLT for SLS MRC Soft Symbols -/

section SlsClt

/-- Single-antenna channel, pilot AWGN, and data AWGN law
$\mathcal{CN}(\mathbf{0}_K,\mathbf{I}_K) \otimes
\mathcal{CN}(\mathbf{0}_\tau,\mathbf{I}_\tau) \otimes \mathcal{CN}(0,1)$. -/
def antChannelDataNoiseLaw (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq τ_idx] : Measure ((K_idx → ℂ) × (τ_idx → ℂ) × ℂ) :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : K_idx → ℂ) 1).prod
    ((TauCeti.Probability.properComplexGaussianMeasure (0 : τ_idx → ℂ) 1).prod
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
        (fun f ↦ f ())))

theorem antChannelDataNoiseLaw_def (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq τ_idx] :
    antChannelDataNoiseLaw K_idx τ_idx =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : K_idx → ℂ) 1).prod
        ((TauCeti.Probability.properComplexGaussianMeasure (0 : τ_idx → ℂ) 1).prod
          ((TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
            (fun f ↦ f ()))) := (rfl)

instance isProbabilityMeasure_antChannelDataNoiseLaw {K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq τ_idx] :
    IsProbabilityMeasure (antChannelDataNoiseLaw K_idx τ_idx) := by
  rw [antChannelDataNoiseLaw_def]
  have : IsProbabilityMeasure
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
        (fun f : Unit → ℂ ↦ f ())) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ()).aemeasurable).2 inferInstance
  infer_instance

/-- Infinite antenna product law `Measure.infinitePi` over `antChannelDataNoiseLaw` across
antenna indices $m \in \mathbb{N}$. -/
def iidRayleighDataAntennaProductLaw (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq τ_idx] :
    Measure (ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) :=
  Measure.infinitePi (fun _ : ℕ ↦ antChannelDataNoiseLaw K_idx τ_idx)

theorem iidRayleighDataAntennaProductLaw_def (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq τ_idx] :
    iidRayleighDataAntennaProductLaw K_idx τ_idx =
      Measure.infinitePi (fun _ : ℕ ↦ antChannelDataNoiseLaw K_idx τ_idx) := (rfl)

instance isProbabilityMeasure_iidRayleighDataAntennaProductLaw {K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq τ_idx] :
    IsProbabilityMeasure (iidRayleighDataAntennaProductLaw K_idx τ_idx) := by
  rw [iidRayleighDataAntennaProductLaw_def]
  infer_instance

section SlsAntDefs

variable {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype τ_idx]

/-- Single-antenna unquantized received data symbol $y_m = \sqrt{\rho}\sum_k h_{k,m} x_k + z_m$. -/
def antReceivedData (ρ : ℝ) (x : K_idx → ℂ) (hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) : ℂ :=
  (√ρ : ℂ) * (∑ k : K_idx, hzm.1 k * x k) + hzm.2.2

omit [Fintype τ_idx] in
theorem antReceivedData_def (ρ : ℝ) (x : K_idx → ℂ)
    (hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) :
    antReceivedData ρ x hzm = (√ρ : ℂ) * (∑ k : K_idx, hzm.1 k * x k) + hzm.2.2 := (rfl)

/-- Single-antenna quantized received data symbol $r_m = Q(y_m)$. -/
def antQuantizedData (ρ : ℝ) (K : ℕ) (x : K_idx → ℂ)
    (hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) : ℂ :=
  oneBitQuantizeScalar ρ K (antReceivedData ρ x hzm)

omit [Fintype τ_idx] in
theorem antQuantizedData_def (ρ : ℝ) (K : ℕ) (x : K_idx → ℂ)
    (hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) :
    antQuantizedData ρ K x hzm = oneBitQuantizeScalar ρ K (antReceivedData ρ x hzm) := (rfl)

/-- Single-antenna SLS soft-estimated term
$\sqrt{\Psi}\,\big(\sum_{u=1}^\tau P_{u,k} [\mathbf{R}_{\mathrm{p}}]_{m,u}\big)^* r_m$
contributing to $\hat{x}_k^{(\mathrm{MRC})}$ at antenna $m$. -/
def slsSoftSymbolAnt (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ)
    (k : K_idx) (hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) : ℂ :=
  star ((√Ψ : ℂ) * ∑ u : τ_idx, antQuantizedPilotVec ρ K P (hzm.1, hzm.2.1) u * P u k) *
    antQuantizedData ρ K x hzm

theorem slsSoftSymbolAnt_def (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ)
    (k : K_idx) (hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) :
    slsSoftSymbolAnt ρ K Ψ P x k hzm =
      star ((√Ψ : ℂ) * ∑ u : τ_idx, antQuantizedPilotVec ρ K P (hzm.1, hzm.2.1) u * P u k) *
        antQuantizedData ρ K x hzm := (rfl)

/-- Finite-$M$ SLS soft-estimated symbol $\hat{x}_{k,M}^{(\mathrm{MRC})} =
\sum_{m=0}^{M-1} \text{slsSoftSymbolAnt}_m$ on the infinite antenna product space
(Appendix E-A, Eq. (88)). -/
def slsSoftSymbolMRCSeq (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ)
    (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) (k : K_idx) : ℂ :=
  ∑ m ∈ Finset.range M, slsSoftSymbolAnt ρ K Ψ P x k (ω m)

theorem slsSoftSymbolMRCSeq_def (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) (k : K_idx) :
    slsSoftSymbolMRCSeq ρ K Ψ P x M ω k =
      ∑ m ∈ Finset.range M, slsSoftSymbolAnt ρ K Ψ P x k (ω m) := (rfl)

/-- **Appendix E-A, Eq. (89)**: centered-plus-mean decomposition
$\hat{x}_{\mathrm{R},k} = \sum_{m=1}^M w_m + \sum_{m=1}^M \bar{w}_m$. -/
theorem slsSoftSymbolMRC_re_eq_sum_centered (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) (k : K_idx)
    (w_bar : ℝ) :
    (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re =
      (∑ m ∈ Finset.range M, ((slsSoftSymbolAnt ρ K Ψ P x k (ω m)).re - w_bar)) +
        (M : ℝ) * w_bar := by
  simp only [slsSoftSymbolMRCSeq_def, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- **Appendix E-A, Eq. (92)**: real linear combinations of
$\hat{x}_{\mathrm{R},k}$ and $\hat{x}_{\mathrm{R},k'}$ preserve the exact SLS bilinear structure
with combined pilot column $\bar{\theta}_1 \mathbf{p}_k + \bar{\theta}_2 \mathbf{p}_{k'}$. -/
theorem slsSoftSymbolMRC_re_linearComb (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ)
    (θ₁ θ₂ : ℝ) (k k' : K_idx) :
    θ₁ * (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re +
        θ₂ * (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k').re =
      ∑ m ∈ Finset.range M,
        (star ((√Ψ : ℂ) * ∑ u : τ_idx, antQuantizedPilotVec ρ K P ((ω m).1, (ω m).2.1) u *
            ((θ₁ : ℂ) * P u k + (θ₂ : ℂ) * P u k')) *
          antQuantizedData ρ K x (ω m)).re := by
  simp only [slsSoftSymbolMRCSeq_def, slsSoftSymbolAnt_def, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.add_re]
  congr 1
  simp only [Complex.star_def, map_mul, map_add, map_sum, Complex.conj_ofReal, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ by ring

omit [Fintype τ_idx] in
private lemma measurable_antQuantizedData' (ρ : ℝ) (K : ℕ) (x : K_idx → ℂ) :
    Measurable (antQuantizedData (τ_idx := τ_idx) ρ K x) := by
  refine (measurable_oneBitQuantizeScalar ρ K).comp ?_
  unfold antReceivedData
  exact (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp measurable_fst).mul measurable_const)).add
    (measurable_snd.comp measurable_snd)

omit [Fintype τ_idx] in
private lemma measurable_antQuantizedPilotVec' (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (u : τ_idx) :
    Measurable fun hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ ↦
      antQuantizedPilotVec ρ K P (hzm.1, hzm.2.1) u := by
  rw [show (fun hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ ↦
      antQuantizedPilotVec ρ K P (hzm.1, hzm.2.1) u) =
      (fun hzm ↦ oneBitQuantizeScalar ρ K (antReceivedPilotVec ρ P (hzm.1, hzm.2.1) u)) by
    ext hzm; simp]
  refine (measurable_oneBitQuantizeScalar ρ K).comp ?_
  simp only [antReceivedPilotVec_def]
  exact (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).comp measurable_fst))).add
    ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd))

private lemma measurable_slsSoftSymbolAnt (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (k : K_idx) :
    Measurable (slsSoftSymbolAnt ρ K Ψ P x k) := by
  unfold slsSoftSymbolAnt
  refine (continuous_star.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun u _ ↦
    (measurable_antQuantizedPilotVec' ρ K P u).mul_const (P u k)))).mul
    (measurable_antQuantizedData' ρ K x)

private lemma bound_slsSoftSymbolAnt (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (k : K_idx) :
    ∃ C : ℝ, ∀ hzm : (K_idx → ℂ) × (τ_idx → ℂ) × ℂ,
      ‖slsSoftSymbolAnt ρ K Ψ P x k hzm‖ ≤ C := by
  let B := 2 * oneBitScale ρ K
  have hB : 0 ≤ B := mul_nonneg zero_le_two (oneBitScale_nonneg ρ K)
  refine ⟨|√Ψ| * (∑ u : τ_idx, B * ‖P u k‖) * B, fun hzm ↦ ?_⟩
  rw [slsSoftSymbolAnt_def, norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul ?_ (by
    unfold antQuantizedData
    exact norm_oneBitQuantizeScalar_le ρ K _) (norm_nonneg _) (by positivity)
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_))
    (abs_nonneg _)
  rw [norm_mul, antQuantizedPilotVec_apply]
  exact mul_le_mul_of_nonneg_right (norm_oneBitQuantizeScalar_le ρ K _) (norm_nonneg _)

end SlsAntDefs

/-! #### General Bounded i.i.d. Infinite-Product CLT & Cramér–Wold Helpers -/

section CltHelpers

private lemma tendstoInDistribution_inv_sqrt_sum_centered_of_bounded
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    {f : Ω₀ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bound : ∀ x, |f x| ≤ C) :
    let μ₀ : ℝ := ∫ x, f x ∂ν
    let σ_sq : ℝ := ∫ x, (f x - μ₀) ^ 2 ∂ν
    TendstoInDistribution
      (fun (M : ℕ) (ω : ℕ → Ω₀) ↦
        (M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range M, (f (ω m) - μ₀))
      atTop
      (fun z : ℝ ↦ z)
      (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν))
      (gaussianReal 0 σ_sq.toNNReal) := by
  intro μ₀ σ_sq
  set P : Measure (ℕ → Ω₀) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hσ_nonneg : 0 ≤ σ_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all _ hf_bound)
  have hf_lp : MemLp (fun x ↦ f x - μ₀) 2 ν :=
    MemLp.of_bound (hf_meas.sub measurable_const).aestronglyMeasurable (C + |μ₀|)
      (ae_of_all _ fun x ↦ by
        have h1 := abs_sub (f x) μ₀; have h2 := hf_bound x; rw [Real.norm_eq_abs]; linarith)
  by_cases hσ_zero : σ_sq = 0
  · have h_ae_zero : ∀ᵐ x ∂ν, f x - μ₀ = 0 := by
      have hsq_int : Integrable (fun x ↦ (f x - μ₀) ^ 2) ν :=
        (hf_lp.integrable_mul hf_lp).congr (ae_of_all _ fun x ↦ by simp [sq])
      have h_ae : ∀ᵐ x ∂ν, (f x - μ₀) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hσ_zero
      filter_upwards [h_ae] with x hx; exact sq_eq_zero_iff.mp hx
    have hω_ae : ∀ M : ℕ, ∀ᵐ ω ∂P,
        (M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range M, (f (ω m) - μ₀) = 0 := by
      intro M
      have hm_ae : ∀ m ∈ Finset.range M, ∀ᵐ ω ∂P, f (ω m) - μ₀ = 0 := fun m _ ↦
        ae_of_ae_map (measurable_pi_apply m).aemeasurable
          (by rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) m]; exact h_ae_zero)
      rw [← eventually_all_finset] at hm_ae
      filter_upwards [hm_ae] with ω hω; simp [Finset.sum_eq_zero hω]
    have hY_meas : ∀ M : ℕ, Measurable (fun ω : ℕ → Ω₀ ↦
        (M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range M, (f (ω m) - μ₀)) := fun M ↦
      measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
        (hf_meas.comp (measurable_pi_apply m)).sub measurable_const)
    have hmap_dirac : ∀ M : ℕ,
        P.map (fun ω ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range M, (f (ω m) - μ₀)) =
          Measure.dirac 0 := fun M ↦ by
      rw [Measure.map_congr (hω_ae M), Measure.map_const, measure_univ, one_smul]
    have hgauss_dirac : gaussianReal 0 σ_sq.toNNReal = Measure.dirac 0 := by
      rw [Real.toNNReal_of_nonpos hσ_zero.le, gaussianReal_zero_var]
    exact tendstoInDistribution_of_identDistrib (0 : ℕ)
      (fun M ↦ ⟨(hY_meas 0).aemeasurable, (hY_meas M).aemeasurable,
        (hmap_dirac 0).trans (hmap_dirac M).symm⟩)
      ⟨(hY_meas 0).aemeasurable, measurable_id.aemeasurable, by
        rw [hmap_dirac 0, show (fun z : ℝ ↦ z) = id from rfl, Measure.map_id, hgauss_dirac]⟩
  · have hσ_pos : 0 < σ_sq := lt_of_le_of_ne hσ_nonneg (Ne.symm hσ_zero)
    let g₀ : Ω₀ → ℝ := fun x ↦ (f x - μ₀) / √σ_sq
    have hg₀_meas : Measurable g₀ := (hf_meas.sub measurable_const).div_const _
    let X : ℕ → (ℕ → Ω₀) → ℝ := fun m ω ↦ g₀ (ω m)
    have hX_meas : ∀ m, Measurable (X m) := fun m ↦ hg₀_meas.comp (measurable_pi_apply m)
    have hX0_int : Integrable (X 0) P := by
      refine (integrable_map_measure hg₀_meas.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mp ?_
      rw [Measure.infinitePi_map_eval]; exact (hf_int.sub (integrable_const _)).div_const _
    have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
      calc ∫ ω, X 0 ω ∂P
          = ∫ x, g₀ x ∂(P.map (fun ω ↦ ω 0)) :=
            (integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
              hg₀_meas.aestronglyMeasurable).symm
        _ = ∫ x, g₀ x ∂ν := by dsimp only [P]; rw [Measure.infinitePi_map_eval]
        _ = 0 := by
            simp only [g₀, μ₀, integral_div, integral_sub hf_int (integrable_const _),
              integral_const, probReal_univ, one_smul, sub_self, zero_div]
    have hX0_sq : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
      let g₂ : Ω₀ → ℝ := fun x ↦ g₀ x ^ 2
      have hg₂_meas : Measurable g₂ := hg₀_meas.pow_const 2
      calc ∫ ω, X 0 ω ^ 2 ∂P
          = ∫ x, g₂ x ∂(P.map (fun ω ↦ ω 0)) :=
            (integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
              hg₂_meas.aestronglyMeasurable).symm
        _ = ∫ x, g₂ x ∂ν := by dsimp only [P]; rw [Measure.infinitePi_map_eval]
        _ = 1 := by
            simp only [g₂, g₀, div_pow, Real.sq_sqrt hσ_pos.le, integral_div]
            exact div_self hσ_pos.ne'
    have hindep : iIndepFun X P :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν)
        (X := fun _ x ↦ (f x - μ₀) / √σ_sq)
        (fun _ ↦ (hf_meas.sub measurable_const).div_const _)
    have hident : ∀ m, IdentDistrib (X m) (X 0) P P := fun m ↦
      IdentDistrib.comp
        ⟨(measurable_pi_apply m).aemeasurable, (measurable_pi_apply 0).aemeasurable,
          (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) m).trans
            (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0).symm⟩
        ((hf_meas.sub measurable_const).div_const _)
    let c : ℕ → ℕ → ℝ := fun M _ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) * √σ_sq
    have hc_sq : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, c M m ^ 2) atTop
        (𝓝 (σ_sq.toNNReal : ℝ)) := by
      rw [Real.coe_toNNReal σ_sq hσ_nonneg]
      have hev : ∀ᶠ M in atTop, ∑ m ∈ Finset.range M, c M m ^ 2 = σ_sq := by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        simp only [c, mul_pow, Real.sq_sqrt hσ_pos.le, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        rw [← Real.rpow_natCast ((M : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hM_pos.le]
        norm_num; rw [Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ m < M, |c M m| ≤ ε := by
      intro ε hε
      have ht : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) * √σ_sq) atTop (𝓝 0) := by
        have h0 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
        simpa using h0.mul tendsto_const_nhds
      filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hε)] with M hM m _
      have hM_nonneg : 0 ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) * √σ_sq := by positivity
      simpa [Real.dist_eq, c, abs_of_nonneg hM_nonneg] using hM.le
    have hclt := ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib
      (P₀ := P) (P' := gaussianReal 0 σ_sq.toNNReal) (k := id)
      hX0_mean hX0_sq hindep hident hc_sq hc_max
      ⟨aemeasurable_id, Measure.map_id⟩
    refine hclt.congr (fun M ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    dsimp only
    simp only [id_eq, c, X, g₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hσ_pos).ne']

private lemma hasLaw_linearSum_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ι → ℝ) :
    HasLaw (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, c i * z i)
      (gaussianReal 0 ⟨c ⬝ᵥ (S *ᵥ c), hS.dotProduct_mulVec_nonneg c⟩)
      (multivariateGaussian 0 S) := by
  have hmeas_sum : Measurable (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, c i * z i) :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (EuclideanSpace.proj i).continuous.measurable
  refine ⟨hmeas_sum.aemeasurable, ?_⟩
  let L : Matrix Unit ι ℝ := Matrix.of fun _ i ↦ c i
  have hL : ∀ z : EuclideanSpace ℝ ι, L.toEuclideanLin z () = ∑ i : ι, c i * z i := fun z ↦ by
    simp [Matrix.mulVec, dotProduct, L]
  have hmapL : (multivariateGaussian 0 S).map (fun z ↦ L.toEuclideanLin z) =
      multivariateGaussian 0 (L * S * Lᵀ) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      hS L (0 : EuclideanSpace ℝ Unit)
  have hquad : (L * S * Lᵀ) () () = c ⬝ᵥ (S *ᵥ c) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply, dotProduct,
      Matrix.mulVec]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  let σ := √(c ⬝ᵥ (S *ᵥ c))
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ σ
  have hD : D * (1 : Matrix Unit Unit ℝ) * Dᵀ = L * S * Lᵀ := by
    ext a b; rcases a with ⟨⟩; rcases b with ⟨⟩
    simp only [D, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
      Matrix.transpose_apply, hquad]
    exact Real.mul_self_sqrt (hS.dotProduct_mulVec_nonneg c)
  have hmapD : (multivariateGaussian (0 : EuclideanSpace ℝ Unit) 1).map
      (fun y ↦ D.toEuclideanLin y) = multivariateGaussian 0 (L * S * Lᵀ) := by
    rw [← hD]
    simpa using TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ Unit)
      Matrix.PosDef.one.posSemidef D (0 : EuclideanSpace ℝ Unit)
  have heval_meas : Measurable (fun w : EuclideanSpace ℝ Unit ↦ w ()) :=
    (EuclideanSpace.proj ()).continuous.measurable
  have hL_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z) :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hD_meas : Measurable (fun y : EuclideanSpace ℝ Unit ↦ D.toEuclideanLin y) :=
    D.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hsum_fn : (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, c i * z i) =
      (fun z ↦ (L.toEuclideanLin z) ()) := funext fun z ↦ (hL z).symm
  calc (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, c i * z i)
      = (multivariateGaussian 0 S).map (fun z ↦ (L.toEuclideanLin z) ()) := by rw [hsum_fn]
    _ = ((multivariateGaussian 0 S).map (fun z ↦ L.toEuclideanLin z)).map (fun w ↦ w ()) := by
          rw [Measure.map_map heval_meas hL_meas]; rfl
    _ = ((multivariateGaussian (0 : EuclideanSpace ℝ Unit) 1).map
          (fun y ↦ D.toEuclideanLin y)).map (fun w ↦ w ()) := by rw [hmapL, ← hmapD]
    _ = (multivariateGaussian (0 : EuclideanSpace ℝ Unit) 1).map (fun y ↦ σ * y ()) := by
          rw [Measure.map_map heval_meas hD_meas]; congr 1; ext y
          simp [Matrix.mulVec, dotProduct, D]
    _ = (Measure.pi fun _ : Unit ↦ gaussianReal 0 1).map (fun f ↦ σ * f ()) := by
          rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
            Measure.map_map (by fun_prop) (by fun_prop)]
          simp only [PiLp.zero_apply]; rfl
    _ = ((Measure.pi fun _ : Unit ↦ gaussianReal 0 1).map (fun f : Unit → ℝ ↦ f ())).map
          (σ * ·) := by
          rw [Measure.map_map (measurable_const_mul σ) (measurable_pi_apply ())]; rfl
    _ = (gaussianReal 0 1).map (σ * ·) := by
          rw [(MeasureTheory.measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()).map_eq]
    _ = gaussianReal 0 ⟨c ⬝ᵥ (S *ᵥ c), hS.dotProduct_mulVec_nonneg c⟩ :=
          TauCeti.Probability.gaussianReal_zero_one_map_const_mul σ
            (Real.sq_sqrt (hS.dotProduct_mulVec_nonneg c))

private lemma posSemidef_covMatrix_of_memLp {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Finite ι]
    (ν : Measure Ω₀) (g : ι → Ω₀ → ℝ) (μ_g : ι → ℝ)
    (hg_lp : ∀ i, MemLp (fun x ↦ g i x - μ_g i) 2 ν) :
    (Matrix.of fun i₁ i₂ ↦ ∫ x, (g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂) ∂ν).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    congr 1; ext x; exact mul_comm _ _
  · intro c
    have hsq : 0 ≤ ∫ x, (∑ i : ι, c i * (g i x - μ_g i)) ^ 2 ∂ν :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ x, (∑ i : ι, c i * (g i x - μ_g i)) ^ 2 =
        ∑ i₁ : ι, ∑ i₂ : ι, c i₁ * c i₂ * ((g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂)) := by
      intro x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
    have hint1 : ∀ i₁ : ι, Integrable (fun x ↦ ∑ i₂ : ι,
        c i₁ * c i₂ * ((g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂))) ν := fun i₁ ↦
      integrable_finsetSum _ fun i₂ _ ↦ ((hg_lp i₁).integrable_mul (hg_lp i₂)).const_mul _
    have heq : ∫ x, (∑ i : ι, c i * (g i x - μ_g i)) ^ 2 ∂ν =
        c ⬝ᵥ ((Matrix.of fun i₁ i₂ ↦ ∫ x, (g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂) ∂ν) *ᵥ c) := by
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ (fun i₁ _ ↦ hint1 i₁)]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun i₂ x ↦
          c i₁ * c i₂ * ((g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂))), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [integral_const_mul]; ring
      · intro i₂ _; exact ((hg_lp i₁).integrable_mul (hg_lp i₂)).const_mul _
    simpa only [star_trivial] using heq ▸ hsq

private lemma tendstoInDistribution_bounded_vec {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] [Fintype ι] [DecidableEq ι]
    (g : ι → Ω₀ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bound : ∀ i, ∃ C : ℝ, ∀ x, |g i x| ≤ C) :
    let μ_g : ι → ℝ := fun i ↦ ∫ x, g i x ∂ν
    let Sigma_g : Matrix ι ι ℝ := Matrix.of fun i₁ i₂ ↦
      ∫ x, (g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂) ∂ν
    TendstoInDistribution
      (fun (M : ℕ) (ω : ℕ → Ω₀) ↦
        WithLp.toLp 2 (fun i : ι ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ m ∈ Finset.range M, (g i (ω m) - μ_g i)))
      atTop
      (fun z : EuclideanSpace ℝ ι ↦ z)
      (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν))
      (multivariateGaussian 0 Sigma_g) := by
  intro μ_g Sigma_g
  choose C_g hC_g using hg_bound
  have hg_int : ∀ i, Integrable (g i) ν := fun i ↦
    Integrable.of_bound (hg_meas i).aestronglyMeasurable (C_g i) (ae_of_all _ (hC_g i))
  have hg_lp : ∀ i, MemLp (fun x ↦ g i x - μ_g i) 2 ν := fun i ↦
    MemLp.of_bound ((hg_meas i).sub measurable_const).aestronglyMeasurable (C_g i + |μ_g i|)
      (ae_of_all _ fun x ↦ by
        have h1 := abs_sub (g i x) (μ_g i)
        have h2 := hC_g i x
        rw [Real.norm_eq_abs]; linarith)
  have hSigma_psd : Sigma_g.PosSemidef := posSemidef_covMatrix_of_memLp ν g μ_g hg_lp
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let X_fin : ℕ → (ℕ → Ω₀) → Fin n → ℝ := fun M ω j ↦
    (M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range M, (g (e.symm j) (ω m) - μ_g (e.symm j))
  let Z_fin : EuclideanSpace ℝ ι → Fin n → ℝ := fun z j ↦ z (e.symm j)
  have hX_meas : ∀ M, AEMeasurable (X_fin M) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    intro M
    refine (measurable_pi_iff.mpr fun j ↦ measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
      ((hg_meas (e.symm j)).comp (measurable_pi_apply m)).sub measurable_const)).aemeasurable
  have hZ_meas : AEMeasurable Z_fin (multivariateGaussian 0 Sigma_g) :=
    (measurable_pi_iff.mpr fun j ↦
      (EuclideanSpace.proj (e.symm j)).continuous.measurable).aemeasurable
  have hcw : TendstoInDistribution X_fin atTop Z_fin
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ ν) (multivariateGaussian 0 Sigma_g) := by
    rw [ProbabilityTheory.tendstoInDistribution_pi_iff_forall_linear_sum hX_meas hZ_meas]
    intro c
    let cι : ι → ℝ := fun i ↦ c (e i)
    let fc : Ω₀ → ℝ := fun x ↦ ∑ i : ι, cι i * g i x
    have hfc_meas : Measurable fc :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hg_meas i)
    have hfc_bound : ∀ x, |fc x| ≤ ∑ i : ι, |cι i| * C_g i := fun x ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC_g i x) (abs_nonneg _))
    have hfc_mean : ∫ x, fc x ∂ν = ∑ i : ι, cι i * μ_g i := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ (hg_int i).const_mul _)]
      refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    have hfc_var : ∫ x, (fc x - ∫ y, fc y ∂ν) ^ 2 ∂ν = cι ⬝ᵥ (Sigma_g *ᵥ cι) := by
      rw [hfc_mean]
      have hdiff : ∀ x, fc x - ∑ i : ι, cι i * μ_g i = ∑ i : ι, cι i * (g i x - μ_g i) := by
        intro x; simp [fc, mul_sub, Finset.sum_sub_distrib]
      simp_rw [hdiff]
      have hexp : ∀ x, (∑ i : ι, cι i * (g i x - μ_g i)) ^ 2 =
          ∑ i₁ : ι, ∑ i₂ : ι, cι i₁ * cι i₂ * ((g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂)) := by
        intro x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
      have hint_fc : ∀ i₁ : ι, Integrable (fun x ↦ ∑ i₂ : ι,
          cι i₁ * cι i₂ * ((g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂))) ν := fun i₁ ↦
        integrable_finsetSum _ fun i₂ _ ↦ ((hg_lp i₁).integrable_mul (hg_lp i₂)).const_mul _
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ (fun i₁ _ ↦ hint_fc i₁)]
      simp only [dotProduct, Matrix.mulVec, Sigma_g, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun i₂ x ↦
          cι i₁ * cι i₂ * ((g i₁ x - μ_g i₁) * (g i₂ x - μ_g i₂))), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [integral_const_mul]; ring
      · intro i₂ _; exact ((hg_lp i₁).integrable_mul (hg_lp i₂)).const_mul _
    have h1d := tendstoInDistribution_inv_sqrt_sum_centered_of_bounded ν hfc_meas hfc_bound
    have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι ↦ ∑ j : Fin n, c j * Z_fin z j)
        (gaussianReal 0 (∫ x, (fc x - ∫ y, fc y ∂ν) ^ 2 ∂ν).toNNReal)
        (multivariateGaussian 0 Sigma_g) := by
      have hsum_eq : (fun z : EuclideanSpace ℝ ι ↦ ∑ j : Fin n, c j * Z_fin z j) =
          (fun z ↦ ∑ i : ι, cι i * z i) := by
        ext z
        simpa only [Z_fin, cι, Equiv.apply_symm_apply] using
          (Equiv.sum_comp e.symm (fun i ↦ c (e i) * z i))
      rw [hsum_eq]
      have hgauss_eq :
          gaussianReal 0 ⟨cι ⬝ᵥ (Sigma_g *ᵥ cι), hSigma_psd.dotProduct_mulVec_nonneg cι⟩ =
            gaussianReal 0 (∫ x, (fc x - ∫ y, fc y ∂ν) ^ 2 ∂ν).toNNReal := by
        congr 1; apply NNReal.coe_injective
        change cι ⬝ᵥ (Sigma_g *ᵥ cι) = ((∫ x, (fc x - ∫ y, fc y ∂ν) ^ 2 ∂ν).toNNReal : ℝ)
        rw [Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _), hfc_var]
      exact hgauss_eq ▸ hasLaw_linearSum_multivariateGaussian hSigma_psd cι
    have hclt_c' : TendstoInDistribution
        (fun (M : ℕ) ω ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ m ∈ Finset.range M, (fc (ω m) - ∫ y, fc y ∂ν))
        atTop (fun z ↦ ∑ j : Fin n, c j * Z_fin z j)
        (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ ν) (multivariateGaussian 0 Sigma_g) := by
      refine ⟨fun M ↦ ?_, hlaw.aemeasurable, ?_⟩
      · exact (measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
          (hfc_meas.comp (measurable_pi_apply m)).sub measurable_const)).aemeasurable
      · have htarget : (multivariateGaussian 0 Sigma_g).map (fun z ↦ ∑ j : Fin n, c j * Z_fin z j) =
            (gaussianReal 0 (∫ x, (fc x - ∫ y, fc y ∂ν) ^ 2 ∂ν).toNNReal).map id := by
          rw [hlaw.map_eq, Measure.map_id]
        simpa [htarget] using h1d.tendsto
    refine hclt_c'.congr (fun M ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    dsimp only
    have hlin : ∑ j : Fin n, c j * X_fin M ω j =
        ∑ i : ι, cι i * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range M, (g i (ω m) - μ_g i)) := by
      simpa only [X_fin, cι, Equiv.apply_symm_apply] using Equiv.sum_comp e.symm
        (fun i ↦ c (e i) * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range M, (g i (ω m) - μ_g i)))
    rw [hlin, hfc_mean]
    simp only [fc]
    have hsum_lhs :
        ∑ m ∈ Finset.range M, ((∑ i : ι, cι i * g i (ω m)) - ∑ i : ι, cι i * μ_g i) =
          ∑ i : ι, cι i * ∑ m ∈ Finset.range M, (g i (ω m) - μ_g i) := by
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_lhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let Φ_back : (Fin n → ℝ) → EuclideanSpace ℝ ι := fun v ↦ WithLp.toLp 2 (fun i ↦ v (e i))
  have hΦ_cont : Continuous Φ_back := by fun_prop
  have hcomp := hcw.continuous_comp hΦ_cont
  have hX_meas' : ∀ M : ℕ, AEMeasurable
      (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ m ∈ Finset.range M, (g i (ω m) - μ_g i)))
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    intro M
    refine ((by fun_prop :
        Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
        ((hg_meas i).comp (measurable_pi_apply m)).sub measurable_const))).aemeasurable
  refine ⟨hX_meas', aemeasurable_id, ?_⟩
  have hX_eq : ∀ M ω, Φ_back (X_fin M ω) =
      WithLp.toLp 2 (fun i : ι ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ m ∈ Finset.range M, (g i (ω m) - μ_g i)) := by
    intro M ω; ext i; simp [Φ_back, X_fin]
  have hZ_eq : (fun z : EuclideanSpace ℝ ι ↦ Φ_back (Z_fin z)) = id := by
    ext z i; simp [Φ_back, Z_fin]
  have hid : (fun z : EuclideanSpace ℝ ι ↦ z) = id := rfl
  rw [hid]
  simpa only [Function.comp_def, hX_eq, hZ_eq] using hcomp.tendsto

end CltHelpers

/-! #### Appendix E-A: Univariate CLT, Joint Real/Imaginary CLT, and JD Error-Vector CLT -/

section AppendixEClt

variable {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype τ_idx]
  [DecidableEq K_idx] [DecidableEq τ_idx]

/-- **Appendix E-A (Eq. (90))**: standardized univariate CLT for
$\hat{x}_{\mathrm{R},k} = \Re[\hat{x}_k^{(\mathrm{MRC})}]$ under the SLS estimator on
`iidRayleighDataAntennaProductLaw`. -/
theorem tendstoInDistribution_slsSoftSymbolMRC_re (ρ : ℝ) (K : ℕ) (Ψ : ℝ)
    (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) (k : K_idx) :
    let w_bar : ℝ := ∫ hzm, (slsSoftSymbolAnt ρ K Ψ P x k hzm).re
      ∂antChannelDataNoiseLaw K_idx τ_idx
    let gamma_sq : ℝ := ∫ hzm, ((slsSoftSymbolAnt ρ K Ψ P x k hzm).re - w_bar) ^ 2
      ∂antChannelDataNoiseLaw K_idx τ_idx
    TendstoInDistribution
      (fun (M : ℕ) ω ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re - (M : ℝ) * w_bar))
      atTop
      (fun z : ℝ ↦ z)
      (fun _ ↦ iidRayleighDataAntennaProductLaw K_idx τ_idx)
      (gaussianReal 0 gamma_sq.toNNReal) := by
  intro w_bar gamma_sq
  let f : ((K_idx → ℂ) × (τ_idx → ℂ) × ℂ) → ℝ := fun hzm ↦ (slsSoftSymbolAnt ρ K Ψ P x k hzm).re
  have hf_meas : Measurable f :=
    Complex.continuous_re.measurable.comp (measurable_slsSoftSymbolAnt ρ K Ψ P x k)
  obtain ⟨C, hC⟩ := bound_slsSoftSymbolAnt ρ K Ψ P x k
  have hf_bound : ∀ hzm, |f hzm| ≤ C := fun hzm ↦
    (Complex.abs_re_le_norm _).trans (hC hzm)
  have hclt := tendstoInDistribution_inv_sqrt_sum_centered_of_bounded
    (antChannelDataNoiseLaw K_idx τ_idx) hf_meas hf_bound
  refine hclt.congr (fun M ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [f, w_bar]
  rw [slsSoftSymbolMRC_re_eq_sum_centered ρ K Ψ P x M ω k w_bar]
  ring

/-- Coordinate vector of real and imaginary parts $(\Re[\hat{\mathbf{x}}], \Im[\hat{\mathbf{x}}])$
evaluated on $M$ antennas (`slsSoftSymbolMRCSeq`). -/
def slsSoftSymbolMRCRealImagVec (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) :
    K_idx ⊕ K_idx → ℝ
  | Sum.inl k => (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re
  | Sum.inr k => (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).im

omit [DecidableEq K_idx] [DecidableEq τ_idx] in
/-- Unfolding lemma for `slsSoftSymbolMRCRealImagVec` on the real part (`Sum.inl`). -/
lemma slsSoftSymbolMRCRealImagVec_apply_inl (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) (k : K_idx) :
    slsSoftSymbolMRCRealImagVec ρ K Ψ P x M ω (Sum.inl k) =
      (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re := (rfl)

omit [DecidableEq K_idx] [DecidableEq τ_idx] in
/-- Unfolding lemma for `slsSoftSymbolMRCRealImagVec` on the imaginary part (`Sum.inr`). -/
lemma slsSoftSymbolMRCRealImagVec_apply_inr (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ) (k : K_idx) :
    slsSoftSymbolMRCRealImagVec ρ K Ψ P x M ω (Sum.inr k) =
      (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).im := (rfl)

/-- Single-antenna real/imaginary SLS mean vector. -/
def slsSoftSymbolAntRealImagMean (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) : K_idx ⊕ K_idx → ℝ
  | Sum.inl k => ∫ hzm, (slsSoftSymbolAnt ρ K Ψ P x k hzm).re
      ∂antChannelDataNoiseLaw K_idx τ_idx
  | Sum.inr k => ∫ hzm, (slsSoftSymbolAnt ρ K Ψ P x k hzm).im
      ∂antChannelDataNoiseLaw K_idx τ_idx

/-- Unfolding lemma for `slsSoftSymbolAntRealImagMean` on the real part (`Sum.inl`). -/
lemma slsSoftSymbolAntRealImagMean_apply_inl (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (k : K_idx) :
    slsSoftSymbolAntRealImagMean ρ K Ψ P x (Sum.inl k) =
      ∫ hzm, (slsSoftSymbolAnt ρ K Ψ P x k hzm).re ∂antChannelDataNoiseLaw K_idx τ_idx := (rfl)

/-- Unfolding lemma for `slsSoftSymbolAntRealImagMean` on the imaginary part (`Sum.inr`). -/
lemma slsSoftSymbolAntRealImagMean_apply_inr (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (k : K_idx) :
    slsSoftSymbolAntRealImagMean ρ K Ψ P x (Sum.inr k) =
      ∫ hzm, (slsSoftSymbolAnt ρ K Ψ P x k hzm).im ∂antChannelDataNoiseLaw K_idx τ_idx := (rfl)

/-- Single-antenna $2K \times 2K$ real/imaginary SLS covariance matrix. -/
def slsSoftSymbolAntRealImagCov (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) : Matrix (K_idx ⊕ K_idx) (K_idx ⊕ K_idx) ℝ :=
  Matrix.of fun s₁ s₂ ↦
    let g : (K_idx ⊕ K_idx) → ((K_idx → ℂ) × (τ_idx → ℂ) × ℂ) → ℝ := fun s hzm ↦ match s with
      | Sum.inl k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).re
      | Sum.inr k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).im
    ∫ hzm, (g s₁ hzm - slsSoftSymbolAntRealImagMean ρ K Ψ P x s₁) *
      (g s₂ hzm - slsSoftSymbolAntRealImagMean ρ K Ψ P x s₂) ∂antChannelDataNoiseLaw K_idx τ_idx

/-- Entrywise unfolding lemma for `slsSoftSymbolAntRealImagCov`. -/
lemma slsSoftSymbolAntRealImagCov_apply (ρ : ℝ) (K : ℕ) (Ψ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (s₁ s₂ : K_idx ⊕ K_idx) :
    slsSoftSymbolAntRealImagCov ρ K Ψ P x s₁ s₂ =
      let g : (K_idx ⊕ K_idx) → ((K_idx → ℂ) × (τ_idx → ℂ) × ℂ) → ℝ := fun s hzm ↦ match s with
        | Sum.inl k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).re
        | Sum.inr k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).im
      ∫ hzm, (g s₁ hzm - slsSoftSymbolAntRealImagMean ρ K Ψ P x s₁) *
        (g s₂ hzm - slsSoftSymbolAntRealImagMean ρ K Ψ P x s₂)
        ∂antChannelDataNoiseLaw K_idx τ_idx := (rfl)

/-- **Appendix E-A multivariate CLT via Cramér–Wold**: standardized
$(\Re[\hat{\mathbf{x}}_M], \Im[\hat{\mathbf{x}}_M])$ converges in distribution on
`iidRayleighDataAntennaProductLaw` to the joint $2K$-variate Gaussian law
`multivariateGaussian 0 (slsSoftSymbolAntRealImagCov ρ K Ψ P x)`. -/
theorem tendstoInDistribution_slsSoftSymbolMRC_realImag (ρ : ℝ) (K : ℕ) (Ψ : ℝ)
    (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) :
    TendstoInDistribution
      (fun (M : ℕ) ω ↦ WithLp.toLp 2 (fun s : K_idx ⊕ K_idx ↦
        (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (slsSoftSymbolMRCRealImagVec ρ K Ψ P x M ω s -
            (M : ℝ) * slsSoftSymbolAntRealImagMean ρ K Ψ P x s)))
      atTop
      (fun z : EuclideanSpace ℝ (K_idx ⊕ K_idx) ↦ z)
      (fun _ ↦ iidRayleighDataAntennaProductLaw K_idx τ_idx)
      (multivariateGaussian 0 (slsSoftSymbolAntRealImagCov ρ K Ψ P x)) := by
  let g : (K_idx ⊕ K_idx) → ((K_idx → ℂ) × (τ_idx → ℂ) × ℂ) → ℝ := fun s hzm ↦ match s with
    | Sum.inl k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).re
    | Sum.inr k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).im
  have hg_meas : ∀ s, Measurable (g s) := fun s ↦ by
    rcases s with k | k
    · exact Complex.continuous_re.measurable.comp (measurable_slsSoftSymbolAnt ρ K Ψ P x k)
    · exact Complex.continuous_im.measurable.comp (measurable_slsSoftSymbolAnt ρ K Ψ P x k)
  have hg_bound : ∀ s, ∃ C : ℝ, ∀ hzm, |g s hzm| ≤ C := fun s ↦ by
    rcases s with k | k <;> obtain ⟨C, hC⟩ := bound_slsSoftSymbolAnt ρ K Ψ P x k
    · exact ⟨C, fun hzm ↦ (Complex.abs_re_le_norm _).trans (hC hzm)⟩
    · exact ⟨C, fun hzm ↦ (Complex.abs_im_le_norm _).trans (hC hzm)⟩
  have hclt := tendstoInDistribution_bounded_vec (antChannelDataNoiseLaw K_idx τ_idx) g
    hg_meas hg_bound
  have hmean_eq : (fun s ↦ ∫ hzm, g s hzm ∂antChannelDataNoiseLaw K_idx τ_idx) =
      slsSoftSymbolAntRealImagMean ρ K Ψ P x := by ext (k | k) <;> rfl
  have hcov_eq : (Matrix.of fun s₁ s₂ ↦
      ∫ hzm, (g s₁ hzm - ∫ y, g s₁ y ∂antChannelDataNoiseLaw K_idx τ_idx) *
        (g s₂ hzm - ∫ y, g s₂ y ∂antChannelDataNoiseLaw K_idx τ_idx)
        ∂antChannelDataNoiseLaw K_idx τ_idx) = slsSoftSymbolAntRealImagCov ρ K Ψ P x := by
    ext s₁ s₂; dsimp only [slsSoftSymbolAntRealImagCov, Matrix.of_apply]; rw [← hmean_eq]
  dsimp only at hclt
  rw [hcov_eq] at hclt
  refine hclt.congr (fun M ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  ext (k | k)
  · simp only [slsSoftSymbolMRCRealImagVec, slsSoftSymbolAntRealImagMean,
      slsSoftSymbolMRCSeq_def, Complex.re_sum, g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · simp only [slsSoftSymbolMRCRealImagVec, slsSoftSymbolAntRealImagMean,
      slsSoftSymbolMRCSeq_def, Complex.im_sum, g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Appendix E-A (Eq. (94)) CLT**: for any finite candidate grid
$T \subseteq \mathcal{S}^K$ and asymptotic symbol expectations $\boldsymbol{\mathsf{e}}(\cdot)$,
the standardized centered JD detection error vector
$M^{-1/2}\big(\boldsymbol{\xi}_M^{(\mathrm{JD})} - \boldsymbol{\mu}_M^{(\mathrm{JD})}\big)$
converges in distribution on `iidRayleighDataAntennaProductLaw` to the multivariate Gaussian
$\mathcal{N}(\mathbf{0}, \mathbf{A}_{\mathrm{JD}}\,\boldsymbol{\Sigma}_{\mathrm{RI}}\,
\mathbf{A}_{\mathrm{JD}}^{\mathrm{T}})$. -/
theorem tendstoInDistribution_jdErrorVec_of_sls (ρ : ℝ) (K : ℕ) (Ψ : ℝ)
    (P : Matrix τ_idx K_idx ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x : K_idx → ℂ) (T : Finset (K_idx → ℂ)) :
    let meanRI : K_idx ⊕ K_idx → ℝ := slsSoftSymbolAntRealImagMean ρ K Ψ P x
    let SigmaRI := slsSoftSymbolAntRealImagCov ρ K Ψ P x
    let A_jd : Matrix T (K_idx ⊕ K_idx) ℝ := Matrix.of fun t s ↦ match s with
      | Sum.inl k => -2 * (jdDiffVec E x t.1 k).re
      | Sum.inr k => -2 * (jdDiffVec E x t.1 k).im
    let mean_jd : ℕ → T → ℝ := fun M t ↦
      -2 * (∑ k : K_idx, (meanRI (Sum.inl k) * (jdDiffVec E x t.1 k).re +
        meanRI (Sum.inr k) * (jdDiffVec E x t.1 k).im)) * (M : ℝ) +
        ((∑ k : K_idx, ‖E t.1 k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2))
    TendstoInDistribution
      (fun (M : ℕ) ω ↦ WithLp.toLp 2 (fun t : T ↦
        (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (jdErrorVec (slsSoftSymbolMRCSeq ρ K Ψ P x M ω) E x t.1 - mean_jd M t)))
      atTop
      (fun z : EuclideanSpace ℝ T ↦ z)
      (fun _ ↦ iidRayleighDataAntennaProductLaw K_idx τ_idx)
      (multivariateGaussian 0 (A_jd * SigmaRI * A_jdᵀ)) := by
  intro meanRI SigmaRI A_jd mean_jd
  have hclt := tendstoInDistribution_slsSoftSymbolMRC_realImag ρ K Ψ P x
  let L : EuclideanSpace ℝ (K_idx ⊕ K_idx) →L[ℝ] EuclideanSpace ℝ T :=
    A_jd.toEuclideanLin.toContinuousLinearMap
  have hSigma_psd : SigmaRI.PosSemidef := by
    let g : (K_idx ⊕ K_idx) → ((K_idx → ℂ) × (τ_idx → ℂ) × ℂ) → ℝ := fun s hzm ↦ match s with
      | Sum.inl k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).re
      | Sum.inr k => (slsSoftSymbolAnt ρ K Ψ P x k hzm).im
    refine posSemidef_covMatrix_of_memLp (antChannelDataNoiseLaw K_idx τ_idx) g meanRI fun s ↦ ?_
    rcases s with k | k <;> obtain ⟨C, hC⟩ := bound_slsSoftSymbolAnt ρ K Ψ P x k
    · exact MemLp.of_bound ((Complex.continuous_re.measurable.comp
        (measurable_slsSoftSymbolAnt ρ K Ψ P x k)).sub measurable_const).aestronglyMeasurable
        (C + |meanRI (Sum.inl k)|) (ae_of_all _ fun hzm ↦ by
          have h1 := abs_sub (g (Sum.inl k) hzm) (meanRI (Sum.inl k))
          have h2 : |g (Sum.inl k) hzm| ≤ C := (Complex.abs_re_le_norm _).trans (hC hzm)
          rw [Real.norm_eq_abs]; linarith)
    · exact MemLp.of_bound ((Complex.continuous_im.measurable.comp
        (measurable_slsSoftSymbolAnt ρ K Ψ P x k)).sub measurable_const).aestronglyMeasurable
        (C + |meanRI (Sum.inr k)|) (ae_of_all _ fun hzm ↦ by
          have h1 := abs_sub (g (Sum.inr k) hzm) (meanRI (Sum.inr k))
          have h2 : |g (Sum.inr k) hzm| ≤ C := (Complex.abs_im_le_norm _).trans (hC hzm)
          rw [Real.norm_eq_abs]; linarith)
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ (K_idx ⊕ K_idx) ↦ L z)
      (multivariateGaussian 0 (A_jd * SigmaRI * A_jdᵀ)) (multivariateGaussian 0 SigmaRI) := by
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    simpa [L] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (K_idx ⊕ K_idx)) hSigma_psd A_jd (0 : EuclideanSpace ℝ T)
  have hcomp := hclt.continuous_comp L.continuous
  have hX_meas : ∀ M : ℕ, AEMeasurable
      (fun ω ↦ WithLp.toLp 2 (fun t : T ↦ (M : ℝ) ^ (-(1 / 2 : ℝ)) *
        (jdErrorVec (slsSoftSymbolMRCSeq ρ K Ψ P x M ω) E x t.1 - mean_jd M t)))
      (iidRayleighDataAntennaProductLaw K_idx τ_idx) := by
    intro M
    have hmeas_M : ∀ k : K_idx, Measurable fun ω ↦ slsSoftSymbolMRCSeq ρ K Ψ P x M ω k := fun k ↦
      Finset.measurable_sum _ fun m _ ↦
        (measurable_slsSoftSymbolAnt ρ K Ψ P x k).comp (measurable_pi_apply m)
    refine ((by fun_prop :
        Continuous (WithLp.toLp 2 : (T → ℝ) → EuclideanSpace ℝ T)).measurable.comp
      (measurable_pi_iff.mpr fun t ↦ measurable_const.mul ?_)).aemeasurable
    simp only [jdErrorVec_def, jdDistSq_def]
    exact (((Finset.measurable_sum _ fun i _ ↦
      ((hmeas_M i).sub measurable_const).norm.pow_const 2).sub
      (Finset.measurable_sum _ fun i _ ↦
        ((hmeas_M i).sub measurable_const).norm.pow_const 2))).sub measurable_const
  have hcongr : ∀ (M : ℕ) (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ) × ℂ),
      L (WithLp.toLp 2 (fun s : K_idx ⊕ K_idx ↦
        (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (slsSoftSymbolMRCRealImagVec ρ K Ψ P x M ω s -
            (M : ℝ) * slsSoftSymbolAntRealImagMean ρ K Ψ P x s))) =
      WithLp.toLp 2 (fun t : T ↦
        (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (jdErrorVec (slsSoftSymbolMRCSeq ρ K Ψ P x M ω) E x t.1 - mean_jd M t)) := by
    intro M ω; ext t
    have hL_apply : (L (WithLp.toLp 2 (fun s : K_idx ⊕ K_idx ↦
        (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (slsSoftSymbolMRCRealImagVec ρ K Ψ P x M ω s -
            (M : ℝ) * slsSoftSymbolAntRealImagMean ρ K Ψ P x s)))) t =
        ∑ s : K_idx ⊕ K_idx, A_jd t s * ((M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (slsSoftSymbolMRCRealImagVec ρ K Ψ P x M ω s -
            (M : ℝ) * slsSoftSymbolAntRealImagMean ρ K Ψ P x s)) := by
      simp [L, Matrix.mulVec, dotProduct]
    rw [hL_apply, Fintype.sum_sum_type]
    dsimp only [PiLp.toLp_apply]
    rw [jdErrorVec_eq_affine]
    simp only [A_jd, Matrix.of_apply, slsSoftSymbolMRCRealImagVec, mean_jd, dotProduct,
      Complex.re_sum, Complex.mul_re, Pi.star_apply, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add]
    dsimp only [meanRI]
    set sM := (M : ℝ) ^ (-(1 / 2 : ℝ))
    set mr := slsSoftSymbolAntRealImagMean ρ K Ψ P x
    have h_l :
        (∑ k : K_idx, -(2 * (jdDiffVec E x t.1 k).re *
          (sM * ((slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re - (M : ℝ) * mr (Sum.inl k))))) +
        (∑ k : K_idx, -(2 * (jdDiffVec E x t.1 k).im *
          (sM * ((slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).im - (M : ℝ) * mr (Sum.inr k))))) =
        ∑ k : K_idx, ((-2 * sM) * ((slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re *
          (jdDiffVec E x t.1 k).re + (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).im *
          (jdDiffVec E x t.1 k).im) + (2 * sM * (M : ℝ)) * (mr (Sum.inl k) *
          (jdDiffVec E x t.1 k).re + mr (Sum.inr k) * (jdDiffVec E x t.1 k).im)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h_r :
        sM * (-(2 * ∑ k : K_idx, ((slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re *
            (jdDiffVec E x t.1 k).re + (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).im *
            (jdDiffVec E x t.1 k).im)) + (∑ k : K_idx, ‖E t.1 k‖ ^ 2) -
          (∑ k : K_idx, ‖E x k‖ ^ 2) - (-((2 * ∑ k : K_idx, (mr (Sum.inl k) *
            (jdDiffVec E x t.1 k).re + mr (Sum.inr k) * (jdDiffVec E x t.1 k).im)) *
            (M : ℝ)) + ((∑ k : K_idx, ‖E t.1 k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2)))) =
        ∑ k : K_idx, ((-2 * sM) * ((slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).re *
          (jdDiffVec E x t.1 k).re + (slsSoftSymbolMRCSeq ρ K Ψ P x M ω k).im *
          (jdDiffVec E x t.1 k).im) + (2 * sM * (M : ℝ)) * (mr (Sum.inl k) *
          (jdDiffVec E x t.1 k).re + mr (Sum.inr k) * (jdDiffVec E x t.1 k).im)) := by
      rw [show ∀ a b c d : ℝ, sM * (-(2 * a) + b - c - (-((2 * d) * (M : ℝ)) + (b - c))) =
          (-2 * sM) * a + (2 * sM * (M : ℝ)) * d from fun _ _ _ _ ↦ by ring,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact h_l.trans h_r.symm
  refine ⟨hX_meas, aemeasurable_id, ?_⟩
  have h_rhs : (multivariateGaussian 0 (slsSoftSymbolAntRealImagCov ρ K Ψ P x)).map (fun z ↦ L z) =
      (multivariateGaussian 0 (A_jd * SigmaRI * A_jdᵀ)).map id := by
    rw [hlaw.map_eq, Measure.map_id]
  have hid : (fun z : EuclideanSpace ℝ T ↦ z) = id := rfl
  rw [hid]
  simpa only [Function.comp_def, hcongr, h_rhs] using hcomp.tendsto

end AppendixEClt

end SlsClt

/-! ### Non-Vacuity Witness (Appendix E) -/

/-- Intended-domain non-vacuity witness for Appendix E on $K = \tau = 2$, $M = 2$, $\rho = 1$,
`witnessPilotMat`, and `witnessTransmitVec`. -/
theorem slsCltAnalysis_nonvacuity_witness :
    let Φ := pilotQuantizedCorrMat 1 2 witnessPilotMat
    (∀ u k : Fin 2, Complex.normSq (witnessPilotMat u k) = 1) ∧
      IsUnit Φ.det ∧
      (∃ lam0 : ℝ, 0 < lam0 ∧ ∀ r_p : Fin 2 × Fin 2 → ℂ, ∀ m : Fin 2,
        blmmseChannelEstUE 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) witnessPilotMat 0
            (pilotBussgangGain 1 2 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
              witnessPilotMat)
            (quantizedPilotCovClosedForm 1 2 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
              witnessPilotMat)
            r_p m =
          slsChannelEstUE (slsScale 1 2 lam0) witnessPilotMat 0 r_p m) ∧
      expectedSoftSymbolMRCSls 1 2 (Fin 2) 1 witnessPilotMat witnessTransmitVec 0 =
        (2 : ℂ) * ((1 * (2 : ℝ) + 1 : ℝ) : ℂ) * (√(1 : ℝ) : ℂ) *
          ∑ u : Fin 2, star (witnessPilotMat u 0) *
            ⟨omegaArcsin (1 * (∑ k' : Fin 2, (witnessPilotMat u k' * witnessTransmitVec k').re) /
                √((1 * (2 : ℝ) + 1) * (1 * (∑ k' : Fin 2,
                  Complex.normSq (witnessTransmitVec k')) + 1))),
              omegaArcsin (1 * (∑ k' : Fin 2, (witnessPilotMat u k' * witnessTransmitVec k').im) /
                √((1 * (2 : ℝ) + 1) * (1 * (∑ k' : Fin 2,
                  Complex.normSq (witnessTransmitVec k')) + 1)))⟩ := by
  intro Φ
  have hP : ∀ u k : Fin 2, Complex.normSq (witnessPilotMat u k) = 1 :=
    witnessPilotMat_normSq_eq_one
  have hdft : ∀ u j : Fin 2, witnessPilotMat u j = dftPilotVec 2 j u := by
    intro u j
    fin_cases u <;> fin_cases j
    · simp [dftPilotVec_def, witnessPilotMat_apply]
    · simp [dftPilotVec_def, witnessPilotMat_apply]
    · simp [dftPilotVec_def, witnessPilotMat_apply]
    · simp only [Fin.mk_one, Fin.isValue, witnessPilotMat_apply, and_self, ↓reduceIte,
        dftPilotVec_def, Fin.val_one, mul_one, pow_one]
      rw [show (2 : ℂ) * π * Complex.I / ((2 : ℕ) : ℂ) = π * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
  have hΦ_diag : Φ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [Φ, pilotQuantizedCorrMat_def, Complex.ext_iff]
  have hΦ : IsUnit Φ.det := by rw [hΦ_diag]; simp
  have hinv := inv_quantizedPilotCovClosedForm_iidRayleigh zero_le_one 2 (M_idx := Fin 2) rfl
    witnessPilotMat hΦ
  obtain ⟨lam0, hlam0, hblm⟩ := blmmseChannelEstUE_iidRayleigh_eq_sls_dft zero_le_one 2
    (Fintype.card_fin 2) id witnessPilotMat hdft _ hΦ hinv.2 0
  refine ⟨hP, hΦ, ⟨lam0, hlam0, hblm⟩, ?_⟩
  simpa using expectedSoftSymbolMRCSls_eq_formula zero_le_one 2 (Fin 2)
    (Fintype.card_fin 2) 1 hP witnessTransmitVec 0

end Papers.arxiv_2312_04183
end
