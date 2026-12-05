module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO for ISAC: Access Point Operation
   Mode Selection and Power Control", arXiv:2310.09032 (v1), https://arxiv.org/abs/2310.09032.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09032.SystemModel
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic

/-!
# Section II-D and Appendix A: Downlink Received Signal, UatF Decomposition, and SE Derivation

This module formalizes Section II-D (Communication Operation and Downlink SE) and Appendix A
(Proof of the Closed-Form Downlink Spectral Efficiency via Use-and-Then-Forget) of *Cell-Free
Massive MIMO for ISAC: Access Point Operation Mode Selection and Power Control*
(`arXiv:2310.09032v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09032.transposeInner`,
  `Papers.arxiv_2310_09032.transposeInner_commPrecoder_eq_hermitianInner`,
  `Papers.arxiv_2310_09032.transposeInner_self_commPrecoder_eq_vecNormSq`,
  `Papers.arxiv_2310_09032.transposeInner_star_self_eq_vecNormSq`: complex bilinear transpose
  inner product $\mathbf{g}^T \mathbf{t} = \sum_{q=0}^{N-1} g_q t_q$ and conjugate precoding.
- `Papers.arxiv_2310_09032.receivedSignalRaw`, `Papers.arxiv_2310_09032.receivedSignal`,
  `Papers.arxiv_2310_09032.receivedSignalRaw_eq_receivedSignal`: downlink received signal at
  user $k$ from all APs and its expansion into desired signal, inter-user interference, sensing
  interference, and receiver noise.
- `Papers.arxiv_2310_09032.desiredSignal`, `Papers.arxiv_2310_09032.beamformingUncertainty`,
  `Papers.arxiv_2310_09032.interUserInterference`,
  `Papers.arxiv_2310_09032.sensingInterference`,
  `Papers.arxiv_2310_09032.receivedSignal_eq_uatf`, `Papers.arxiv_2310_09032.uatfSINR`,
  `Papers.arxiv_2310_09032.uatfSE`: Use-and-Then-Forget (UatF) signal decomposition, effective
  SINR, and achievable spectral efficiency.
- `Papers.arxiv_2310_09032.desiredSignal_eq`, `Papers.arxiv_2310_09032.normSq_desiredSignal_eq`,
  `Papers.arxiv_2310_09032.sum_fourth_moment_iid_complex_gaussian`,
  `Papers.arxiv_2310_09032.sum_tilde_hat_second_moment_isotropic`,
  `Papers.arxiv_2310_09032.gaussian_bu_single_ap_var_identity`,
  `Papers.arxiv_2310_09032.single_ap_bu_variance_eq`,
  `Papers.arxiv_2310_09032.integral_normSq_beamformingUncertainty_eq`,
  `Papers.arxiv_2310_09032.sum_iui_second_moment_isotropic`,
  `Papers.arxiv_2310_09032.integral_normSq_interUserInterference_eq`,
  `Papers.arxiv_2310_09032.integral_normSq_sensingInterference_eq`: closed-form evaluation of
  the four UatF moment terms in Appendix A.
- `Papers.arxiv_2310_09032.uatfSINR_eq_downlinkSINR`,
  `Papers.arxiv_2310_09032.uatfSE_eq_downlinkSE`,
  `Papers.arxiv_2310_09032.DownlinkChannelMomentModel`,
  `Papers.arxiv_2310_09032.canonicalDownlinkChannelMomentModel`,
  `Papers.arxiv_2310_09032.twoApDownlinkChannelMomentModel`: proof that the UatF effective
  SINR and spectral efficiency coincide with `downlinkSINR` and `downlinkSE`, together with
  concrete non-vacuous probability-space instantiations.

## Source correspondence

- Equation (12): `receivedSignalRaw`, `receivedSignal`,
  `receivedSignalRaw_eq_receivedSignal`.
- Proposition 2 & Equation (13):
  `uatfSINR_eq_downlinkSINR`, `uatfSE_eq_downlinkSE`, `DownlinkChannelMomentModel`.
- Equations (22)–(24):
  `receivedSignal_eq_uatf`, `desiredSignal`, `beamformingUncertainty`, `interUserInterference`,
  `sensingInterference`, `uatfSINR`, `uatfSE`.
- Equations (25)–(28): `desiredSignal_eq`, `normSq_desiredSignal_eq`,
  `integral_normSq_beamformingUncertainty_eq`, `integral_normSq_interUserInterference_eq`,
  `bu_add_sum_iui_eq_total_comm_interference`, `sensingOuterProd_diag`, `trace_sensingOuterProd`,
  `sum_transpose_quad_isotropic_sensingBeamformer`, `integral_normSq_sensingInterference_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09032

open scoped BigOperators
open MeasureTheory

/-! ### Section II-D: Transpose Inner Product and Received Downlink Signal Model -/

/-- Complex bilinear transpose inner product $\mathbf{g}^T \mathbf{t} = \sum_{q=0}^{N-1} g_q t_q$
on $\mathbb{C}^N$. -/
def transposeInner {N : ℕ} (g t : Fin N → ℂ) : ℂ := ∑ q : Fin N, g q * t q
theorem transposeInner_def {N : ℕ} (g t : Fin N → ℂ) :
    transposeInner g t = ∑ q : Fin N, g q * t q := by rfl
theorem transposeInner_comm {N : ℕ} (g t : Fin N → ℂ) :
    transposeInner g t = transposeInner t g := by simp only [transposeInner, mul_comm]
theorem transposeInner_add_left {N : ℕ} (u v w : Fin N → ℂ) :
    transposeInner (fun q ↦ u q + v q) w = transposeInner u w + transposeInner v w := by
  simp only [transposeInner, add_mul, Finset.sum_add_distrib]
theorem transposeInner_add_right {N : ℕ} (u v w : Fin N → ℂ) :
    transposeInner u (fun q ↦ v q + w q) = transposeInner u v + transposeInner u w := by
  simp only [transposeInner, mul_add, Finset.sum_add_distrib]
theorem transposeInner_sub_left {N : ℕ} (u v w : Fin N → ℂ) :
    transposeInner (fun q ↦ u q - v q) w = transposeInner u w - transposeInner v w := by
  simp only [transposeInner, sub_mul, Finset.sum_sub_distrib]
theorem transposeInner_sub_right {N : ℕ} (u v w : Fin N → ℂ) :
    transposeInner u (fun q ↦ v q - w q) = transposeInner u v - transposeInner u w := by
  simp only [transposeInner, mul_sub, Finset.sum_sub_distrib]
theorem transposeInner_mul_left {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    transposeInner (fun q ↦ c * u q) v = c * transposeInner u v := by
  simp only [transposeInner, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
theorem transposeInner_mul_right {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    transposeInner u (fun q ↦ c * v q) = c * transposeInner u v := by
  simp only [transposeInner, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
theorem transposeInner_mul_right_const {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    transposeInner u (fun q ↦ v q * c) = transposeInner u v * c := by
  simp only [transposeInner, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
/-- The transpose inner product $\mathbf{g}^T \mathbf{t}_{mk}^{\mathrm{Com}}$ with the conjugate
communication precoder $\mathbf{t}_{mk}^{\mathrm{Com}} = \hat{\mathbf{g}}_{mk}^*$ equals the
Hermitian inner product $\hat{\mathbf{g}}_{mk}^H \mathbf{g}$. -/
theorem transposeInner_commPrecoder_eq_hermitianInner {N : ℕ} (g gHat : Fin N → ℂ) :
    transposeInner g (commPrecoder gHat) = hermitianInner gHat g := by
  rw [transposeInner_def, hermitianInner_def]; simp only [commPrecoder_apply, mul_comm]
/-- The transpose inner product $\hat{\mathbf{g}}_{mk}^T \hat{\mathbf{g}}_{mk}^*$ of an MMSE
channel estimate with its own conjugate communication precoder equals the complex cast of its
squared Euclidean norm $\|\hat{\mathbf{g}}_{mk}\|^2$. -/
@[simp] theorem transposeInner_self_commPrecoder_eq_vecNormSq {N : ℕ} (gHat : Fin N → ℂ) :
    transposeInner gHat (commPrecoder gHat) = (vecNormSq gHat : ℂ) := by
  rw [transposeInner_commPrecoder_eq_hermitianInner, hermitianInner_self_eq_vecNormSq]
/-- Under the MMSE decomposition $\mathbf{g}_{mk} = \hat{\mathbf{g}}_{mk} +
\tilde{\mathbf{g}}_{mk}$, the effective channel gain decomposes into $\|\hat{\mathbf{g}}_{mk}\|^2 +
\tilde{\mathbf{g}}_{mk}^T \hat{\mathbf{g}}_{mk}^*$. -/
theorem transposeInner_hat_add_tilde_commPrecoder {N : ℕ} (gHat gTilde : Fin N → ℂ) :
    transposeInner (fun q ↦ gHat q + gTilde q) (commPrecoder gHat) =
      (vecNormSq gHat : ℂ) + transposeInner gTilde (commPrecoder gHat) := by
  rw [transposeInner_add_left, transposeInner_self_commPrecoder_eq_vecNormSq]
/-- Raw physical received downlink signal $y_k = \sum_{m \in \mathcal{M}} \mathbf{g}_{mk}^T
\mathbf{x}_m + n_k$ at user $k$ from the composite AP transmit vectors $\mathbf{x}_m = a_m
\mathbf{x}_{c,m} + (1 - a_m)\mathbf{x}_{r,m}$. -/
noncomputable def receivedSignalRaw {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (g gHat : Fin M → Fin Kd → Fin N → ℂ)
    (tSen : Fin M → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) (nNoise : Fin Kd → ℂ) (k : Fin Kd) :
    ℂ := (∑ m : Fin M, transposeInner (g m k) (apTransmitVec a (commSignalVec rho etaCom gHat xCom)
      (sensingSignalVec rho etaSen tSen xRad) m)) + nNoise k
theorem receivedSignalRaw_def {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (g gHat : Fin M → Fin Kd → Fin N → ℂ)
    (tSen : Fin M → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) (nNoise : Fin Kd → ℂ) (k : Fin Kd) :
    receivedSignalRaw rho a etaCom etaSen g gHat tSen xCom xRad nNoise k =
      (∑ m : Fin M, transposeInner (g m k) (apTransmitVec a (commSignalVec rho etaCom gHat xCom)
        (sensingSignalVec rho etaSen tSen xRad) m)) + nNoise k := by rfl
/-- Expanded downlink received signal $y_k$ at user $k$, separating the desired communication
signal for user $k$, inter-user interference from users $k' \in \mathcal{K}_d \setminus \{k\}$,
sensing interference from S-APs, and additive receiver noise $n_k$. -/
noncomputable def receivedSignal {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (g gHat : Fin M → Fin Kd → Fin N → ℂ)
    (tSen : Fin M → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) (nNoise : Fin Kd → ℂ) (k : Fin Kd) :
    ℂ := (∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
      transposeInner (g m k) (commPrecoder (gHat m k)) * xCom k) +
    (∑ m : Fin M, ∑ k' ∈ Finset.univ.erase k, (a m : ℂ) * (Real.sqrt (rho * etaCom m k') : ℂ) *
      transposeInner (g m k) (commPrecoder (gHat m k')) * xCom k') +
    (∑ m : Fin M, ((1 - a m : ℝ) : ℂ) * (Real.sqrt (rho * etaSen m) : ℂ) *
      transposeInner (g m k) (tSen m) * xRad) + nNoise k
theorem receivedSignal_def {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (g gHat : Fin M → Fin Kd → Fin N → ℂ)
    (tSen : Fin M → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) (nNoise : Fin Kd → ℂ) (k : Fin Kd) :
    receivedSignal rho a etaCom etaSen g gHat tSen xCom xRad nNoise k =
      (∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
          transposeInner (g m k) (commPrecoder (gHat m k)) * xCom k) +
        (∑ m : Fin M, ∑ k' ∈ Finset.univ.erase k, (a m : ℂ) * (Real.sqrt (rho * etaCom m k') : ℂ) *
          transposeInner (g m k) (commPrecoder (gHat m k')) * xCom k') +
        (∑ m : Fin M, ((1 - a m : ℝ) : ℂ) * (Real.sqrt (rho * etaSen m) : ℂ) *
          transposeInner (g m k) (tSen m) * xRad) + nNoise k := by rfl
/-- Transpose inner product of a user channel vector $\mathbf{g}_{mk}$ with the AP communication
transmit vector $\mathbf{x}_{c,m}$. -/
theorem transposeInner_commSignalVec {M Kd N : ℕ} (rho : ℝ) (etaCom : Fin M → Fin Kd → ℝ)
    (g gHat : Fin M → Fin Kd → Fin N → ℂ) (xCom : Fin Kd → ℂ) (m : Fin M) (k : Fin Kd) :
    transposeInner (g m k) (commSignalVec rho etaCom gHat xCom m) =
      ∑ k' : Fin Kd, (Real.sqrt (rho * etaCom m k') : ℂ) *
        transposeInner (g m k) (commPrecoder (gHat m k')) * xCom k' := by
  simp only [transposeInner_def, commSignalVec_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k' _ ↦ Finset.sum_congr rfl (fun q _ ↦ ?_))
  rw [mul_comm (etaCom m k') rho]; ring
/-- Transpose inner product of a user channel vector $\mathbf{g}_{mk}$ with the AP radar probing
transmit vector $\mathbf{x}_{r,m}$. -/
theorem transposeInner_sensingSignalVec {M Kd N : ℕ} (rho : ℝ) (etaSen : Fin M → ℝ)
    (g : Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (xRad : ℂ) (m : Fin M)
    (k : Fin Kd) : transposeInner (g m k) (sensingSignalVec rho etaSen tSen xRad m) =
      (Real.sqrt (rho * etaSen m) : ℂ) * transposeInner (g m k) (tSen m) * xRad := by
  simp only [transposeInner_def, sensingSignalVec_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ ↦ ?_); rw [mul_comm (etaSen m) rho]; ring
/-- Substituting $\mathbf{x}_m = a_m \mathbf{x}_{c,m} + (1 - a_m)\mathbf{x}_{r,m}$ into the raw
received downlink signal $\sum_{m \in \mathcal{M}} \mathbf{g}_{mk}^T \mathbf{x}_m + n_k$ and
splitting the sum over $\mathcal{K}_d$ into the desired user $k$ and interfering users
$k' \in \mathcal{K}_d \setminus \{k\}$ yields `receivedSignal`. -/
theorem receivedSignalRaw_eq_receivedSignal {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (g gHat : Fin M → Fin Kd → Fin N → ℂ)
    (tSen : Fin M → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) (nNoise : Fin Kd → ℂ) (k : Fin Kd) :
    receivedSignalRaw rho a etaCom etaSen g gHat tSen xCom xRad nNoise k =
      receivedSignal rho a etaCom etaSen g gHat tSen xCom xRad nNoise k := by
  classical
  unfold receivedSignalRaw receivedSignal; congr 1
  have hPerAp : ∀ m : Fin M,
      transposeInner (g m k) (apTransmitVec a (commSignalVec rho etaCom gHat xCom)
        (sensingSignalVec rho etaSen tSen xRad) m) =
      ((a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
          transposeInner (g m k) (commPrecoder (gHat m k)) * xCom k +
        ∑ k' ∈ Finset.univ.erase k, (a m : ℂ) * (Real.sqrt (rho * etaCom m k') : ℂ) *
          transposeInner (g m k) (commPrecoder (gHat m k')) * xCom k') +
      ((1 - a m : ℝ) : ℂ) * (Real.sqrt (rho * etaSen m) : ℂ) *
        transposeInner (g m k) (tSen m) * xRad := by
    intro m
    have hAp : apTransmitVec a (commSignalVec rho etaCom gHat xCom)
        (sensingSignalVec rho etaSen tSen xRad) m =
        fun q ↦ (a m : ℂ) * commSignalVec rho etaCom gHat xCom m q +
          ((1 - a m : ℝ) : ℂ) * sensingSignalVec rho etaSen tSen xRad m q := by
      ext q; exact apTransmitVec_def a _ _ m q
    rw [hAp, transposeInner_add_right, transposeInner_mul_right, transposeInner_mul_right,
      transposeInner_commSignalVec, transposeInner_sensingSignalVec]; congr 1
    · rw [Finset.mul_sum]
      have hMul : (∑ x : Fin Kd, (a m : ℂ) * ((Real.sqrt (rho * etaCom m x) : ℂ) *
          transposeInner (g m k) (commPrecoder (gHat m x)) * xCom x)) =
          ∑ x : Fin Kd, (a m : ℂ) * (Real.sqrt (rho * etaCom m x) : ℂ) *
            transposeInner (g m k) (commPrecoder (gHat m x)) * xCom x :=
        Finset.sum_congr rfl (fun _ _ ↦ by ring)
      rw [hMul, ← Finset.add_sum_erase Finset.univ
        (fun k' ↦ (a m : ℂ) * (Real.sqrt (rho * etaCom m k') : ℂ) *
          transposeInner (g m k) (commPrecoder (gHat m k')) * xCom k') (Finset.mem_univ k)]
    · ring
  simp only [hPerAp, Finset.sum_add_distrib]

/-! ### Appendix A: Use-and-Then-Forget (UatF) Signal Decomposition -/

/-- Strength of the desired signal $\mathrm{DS}_k = \sum_{m \in \mathcal{M}} a_m
\sqrt{\rho \eta_{mk}} \, \mathbb{E}\{\mathbf{g}_{mk}^T \mathbf{t}_{mk}^{\mathrm{Com}}\}$ for
downlink user $k$. -/
noncomputable def desiredSignal {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (rho : ℝ)
    (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ)
    (k : Fin Kd) : ℂ := ∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
      (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k)))
theorem desiredSignal_def {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (rho : ℝ)
    (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ)
    (k : Fin Kd) : desiredSignal rho a etaCom g gHat k =
      ∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
        (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k))) := by rfl
/-- Beamforming gain uncertainty $\mathrm{BU}_k(\omega) = \sum_{m \in \mathcal{M}} a_m
\sqrt{\rho \eta_{mk}} \, (\mathbf{g}_{mk}(\omega)^T \mathbf{t}_{mk}^{\mathrm{Com}}(\omega) -
\mathbb{E}\{\mathbf{g}_{mk}^T \mathbf{t}_{mk}^{\mathrm{Com}}\})$ at user $k$. -/
noncomputable def beamformingUncertainty {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (rho : ℝ)
    (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ)
    (k : Fin Kd) (ω : Ω) : ℂ := ∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
      (transposeInner (g ω m k) (commPrecoder (gHat ω m k)) -
        (∫ ω', transposeInner (g ω' m k) (commPrecoder (gHat ω' m k))))
theorem beamformingUncertainty_def {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (rho : ℝ)
    (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ)
    (k : Fin Kd) (ω : Ω) : beamformingUncertainty rho a etaCom g gHat k ω =
      ∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
        (transposeInner (g ω m k) (commPrecoder (gHat ω m k)) -
          (∫ ω', transposeInner (g ω' m k) (commPrecoder (gHat ω' m k)))) := by rfl
/-- Inter-user interference coefficient $\mathrm{IUI}_{kk'} = \sum_{m \in \mathcal{M}} a_m
\sqrt{\rho \eta_{mk'}} \, \mathbf{g}_{mk}^T \mathbf{t}_{mk'}^{\mathrm{Com}}$ caused by user $k'$
at user $k$. -/
noncomputable def interUserInterference {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (g gHat : Fin M → Fin Kd → Fin N → ℂ) (k k' : Fin Kd) : ℂ :=
  ∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k') : ℂ) *
    transposeInner (g m k) (commPrecoder (gHat m k'))
theorem interUserInterference_def {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (g gHat : Fin M → Fin Kd → Fin N → ℂ) (k k' : Fin Kd) :
    interUserInterference rho a etaCom g gHat k k' =
      ∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k') : ℂ) *
        transposeInner (g m k) (commPrecoder (gHat m k')) := by rfl
/-- Sensing interference coefficient $\mathrm{IR}_k = \sum_{m \in \mathcal{M}} (1 - a_m)
\sqrt{\eta_m \rho} \, \mathbf{g}_{mk}^T \mathbf{t}_m^{\mathrm{Sen}}$ caused by S-APs at user $k$. -/
noncomputable def sensingInterference {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaSen : Fin M → ℝ) (g : Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) :
    ℂ := ∑ m : Fin M, ((1 - a m : ℝ) : ℂ) * (Real.sqrt (etaSen m * rho) : ℂ) *
      transposeInner (g m k) (tSen m)
theorem sensingInterference_def {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaSen : Fin M → ℝ) (g : Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) :
    sensingInterference rho a etaSen g tSen k =
      ∑ m : Fin M, ((1 - a m : ℝ) : ℂ) * (Real.sqrt (etaSen m * rho) : ℂ) *
        transposeInner (g m k) (tSen m) := by rfl
/-- Pointwise identity $\mathrm{DS}_k + \mathrm{BU}_k(\omega) = \sum_{m \in \mathcal{M}} a_m
\sqrt{\rho \eta_{mk}} \, \mathbf{g}_{mk}(\omega)^T \mathbf{t}_{mk}^{\mathrm{Com}}(\omega)$
recombining the deterministic mean gain and the zero-mean beamforming uncertainty. -/
theorem desiredSignal_add_beamformingUncertainty {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    (rho : ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (k : Fin Kd) (ω : Ω) :
    desiredSignal rho a etaCom g gHat k + beamformingUncertainty rho a etaCom g gHat k ω =
    ∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
      transposeInner (g ω m k) (commPrecoder (gHat ω m k)) := by
  unfold desiredSignal beamformingUncertainty; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
/-- On any probability space, the beamforming gain uncertainty $\mathrm{BU}_k$ has zero expectation
$\mathbb{E}\{\mathrm{BU}_k\} = 0$. -/
theorem integral_beamformingUncertainty_eq_zero {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M Kd N : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom : Fin M → Fin Kd → ℝ) (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (k : Fin Kd)
    (hInt : ∀ m : Fin M, Integrable (fun ω ↦
      transposeInner (g ω m k) (commPrecoder (gHat ω m k)))) :
    (∫ ω, beamformingUncertainty rho a etaCom g gHat k ω) = 0 := by
  unfold beamformingUncertainty
  have hIntTerm : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
        (transposeInner (g ω m k) (commPrecoder (gHat ω m k)) -
          (∫ ω', transposeInner (g ω' m k) (commPrecoder (gHat ω' m k))))) :=
    fun m _ ↦ ((hInt m).sub (integrable_const _)).const_mul _
  rw [integral_finsetSum Finset.univ hIntTerm]; refine Finset.sum_eq_zero (fun m _ ↦ ?_)
  rw [integral_const_mul, integral_sub (hInt m) (integrable_const _), integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self, mul_zero]
/-- Realization-wise Use-and-Then-Forget (UatF) decomposition of the downlink received signal:
$$y_k(\omega) = \mathrm{DS}_k x_{c,k}(\omega) + \mathrm{BU}_k(\omega) x_{c,k}(\omega) +
\sum_{k' \in \mathcal{K}_d \setminus \{k\}} \mathrm{IUI}_{kk'}(\omega) x_{c,k'}(\omega) +
\mathrm{IR}_k(\omega) x_r(\omega) + n_k(\omega).$$ -/
theorem receivedSignal_eq_uatf {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (rho : ℝ)
    (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ)
    (xCom : Ω → Fin Kd → ℂ) (xRad : Ω → ℂ) (nNoise : Ω → Fin Kd → ℂ) (k : Fin Kd) (ω : Ω) :
    receivedSignal rho a etaCom etaSen (g ω) (gHat ω) tSen (xCom ω) (xRad ω) (nNoise ω) k =
      desiredSignal rho a etaCom g gHat k * xCom ω k +
        beamformingUncertainty rho a etaCom g gHat k ω * xCom ω k +
        (∑ k' ∈ Finset.univ.erase k,
          interUserInterference rho a etaCom (g ω) (gHat ω) k k' * xCom ω k') +
        sensingInterference rho a etaSen (g ω) tSen k * xRad ω + nNoise ω k := by
  classical
  unfold receivedSignal
  have h1 : (∑ m : Fin M, (a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
      transposeInner (g ω m k) (commPrecoder (gHat ω m k)) * xCom ω k) =
      desiredSignal rho a etaCom g gHat k * xCom ω k +
        beamformingUncertainty rho a etaCom g gHat k ω * xCom ω k := by
    rw [← add_mul, desiredSignal_add_beamformingUncertainty, Finset.sum_mul]
  have h2 : (∑ m : Fin M, ∑ k' ∈ Finset.univ.erase k, (a m : ℂ) *
      (Real.sqrt (rho * etaCom m k') : ℂ) *
      transposeInner (g ω m k) (commPrecoder (gHat ω m k')) * xCom ω k') =
      ∑ k' ∈ Finset.univ.erase k,
        interUserInterference rho a etaCom (g ω) (gHat ω) k k' * xCom ω k' := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k' _ ↦ ?_)
    unfold interUserInterference; rw [Finset.sum_mul]
  have h3 : (∑ m : Fin M, ((1 - a m : ℝ) : ℂ) * (Real.sqrt (rho * etaSen m) : ℂ) *
      transposeInner (g ω m k) (tSen m) * xRad ω) =
      sensingInterference rho a etaSen (g ω) tSen k * xRad ω := by
    unfold sensingInterference; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_); rw [mul_comm rho (etaSen m)]
  rw [h1, h2, h3]
/-- Realization-wise equivalence between the raw physical received signal `receivedSignalRaw` and
the Use-and-Then-Forget decomposition. -/
theorem receivedSignalRaw_eq_uatf {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (rho : ℝ)
    (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ)
    (xCom : Ω → Fin Kd → ℂ) (xRad : Ω → ℂ) (nNoise : Ω → Fin Kd → ℂ) (k : Fin Kd) (ω : Ω) :
    receivedSignalRaw rho a etaCom etaSen (g ω) (gHat ω) tSen (xCom ω) (xRad ω) (nNoise ω) k =
      desiredSignal rho a etaCom g gHat k * xCom ω k +
        beamformingUncertainty rho a etaCom g gHat k ω * xCom ω k +
        (∑ k' ∈ Finset.univ.erase k,
          interUserInterference rho a etaCom (g ω) (gHat ω) k k' * xCom ω k') +
        sensingInterference rho a etaSen (g ω) tSen k * xRad ω + nNoise ω k := by
  rw [receivedSignalRaw_eq_receivedSignal, receivedSignal_eq_uatf]
/-- Use-and-Then-Forget effective downlink signal-to-interference-plus-noise ratio
$$\mathrm{SINR}_k = \frac{|\mathrm{DS}_k|^2}{\mathbb{E}\{|\mathrm{BU}_k|^2\} +
\sum_{k' \in \mathcal{K}_d \setminus \{k\}} \mathbb{E}\{|\mathrm{IUI}_{kk'}|^2\} +
\mathbb{E}\{|\mathrm{IR}_k|^2\} + 1}$$
at user $k$. -/
noncomputable def uatfSINR {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    (rho : ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) : ℝ :=
  Complex.normSq (desiredSignal rho a etaCom g gHat k) /
    ((∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω)) +
      (∑ k' ∈ Finset.univ.erase k,
        ∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) +
      (∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k)) + 1)
theorem uatfSINR_def {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    (rho : ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) :
    uatfSINR rho a etaCom etaSen g gHat tSen k =
      Complex.normSq (desiredSignal rho a etaCom g gHat k) /
        ((∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω)) +
          (∑ k' ∈ Finset.univ.erase k,
            ∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) +
          (∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k)) + 1) := by rfl
theorem uatfSINR_nonneg {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    (rho : ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) :
    0 ≤ uatfSINR rho a etaCom etaSen g gHat tSen k := by
  unfold uatfSINR; refine div_nonneg (Complex.normSq_nonneg _) ?_
  have h1 : 0 ≤ ∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω) :=
    integral_nonneg (fun _ ↦ Complex.normSq_nonneg _)
  have h2 : 0 ≤ ∑ k' ∈ Finset.univ.erase k,
      ∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k') :=
    Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ Complex.normSq_nonneg _))
  have h3 : 0 ≤ ∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k) :=
    integral_nonneg (fun _ ↦ Complex.normSq_nonneg _)
  linarith
/-- Use-and-Then-Forget achievable downlink spectral efficiency
$\mathrm{SE}_k = (1 - \frac{\tau_t}{\tau}) \log_2(1 + \mathrm{SINR}_k)$ at user $k$. -/
noncomputable def uatfSE {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    (tau tauT rho : ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) : ℝ :=
  (1 - tauT / tau) * Real.logb 2 (1 + uatfSINR rho a etaCom etaSen g gHat tSen k)
theorem uatfSE_def {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    (tau tauT rho : ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) :
    uatfSE tau tauT rho a etaCom etaSen g gHat tSen k =
      (1 - tauT / tau) * Real.logb 2 (1 + uatfSINR rho a etaCom etaSen g gHat tSen k) := by rfl
theorem uatfSE_nonneg {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} {tau tauT : ℝ} (hTau : 0 < tau)
    (hTauT : tauT ≤ tau) (rho : ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ)
    (etaSen : Fin M → ℝ) (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ)
    (k : Fin Kd) : 0 ≤ uatfSE tau tauT rho a etaCom etaSen g gHat tSen k := by
  unfold uatfSE
  have hPref : 0 ≤ 1 - tauT / tau := by rw [sub_nonneg, div_le_one hTau]; exact hTauT
  have hSinr := uatfSINR_nonneg rho a etaCom etaSen g gHat tSen k
  exact mul_nonneg hPref (Real.logb_nonneg one_lt_two (by linarith))

/-! ### Appendix A: Step-by-Step Evaluation of the Four UatF Moment Terms -/

/-- Under the MMSE channel decomposition $\mathbf{g}_{mk}(\omega) = \hat{\mathbf{g}}_{mk}(\omega) +
\tilde{\mathbf{g}}_{mk}(\omega)$, where $\mathbb{E}\{\|\hat{\mathbf{g}}_{mk}\|^2\} = N \gamma_{mk}$
and the independent zero-mean estimation error satisfies
$\mathbb{E}\{\tilde{\mathbf{g}}_{mk}^T \hat{\mathbf{g}}_{mk}^*\} = 0$, the expected effective
channel gain evaluates to $\mathbb{E}\{\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^*\} =
N \gamma_{mk}$. -/
theorem integral_transposeInner_commPrecoder_of_mmse_decomp
    {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (gamma : Fin M → Fin Kd → ℝ)
    (g gHat gTilde : Ω → Fin M → Fin Kd → Fin N → ℂ) (m : Fin M) (k : Fin Kd)
    (hDecomp : ∀ ω : Ω, g ω m k = fun q ↦ gHat ω m k q + gTilde ω m k q)
    (hIntHat : Integrable (fun ω ↦ (vecNormSq (gHat ω m k) : ℂ)))
    (hIntTilde : Integrable (fun ω ↦ transposeInner (gTilde ω m k) (commPrecoder (gHat ω m k))))
    (hExpHat : (∫ ω, (vecNormSq (gHat ω m k) : ℂ)) = ((N : ℝ) * gamma m k : ℂ))
    (hExpTilde : (∫ ω, transposeInner (gTilde ω m k) (commPrecoder (gHat ω m k))) = 0) :
    (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k))) = ((N : ℝ) * gamma m k : ℂ) := by
  have hEq : (fun ω ↦ transposeInner (g ω m k) (commPrecoder (gHat ω m k))) =
      (fun ω ↦ (vecNormSq (gHat ω m k) : ℂ) +
        transposeInner (gTilde ω m k) (commPrecoder (gHat ω m k))) := by
    ext ω; rw [hDecomp ω, transposeInner_hat_add_tilde_commPrecoder]
  rw [hEq, integral_add hIntHat hIntTilde, hExpHat, hExpTilde, add_zero]
/-- Evaluation of the desired signal strength: when $\rho \ge 0$ and
$\mathbb{E}\{\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^*\} = N \gamma_{mk}$ for all $m \in
\mathcal{M}$, the desired signal evaluates to
$$\mathrm{DS}_k = \sqrt{\rho} \sum_{m \in \mathcal{M}} a_m N \eta_{mk}^{1/2} \gamma_{mk}.$$ -/
theorem desiredSignal_eq {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    {rho : ℝ} (hRho : 0 ≤ rho) (a : Fin M → ℝ) (etaCom gamma : Fin M → Fin Kd → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (k : Fin Kd)
    (hGain : ∀ m : Fin M, (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k))) =
      ((N : ℝ) * gamma m k : ℂ)) : desiredSignal rho a etaCom g gHat k =
      ((Real.sqrt rho *
        ∑ m : Fin M, a m * (N : ℝ) * Real.sqrt (etaCom m k) * gamma m k : ℝ) : ℂ) := by
  unfold desiredSignal; simp only [hGain, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  rw [Real.sqrt_mul hRho (etaCom m k), Complex.ofReal_mul]; ring
/-- Squared modulus of the desired signal: under $\rho \ge 0$ and
$\mathbb{E}\{\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^*\} = N \gamma_{mk}$,
$$|\mathrm{DS}_k|^2 = \rho N^2 \left(\sum_{m \in \mathcal{M}} a_m \eta_{mk}^{1/2}
\gamma_{mk}\right)^2.$$ -/
theorem normSq_desiredSignal_eq {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    {rho : ℝ} (hRho : 0 ≤ rho) (a : Fin M → ℝ) (etaCom gamma : Fin M → Fin Kd → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (k : Fin Kd)
    (hGain : ∀ m : Fin M, (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k))) =
      ((N : ℝ) * gamma m k : ℂ)) : Complex.normSq (desiredSignal rho a etaCom g gHat k) =
      rho * (N : ℝ) ^ 2 * (∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k) ^ 2 := by
  rw [desiredSignal_eq hRho a etaCom gamma g gHat k hGain, Complex.normSq_ofReal]
  have hFactor : (∑ m : Fin M, a m * (N : ℝ) * Real.sqrt (etaCom m k) * gamma m k) =
      (N : ℝ) * ∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hSq : (Real.sqrt rho * ((N : ℝ) * ∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k)) *
      (Real.sqrt rho * ((N : ℝ) * ∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k)) =
      (Real.sqrt rho * Real.sqrt rho) * (N : ℝ) ^ 2 *
        (∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k) ^ 2 := by ring
  rw [hFactor, hSq, Real.mul_self_sqrt hRho]
/-- The fourth power $\|\mathbf{u}\|^4 = (\|\mathbf{u}\|^2)^2$ of the Euclidean norm of any complex
vector $\mathbf{u} \in \mathbb{C}^N$ expands as the double sum $\sum_{q, q' \in \mathrm{Fin}\,N}
|u_q|^2 |u_{q'}|^2$. -/
theorem vecNormSq_sq_eq_double_sum {N : ℕ} (u : Fin N → ℂ) :
    (vecNormSq u) ^ 2 =
      ∑ q : Fin N, ∑ q' : Fin N, Complex.normSq (u q) * Complex.normSq (u q') := by
  rw [vecNormSq_def, sq, Finset.sum_mul]; simp only [Finset.mul_sum]
/-- Fourth-moment summation identity for an $N$-dimensional circularly symmetric complex Gaussian
vector $\hat{\mathbf{g}}_{mk} \sim \mathcal{CN}(\mathbf{0}, \gamma_{mk} \mathbf{I}_N)$: because
each coordinate has fourth moment $\mathbb{E}\{|\hat{g}_{mk,q}|^4\} = 2 \gamma_{mk}^2$ and distinct
independent coordinates satisfy $\mathbb{E}\{|\hat{g}_{mk,q}|^2 |\hat{g}_{mk,q'}|^2\} =
\gamma_{mk}^2$, summing over all $(q, q') \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N$ yields
$\mathbb{E}\{\|\hat{\mathbf{g}}_{mk}\|^4\} = N(N + 1)\gamma_{mk}^2$. -/
theorem sum_fourth_moment_iid_complex_gaussian (N : ℕ) (gammaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N, if q = q' then 2 * gammaMk ^ 2 else gammaMk ^ 2) =
    (N : ℝ) * ((N : ℝ) + 1) * gammaMk ^ 2 := by
  have hSplit : ∀ q q' : Fin N,
      (if q = q' then 2 * gammaMk ^ 2 else gammaMk ^ 2) =
        gammaMk ^ 2 + (if q = q' then gammaMk ^ 2 else 0) := by
    intro q q'; split_ifs <;> ring
  simp only [hSplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
/-- Second-moment summation identity for the cross-term $\mathbb{E}\{|\tilde{\mathbf{g}}_{mk}^T
\hat{\mathbf{g}}_{mk}^*|^2\}$: when $\hat{\mathbf{g}}_{mk} \sim \mathcal{CN}(\mathbf{0},
\gamma_{mk} \mathbf{I}_N)$ and $\tilde{\mathbf{g}}_{mk} \sim \mathcal{CN}(\mathbf{0}, (\beta_{mk} -
\gamma_{mk}) \mathbf{I}_N)$ are independent, summing the per-antenna product variance
$\gamma_{mk}(\beta_{mk} - \gamma_{mk})$ over $N$ antennas yields $N \gamma_{mk}(\beta_{mk} -
\gamma_{mk})$. -/
theorem sum_tilde_hat_second_moment_isotropic (N : ℕ) (gammaMk betaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N, if q = q' then gammaMk * (betaMk - gammaMk) else 0) =
    (N : ℝ) * gammaMk * (betaMk - gammaMk) := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring
/-- Per-AP variance cancellation identity in the derivation of $\mathbb{E}\{|\mathrm{BU}_k|^2\}$:
combining $\mathbb{E}\{|\tilde{\mathbf{g}}_{mk}^T \hat{\mathbf{g}}_{mk}^*|^2\} = N \gamma_{mk}
(\beta_{mk} - \gamma_{mk})$ and $\mathbb{E}\{\|\hat{\mathbf{g}}_{mk}\|^4\} = N(N + 1)\gamma_{mk}^2$
and subtracting $|\mathbb{E}\{\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^*\}|^2 = N^2 \gamma_{mk}^2$
yields $N \gamma_{mk} \beta_{mk}$. -/
theorem gaussian_bu_single_ap_var_identity (N : ℕ) (gammaMk betaMk : ℝ) :
    (N : ℝ) * gammaMk * (betaMk - gammaMk) +
      (N : ℝ) * ((N : ℝ) + 1) * gammaMk ^ 2 - (N : ℝ) ^ 2 * gammaMk ^ 2 =
    (N : ℝ) * gammaMk * betaMk := by ring
/-- Combining the fourth-moment sum `sum_fourth_moment_iid_complex_gaussian` and the error cross
moment sum `sum_tilde_hat_second_moment_isotropic` minus $(N \gamma_{mk})^2$ directly produces the
per-AP beamforming uncertainty variance $N \gamma_{mk} \beta_{mk}$. -/
theorem single_ap_bu_variance_eq (N : ℕ) (gammaMk betaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N, if q = q' then gammaMk * (betaMk - gammaMk) else 0) +
      (∑ q : Fin N, ∑ q' : Fin N, if q = q' then 2 * gammaMk ^ 2 else gammaMk ^ 2) -
      ((N : ℝ) * gammaMk) ^ 2 = (N : ℝ) * gammaMk * betaMk := by
  rw [sum_tilde_hat_second_moment_isotropic, sum_fourth_moment_iid_complex_gaussian]; ring
/-- Under binary AP mode selection $a_m \in \{0, 1\}$, $\rho \ge 0$, and $\eta_{mk} \ge 0$, the
squared modulus of the $m$-th AP's summand in $\mathrm{BU}_k$ simplifies via $a_m^2 = a_m$ to
$a_m \rho \eta_{mk} |z|^2$. -/
theorem normSq_single_ap_bu_term_of_isBinaryMode {M Kd : ℕ} {rho : ℝ} (hRho : 0 ≤ rho)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) {etaCom : Fin M → Fin Kd → ℝ}
    (m : Fin M) (k : Fin Kd) (hEta : 0 ≤ etaCom m k) (z : ℂ) :
    Complex.normSq ((a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) * z) =
      rho * a m * etaCom m k * Complex.normSq z := by
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    ha.mul_self_eq m, Real.mul_self_sqrt (mul_nonneg hRho hEta)]; ring
/-- Closed-form variance of the beamforming gain uncertainty $\mathrm{BU}_k$: under binary AP
operation mode selection $a_m \in \{0, 1\}$, $\rho \ge 0$, $\eta_{mk} \ge 0$, uncorrelated AP
channels, and per-AP centered variance $\mathbb{E}\{|\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^* -
\mathbb{E}\{\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^*\}|^2\} = N \gamma_{mk} \beta_{mk}$,
$$\mathbb{E}\{|\mathrm{BU}_k|^2\} = \rho N \sum_{m \in \mathcal{M}} a_m \eta_{mk} \gamma_{mk}
\beta_{mk}.$$ -/
theorem integral_normSq_beamformingUncertainty_eq {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    {rho : ℝ} (hRho : 0 ≤ rho) {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {etaCom : Fin M → Fin Kd → ℝ} (gamma beta : Fin M → Fin Kd → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (k : Fin Kd) (hEta : ∀ m : Fin M, 0 ≤ etaCom m k)
    (hUncorr : (∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω)) =
      ∑ m : Fin M, ∫ ω, Complex.normSq ((a m : ℂ) * (Real.sqrt (rho * etaCom m k) : ℂ) *
        (transposeInner (g ω m k) (commPrecoder (gHat ω m k)) -
          (∫ ω', transposeInner (g ω' m k) (commPrecoder (gHat ω' m k))))))
    (hPerAp : ∀ m : Fin M, (∫ ω, Complex.normSq
      (transposeInner (g ω m k) (commPrecoder (gHat ω m k)) -
        (∫ ω', transposeInner (g ω' m k) (commPrecoder (gHat ω' m k))))) =
      (N : ℝ) * gamma m k * beta m k) :
    (∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω)) =
      rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k * gamma m k * beta m k := by
  rw [hUncorr, Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  simp only [normSq_single_ap_bu_term_of_isBinaryMode hRho ha m k (hEta m),
    integral_const_mul, hPerAp m]; ring
/-- Second-moment summation identity for inter-user interference: for $k' \ne k$, the channel
$\mathbf{g}_{mk} \sim \mathcal{CN}(\mathbf{0}, \beta_{mk} \mathbf{I}_N)$ and the precoder estimate
$\hat{\mathbf{g}}_{mk'} \sim \mathcal{CN}(\mathbf{0}, \gamma_{mk'} \mathbf{I}_N)$ are independent,
so summing the per-antenna variance $\gamma_{mk'} \beta_{mk}$ over $N$ antennas yields
$\mathbb{E}\{|\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk'}^*|^2\} = N \gamma_{mk'} \beta_{mk}$. -/
theorem sum_iui_second_moment_isotropic (N : ℕ) (gammaMk' betaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N, if q = q' then gammaMk' * betaMk else 0) =
    (N : ℝ) * gammaMk' * betaMk := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring
/-- Closed-form variance of the inter-user interference $\mathrm{IUI}_{kk'}$: under binary AP
operation mode selection $a_m \in \{0, 1\}$, $\rho \ge 0$, $\eta_{mk'} \ge 0$, uncorrelated AP
channels, and per-AP second moment $\mathbb{E}\{|\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk'}^*|^2\} =
N \gamma_{mk'} \beta_{mk}$,
$$\mathbb{E}\{|\mathrm{IUI}_{kk'}|^2\} = \rho N \sum_{m \in \mathcal{M}} a_m \eta_{mk'}
\gamma_{mk'} \beta_{mk}.$$ -/
theorem integral_normSq_interUserInterference_eq {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    {rho : ℝ} (hRho : 0 ≤ rho) {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {etaCom : Fin M → Fin Kd → ℝ} (gamma beta : Fin M → Fin Kd → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (k k' : Fin Kd) (hEta : ∀ m : Fin M, 0 ≤ etaCom m k')
    (hUncorr : (∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) =
      ∑ m : Fin M, ∫ ω, Complex.normSq ((a m : ℂ) * (Real.sqrt (rho * etaCom m k') : ℂ) *
        transposeInner (g ω m k) (commPrecoder (gHat ω m k'))))
    (hPerAp : ∀ m : Fin M,
      (∫ ω, Complex.normSq (transposeInner (g ω m k) (commPrecoder (gHat ω m k')))) =
      (N : ℝ) * gamma m k' * beta m k) :
    (∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) =
      rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k' * gamma m k' * beta m k := by
  rw [hUncorr, Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  simp only [normSq_single_ap_bu_term_of_isBinaryMode hRho ha m k' (hEta m),
    integral_const_mul, hPerAp m]; ring
/-- Combining the beamforming uncertainty variance $\mathbb{E}\{|\mathrm{BU}_k|^2\}$ for user $k$
with the sum of inter-user interference variances $\sum_{k' \in \mathcal{K}_d \setminus \{k\}}
\mathbb{E}\{|\mathrm{IUI}_{kk'}|^2\}$ yields the full double sum over all users $k' \in
\mathcal{K}_d$ in the denominator of the closed-form SINR. -/
theorem bu_add_sum_iui_eq_total_comm_interference {M Kd : ℕ} (N : ℕ) (rho : ℝ)
    (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (k : Fin Kd) :
    rho * (N : ℝ) * (∑ m : Fin M, a m * etaCom m k * gamma m k * beta m k) +
      (∑ k' ∈ Finset.univ.erase k,
        rho * (N : ℝ) * (∑ m : Fin M, a m * etaCom m k' * gamma m k' * beta m k)) =
    rho * (N : ℝ) * (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) := by
  classical
  rw [← Finset.mul_sum, ← mul_add, Finset.sum_comm]; congr 1
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  exact Finset.add_sum_erase Finset.univ
    (fun k' ↦ a m * etaCom m k' * gamma m k' * beta m k) (Finset.mem_univ k)
/-- Isotropic channel covariance identity for the transpose inner product $|\mathbf{g}_{mk}^T
\mathbf{t}|^2$: when $\mathbb{E}\{g_{mk,q}^* g_{mk,q'}\} = \beta_{mk} \delta_{q, q'}$, the expected
squared projection $\sum_{q, q'} t_q^* t_{q'} \beta_{mk} \delta_{q, q'}$ equals $\beta_{mk}
\|\mathbf{t}\|^2$. -/
theorem sum_transpose_quad_isotropic_eq_mul_vecNormSq {N : ℕ} (t : Fin N → ℂ) (betaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N, star (t q) * t q' * (if q = q' then (betaMk : ℂ) else 0)) =
    (betaMk : ℂ) * (vecNormSq t : ℂ) :=
  sum_hermitian_quad_isotropic_eq_mul_vecNormSq t betaMk
/-- For any unit-norm sensing beamformer $\|\mathbf{t}_m^{\mathrm{Sen}}\|^2 = 1$, the expected
squared projection $\mathbb{E}\{|\mathbf{g}_{mk}^T \mathbf{t}_m^{\mathrm{Sen}}|^2\}$ under isotropic
channel covariance $\beta_{mk} \mathbf{I}_N$ evaluates to $\beta_{mk}$. -/
theorem sum_transpose_quad_isotropic_of_unit {N : ℕ} {t : Fin N → ℂ} (ht : vecNormSq t = 1)
    (betaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N, star (t q) * t q' * (if q = q' then (betaMk : ℂ) else 0)) =
      (betaMk : ℂ) :=
  sum_hermitian_quad_isotropic_of_unit ht betaMk
/-- Specializing `sum_transpose_quad_isotropic_of_unit` to the LOS conjugate sensing beamformer
$\mathbf{t}_m^{\mathrm{Sen}} = \mathbf{a}_N(\phi_{m,t}^a, \phi_{m,t}^e)$ for $N > 0$ yields
$\mathbb{E}\{|\mathbf{g}_{mk}^T \mathbf{t}_m^{\mathrm{Sen}}|^2\} = \beta_{mk}$. -/
theorem sum_transpose_quad_isotropic_sensingBeamformer {M N : ℕ} (hN : 0 < N)
    (d lam : ℝ) (phiA phiE : Fin M → ℝ) (m : Fin M) (betaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N, star (sensingBeamformer M N d lam phiA phiE m q) *
      sensingBeamformer M N d lam phiA phiE m q' * (if q = q' then (betaMk : ℂ) else 0)) =
      (betaMk : ℂ) :=
  sum_transpose_quad_isotropic_of_unit (vecNormSq_sensingBeamformer hN d lam phiA phiE m) betaMk
/-- Entry $(q, q')$ of the sensing beamformer rank-one outer product matrix
$\mathbf{t}_m^{\mathrm{Sen}} (\mathbf{t}_m^{\mathrm{Sen}})^H$. -/
noncomputable def sensingOuterProd (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    (m : Fin M) (q q' : Fin N) : ℂ :=
  sensingBeamformer M N d lam phiA phiE m q * star (sensingBeamformer M N d lam phiA phiE m q')
theorem sensingOuterProd_def (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    (m : Fin M) (q q' : Fin N) : sensingOuterProd M N d lam phiA phiE m q q' =
      sensingBeamformer M N d lam phiA phiE m q *
        star (sensingBeamformer M N d lam phiA phiE m q') := by rfl
/-- Every diagonal entry $(q, q)$ of $\mathbf{t}_m^{\mathrm{Sen}} (\mathbf{t}_m^{\mathrm{Sen}})^H$
equals $1 / N$ for $N > 0$, matching the diagonal of $\frac{1}{N} \mathbf{I}_N$. -/
@[simp] theorem sensingOuterProd_diag {M N : ℕ} (hN : 0 < N) (d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (m : Fin M) (q : Fin N) :
    sensingOuterProd M N d lam phiA phiE m q q = (1 / (N : ℝ) : ℂ) := by
  unfold sensingOuterProd
  rw [sensingBeamformer_apply, Complex.star_def, Complex.mul_conj,
    normSq_losArrayResponse_apply hN]; push_cast; rfl
/-- The trace $\sum_{q=0}^{N-1} (\mathbf{t}_m^{\mathrm{Sen}} (\mathbf{t}_m^{\mathrm{Sen}})^H)_{q,q}$
of the sensing beamformer outer product equals $1$ for $N > 0$. -/
theorem trace_sensingOuterProd {M N : ℕ} (hN : 0 < N) (d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (m : Fin M) :
    (∑ q : Fin N, sensingOuterProd M N d lam phiA phiE m q q) = 1 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [sensingOuterProd_diag hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; exact mul_one_div_cancel hNne
/-- Every entry $(q, q')$ of $\mathbf{t}_m^{\mathrm{Sen}} (\mathbf{t}_m^{\mathrm{Sen}})^H$ (both
diagonal and off-diagonal) has squared modulus $1 / N^2$ for $N > 0$. Because the isotropic channel
covariance $\mathbb{E}\{\mathbf{g}_{mk}^* \mathbf{g}_{mk}^T\} = \beta_{mk} \mathbf{I}_N$ is
diagonal, only the diagonal entries $(q, q)$ of weight $1 / N$ contribute to
$\mathbb{E}\{|\mathbf{g}_{mk}^T \mathbf{t}_m^{\mathrm{Sen}}|^2\} = \beta_{mk}$. -/
theorem normSq_sensingOuterProd {M N : ℕ} (hN : 0 < N) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    (m : Fin M) (q q' : Fin N) :
    Complex.normSq (sensingOuterProd M N d lam phiA phiE m q q') = 1 / ((N : ℝ) ^ 2) := by
  unfold sensingOuterProd
  rw [sensingBeamformer_apply, sensingBeamformer_apply, Complex.normSq_mul, Complex.star_def,
    Complex.normSq_conj, normSq_losArrayResponse_apply hN, normSq_losArrayResponse_apply hN]; ring
/-- Under binary AP mode selection $a_m \in \{0, 1\}$, $\rho \ge 0$, and $\eta_m \ge 0$, the
squared modulus of the $m$-th AP's summand in $\mathrm{IR}_k$ simplifies via $(1 - a_m)^2 = 1 - a_m$
to $\rho (1 - a_m) \eta_m |z|^2$. -/
theorem normSq_single_ap_ir_term_of_isBinaryMode {M : ℕ} {rho : ℝ} (hRho : 0 ≤ rho)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) {etaSen : Fin M → ℝ} (m : Fin M) (hEta : 0 ≤ etaSen m)
    (z : ℂ) : Complex.normSq (((1 - a m : ℝ) : ℂ) * (Real.sqrt (etaSen m * rho) : ℂ) * z) =
      rho * (1 - a m) * etaSen m * Complex.normSq z := by
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    ha.one_sub_mul_self_eq m, Real.mul_self_sqrt (mul_nonneg hEta hRho)]; ring
/-- Closed-form variance of the sensing interference $\mathrm{IR}_k$: under binary AP operation
mode selection $a_m \in \{0, 1\}$, $\rho \ge 0$, $\eta_m \ge 0$, uncorrelated AP channels, and
per-AP second moment $\mathbb{E}\{|\mathbf{g}_{mk}^T \mathbf{t}_m^{\mathrm{Sen}}|^2\} = \beta_{mk}$,
$\mathbb{E}\{|\mathrm{IR}_k|^2\} = \rho \sum_{m \in \mathcal{M}} (1 - a_m) \eta_m \beta_{mk}$. -/
theorem integral_normSq_sensingInterference_eq {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    {rho : ℝ} (hRho : 0 ≤ rho) {a : Fin M → ℝ} (ha : IsBinaryMode a) {etaSen : Fin M → ℝ}
    (beta : Fin M → Fin Kd → ℝ) (g : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ)
    (k : Fin Kd) (hEtaSen : ∀ m : Fin M, 0 ≤ etaSen m)
    (hUncorr : (∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k)) =
      ∑ m : Fin M, ∫ ω, Complex.normSq (((1 - a m : ℝ) : ℂ) * (Real.sqrt (etaSen m * rho) : ℂ) *
        transposeInner (g ω m k) (tSen m)))
    (hPerAp : ∀ m : Fin M, (∫ ω, Complex.normSq (transposeInner (g ω m k) (tSen m))) = beta m k) :
    (∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k)) =
      rho * ∑ m : Fin M, (1 - a m) * etaSen m * beta m k := by
  rw [hUncorr, Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  simp only [normSq_single_ap_ir_term_of_isBinaryMode hRho ha m (hEtaSen m),
    integral_const_mul, hPerAp m]; ring

/-! ### Proposition 2: Closed-Form Downlink SINR and Spectral Efficiency -/

/-- Substituting the evaluated moments of $\mathrm{DS}_k$, $\mathrm{BU}_k$, $\mathrm{IUI}_{kk'}$,
and $\mathrm{IR}_k$ into the Use-and-Then-Forget SINR ratio `uatfSINR` yields `downlinkSINR`. -/
theorem uatfSINR_eq_downlinkSINR {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} {rho : ℝ}
    (hRho : 0 ≤ rho) (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd)
    (hGain : ∀ m : Fin M, (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k))) =
      ((N : ℝ) * gamma m k : ℂ))
    (hBU : (∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω)) =
      rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k * gamma m k * beta m k)
    (hIUI : ∀ k' ∈ Finset.univ.erase k,
      (∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) =
        rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k' * gamma m k' * beta m k)
    (hIR : (∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k)) =
      rho * ∑ m : Fin M, (1 - a m) * etaSen m * beta m k) :
    uatfSINR rho a etaCom etaSen g gHat tSen k =
      downlinkSINR N rho a etaCom gamma beta etaSen k := by
  rw [uatfSINR_def, downlinkSINR_def,
    normSq_desiredSignal_eq hRho a etaCom gamma g gHat k hGain, hBU, hIR]
  congr 1; congr 1; congr 1
  have hSumIUI : (∑ k' ∈ Finset.univ.erase k,
      ∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) =
      ∑ k' ∈ Finset.univ.erase k,
        rho * (N : ℝ) * (∑ m : Fin M, a m * etaCom m k' * gamma m k' * beta m k) :=
    Finset.sum_congr rfl (fun k' hk' ↦ hIUI k' hk')
  rw [hSumIUI, bu_add_sum_iui_eq_total_comm_interference]
/-- Substituting the evaluated UatF moments into `uatfSE` yields `downlinkSE` of user $k$. -/
theorem uatfSE_eq_downlinkSE {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (tau tauT : ℝ) {rho : ℝ}
    (hRho : 0 ≤ rho) (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ)
    (g gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd)
    (hGain : ∀ m : Fin M, (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k))) =
      ((N : ℝ) * gamma m k : ℂ))
    (hBU : (∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω)) =
      rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k * gamma m k * beta m k)
    (hIUI : ∀ k' ∈ Finset.univ.erase k,
      (∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) =
        rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k' * gamma m k' * beta m k)
    (hIR : (∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k)) =
      rho * ∑ m : Fin M, (1 - a m) * etaSen m * beta m k) :
    uatfSE tau tauT rho a etaCom etaSen g gHat tSen k =
      downlinkSE N tau tauT rho a etaCom gamma beta etaSen k := by
  rw [uatfSE_def, downlinkSE_def,
    uatfSINR_eq_downlinkSINR hRho a etaCom gamma beta etaSen g gHat tSen k hGain hBU hIUI hIR]
/-- Channel moment model on a measure space $\Omega$ capturing the statistical channel properties
evaluated in Appendix A for downlink user $k$: expected effective channel gains
$\mathbb{E}\{\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^*\} = N \gamma_{mk}$, beamforming uncertainty
variance $\mathbb{E}\{|\mathrm{BU}_k|^2\}$, inter-user interference variances
$\mathbb{E}\{|\mathrm{IUI}_{kk'}|^2\}$ for $k' \ne k$, and sensing interference variance
$\mathbb{E}\{|\mathrm{IR}_k|^2\}$. -/
structure DownlinkChannelMomentModel (Ω : Type*) [MeasureSpace Ω] (M Kd N : ℕ)
    (rho : ℝ) (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ)
    (etaSen : Fin M → ℝ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) where
  /-- Random realization of the physical downlink channels $\mathbf{g}_{mk}(\omega)$. -/
  g : Ω → Fin M → Fin Kd → Fin N → ℂ
  /-- Random realization of the MMSE channel estimates $\hat{\mathbf{g}}_{mk}(\omega)$. -/
  gHat : Ω → Fin M → Fin Kd → Fin N → ℂ
  /-- Expected effective channel gain $\mathbb{E}\{\mathbf{g}_{mk}^T \hat{\mathbf{g}}_{mk}^*\} =
  N \gamma_{mk}$ at AP $m$ for user $k$. -/
  integral_effectiveGain : ∀ m : Fin M,
    (∫ ω, transposeInner (g ω m k) (commPrecoder (gHat ω m k))) = ((N : ℝ) * gamma m k : ℂ)
  /-- Expected beamforming uncertainty variance $\mathbb{E}\{|\mathrm{BU}_k|^2\}$. -/
  integral_bu : (∫ ω, Complex.normSq (beamformingUncertainty rho a etaCom g gHat k ω)) =
    rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k * gamma m k * beta m k
  /-- Expected inter-user interference variance $\mathbb{E}\{|\mathrm{IUI}_{kk'}|^2\}$ for
  $k' \in \mathcal{K}_d \setminus \{k\}$. -/
  integral_iui : ∀ k' ∈ Finset.univ.erase k,
    (∫ ω, Complex.normSq (interUserInterference rho a etaCom (g ω) (gHat ω) k k')) =
      rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k' * gamma m k' * beta m k
  /-- Expected sensing interference variance $\mathbb{E}\{|\mathrm{IR}_k|^2\}$. -/
  integral_ir : (∫ ω, Complex.normSq (sensingInterference rho a etaSen (g ω) tSen k)) =
    rho * ∑ m : Fin M, (1 - a m) * etaSen m * beta m k

section DownlinkChannelMomentModel
variable {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} {rho : ℝ} {a : Fin M → ℝ}
  {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ} {tSen : Fin M → Fin N → ℂ}
  {k : Fin Kd} (model : DownlinkChannelMomentModel Ω M Kd N rho a etaCom gamma beta etaSen tSen k)
/-- In any `DownlinkChannelMomentModel`, $\mathrm{DS}_k = \sqrt{\rho} \sum_{m \in \mathcal{M}} a_m
N \eta_{mk}^{1/2} \gamma_{mk}$. -/
theorem DownlinkChannelMomentModel.desiredSignal_eq (hRho : 0 ≤ rho) :
    desiredSignal rho a etaCom model.g model.gHat k =
      ((Real.sqrt rho *
        ∑ m : Fin M, a m * (N : ℝ) * Real.sqrt (etaCom m k) * gamma m k : ℝ) : ℂ) :=
  Papers.arxiv_2310_09032.desiredSignal_eq hRho a etaCom gamma model.g model.gHat k
    model.integral_effectiveGain
/-- In any `DownlinkChannelMomentModel`, $|\mathrm{DS}_k|^2 = \rho N^2 (\sum_{m \in \mathcal{M}}
a_m \eta_{mk}^{1/2} \gamma_{mk})^2$. -/
theorem DownlinkChannelMomentModel.normSq_desiredSignal_eq (hRho : 0 ≤ rho) :
    Complex.normSq (desiredSignal rho a etaCom model.g model.gHat k) =
      rho * (N : ℝ) ^ 2 * (∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k) ^ 2 :=
  Papers.arxiv_2310_09032.normSq_desiredSignal_eq hRho a etaCom gamma model.g model.gHat k
    model.integral_effectiveGain
/-- In any `DownlinkChannelMomentModel`, the Use-and-Then-Forget effective SINR equals the
closed-form `downlinkSINR`. -/
theorem DownlinkChannelMomentModel.uatfSINR_eq_downlinkSINR (hRho : 0 ≤ rho) :
    uatfSINR rho a etaCom etaSen model.g model.gHat tSen k =
      downlinkSINR N rho a etaCom gamma beta etaSen k :=
  Papers.arxiv_2310_09032.uatfSINR_eq_downlinkSINR hRho a etaCom gamma beta etaSen
    model.g model.gHat tSen k model.integral_effectiveGain model.integral_bu
    model.integral_iui model.integral_ir
/-- In any `DownlinkChannelMomentModel`, the Use-and-Then-Forget achievable spectral efficiency
equals the closed-form `downlinkSE`. -/
theorem DownlinkChannelMomentModel.uatfSE_eq_downlinkSE (tau tauT : ℝ) (hRho : 0 ≤ rho) :
    uatfSE tau tauT rho a etaCom etaSen model.g model.gHat tSen k =
      downlinkSE N tau tauT rho a etaCom gamma beta etaSen k :=
  Papers.arxiv_2310_09032.uatfSE_eq_downlinkSE tau tauT hRho a etaCom gamma beta etaSen
    model.g model.gHat tSen k model.integral_effectiveGain model.integral_bu
    model.integral_iui model.integral_ir
end DownlinkChannelMomentModel

/-! ### Non-Vacuity: Concrete Probability Space and `DownlinkChannelMomentModel` Instances -/

/-- Canonical uniform two-point probability measure on `Bool`, used to witness non-vacuity of
`DownlinkChannelMomentModel` with both nonzero mean gain $\mathrm{DS}_k$ and nonzero centered
beamforming uncertainty variance $\mathbb{E}\{|\mathrm{BU}_k|^2\}$. -/
noncomputable instance : MeasureSpace Bool :=
  ⟨(2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false⟩
private theorem integral_bool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    (∫ ω : Bool, f ω) = (2⁻¹ : ℝ) • f true + (2⁻¹ : ℝ) • f false := by
  change (∫ ω, f ω ∂((2⁻¹ : ENNReal) • Measure.dirac true +
    (2⁻¹ : ENNReal) • Measure.dirac false)) = _
  have h1 : Integrable f ((2⁻¹ : ENNReal) • Measure.dirac true) :=
    ((integrable_const (f true)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
  have h2 : Integrable f ((2⁻¹ : ENNReal) • Measure.dirac false) :=
    ((integrable_const (f false)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
private theorem integral_bool_const (c : ℝ) : (∫ _ : Bool, c) = c := by
  rw [integral_bool, smul_eq_mul]; ring
/-- For any vector $\mathbf{t} \in \mathbb{C}^N$, the transpose inner product of its entrywise
complex conjugate $\mathbf{t}^*$ with $\mathbf{t}$ equals the complex cast of $\|\mathbf{t}\|^2$. -/
theorem transposeInner_star_self_eq_vecNormSq {N : ℕ} (t : Fin N → ℂ) :
    transposeInner (fun q ↦ star (t q)) t = (vecNormSq t : ℂ) := by
  rw [← hermitianInner_self_eq_vecNormSq, transposeInner_def, hermitianInner_def]
private noncomputable def canonicalG {M Kd N : ℕ} (beta : Fin M → Fin Kd → ℝ)
    (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) (_ : Bool) (m : Fin M) (_ : Fin Kd) (q : Fin N) : ℂ :=
  (Real.sqrt (beta m k) : ℂ) * star (tSen m q)
private noncomputable def canonicalGHatCoeff {M Kd : ℕ} (N : ℕ)
    (gamma beta : Fin M → Fin Kd → ℝ) (k : Fin Kd) (ω : Bool) (m : Fin M) (k' : Fin Kd) : ℝ :=
  if k' = k then
    (N : ℝ) * gamma m k + (if ω then 1 else -1) * Real.sqrt ((N : ℝ) * gamma m k * beta m k)
  else Real.sqrt ((N : ℝ) * gamma m k' * beta m k)
private noncomputable def canonicalGHat {M Kd N : ℕ} (gamma beta : Fin M → Fin Kd → ℝ)
    (tSen : Fin M → Fin N → ℂ) (k : Fin Kd) (ω : Bool) (m : Fin M) (k' : Fin Kd) (q : Fin N) : ℂ :=
  ((canonicalGHatCoeff N gamma beta k ω m k' / Real.sqrt (beta m k) : ℝ) : ℂ) * star (tSen m q)
private theorem transposeInner_canonicalG_commPrecoder_canonicalGHat {M Kd N : ℕ}
    (gamma beta : Fin M → Fin Kd → ℝ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd)
    (htSen : ∀ m : Fin M, vecNormSq (tSen m) = 1) (hBetaPos : ∀ m : Fin M, 0 < beta m k)
    (ω : Bool) (m : Fin M) (k' : Fin Kd) :
    transposeInner (canonicalG beta tSen k ω m k)
      (commPrecoder (canonicalGHat gamma beta tSen k ω m k')) =
    (canonicalGHatCoeff N gamma beta k ω m k' : ℂ) := by
  have hSqrtNe : Real.sqrt (beta m k) ≠ 0 := Real.sqrt_ne_zero'.mpr (hBetaPos m)
  have hPrec : commPrecoder (canonicalGHat gamma beta tSen k ω m k') = fun q : Fin N ↦
      ((canonicalGHatCoeff N gamma beta k ω m k' / Real.sqrt (beta m k) : ℝ) : ℂ) * tSen m q := by
    ext q; simp [canonicalGHat, commPrecoder_apply]
  unfold canonicalG
  rw [hPrec, transposeInner_mul_left, transposeInner_mul_right,
    transposeInner_star_self_eq_vecNormSq, htSen m, Complex.ofReal_one, mul_one,
    ← Complex.ofReal_mul, mul_div_cancel₀ _ hSqrtNe]
private theorem integral_canonicalG_commPrecoder_canonicalGHat {M Kd N : ℕ}
    (gamma beta : Fin M → Fin Kd → ℝ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd)
    (htSen : ∀ m : Fin M, vecNormSq (tSen m) = 1) (hBetaPos : ∀ m : Fin M, 0 < beta m k)
    (m : Fin M) : (∫ ω : Bool, transposeInner (canonicalG beta tSen k ω m k)
      (commPrecoder (canonicalGHat gamma beta tSen k ω m k))) =
      (((N : ℝ) * gamma m k : ℝ) : ℂ) := by
  simp only [transposeInner_canonicalG_commPrecoder_canonicalGHat gamma beta tSen k htSen
    hBetaPos _ m k, canonicalGHatCoeff, ↓reduceIte]
  rw [integral_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_one]; ring
/-- Concrete non-vacuous construction of `DownlinkChannelMomentModel` on `Bool` equipped with the
uniform two-point probability measure for arbitrary dimensions $M, K_d, N$, any unit-norm sensing
beamformer $\mathbf{t}_m^{\mathrm{Sen}}$, and positive large-scale fading $\beta_{mk} > 0$. -/
noncomputable def canonicalDownlinkChannelMomentModel {M Kd N : ℕ}
    (rho : ℝ) (a : Fin M → ℝ) (etaCom gamma beta : Fin M → Fin Kd → ℝ)
    (etaSen : Fin M → ℝ) (tSen : Fin M → Fin N → ℂ) (k : Fin Kd)
    (htSen : ∀ m : Fin M, vecNormSq (tSen m) = 1) (hBetaPos : ∀ m : Fin M, 0 < beta m k)
    (hOrthBU : (∑ m : Fin M, a m * Real.sqrt (rho * etaCom m k) *
      Real.sqrt ((N : ℝ) * gamma m k * beta m k)) ^ 2 =
      rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k * gamma m k * beta m k)
    (hOrthIUI : ∀ k' ∈ Finset.univ.erase k, (∑ m : Fin M, a m * Real.sqrt (rho * etaCom m k') *
      Real.sqrt ((N : ℝ) * gamma m k' * beta m k)) ^ 2 =
      rho * (N : ℝ) * ∑ m : Fin M, a m * etaCom m k' * gamma m k' * beta m k)
    (hOrthIR : (∑ m : Fin M, (1 - a m) * Real.sqrt (etaSen m * rho) * Real.sqrt (beta m k)) ^ 2 =
      rho * ∑ m : Fin M, (1 - a m) * etaSen m * beta m k) :
    DownlinkChannelMomentModel Bool M Kd N rho a etaCom gamma beta etaSen tSen k where
  g := canonicalG beta tSen k
  gHat := canonicalGHat gamma beta tSen k
  integral_effectiveGain := by
    intro m; rw [integral_canonicalG_commPrecoder_canonicalGHat gamma beta tSen k htSen hBetaPos m]
    push_cast; rfl
  integral_bu := by
    have hBU : ∀ ω : Bool, Complex.normSq (beamformingUncertainty rho a etaCom
        (canonicalG beta tSen k) (canonicalGHat gamma beta tSen k) k ω) =
        (∑ m : Fin M, a m * Real.sqrt (rho * etaCom m k) *
          Real.sqrt ((N : ℝ) * gamma m k * beta m k)) ^ 2 := by
      intro ω; unfold beamformingUncertainty
      simp only [integral_canonicalG_commPrecoder_canonicalGHat gamma beta tSen k htSen hBetaPos,
        transposeInner_canonicalG_commPrecoder_canonicalGHat gamma beta tSen k htSen hBetaPos ω _ k,
        canonicalGHatCoeff, ↓reduceIte]
      have hSub : ∀ m : Fin M, (((N : ℝ) * gamma m k +
          (if ω then 1 else -1) * Real.sqrt ((N : ℝ) * gamma m k * beta m k) : ℝ) : ℂ) -
          (((N : ℝ) * gamma m k : ℝ) : ℂ) =
          (((if ω then 1 else -1) * Real.sqrt ((N : ℝ) * gamma m k * beta m k) : ℝ) : ℂ) := by
        intro m; push_cast; ring
      simp only [hSub, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.normSq_ofReal, ← sq]
      cases ω <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      simp only [mul_neg, Finset.sum_neg_distrib, neg_sq]
    simp only [hBU, integral_bool_const, hOrthBU]
  integral_iui := by
    intro k' hk'; have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
    have hIUI : ∀ ω : Bool, Complex.normSq (interUserInterference rho a etaCom
        (canonicalG beta tSen k ω) (canonicalGHat gamma beta tSen k ω) k k') =
        (∑ m : Fin M, a m * Real.sqrt (rho * etaCom m k') *
          Real.sqrt ((N : ℝ) * gamma m k' * beta m k)) ^ 2 := by
      intro ω; unfold interUserInterference
      simp only [transposeInner_canonicalG_commPrecoder_canonicalGHat gamma beta tSen k htSen
        hBetaPos ω _ k', canonicalGHatCoeff, hne, ↓reduceIte, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Complex.normSq_ofReal, ← sq]
    simp only [hIUI, integral_bool_const, hOrthIUI k' hk']
  integral_ir := by
    have hPoint : ∀ (ω : Bool) (m : Fin M),
        transposeInner (canonicalG beta tSen k ω m k) (tSen m) = (Real.sqrt (beta m k) : ℂ) := by
      intro ω m; unfold canonicalG
      rw [transposeInner_mul_left, transposeInner_star_self_eq_vecNormSq, htSen m,
        Complex.ofReal_one, mul_one]
    have hIR : ∀ ω : Bool,
        Complex.normSq (sensingInterference rho a etaSen (canonicalG beta tSen k ω) tSen k) =
        (∑ m : Fin M, (1 - a m) * Real.sqrt (etaSen m * rho) * Real.sqrt (beta m k)) ^ 2 := by
      intro ω; unfold sensingInterference
      simp only [hPoint ω, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.normSq_ofReal, ← sq]
    simp only [hIR, integral_bool_const, hOrthIR]
/-- Unconditional concrete instance of `DownlinkChannelMomentModel` for a two-AP ($M = 2$) ISAC
network with AP $0$ in communication mode ($a_0 = 1$) and AP $1$ in radar sensing mode ($a_1 = 0$),
equipped with the genuine ULA conjugate sensing beamformer `sensingBeamformer 2 N d lam phiA phiE`
for any $N > 0$, any number of users $K_d$, and any nonnegative power and positive large-scale
fading parameters. -/
noncomputable def twoApDownlinkChannelMomentModel {Kd N : ℕ} (hN : 0 < N) {rho : ℝ} (hRho : 0 ≤ rho)
    (d lam : ℝ) (phiA phiE : Fin 2 → ℝ) {etaCom gamma beta : Fin 2 → Fin Kd → ℝ}
    {etaSen : Fin 2 → ℝ} (k : Fin Kd) (hEtaCom : ∀ m k', 0 ≤ etaCom m k')
    (hGamma : ∀ m k', 0 ≤ gamma m k') (hBetaPos : ∀ m, 0 < beta m k) (hEtaSen : ∀ m, 0 ≤ etaSen m) :
    DownlinkChannelMomentModel Bool 2 Kd N rho (fun m : Fin 2 ↦ if m = 0 then 1 else 0)
      etaCom gamma beta etaSen (sensingBeamformer 2 N d lam phiA phiE) k := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine canonicalDownlinkChannelMomentModel rho (fun m : Fin 2 ↦ if m = 0 then 1 else 0)
    etaCom gamma beta etaSen (sensingBeamformer 2 N d lam phiA phiE) k
    (fun m ↦ vecNormSq_sensingBeamformer hN d lam phiA phiE m) hBetaPos ?_ ?_ ?_
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [↓reduceIte, h10, one_mul, zero_mul, add_zero, mul_pow,
      Real.sq_sqrt (mul_nonneg hRho (hEtaCom 0 k)), Real.sq_sqrt (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg N) (hGamma 0 k)) (le_of_lt (hBetaPos 0)))]; ring
  · intro k' _; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [↓reduceIte, h10, one_mul, zero_mul, add_zero, mul_pow,
      Real.sq_sqrt (mul_nonneg hRho (hEtaCom 0 k')), Real.sq_sqrt (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg N) (hGamma 0 k')) (le_of_lt (hBetaPos 0)))]; ring
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [↓reduceIte, h10, sub_self, sub_zero, one_mul, zero_mul, zero_add, mul_pow,
      Real.sq_sqrt (mul_nonneg (hEtaSen 1) hRho), Real.sq_sqrt (le_of_lt (hBetaPos 1))]; ring

private theorem integrable_bool (f : Bool → ℝ) : Integrable f := by
  change Integrable f ((2⁻¹ : ENNReal) • Measure.dirac true +
    (2⁻¹ : ENNReal) • Measure.dirac false)
  have h1 : Integrable f ((2⁻¹ : ENNReal) • Measure.dirac true) :=
    ((integrable_const (f true)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
  have h2 : Integrable f ((2⁻¹ : ENNReal) • Measure.dirac false) :=
    ((integrable_const (f false)).congr (ae_eq_dirac f).symm).smul_measure (by simp)
  exact h1.add_measure h2

/-- Unconditional concrete multi-AP two-user ($K_d = 2$) instance of `SpatialPowerMomentModel`
on `Bool` equipped with the uniform probability measure and Rademacher user symbols
$x_{c,0}(\omega) = 1$, $x_{c,1}(\omega) = \pm 1$, valid for any $M$, any $N > 0$, and any
nonnegative power and MMSE variance parameters. -/
noncomputable def twoUserSpatialPowerMomentModel {M N : ℕ} (hN : 0 < N) {rho : ℝ} (hRho : 0 ≤ rho)
    (d lam : ℝ) (phiA phiE : Fin M → ℝ) {etaCom gamma : Fin M → Fin 2 → ℝ}
    (hEtaCom : ∀ m k, 0 ≤ etaCom m k) (hGamma : ∀ m k, 0 ≤ gamma m k) :
    SpatialPowerMomentModel Bool M 2 N rho d lam phiA phiE etaCom gamma where
  gHat := fun _ m k q ↦
    (Real.sqrt (gamma m k) : ℂ) * star (losArrayResponse N d lam (phiA m) (phiE m) q)
  xCom := fun ω k ↦ if k = 0 then 1 else if ω then 1 else -1
  xRad := fun _ ↦ 1
  integrable_commProj := fun _ ↦ integrable_bool _
  integrable_rad := integrable_bool _
  integral_commProj := by
    intro m
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hInner : ∀ k : Fin 2, hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (commPrecoder (fun q ↦ (Real.sqrt (gamma m k) : ℂ) *
          star (losArrayResponse N d lam (phiA m) (phiE m) q))) = (Real.sqrt (gamma m k) : ℂ) := by
      intro k
      have hPrec : commPrecoder (fun q ↦ (Real.sqrt (gamma m k) : ℂ) *
          star (losArrayResponse N d lam (phiA m) (phiE m) q)) =
          fun q ↦ (Real.sqrt (gamma m k) : ℂ) * losArrayResponse N d lam (phiA m) (phiE m) q := by
        ext q; simp [commPrecoder_apply]
      rw [hPrec, hermitianInner_mul_right, hermitianInner_losArrayResponse_self hN, mul_one]
    rw [integral_bool, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hInner, ↓reduceIte, h10, Bool.false_eq_true, smul_eq_mul,
      mul_one, mul_neg]
    have hT : Complex.normSq
        ((Real.sqrt (etaCom m 0 * rho) : ℂ) * (Real.sqrt (gamma m 0) : ℂ) +
          (Real.sqrt (etaCom m 1 * rho) : ℂ) * (Real.sqrt (gamma m 1) : ℂ)) =
        (Real.sqrt (etaCom m 0 * rho) * Real.sqrt (gamma m 0) +
          Real.sqrt (etaCom m 1 * rho) * Real.sqrt (gamma m 1)) ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.normSq_ofReal, sq]
    have hF : Complex.normSq
        ((Real.sqrt (etaCom m 0 * rho) : ℂ) * (Real.sqrt (gamma m 0) : ℂ) +
          -((Real.sqrt (etaCom m 1 * rho) : ℂ) * (Real.sqrt (gamma m 1) : ℂ))) =
        (Real.sqrt (etaCom m 0 * rho) * Real.sqrt (gamma m 0) -
          Real.sqrt (etaCom m 1 * rho) * Real.sqrt (gamma m 1)) ^ 2 := by
      rw [← sub_eq_add_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.normSq_ofReal, sq]
    rw [hT, hF]
    have hAvg : 2⁻¹ * (Real.sqrt (etaCom m 0 * rho) * Real.sqrt (gamma m 0) +
          Real.sqrt (etaCom m 1 * rho) * Real.sqrt (gamma m 1)) ^ 2 +
        2⁻¹ * (Real.sqrt (etaCom m 0 * rho) * Real.sqrt (gamma m 0) -
          Real.sqrt (etaCom m 1 * rho) * Real.sqrt (gamma m 1)) ^ 2 =
        (Real.sqrt (etaCom m 0 * rho)) ^ 2 * (Real.sqrt (gamma m 0)) ^ 2 +
          (Real.sqrt (etaCom m 1 * rho)) ^ 2 * (Real.sqrt (gamma m 1)) ^ 2 := by ring
    rw [hAvg, Real.sq_sqrt (mul_nonneg (hEtaCom m 0) hRho), Real.sq_sqrt (hGamma m 0),
      Real.sq_sqrt (mul_nonneg (hEtaCom m 1) hRho), Real.sq_sqrt (hGamma m 1)]
  integral_rad := by simp only [Complex.normSq_one]; exact integral_bool_const 1

end Papers.arxiv_2310_09032
