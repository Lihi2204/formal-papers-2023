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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic

/-!
# Section II: System Model, Sensing Spatial Power Pattern, and MASR

This module formalizes Section II of *Cell-Free Massive MIMO for ISAC: Access Point Operation Mode
Selection and Power Control* (`arXiv:2310.09032v1`) under standard Lean axioms.

We model a cell-free massive multiple-input multiple-output (MIMO) integrated sensing and
communication (ISAC) network with $M$ access points (APs), each equipped with $N$ antennas,
serving $K_d$ single-antenna downlink users while illuminating a radar target direction.

## Main declarations

- `Papers.arxiv_2310_09032.losArrayResponse`: uniform linear array line-of-sight (LOS) response
  vector $\mathbf{a}_N(\phi^a, \phi^e) \in \mathbb{C}^N$ and its unit Euclidean norm
  (`vecNormSq_losArrayResponse`, `hermitianInner_losArrayResponse_self`).
- `Papers.arxiv_2310_09032.losSensingChannel`: AP-to-target LOS sensing channel
  $\mathbf{g}_m = \mathbf{a}_N(\phi_{m,t}^a, \phi_{m,t}^e)$.
- `Papers.arxiv_2310_09032.commChannelVec`, `Papers.arxiv_2310_09032.mmseVar`,
  `Papers.arxiv_2310_09032.mmseErrorVar`: communication channel vector
  $\mathbf{g}_{mk} = \sqrt{\beta_{mk}}\mathbf{h}_{mk}$, uplink pilot MMSE estimate variance
  $\gamma_{mk} = \frac{\tau_t \rho_t \beta_{mk}^2}{\tau_t \rho_t \beta_{mk} + 1}$, and estimation
  error variance $\beta_{mk} - \gamma_{mk} = \frac{\beta_{mk}}{\tau_t \rho_t \beta_{mk} + 1}$.
- `Papers.arxiv_2310_09032.IsBinaryMode`, `Papers.arxiv_2310_09032.cApSet`,
  `Papers.arxiv_2310_09032.sApSet`: binary AP operation mode indicator $a_m \in \{0, 1\}$ and the
  induced partition of APs into communication APs ($\mathcal{A}_{\mathrm{Com}}$) and sensing APs
  ($\mathcal{A}_{\mathrm{Sen}}$).
- `Papers.arxiv_2310_09032.sensingBeamformer`, `Papers.arxiv_2310_09032.commPrecoder`,
  `Papers.arxiv_2310_09032.commSignalVec`, `Papers.arxiv_2310_09032.sensingSignalVec`,
  `Papers.arxiv_2310_09032.apTransmitVec`: conjugate sensing beamformer
  $\mathbf{t}_m^{\mathrm{Sen}}$, conjugate communication precoder $\mathbf{t}_{mk}^{\mathrm{Com}}$,
  and composite AP transmit vector
  $\mathbf{x}_m = a_m \mathbf{x}_{c,m} + (1 - a_m)\mathbf{x}_{r,m}$.
- `Papers.arxiv_2310_09032.spatialPowerRealization`, `Papers.arxiv_2310_09032.aveCommPower`,
  `Papers.arxiv_2310_09032.aveSensingPower`, `Papers.arxiv_2310_09032.aveSpatialPower`,
  `Papers.arxiv_2310_09032.integral_spatialPowerRealization_eq_aveSpatialPower`: realization-level
  and expected sensing spatial power pattern $P^{\mathrm{ave}} = P^{\mathrm{ave}}_{\mathrm{Com}} +
  P^{\mathrm{ave}}_{\mathrm{Sen}}$.
- `Papers.arxiv_2310_09032.masr`: mainlobe-to-average-sidelobe ratio (MASR) and its ratio and
  linear threshold characterizations (`aveSensingPower_div_aveCommPower_eq_masr`, `masr_ge_iff`).
- `Papers.arxiv_2310_09032.downlinkSINR`, `Papers.arxiv_2310_09032.downlinkSE`: closed-form
  downlink SINR and spectral efficiency expressions for user $k$.

## Source correspondence

- Equation (1): `losSensingChannel`.
- Equation (2): `losArrayResponse`, `vecNormSq_losArrayResponse`.
- Equation (3): `mmseVar`, `mmseErrorVar`, `mmseErrorVar_eq`.
- Equation (4): `IsBinaryMode`, `cApSet`, `sApSet`.
- Equations (5)–(6): `apTransmitVec`, `vecNormSq_apTransmitVec_of_isBinaryMode`.
- Equations (7)–(8): `sensingBeamformer`, `commPrecoder`.
- Equation (9): `spatialPowerRealization`,
  `spatialPowerRealization_eq_of_isBinaryMode`.
- Proposition 1 and Equations (10a)–(10b): `aveCommPower`,
  `aveSensingPower`, `aveSpatialPower`, `integral_spatialPowerRealization_eq_aveSpatialPower`,
  `SpatialPowerMomentModel.integral_spatialPowerRealization_eq`.
- Equation (11): `masr`, `aveSensingPower_div_aveCommPower_eq_masr`,
  `masr_ge_iff`.
- Proposition 2 and Equation (13): `downlinkSE`,
  `downlinkSINR`, `downlinkSE_le_iff_downlinkSINR_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09032

open scoped BigOperators
open MeasureTheory

/-! ### Section II-A: Hermitian vector operations, LOS array response, and MMSE variance -/

/-- Hermitian inner product $\mathbf{u}^H \mathbf{v} = \sum_{q=0}^{N-1} u_q^* v_q$ on
$\mathbb{C}^N$. -/
def hermitianInner {N : ℕ} (u v : Fin N → ℂ) : ℂ := ∑ q : Fin N, star (u q) * v q
theorem hermitianInner_def {N : ℕ} (u v : Fin N → ℂ) :
    hermitianInner u v = ∑ q : Fin N, star (u q) * v q := by rfl
/-- Squared Euclidean norm $\|\mathbf{u}\|^2 = \sum_{q=0}^{N-1} |u_q|^2$ on $\mathbb{C}^N$. -/
def vecNormSq {N : ℕ} (u : Fin N → ℂ) : ℝ := ∑ q : Fin N, Complex.normSq (u q)
theorem vecNormSq_def {N : ℕ} (u : Fin N → ℂ) :
    vecNormSq u = ∑ q : Fin N, Complex.normSq (u q) := by rfl
theorem vecNormSq_nonneg {N : ℕ} (u : Fin N → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg (fun q _ ↦ Complex.normSq_nonneg (u q))
/-- The self Hermitian inner product $\mathbf{u}^H \mathbf{u}$ equals the complex cast of the
squared Euclidean norm $\|\mathbf{u}\|^2$. -/
theorem hermitianInner_self_eq_vecNormSq {N : ℕ} (u : Fin N → ℂ) :
    hermitianInner u u = (vecNormSq u : ℂ) := by
  simp only [hermitianInner, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun q _ ↦ ?_)
  rw [mul_comm, Complex.star_def, Complex.mul_conj]
theorem hermitianInner_add_right {N : ℕ} (u v w : Fin N → ℂ) :
    hermitianInner u (fun q ↦ v q + w q) = hermitianInner u v + hermitianInner u w := by
  simp only [hermitianInner, mul_add, Finset.sum_add_distrib]
theorem hermitianInner_mul_right {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    hermitianInner u (fun q ↦ c * v q) = c * hermitianInner u v := by
  simp only [hermitianInner, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
theorem hermitianInner_mul_right_const {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    hermitianInner u (fun q ↦ v q * c) = hermitianInner u v * c := by
  simp only [hermitianInner, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
/-- The $q$-th entry of the $N$-antenna uniform array line-of-sight (LOS) response vector
$\mathbf{a}_N(\phi^a, \phi^e) \in \mathbb{C}^N$, defined by $\frac{1}{\sqrt{N}} \exp(j 2\pi
\frac{d}{\lambda} q \sin \phi^e \sin \phi^a)$ for $0$-indexed antenna index $q \in \{0, \dots,
N-1\}$. -/
noncomputable def losArrayResponse (N : ℕ) (d lam phiA phiE : ℝ) (q : Fin N) : ℂ :=
  (1 / (Real.sqrt (N : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (2 * Real.pi * (d / lam) * (q : ℝ) *
      Real.sin phiE * Real.sin phiA : ℝ))
theorem losArrayResponse_def (N : ℕ) (d lam phiA phiE : ℝ) (q : Fin N) :
    losArrayResponse N d lam phiA phiE q = (1 / (Real.sqrt (N : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) * (q : ℝ) *
        Real.sin phiE * Real.sin phiA : ℝ)) := by rfl
theorem losArrayResponse_apply (N : ℕ) (d lam phiA phiE : ℝ) (q : Fin N) :
    losArrayResponse N d lam phiA phiE q = (1 / (Real.sqrt (N : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) * (q : ℝ) *
        Real.sin phiE * Real.sin phiA : ℝ)) := by rfl
/-- Each entry of the array response vector has complex modulus $1 / \sqrt{N}$. -/
@[simp] theorem norm_losArrayResponse_apply (N : ℕ) (d lam phiA phiE : ℝ) (q : Fin N) :
    ‖losArrayResponse N d lam phiA phiE q‖ = 1 / Real.sqrt (N : ℝ) := by
  rw [losArrayResponse_apply, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg (N : ℝ)), Complex.norm_exp]
  have hre : (Complex.I * (2 * Real.pi * (d / lam) * (q : ℝ) *
      Real.sin phiE * Real.sin phiA : ℝ)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]
/-- Each entry of the array response vector has squared modulus $1 / N$ when $N > 0$. -/
@[simp]
theorem normSq_losArrayResponse_apply {N : ℕ} (hN : 0 < N) (d lam phiA phiE : ℝ) (q : Fin N) :
    Complex.normSq (losArrayResponse N d lam phiA phiE q) = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Complex.normSq_eq_norm_sq, norm_losArrayResponse_apply, div_pow, one_pow,
    Real.sq_sqrt (le_of_lt hNpos)]
/-- The LOS array response vector $\mathbf{a}_N(\phi^a, \phi^e)$ has unit squared Euclidean norm
$\|\mathbf{a}_N(\phi^a, \phi^e)\|^2 = 1$ for $N > 0$. -/
@[simp] theorem vecNormSq_losArrayResponse {N : ℕ} (hN : 0 < N) (d lam phiA phiE : ℝ) :
    vecNormSq (losArrayResponse N d lam phiA phiE) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [vecNormSq, normSq_losArrayResponse_apply hN, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hNne]
/-- The LOS array response vector satisfies $\mathbf{a}_N^H(\phi^a, \phi^e) \mathbf{a}_N(\phi^a,
\phi^e) = 1$ for $N > 0$. -/
@[simp] theorem hermitianInner_losArrayResponse_self {N : ℕ} (hN : 0 < N) (d lam phiA phiE : ℝ) :
    hermitianInner (losArrayResponse N d lam phiA phiE)
      (losArrayResponse N d lam phiA phiE) = 1 := by
  rw [hermitianInner_self_eq_vecNormSq, vecNormSq_losArrayResponse hN, Complex.ofReal_one]
/-- The line-of-sight (LOS) sensing channel vector $\mathbf{g}_m = \mathbf{a}_N(\phi_{m,t}^a,
\phi_{m,t}^e)$ between AP $m$ and the target. -/
noncomputable def losSensingChannel (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    (m : Fin M) : Fin N → ℂ :=
  losArrayResponse N d lam (phiA m) (phiE m)
theorem losSensingChannel_def (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ) (m : Fin M) :
    losSensingChannel M N d lam phiA phiE m = losArrayResponse N d lam (phiA m) (phiE m) := by rfl
@[simp, grind =] theorem losSensingChannel_apply (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    (m : Fin M) (q : Fin N) :
    losSensingChannel M N d lam phiA phiE m q =
      losArrayResponse N d lam (phiA m) (phiE m) q := by rfl
@[simp] theorem vecNormSq_losSensingChannel {M N : ℕ} (hN : 0 < N) (d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (m : Fin M) :
    vecNormSq (losSensingChannel M N d lam phiA phiE m) = 1 :=
  vecNormSq_losArrayResponse hN d lam (phiA m) (phiE m)
@[simp] theorem hermitianInner_losSensingChannel_self {M N : ℕ} (hN : 0 < N) (d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (m : Fin M) :
    hermitianInner (losSensingChannel M N d lam phiA phiE m)
      (losSensingChannel M N d lam phiA phiE m) = 1 :=
  hermitianInner_losArrayResponse_self hN d lam (phiA m) (phiE m)
/-- The communication channel vector $\mathbf{g}_{mk} = \sqrt{\beta_{mk}} \mathbf{h}_{mk}$ between
AP $m$ and user $k$, combining large-scale fading $\beta_{mk}$ and small-scale fading
$\mathbf{h}_{mk} \in \mathbb{C}^N$. -/
noncomputable def commChannelVec {N : ℕ} (betaMk : ℝ) (hMk : Fin N → ℂ) (q : Fin N) : ℂ :=
  (Real.sqrt betaMk : ℂ) * hMk q
theorem commChannelVec_def {N : ℕ} (betaMk : ℝ) (hMk : Fin N → ℂ) :
    commChannelVec betaMk hMk = fun q ↦ (Real.sqrt betaMk : ℂ) * hMk q := by rfl
@[simp, grind =] theorem commChannelVec_apply {N : ℕ} (betaMk : ℝ) (hMk : Fin N → ℂ) (q : Fin N) :
    commChannelVec betaMk hMk q = (Real.sqrt betaMk : ℂ) * hMk q := by rfl
/-- The squared Euclidean norm of the communication channel vector satisfies
$\|\mathbf{g}_{mk}\|^2 = \beta_{mk} \|\mathbf{h}_{mk}\|^2$ for $\beta_{mk} \ge 0$. -/
theorem vecNormSq_commChannelVec {N : ℕ} {betaMk : ℝ} (hBeta : 0 ≤ betaMk) (hMk : Fin N → ℂ) :
    vecNormSq (commChannelVec betaMk hMk) = betaMk * vecNormSq hMk := by
  simp only [vecNormSq, commChannelVec_apply, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt hBeta, ← Finset.mul_sum]
/-- The per-antenna variance $\gamma_{mk} = \frac{\tau_t \rho_t \beta_{mk}^2} {\tau_t \rho_t
\beta_{mk} + 1}$ of the uplink MMSE channel estimate $\hat{\mathbf{g}}_{mk} \sim
\mathcal{CN}(\mathbf{0}, \gamma_{mk} \mathbf{I}_N)$. -/
noncomputable def mmseVar (tauT rhoT betaMk : ℝ) : ℝ :=
  (tauT * rhoT * betaMk ^ 2) / (tauT * rhoT * betaMk + 1)
theorem mmseVar_def (tauT rhoT betaMk : ℝ) :
    mmseVar tauT rhoT betaMk = (tauT * rhoT * betaMk ^ 2) / (tauT * rhoT * betaMk + 1) := by rfl
/-- The per-antenna variance $e_{mk} = \beta_{mk} - \gamma_{mk}$ of the uplink MMSE channel
estimation error $\tilde{\mathbf{g}}_{mk} = \mathbf{g}_{mk} - \hat{\mathbf{g}}_{mk}$. -/
noncomputable def mmseErrorVar (tauT rhoT betaMk : ℝ) : ℝ := betaMk - mmseVar tauT rhoT betaMk
theorem mmseErrorVar_def (tauT rhoT betaMk : ℝ) :
    mmseErrorVar tauT rhoT betaMk = betaMk - mmseVar tauT rhoT betaMk := by rfl
theorem mmseVar_add_mmseErrorVar (tauT rhoT betaMk : ℝ) :
    mmseVar tauT rhoT betaMk + mmseErrorVar tauT rhoT betaMk = betaMk := add_sub_cancel _ _
theorem mmseVar_nonneg {tauT rhoT betaMk : ℝ} (hTau : 0 ≤ tauT) (hRho : 0 ≤ rhoT)
    (hBeta : 0 ≤ betaMk) : 0 ≤ mmseVar tauT rhoT betaMk := by
  unfold mmseVar; refine div_nonneg (mul_nonneg (mul_nonneg hTau hRho) (sq_nonneg betaMk)) ?_
  linarith [mul_nonneg (mul_nonneg hTau hRho) hBeta]
theorem mmseVar_pos {tauT rhoT betaMk : ℝ} (hTau : 0 < tauT) (hRho : 0 < rhoT)
    (hBeta : 0 < betaMk) : 0 < mmseVar tauT rhoT betaMk := by
  unfold mmseVar; refine div_pos (mul_pos (mul_pos hTau hRho) (sq_pos_of_pos hBeta)) ?_
  linarith [mul_pos (mul_pos hTau hRho) hBeta]
/-- Closed-form expression $\beta_{mk} - \gamma_{mk} = \frac{\beta_{mk}}{\tau_t \rho_t \beta_{mk}
+ 1}$ for the MMSE channel estimation error variance. -/
theorem mmseErrorVar_eq {tauT rhoT betaMk : ℝ} (hDenom : tauT * rhoT * betaMk + 1 ≠ 0) :
    mmseErrorVar tauT rhoT betaMk = betaMk / (tauT * rhoT * betaMk + 1) := by
  unfold mmseErrorVar mmseVar; rw [sub_div' hDenom]; ring_nf
theorem mmseErrorVar_nonneg {tauT rhoT betaMk : ℝ} (hTau : 0 ≤ tauT) (hRho : 0 ≤ rhoT)
    (hBeta : 0 ≤ betaMk) : 0 ≤ mmseErrorVar tauT rhoT betaMk := by
  have hDenomPos : 0 < tauT * rhoT * betaMk + 1 := by
    linarith [mul_nonneg (mul_nonneg hTau hRho) hBeta]
  rw [mmseErrorVar_eq (ne_of_gt hDenomPos)]; exact div_nonneg hBeta (le_of_lt hDenomPos)
theorem mmseErrorVar_pos {tauT rhoT betaMk : ℝ} (hTau : 0 ≤ tauT) (hRho : 0 ≤ rhoT)
    (hBeta : 0 < betaMk) : 0 < mmseErrorVar tauT rhoT betaMk := by
  have hDenomPos : 0 < tauT * rhoT * betaMk + 1 := by
    linarith [mul_nonneg (mul_nonneg hTau hRho) (le_of_lt hBeta)]
  rw [mmseErrorVar_eq (ne_of_gt hDenomPos)]; exact div_pos hBeta hDenomPos
theorem mmseVar_le_beta {tauT rhoT betaMk : ℝ} (hTau : 0 ≤ tauT) (hRho : 0 ≤ rhoT)
    (hBeta : 0 ≤ betaMk) : mmseVar tauT rhoT betaMk ≤ betaMk := by
  linarith [mmseErrorVar_nonneg hTau hRho hBeta, mmseVar_add_mmseErrorVar tauT rhoT betaMk]
theorem mmseVar_lt_beta {tauT rhoT betaMk : ℝ} (hTau : 0 ≤ tauT) (hRho : 0 ≤ rhoT)
    (hBeta : 0 < betaMk) : mmseVar tauT rhoT betaMk < betaMk := by
  linarith [mmseErrorVar_pos hTau hRho hBeta, mmseVar_add_mmseErrorVar tauT rhoT betaMk]
/-- Increasing the pilot duration $\tau_t$ monotonically increases the MMSE channel estimate
variance $\gamma_{mk}$. -/
theorem mmseVar_mono_tauT {tauT₁ tauT₂ rhoT betaMk : ℝ} (hTau₁ : 0 ≤ tauT₁)
    (hTau₁₂ : tauT₁ ≤ tauT₂) (hRho : 0 ≤ rhoT) (hBeta : 0 ≤ betaMk) :
    mmseVar tauT₁ rhoT betaMk ≤ mmseVar tauT₂ rhoT betaMk := by
  have hTau₂ : 0 ≤ tauT₂ := le_trans hTau₁ hTau₁₂
  have hD₁ : 0 < tauT₁ * rhoT * betaMk + 1 := by linarith [mul_nonneg (mul_nonneg hTau₁ hRho) hBeta]
  have hD₂ : 0 < tauT₂ * rhoT * betaMk + 1 := by linarith [mul_nonneg (mul_nonneg hTau₂ hRho) hBeta]
  unfold mmseVar; rw [div_le_div_iff₀ hD₁ hD₂]
  nlinarith [sq_nonneg betaMk, mul_nonneg hRho (sq_nonneg betaMk)]
/-- Increasing the pilot transmit power $\rho_t$ monotonically increases the MMSE channel estimate
variance $\gamma_{mk}$. -/
theorem mmseVar_mono_rhoT {tauT rhoT₁ rhoT₂ betaMk : ℝ} (hTau : 0 ≤ tauT)
    (hRho₁ : 0 ≤ rhoT₁) (hRho₁₂ : rhoT₁ ≤ rhoT₂) (hBeta : 0 ≤ betaMk) :
    mmseVar tauT rhoT₁ betaMk ≤ mmseVar tauT rhoT₂ betaMk := by
  have hRho₂ : 0 ≤ rhoT₂ := le_trans hRho₁ hRho₁₂
  have hD₁ : 0 < tauT * rhoT₁ * betaMk + 1 := by linarith [mul_nonneg (mul_nonneg hTau hRho₁) hBeta]
  have hD₂ : 0 < tauT * rhoT₂ * betaMk + 1 := by linarith [mul_nonneg (mul_nonneg hTau hRho₂) hBeta]
  unfold mmseVar; rw [div_le_div_iff₀ hD₁ hD₂]
  nlinarith [sq_nonneg betaMk, mul_nonneg hTau (sq_nonneg betaMk)]

/-! ### Section II-B: AP Operation Mode Selection and Transmit Signal Model -/

/-- Binary AP operation mode predicate $a_m \in \{0, 1\}$ for all $m \in \mathcal{M}$, where $a_m
= 1$ indicates that AP $m$ operates as a communication AP (C-AP) and $a_m = 0$ indicates that AP
$m$ operates as a sensing AP (S-AP). -/
def IsBinaryMode {M : ℕ} (a : Fin M → ℝ) : Prop := ∀ m : Fin M, a m = 0 ∨ a m = 1
theorem isBinaryMode_def {M : ℕ} (a : Fin M → ℝ) :
    IsBinaryMode a ↔ ∀ m : Fin M, a m = 0 ∨ a m = 1 := Iff.rfl
@[simp] theorem IsBinaryMode.zero (M : ℕ) : IsBinaryMode (fun _ : Fin M ↦ (0 : ℝ)) :=
  fun _ ↦ Or.inl rfl
@[simp] theorem IsBinaryMode.one (M : ℕ) : IsBinaryMode (fun _ : Fin M ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inr rfl
theorem IsBinaryMode.nonneg {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M) :
    0 ≤ a m := by rcases ha m with h0 | h1 <;> linarith
theorem IsBinaryMode.le_one {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M) :
    a m ≤ 1 := by rcases ha m with h0 | h1 <;> linarith
theorem IsBinaryMode.one_sub_nonneg {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M) :
    0 ≤ 1 - a m := by linarith [ha.le_one m]
theorem IsBinaryMode.one_sub_le_one {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M) :
    1 - a m ≤ 1 := by linarith [ha.nonneg m]
theorem IsBinaryMode.sq_eq {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M) :
    (a m) ^ 2 = a m := by rcases ha m with h | h <;> simp [h]
theorem IsBinaryMode.mul_self_eq {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M) :
    a m * a m = a m := by rcases ha m with h | h <;> simp [h]
theorem IsBinaryMode.one_sub_sq_eq {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M) :
    (1 - a m) ^ 2 = 1 - a m := by rcases ha m with h | h <;> simp [h]
theorem IsBinaryMode.one_sub_mul_self_eq {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (m : Fin M) : (1 - a m) * (1 - a m) = 1 - a m := by rcases ha m with h | h <;> simp [h]
theorem IsBinaryMode.mul_one_sub_eq_zero {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (m : Fin M) : a m * (1 - a m) = 0 := by rcases ha m with h | h <;> simp [h]
theorem IsBinaryMode.one_sub_mul_eq_zero {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (m : Fin M) : (1 - a m) * a m = 0 := by rcases ha m with h | h <;> simp [h]
theorem IsBinaryMode.one_sub_isBinaryMode {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) :
    IsBinaryMode (fun m ↦ 1 - a m) := by
  intro m; rcases ha m with h0 | h1
  · right; simp [h0]
  · left; simp [h1]
/-- For a binary mode variable $a_m \in \{0, 1\}$ and any complex numbers $u, v \in \mathbb{C}$,
the squared modulus of $a_m u + (1 - a_m) v$ splits without cross-terms as $a_m |u|^2 + (1 - a_m)
|v|^2$. -/
theorem IsBinaryMode.normSq_comb {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (m : Fin M)
    (u v : ℂ) :
    Complex.normSq ((a m : ℂ) * u + ((1 - a m : ℝ) : ℂ) * v) =
      a m * Complex.normSq u + (1 - a m) * Complex.normSq v := by
  rcases ha m with h | h <;> simp [h]
/-- The finite set $\mathcal{A}_{\mathrm{Com}} = \{m \in \mathcal{M} \mid a_m = 1\}$ of APs
operating in downlink communication mode (C-APs). -/
noncomputable def cApSet {M : ℕ} (a : Fin M → ℝ) : Finset (Fin M) :=
  by classical exact Finset.univ.filter (fun m ↦ a m = 1)
/-- The finite set $\mathcal{A}_{\mathrm{Sen}} = \{m \in \mathcal{M} \mid a_m = 0\}$ of APs
operating in radar sensing mode (S-APs). -/
noncomputable def sApSet {M : ℕ} (a : Fin M → ℝ) : Finset (Fin M) :=
  by classical exact Finset.univ.filter (fun m ↦ a m = 0)
@[simp] theorem mem_cApSet_iff {M : ℕ} (a : Fin M → ℝ) (m : Fin M) :
    m ∈ cApSet a ↔ a m = 1 := by classical simp [cApSet]
@[simp] theorem mem_sApSet_iff {M : ℕ} (a : Fin M → ℝ) (m : Fin M) :
    m ∈ sApSet a ↔ a m = 0 := by classical simp [sApSet]
theorem disjoint_cApSet_sApSet {M : ℕ} (a : Fin M → ℝ) : Disjoint (cApSet a) (sApSet a) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmC hmS
  rw [mem_cApSet_iff] at hmC; rw [mem_sApSet_iff] at hmS; linarith
theorem cApSet_union_sApSet {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) :
    cApSet a ∪ sApSet a = Finset.univ := by
  classical
  ext m
  simp only [Finset.mem_union, mem_cApSet_iff, mem_sApSet_iff, Finset.mem_univ, iff_true]
  exact (ha m).symm
theorem card_cApSet_add_card_sApSet {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) :
    (cApSet a).card + (sApSet a).card = M := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_cApSet_sApSet a), cApSet_union_sApSet ha,
    Finset.card_univ, Fintype.card_fin]
/-- Under binary mode selection $a_m \in \{0, 1\}$, weighting a sum over all APs by $a_m$ is
equivalent to summing over the C-AP index set $\mathcal{A}_{\mathrm{Com}}$. -/
theorem sum_mul_a_eq_sum_cApSet {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a) (f : Fin M → ℝ) :
    (∑ m : Fin M, a m * f m) = ∑ m ∈ cApSet a, f m := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (cApSet a))]
  · refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    rw [mem_cApSet_iff] at hm; simp [hm]
  · intro m _ hm
    rw [mem_cApSet_iff] at hm
    rcases ha m with h0 | h1
    · simp [h0]
    · exact False.elim (hm h1)
/-- Under binary mode selection $a_m \in \{0, 1\}$, weighting a sum over all APs by $1 - a_m$ is
equivalent to summing over the S-AP index set $\mathcal{A}_{\mathrm{Sen}}$. -/
theorem sum_mul_one_sub_a_eq_sum_sApSet {M : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (f : Fin M → ℝ) : (∑ m : Fin M, (1 - a m) * f m) = ∑ m ∈ sApSet a, f m := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (sApSet a))]
  · refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    rw [mem_sApSet_iff] at hm; simp [hm]
  · intro m _ hm
    rw [mem_sApSet_iff] at hm
    rcases ha m with h0 | h1
    · exact False.elim (hm h0)
    · simp [h1]
/-- Conjugate sensing beamforming vector $\mathbf{t}_m^{\mathrm{Sen}} = \mathbf{a}_N(\phi_{m,t}^a,
\phi_{m,t}^e)$ at S-AP $m$. -/
noncomputable def sensingBeamformer (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    (m : Fin M) : Fin N → ℂ :=
  losArrayResponse N d lam (phiA m) (phiE m)
theorem sensingBeamformer_def (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ) (m : Fin M) :
    sensingBeamformer M N d lam phiA phiE m = losArrayResponse N d lam (phiA m) (phiE m) := by rfl
@[simp, grind =] theorem sensingBeamformer_apply (M N : ℕ) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    (m : Fin M) (q : Fin N) :
    sensingBeamformer M N d lam phiA phiE m q =
      losArrayResponse N d lam (phiA m) (phiE m) q := by rfl
@[simp] theorem vecNormSq_sensingBeamformer {M N : ℕ} (hN : 0 < N) (d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (m : Fin M) :
    vecNormSq (sensingBeamformer M N d lam phiA phiE m) = 1 :=
  vecNormSq_losArrayResponse hN d lam (phiA m) (phiE m)
@[simp]
theorem hermitianInner_losArrayResponse_sensingBeamformer {M N : ℕ} (hN : 0 < N) (d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (m : Fin M) :
    hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (sensingBeamformer M N d lam phiA phiE m) = 1 :=
  hermitianInner_losArrayResponse_self hN d lam (phiA m) (phiE m)
/-- Conjugate communication precoding vector $\mathbf{t}_{mk}^{\mathrm{Com}} =
\hat{\mathbf{g}}_{mk}^*$ at C-AP $m$ for user $k$. -/
def commPrecoder {N : ℕ} (gHatMk : Fin N → ℂ) (q : Fin N) : ℂ := star (gHatMk q)
theorem commPrecoder_def {N : ℕ} (gHatMk : Fin N → ℂ) :
    commPrecoder gHatMk = fun q ↦ star (gHatMk q) := by rfl
@[simp, grind =] theorem commPrecoder_apply {N : ℕ} (gHatMk : Fin N → ℂ) (q : Fin N) :
    commPrecoder gHatMk q = star (gHatMk q) := by rfl
@[simp] theorem vecNormSq_commPrecoder {N : ℕ} (gHatMk : Fin N → ℂ) :
    vecNormSq (commPrecoder gHatMk) = vecNormSq gHatMk := by
  simp only [vecNormSq, commPrecoder_apply, Complex.star_def, Complex.normSq_conj]
/-- Downlink communication signal vector $\mathbf{x}_{c,m} = \sum_{k \in \mathcal{K}_d}
\sqrt{\eta_{mk} \rho} \, \mathbf{t}_{mk}^{\mathrm{Com}} x_{c,k}$ transmitted by C-AP $m$. -/
noncomputable def commSignalVec {M Kd N : ℕ} (rho : ℝ) (etaCom : Fin M → Fin Kd → ℝ)
    (gHat : Fin M → Fin Kd → Fin N → ℂ) (xCom : Fin Kd → ℂ) (m : Fin M) (q : Fin N) : ℂ :=
  ∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) * commPrecoder (gHat m k) q * xCom k
theorem commSignalVec_def {M Kd N : ℕ} (rho : ℝ) (etaCom : Fin M → Fin Kd → ℝ)
    (gHat : Fin M → Fin Kd → Fin N → ℂ) (xCom : Fin Kd → ℂ) (m : Fin M) (q : Fin N) :
    commSignalVec rho etaCom gHat xCom m q =
      ∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) * commPrecoder (gHat m k) q * xCom k := by
  rfl
/-- Radar probing signal vector $\mathbf{x}_{r,m} = \sqrt{\eta_m \rho} \,
\mathbf{t}_m^{\mathrm{Sen}} x_r$ transmitted by S-AP $m$. -/
noncomputable def sensingSignalVec {M N : ℕ} (rho : ℝ) (etaSen : Fin M → ℝ)
    (tSen : Fin M → Fin N → ℂ) (xRad : ℂ) (m : Fin M) (q : Fin N) : ℂ :=
  (Real.sqrt (etaSen m * rho) : ℂ) * tSen m q * xRad
theorem sensingSignalVec_def {M N : ℕ} (rho : ℝ) (etaSen : Fin M → ℝ)
    (tSen : Fin M → Fin N → ℂ) (xRad : ℂ) (m : Fin M) (q : Fin N) :
    sensingSignalVec rho etaSen tSen xRad m q =
      (Real.sqrt (etaSen m * rho) : ℂ) * tSen m q * xRad := by rfl
/-- The squared Euclidean norm of the radar probing signal vector satisfies
$\|\mathbf{x}_{r,m}\|^2 = \eta_m \rho \|\mathbf{t}_m^{\mathrm{Sen}}\|^2 |x_r|^2$ when $\eta_m \ge
0$ and $\rho \ge 0$. -/
theorem vecNormSq_sensingSignalVec {M N : ℕ} {rho : ℝ} {etaSen : Fin M → ℝ}
    (tSen : Fin M → Fin N → ℂ) (xRad : ℂ) (m : Fin M) (hEta : 0 ≤ etaSen m) (hRho : 0 ≤ rho) :
    vecNormSq (sensingSignalVec rho etaSen tSen xRad m) =
      etaSen m * rho * vecNormSq (tSen m) * Complex.normSq xRad := by
  simp only [vecNormSq, sensingSignalVec, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (mul_nonneg hEta hRho)]
  rw [Finset.mul_sum, Finset.sum_mul]
/-- Composite signal vector $\mathbf{x}_m = a_m \mathbf{x}_{c,m} + (1 - a_m) \mathbf{x}_{r,m}$
transmitted by AP $m$. -/
noncomputable def apTransmitVec {M N : ℕ} (a : Fin M → ℝ)
    (xComVec xRadVec : Fin M → Fin N → ℂ) (m : Fin M) (q : Fin N) : ℂ :=
  (a m : ℂ) * xComVec m q + ((1 - a m : ℝ) : ℂ) * xRadVec m q
theorem apTransmitVec_def {M N : ℕ} (a : Fin M → ℝ)
    (xComVec xRadVec : Fin M → Fin N → ℂ) (m : Fin M) (q : Fin N) :
    apTransmitVec a xComVec xRadVec m q =
      (a m : ℂ) * xComVec m q + ((1 - a m : ℝ) : ℂ) * xRadVec m q := by rfl
/-- Under binary AP operation mode selection $a_m \in \{0, 1\}$, the squared Euclidean norm of the
composite transmit vector decomposes without cross-terms: $\|\mathbf{x}_m\|^2 = a_m
\|\mathbf{x}_{c,m}\|^2 + (1 - a_m) \|\mathbf{x}_{r,m}\|^2$. -/
theorem vecNormSq_apTransmitVec_of_isBinaryMode {M N : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (xComVec xRadVec : Fin M → Fin N → ℂ) (m : Fin M) :
    vecNormSq (apTransmitVec a xComVec xRadVec m) =
      a m * vecNormSq (xComVec m) + (1 - a m) * vecNormSq (xRadVec m) := by
  simp only [vecNormSq, apTransmitVec, ha.normSq_comb m, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-! ### Section II-C: Sensing Spatial Power Pattern, Expected Power Derivation, and MASR -/

/-- Closed-form average communication spatial power component $P^{\mathrm{ave}}_{\mathrm{Com}} =
\rho \sum_{m \in \mathcal{M}} \sum_{k \in \mathcal{K}_d} a_m \eta_{mk} \gamma_{mk}$ radiated
towards the target direction. -/
def aveCommPower {M Kd : ℕ} (rho : ℝ) (a : Fin M → ℝ) (etaCom gamma : Fin M → Fin Kd → ℝ) : ℝ :=
  rho * ∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k
theorem aveCommPower_def {M Kd : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) :
    aveCommPower rho a etaCom gamma =
      rho * ∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k := by rfl
/-- Closed-form average sensing spatial power component $P^{\mathrm{ave}}_{\mathrm{Sen}} = \rho
\sum_{m \in \mathcal{M}} (1 - a_m) \eta_m$ radiated towards the target direction. -/
def aveSensingPower {M : ℕ} (rho : ℝ) (a etaSen : Fin M → ℝ) : ℝ :=
  rho * ∑ m : Fin M, (1 - a m) * etaSen m
theorem aveSensingPower_def {M : ℕ} (rho : ℝ) (a etaSen : Fin M → ℝ) :
    aveSensingPower rho a etaSen = rho * ∑ m : Fin M, (1 - a m) * etaSen m := by rfl
/-- Total closed-form average spatial power pattern $P^{\mathrm{ave}} =
P^{\mathrm{ave}}_{\mathrm{Com}} + P^{\mathrm{ave}}_{\mathrm{Sen}}$ radiated towards the target
direction. -/
def aveSpatialPower {M Kd : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) : ℝ :=
  aveCommPower rho a etaCom gamma + aveSensingPower rho a etaSen
theorem aveSpatialPower_def {M Kd : ℕ} (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    aveSpatialPower rho a etaCom gamma etaSen =
      aveCommPower rho a etaCom gamma + aveSensingPower rho a etaSen := by rfl
theorem aveCommPower_nonneg {M Kd : ℕ} {rho : ℝ} {a : Fin M → ℝ}
    {etaCom gamma : Fin M → Fin Kd → ℝ} (hRho : 0 ≤ rho) (ha : IsBinaryMode a)
    (hEtaCom : ∀ m k, 0 ≤ etaCom m k) (hGamma : ∀ m k, 0 ≤ gamma m k) :
    0 ≤ aveCommPower rho a etaCom gamma := by
  refine mul_nonneg hRho (Finset.sum_nonneg (fun m _ ↦ Finset.sum_nonneg (fun k _ ↦ ?_)))
  exact mul_nonneg (mul_nonneg (ha.nonneg m) (hEtaCom m k)) (hGamma m k)
theorem aveSensingPower_nonneg {M : ℕ} {rho : ℝ} {a etaSen : Fin M → ℝ}
    (hRho : 0 ≤ rho) (ha : IsBinaryMode a) (hEtaSen : ∀ m, 0 ≤ etaSen m) :
    0 ≤ aveSensingPower rho a etaSen := by
  refine mul_nonneg hRho (Finset.sum_nonneg (fun m _ ↦ ?_))
  exact mul_nonneg (ha.one_sub_nonneg m) (hEtaSen m)
/-- Realization-level spatial power pattern $\sum_{m \in \mathcal{M}}
|\mathbf{a}_N^H(\phi_{m,t}^a, \phi_{m,t}^e) \mathbf{x}_m|^2$ directed towards the target angle for
a given realization of the MMSE channel estimates $\hat{\mathbf{g}}$, communication symbols
$\mathbf{x}_c$, and radar symbol $x_r$. -/
noncomputable def spatialPowerRealization {M Kd N : ℕ} (rho d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (a : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ)
    (etaSen : Fin M → ℝ) (gHat : Fin M → Fin Kd → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) : ℝ :=
  ∑ m : Fin M, Complex.normSq
    (hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (apTransmitVec a (commSignalVec rho etaCom gHat xCom)
        (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) xRad) m))
/-- Inner product of the target LOS array response $\mathbf{a}_N(\phi_{m,t}^a, \phi_{m,t}^e)$ with
the communication transmit vector $\mathbf{x}_{c,m}$. -/
theorem hermitianInner_losArrayResponse_commSignalVec {M Kd N : ℕ} (rho d lam : ℝ)
    (phiA phiE : Fin M → ℝ) (etaCom : Fin M → Fin Kd → ℝ)
    (gHat : Fin M → Fin Kd → Fin N → ℂ) (xCom : Fin Kd → ℂ) (m : Fin M) :
    hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (commSignalVec rho etaCom gHat xCom m) =
      ∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
        hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (commPrecoder (gHat m k)) * xCom k := by
  simp only [hermitianInner, commSignalVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
/-- Inner product of the target LOS array response $\mathbf{a}_N(\phi_{m,t}^a, \phi_{m,t}^e)$ with
the radar probing vector $\mathbf{x}_{r,m}$ under conjugate sensing beamforming
$\mathbf{t}_m^{\mathrm{Sen}} = \mathbf{a}_N(\phi_{m,t}^a, \phi_{m,t}^e)$. -/
theorem hermitianInner_losArrayResponse_sensingSignalVec {M N : ℕ} (hN : 0 < N)
    (rho d lam : ℝ) (phiA phiE : Fin M → ℝ) (etaSen : Fin M → ℝ) (xRad : ℂ) (m : Fin M) :
    hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) xRad m) =
      (Real.sqrt (etaSen m * rho) : ℂ) * xRad := by
  have h1 : hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) xRad m) =
      (Real.sqrt (etaSen m * rho) : ℂ) *
        hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (sensingBeamformer M N d lam phiA phiE m) * xRad := by
    simp only [hermitianInner, sensingSignalVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [h1, hermitianInner_losArrayResponse_sensingBeamformer hN, mul_one]
/-- Pointwise per-AP expansion of $|\mathbf{a}_N^H(\phi_{m,t}^a, \phi_{m,t}^e) \mathbf{x}_m|^2$
under binary mode selection $a_m \in \{0, 1\}$ and $N > 0$. -/
theorem normSq_hermitianInner_apTransmitVec_eq {M Kd N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 ≤ rho) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) (etaCom : Fin M → Fin Kd → ℝ)
    {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m)
    (gHat : Fin M → Fin Kd → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) (m : Fin M) :
    Complex.normSq (hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (apTransmitVec a (commSignalVec rho etaCom gHat xCom)
        (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) xRad) m)) =
      a m * Complex.normSq (∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
        hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (commPrecoder (gHat m k)) * xCom k) +
      (1 - a m) * (etaSen m * rho * Complex.normSq xRad) := by
  have hInner : hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (apTransmitVec a (commSignalVec rho etaCom gHat xCom)
        (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) xRad) m) =
      (a m : ℂ) * hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (commSignalVec rho etaCom gHat xCom m) +
      ((1 - a m : ℝ) : ℂ) * hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) xRad m) := by
    unfold apTransmitVec
    rw [hermitianInner_add_right, hermitianInner_mul_right, hermitianInner_mul_right]
  rw [hInner, ha.normSq_comb m, hermitianInner_losArrayResponse_commSignalVec,
    hermitianInner_losArrayResponse_sensingSignalVec hN, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (mul_nonneg (hEtaSen m) hRho)]
/-- Under binary AP mode selection $a_m \in \{0, 1\}$ and $N > 0$, the realization-level spatial
power pattern splits into communication and sensing contributions across all APs. -/
theorem spatialPowerRealization_eq_of_isBinaryMode {M Kd N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 ≤ rho) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) (etaCom : Fin M → Fin Kd → ℝ)
    {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m)
    (gHat : Fin M → Fin Kd → Fin N → ℂ) (xCom : Fin Kd → ℂ) (xRad : ℂ) :
    spatialPowerRealization rho d lam phiA phiE a etaCom etaSen gHat xCom xRad =
      (∑ m : Fin M, a m * Complex.normSq (∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
        hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (commPrecoder (gHat m k)) * xCom k)) +
      (∑ m : Fin M, (1 - a m) * (etaSen m * rho * Complex.normSq xRad)) := by
  unfold spatialPowerRealization; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  exact normSq_hermitianInner_apTransmitVec_eq hN hRho d lam phiA phiE ha etaCom hEtaSen
    gHat xCom xRad m
/-- Finite-dimensional isotropic covariance quadratic-form identity: for any vector $\mathbf{u}
\in \mathbb{C}^N$ and scalar variance $\gamma_{mk} \in \mathbb{R}$, $\sum_{q, q'} u_q^* u_{q'}
\gamma_{mk} \delta_{q, q'} = \gamma_{mk} \|\mathbf{u}\|^2$. This explains why
$\mathbb{E}\{|\mathbf{u}^H \mathbf{t}_{mk}^{\mathrm{Com}}|^2\} = \mathbf{u}^H (\gamma_{mk}
\mathbf{I}_N) \mathbf{u} = \gamma_{mk} \|\mathbf{u}\|^2$. -/
theorem sum_hermitian_quad_isotropic_eq_mul_vecNormSq {N : ℕ} (u : Fin N → ℂ) (gammaMk : ℝ) :
    (∑ q : Fin N, ∑ q' : Fin N,
      star (u q) * u q' * (if q = q' then (gammaMk : ℂ) else 0)) =
    (gammaMk : ℂ) * (vecNormSq u : ℂ) := by
  simp only [vecNormSq, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ ↦ ?_)
  rw [Finset.sum_eq_single q]
  · simp only [↓reduceIte]
    rw [mul_comm (star (u q)), Complex.star_def, Complex.mul_conj, mul_comm]
  · intro q' _ hqq'
    have hne : ¬ (q = q') := Ne.symm hqq'
    simp [hne]
  · intro hq; exact False.elim (hq (Finset.mem_univ q))
/-- When $\mathbf{u} \in \mathbb{C}^N$ has unit norm ($\|\mathbf{u}\|^2 = 1$), the isotropic
covariance quadratic form $\mathbf{u}^H (\gamma_{mk} \mathbf{I}_N) \mathbf{u}$ evaluates to
$\gamma_{mk}$. -/
theorem sum_hermitian_quad_isotropic_of_unit {N : ℕ} {u : Fin N → ℂ} (hu : vecNormSq u = 1)
    (gammaMk : ℝ) : (∑ q : Fin N, ∑ q' : Fin N,
      star (u q) * u q' * (if q = q' then (gammaMk : ℂ) else 0)) = (gammaMk : ℂ) := by
  rw [sum_hermitian_quad_isotropic_eq_mul_vecNormSq, hu, Complex.ofReal_one, mul_one]
/-- Expected squared projection of an individual user's communication beam onto the target LOS
array response vector: when $\mathbb{E}\{|\mathbf{a}_N^H \mathbf{t}_{mk}^{\mathrm{Com}}|^2
|x_{c,k}|^2\} = \gamma_{mk}$, scaling by $\sqrt{\eta_{mk} \rho}$ yields expected power $\eta_{mk}
\rho \gamma_{mk}$. -/
theorem integral_normSq_userCommProj_eq {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ}
    {rho : ℝ} (hRho : 0 ≤ rho) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    {etaCom : Fin M → Fin Kd → ℝ} (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (gamma : Fin M → Fin Kd → ℝ) (gHat : Ω → Fin M → Fin Kd → Fin N → ℂ)
    (xCom : Ω → Fin Kd → ℂ) (m : Fin M) (k : Fin Kd)
    (hUser : (∫ ω, Complex.normSq (hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
      (commPrecoder (gHat ω m k))) * Complex.normSq (xCom ω k)) = gamma m k) :
    (∫ ω, Complex.normSq ((Real.sqrt (etaCom m k * rho) : ℂ) *
      hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (commPrecoder (gHat ω m k)) * xCom ω k)) = etaCom m k * rho * gamma m k := by
  have hEq : (fun ω ↦ Complex.normSq ((Real.sqrt (etaCom m k * rho) : ℂ) *
      hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (commPrecoder (gHat ω m k)) * xCom ω k)) =
      (fun ω ↦ (etaCom m k * rho) * (Complex.normSq
        (hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (commPrecoder (gHat ω m k))) * Complex.normSq (xCom ω k))) := by
    ext ω
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (mul_nonneg (hEtaCom m k) hRho), mul_assoc]
  rw [hEq, integral_const_mul, hUser]
/-- Expectation of the sensing spatial power pattern over a measure space $\Omega$: under binary
AP operation mode selection $a_m \in \{0, 1\}$, $N > 0$, unit expected radar symbol power
$\int_\Omega |x_r(\omega)|^2 \, d\mu(\omega) = 1$, and expected squared projection $\int_\Omega
|\sum_{k \in \mathcal{K}_d} \sqrt{\eta_{mk} \rho} \, \mathbf{a}_N^H
\mathbf{t}_{mk}^{\mathrm{Com}}(\omega) x_{c,k}(\omega)|^2 \, d\mu(\omega) = \sum_{k \in
\mathcal{K}_d} \eta_{mk} \rho \gamma_{mk}$, the expected spatial power pattern equals
$P^{\mathrm{ave}} = P^{\mathrm{ave}}_{\mathrm{Com}} + P^{\mathrm{ave}}_{\mathrm{Sen}}$. -/
theorem integral_spatialPowerRealization_eq_aveSpatialPower
    {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} (hN : 0 < N)
    {rho : ℝ} (hRho : 0 ≤ rho) (d lam : ℝ) (phiA phiE : Fin M → ℝ)
    {a : Fin M → ℝ} (ha : IsBinaryMode a) (etaCom gamma : Fin M → Fin Kd → ℝ)
    {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m)
    (gHat : Ω → Fin M → Fin Kd → Fin N → ℂ) (xCom : Ω → Fin Kd → ℂ) (xRad : Ω → ℂ)
    (hIntComm : ∀ m : Fin M, Integrable (fun ω ↦ Complex.normSq
      (∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
        hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (commPrecoder (gHat ω m k)) * xCom ω k)))
    (hIntRad : Integrable (fun ω ↦ Complex.normSq (xRad ω)))
    (hExpComm : ∀ m : Fin M, (∫ ω, Complex.normSq
      (∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
        hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (commPrecoder (gHat ω m k)) * xCom ω k)) = ∑ k : Fin Kd, etaCom m k * rho * gamma m k)
    (hExpRad : (∫ ω, Complex.normSq (xRad ω)) = 1) :
    (∫ ω, spatialPowerRealization rho d lam phiA phiE a etaCom etaSen
      (gHat ω) (xCom ω) (xRad ω)) = aveSpatialPower rho a etaCom gamma etaSen := by
  unfold spatialPowerRealization; have hTerm : ∀ m : Fin M, (fun ω ↦ Complex.normSq
      (hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (apTransmitVec a (commSignalVec rho etaCom (gHat ω) (xCom ω))
          (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) (xRad ω)) m))) =
      (fun ω ↦ a m * Complex.normSq (∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
        hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
          (commPrecoder (gHat ω m k)) * xCom ω k) +
        (1 - a m) * (etaSen m * rho * Complex.normSq (xRad ω))) := by
    intro m; ext ω
    exact normSq_hermitianInner_apTransmitVec_eq hN hRho d lam phiA phiE ha etaCom hEtaSen
      (gHat ω) (xCom ω) (xRad ω) m
  rw [integral_finsetSum Finset.univ (fun m _ ↦ by
    rw [hTerm m]
    exact ((hIntComm m).const_mul (a m)).add
      ((hIntRad.const_mul (etaSen m * rho)).const_mul (1 - a m)))]
  have hEach : ∀ m : Fin M, (∫ ω, Complex.normSq
      (hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (apTransmitVec a (commSignalVec rho etaCom (gHat ω) (xCom ω))
          (sensingSignalVec rho etaSen (sensingBeamformer M N d lam phiA phiE) (xRad ω)) m))) =
      (rho * ∑ k : Fin Kd, a m * etaCom m k * gamma m k) + rho * ((1 - a m) * etaSen m) := by
    intro m
    have hCon := congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω) (hTerm m)
    rw [hCon, integral_add ((hIntComm m).const_mul (a m))
      ((hIntRad.const_mul (etaSen m * rho)).const_mul (1 - a m)),
      integral_const_mul, hExpComm m, integral_const_mul, integral_const_mul, hExpRad, mul_one]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    · ring
  simp only [hEach, Finset.sum_add_distrib, ← Finset.mul_sum, aveSpatialPower_def,
    aveCommPower_def, aveSensingPower_def]
/-- Second-moment model on a measure space $\Omega$ capturing the statistical assumptions for the
sensing spatial power pattern: independent zero-mean user symbols and isotropic MMSE channel
estimates $\hat{\mathbf{g}}_{mk} \sim \mathcal{CN}(\mathbf{0}, \gamma_{mk} \mathbf{I}_N)$,
together with unit-power radar probing symbols. -/
structure SpatialPowerMomentModel (Ω : Type*) [MeasureSpace Ω] (M Kd N : ℕ)
    (rho d lam : ℝ) (phiA phiE : Fin M → ℝ) (etaCom gamma : Fin M → Fin Kd → ℝ) where
  /-- Random realization of the MMSE channel estimates $\hat{\mathbf{g}}_{mk}(\omega)$. -/
  gHat : Ω → Fin M → Fin Kd → Fin N → ℂ
  /-- Random realization of the downlink user data symbols $x_{c,k}(\omega)$. -/
  xCom : Ω → Fin Kd → ℂ
  /-- Random realization of the radar probing symbol $x_r(\omega)$. -/
  xRad : Ω → ℂ
  /-- Integrability of the squared communication projection at each AP $m$. -/
  integrable_commProj : ∀ m : Fin M, Integrable (fun ω ↦ Complex.normSq
    (∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
      hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (commPrecoder (gHat ω m k)) * xCom ω k))
  /-- Integrability of the squared radar symbol modulus $|x_r(\omega)|^2$. -/
  integrable_rad : Integrable (fun ω ↦ Complex.normSq (xRad ω))
  /-- Expected squared projection of the communication signal onto $\mathbf{a}_N(\phi_{m,t}^a,
  \phi_{m,t}^e)$ equals $\sum_{k \in \mathcal{K}_d} \eta_{mk} \rho \gamma_{mk}$. -/
  integral_commProj : ∀ m : Fin M, (∫ ω, Complex.normSq
    (∑ k : Fin Kd, (Real.sqrt (etaCom m k * rho) : ℂ) *
      hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (commPrecoder (gHat ω m k)) * xCom ω k)) = ∑ k : Fin Kd, etaCom m k * rho * gamma m k
  /-- Unit average power $\mathbb{E}\{|x_r|^2\} = 1$ of the radar probing symbol. -/
  integral_rad : (∫ ω, Complex.normSq (xRad ω)) = 1
/-- In any `SpatialPowerMomentModel`, the expected spatial power pattern equals the closed-form
sum $P^{\mathrm{ave}} = P^{\mathrm{ave}}_{\mathrm{Com}} + P^{\mathrm{ave}}_{\mathrm{Sen}}$. -/
theorem SpatialPowerMomentModel.integral_spatialPowerRealization_eq
    {Ω : Type*} [MeasureSpace Ω] {M Kd N : ℕ} {rho d lam : ℝ}
    {phiA phiE : Fin M → ℝ} {etaCom gamma : Fin M → Fin Kd → ℝ}
    (model : SpatialPowerMomentModel Ω M Kd N rho d lam phiA phiE etaCom gamma)
    (hN : 0 < N) (hRho : 0 ≤ rho) {a : Fin M → ℝ} (ha : IsBinaryMode a)
    {etaSen : Fin M → ℝ} (hEtaSen : ∀ m, 0 ≤ etaSen m) :
    (∫ ω, spatialPowerRealization rho d lam phiA phiE a etaCom etaSen
      (model.gHat ω) (model.xCom ω) (model.xRad ω)) =
    aveSpatialPower rho a etaCom gamma etaSen :=
  integral_spatialPowerRealization_eq_aveSpatialPower hN hRho d lam phiA phiE ha etaCom gamma
    hEtaSen model.gHat model.xCom model.xRad model.integrable_commProj model.integrable_rad
    model.integral_commProj model.integral_rad
/-- Canonical Dirac measure space instance on `Unit`, used to witness non-vacuity of
`SpatialPowerMomentModel` for arbitrary system dimensions $M, K_d, N > 0$. -/
private noncomputable instance : MeasureSpace Unit := ⟨Measure.dirac ()⟩

private instance : IsProbabilityMeasure (volume : Measure Unit) := by
  change IsProbabilityMeasure (Measure.dirac ()); infer_instance
/-- Concrete non-vacuous construction of `SpatialPowerMomentModel` on `(Unit, Measure.dirac ())`
for any $N > 0$, obtained by aligning each precoder with the unit-norm array response vector scaled
by $\sqrt{\gamma_{mk}}$ and picking orthogonal user phases. -/
noncomputable def canonicalSpatialPowerMomentModel {M Kd N : ℕ} (hN : 0 < N)
    (rho d lam : ℝ) (phiA phiE : Fin M → ℝ) (etaCom gamma : Fin M → Fin Kd → ℝ)
    (hOrth : ∀ m : Fin M,
      (∑ k : Fin Kd, Real.sqrt (etaCom m k * rho) * Real.sqrt (gamma m k)) ^ 2 =
      ∑ k : Fin Kd, etaCom m k * rho * gamma m k) :
    SpatialPowerMomentModel Unit M Kd N rho d lam phiA phiE etaCom gamma where
  gHat := fun _ m k q ↦
    (Real.sqrt (gamma m k) : ℂ) * star (losArrayResponse N d lam (phiA m) (phiE m) q)
  xCom := fun _ _ ↦ 1
  xRad := fun _ ↦ 1
  integrable_commProj := fun _ ↦ integrable_const _
  integrable_rad := integrable_const _
  integral_commProj := by
    intro m
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hInner : ∀ k : Fin Kd, hermitianInner (losArrayResponse N d lam (phiA m) (phiE m))
        (commPrecoder (fun q ↦ (Real.sqrt (gamma m k) : ℂ) *
          star (losArrayResponse N d lam (phiA m) (phiE m) q))) = (Real.sqrt (gamma m k) : ℂ) := by
      intro k
      have hPrec : commPrecoder (fun q ↦ (Real.sqrt (gamma m k) : ℂ) *
          star (losArrayResponse N d lam (phiA m) (phiE m) q)) =
          fun q ↦ (Real.sqrt (gamma m k) : ℂ) * losArrayResponse N d lam (phiA m) (phiE m) q := by
        ext q; simp [commPrecoder]
      rw [hPrec, hermitianInner_mul_right, hermitianInner_losArrayResponse_self hN, mul_one]
    simp only [hInner, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.normSq_ofReal, ← sq]
    exact hOrth m
  integral_rad := by
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      Complex.normSq_one]
/-- Mainlobe-to-Average-Sidelobe Ratio (MASR): $\mathrm{MASR}(\mathbf{a},
\boldsymbol{\eta}^{\mathrm{Com}}, \boldsymbol{\eta}^{\mathrm{Sen}}) = \frac{\sum_{m \in
\mathcal{M}} (1 - a_m) \eta_m}{\sum_{m \in \mathcal{M}} \sum_{k \in \mathcal{K}_d} a_m \eta_{mk}
\gamma_{mk}}$. -/
noncomputable def masr {M Kd : ℕ} (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, (1 - a m) * etaSen m) /
    (∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k)
theorem masr_def {M Kd : ℕ} (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    masr a etaCom gamma etaSen = (∑ m : Fin M, (1 - a m) * etaSen m) /
      (∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k) := by rfl
/-- For any nonzero maximum transmit power $\rho \ne 0$, the ratio of the average sensing spatial
power to the average communication spatial power equals the MASR:
$\frac{P^{\mathrm{ave}}_{\mathrm{Sen}}}{P^{\mathrm{ave}}_{\mathrm{Com}}} = \mathrm{MASR}$. -/
theorem aveSensingPower_div_aveCommPower_eq_masr {M Kd : ℕ} {rho : ℝ} (hRho : rho ≠ 0)
    (a : Fin M → ℝ) (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    aveSensingPower rho a etaSen / aveCommPower rho a etaCom gamma =
      masr a etaCom gamma etaSen := by
  unfold aveSensingPower aveCommPower masr; exact mul_div_mul_left _ _ hRho
theorem masr_nonneg {M Kd : ℕ} {a : Fin M → ℝ}
    {etaCom gamma : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ}
    (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hEtaSen : ∀ m, 0 ≤ etaSen m) :
    0 ≤ masr a etaCom gamma etaSen := by
  unfold masr; refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg (fun m _ ↦ mul_nonneg (ha.one_sub_nonneg m) (hEtaSen m))
  · exact Finset.sum_nonneg (fun m _ ↦ Finset.sum_nonneg (fun k _ ↦
      mul_nonneg (mul_nonneg (ha.nonneg m) (hEtaCom m k)) (hGamma m k)))
/-- When the average communication power denominator is strictly positive, the sensing MASR
requirement $\mathrm{MASR}(\mathbf{a}, \boldsymbol{\eta}^{\mathrm{Com}},
\boldsymbol{\eta}^{\mathrm{Sen}}) \ge \kappa$ is equivalent to the linear constraint $\kappa
\sum_{m \in \mathcal{M}} \sum_{k \in \mathcal{K}_d} a_m \eta_{mk} \gamma_{mk} \le \sum_{m \in
\mathcal{M}} (1 - a_m) \eta_m$. -/
theorem masr_ge_iff {M Kd : ℕ} (a : Fin M → ℝ)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (kappa : ℝ)
    (hDenom : 0 < ∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k) :
    kappa ≤ masr a etaCom gamma etaSen ↔
      kappa * (∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k) ≤
        ∑ m : Fin M, (1 - a m) * etaSen m :=
  le_div_iff₀ hDenom
/-- Under binary AP mode selection $a_m \in \{0, 1\}$, the MASR can be expressed directly in terms
of the S-AP set $\mathcal{A}_{\mathrm{Sen}}$ and C-AP set $\mathcal{A}_{\mathrm{Com}}$. -/
theorem masr_eq_sApSet_div_cApSet {M Kd : ℕ} {a : Fin M → ℝ} (ha : IsBinaryMode a)
    (etaCom gamma : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) :
    masr a etaCom gamma etaSen = (∑ m ∈ sApSet a, etaSen m) /
      (∑ m ∈ cApSet a, ∑ k : Fin Kd, etaCom m k * gamma m k) := by
  unfold masr; rw [sum_mul_one_sub_a_eq_sum_sApSet ha]
  congr 1
  have hComm : (∑ m : Fin M, ∑ k : Fin Kd, a m * etaCom m k * gamma m k) =
      ∑ m : Fin M, a m * (∑ k : Fin Kd, etaCom m k * gamma m k) := by
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hComm, sum_mul_a_eq_sum_cApSet ha]

/-! ### Section II-D: Closed-Form Downlink SINR and Spectral Efficiency -/

/-- Closed-form effective downlink signal-to-interference-plus-noise ratio
$\mathrm{SINR}_k(\mathbf{a}, \boldsymbol{\eta}^{\mathrm{Com}}, \boldsymbol{\eta}^{\mathrm{Sen}})$
for user $k$ under conjugate precoding: $$\mathrm{SINR}_k = \frac{\rho N^2 (\sum_{m \in
\mathcal{M}} a_m \eta_{mk}^{1/2} \gamma_{mk})^2} {\rho N \sum_{m \in \mathcal{M}} \sum_{k' \in
\mathcal{K}_d} a_m \eta_{mk'} \gamma_{mk'} \beta_{mk} + \rho \sum_{m \in \mathcal{M}} (1 - a_m)
\eta_m \beta_{mk} + 1}.$$ -/
noncomputable def downlinkSINR {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) : ℝ :=
  (rho * (N : ℝ) ^ 2 * (∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k) ^ 2) /
    (rho * (N : ℝ) * (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
      rho * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + 1)
theorem downlinkSINR_def {M Kd : ℕ} (N : ℕ) (rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) :
    downlinkSINR N rho a etaCom gamma beta etaSen k =
      (rho * (N : ℝ) ^ 2 * (∑ m : Fin M, a m * Real.sqrt (etaCom m k) * gamma m k) ^ 2) /
        (rho * (N : ℝ) * (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
          rho * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + 1) := by rfl
/-- Closed-form achievable downlink spectral efficiency $\mathrm{SE}_k = (1 - \frac{\tau_t}{\tau})
\log_2(1 + \mathrm{SINR}_k(\mathbf{a}, \boldsymbol{\eta}^{\mathrm{Com}},
\boldsymbol{\eta}^{\mathrm{Sen}}))$ for user $k$. -/
noncomputable def downlinkSE {M Kd : ℕ} (N : ℕ) (tau tauT rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) : ℝ :=
  (1 - tauT / tau) * Real.logb 2 (1 + downlinkSINR N rho a etaCom gamma beta etaSen k)
theorem downlinkSE_def {M Kd : ℕ} (N : ℕ) (tau tauT rho : ℝ) (a : Fin M → ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) :
    downlinkSE N tau tauT rho a etaCom gamma beta etaSen k =
      (1 - tauT / tau) * Real.logb 2 (1 + downlinkSINR N rho a etaCom gamma beta etaSen k) := by
  rfl
/-- The interference-plus-noise denominator of `downlinkSINR` is at least $1$ (and hence strictly
positive) whenever the power and fading parameters are nonnegative and $a_m \in \{0, 1\}$. -/
theorem one_le_downlinkSINR_denom {M Kd : ℕ} (N : ℕ) {rho : ℝ} {a : Fin M → ℝ}
    {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ}
    (hRho : 0 ≤ rho) (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k)
    (hEtaSen : ∀ m, 0 ≤ etaSen m) (k : Fin Kd) :
    1 ≤ rho * (N : ℝ) * (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
      rho * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + 1 := by
  have h1 : 0 ≤ rho * (N : ℝ) *
      (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) := by
    refine mul_nonneg (mul_nonneg hRho (Nat.cast_nonneg N))
      (Finset.sum_nonneg (fun m _ ↦ Finset.sum_nonneg (fun k' _ ↦ ?_)))
    exact mul_nonneg (mul_nonneg (mul_nonneg (ha.nonneg m) (hEtaCom m k')) (hGamma m k'))
      (hBeta m k)
  have h2 : 0 ≤ rho * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) := by
    refine mul_nonneg hRho (Finset.sum_nonneg (fun m _ ↦ ?_))
    exact mul_nonneg (mul_nonneg (ha.one_sub_nonneg m) (hEtaSen m)) (hBeta m k)
  linarith
theorem downlinkSINR_denom_pos {M Kd : ℕ} (N : ℕ) {rho : ℝ} {a : Fin M → ℝ}
    {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ}
    (hRho : 0 ≤ rho) (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k)
    (hEtaSen : ∀ m, 0 ≤ etaSen m) (k : Fin Kd) :
    0 < rho * (N : ℝ) * (∑ m : Fin M, ∑ k' : Fin Kd, a m * etaCom m k' * gamma m k' * beta m k) +
      rho * (∑ m : Fin M, (1 - a m) * etaSen m * beta m k) + 1 :=
  lt_of_lt_of_le zero_lt_one (one_le_downlinkSINR_denom N hRho ha hEtaCom hGamma hBeta hEtaSen k)
theorem downlinkSINR_nonneg {M Kd : ℕ} (N : ℕ) {rho : ℝ} {a : Fin M → ℝ}
    {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ}
    (hRho : 0 ≤ rho) (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k)
    (hEtaSen : ∀ m, 0 ≤ etaSen m) (k : Fin Kd) :
    0 ≤ downlinkSINR N rho a etaCom gamma beta etaSen k := by
  unfold downlinkSINR; refine div_nonneg ?_
    (le_of_lt (downlinkSINR_denom_pos N hRho ha hEtaCom hGamma hBeta hEtaSen k))
  exact mul_nonneg (mul_nonneg hRho (sq_nonneg (N : ℝ))) (sq_nonneg _)
theorem downlinkSE_nonneg {M Kd : ℕ} (N : ℕ) {tau tauT rho : ℝ} {a : Fin M → ℝ}
    {etaCom gamma beta : Fin M → Fin Kd → ℝ} {etaSen : Fin M → ℝ}
    (hTau : 0 < tau) (hTauT : tauT ≤ tau)
    (hRho : 0 ≤ rho) (ha : IsBinaryMode a) (hEtaCom : ∀ m k, 0 ≤ etaCom m k)
    (hGamma : ∀ m k, 0 ≤ gamma m k) (hBeta : ∀ m k, 0 ≤ beta m k)
    (hEtaSen : ∀ m, 0 ≤ etaSen m) (k : Fin Kd) :
    0 ≤ downlinkSE N tau tauT rho a etaCom gamma beta etaSen k := by
  unfold downlinkSE
  have hPref : 0 ≤ 1 - tauT / tau := by rw [sub_nonneg, div_le_one hTau]; exact hTauT
  have hSinr := downlinkSINR_nonneg N hRho ha hEtaCom hGamma hBeta hEtaSen k
  exact mul_nonneg hPref (Real.logb_nonneg one_lt_two (by linarith))
/-- When all APs are assigned to sensing mode ($a_m = 0$ for all $m$), the downlink SINR of every
user $k$ is $0$. -/
@[simp] theorem downlinkSINR_eq_zero_of_all_sensing {M Kd : ℕ} (N : ℕ) (rho : ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) :
    downlinkSINR N rho (fun _ ↦ 0) etaCom gamma beta etaSen k = 0 := by simp [downlinkSINR]
/-- When all APs are assigned to sensing mode ($a_m = 0$ for all $m$), the downlink spectral
efficiency of every user $k$ is $0$. -/
@[simp] theorem downlinkSE_eq_zero_of_all_sensing {M Kd : ℕ} (N : ℕ) (tau tauT rho : ℝ)
    (etaCom gamma beta : Fin M → Fin Kd → ℝ) (etaSen : Fin M → ℝ) (k : Fin Kd) :
    downlinkSE N tau tauT rho (fun _ ↦ 0) etaCom gamma beta etaSen k = 0 := by simp [downlinkSE]
/-- The spectral efficiency transformation $x \mapsto (1 - \tau_t / \tau) \log_2(1 + x)$ is
strictly increasing on $[0, \infty)$ whenever $0 < \tau$ and $\tau_t < \tau$. This justifies the
equivalence between maximizing the minimum per-user spectral efficiency and maximizing the minimum
per-user SINR. -/
theorem downlinkSE_strictMono_in_sinr {tau tauT s₁ s₂ : ℝ} (hTau : 0 < tau)
    (hTauT : tauT < tau) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) :
    (1 - tauT / tau) * Real.logb 2 (1 + s₁) <
      (1 - tauT / tau) * Real.logb 2 (1 + s₂) := by
  have hPref : 0 < 1 - tauT / tau := by rw [sub_pos, div_lt_one hTau]; exact hTauT
  refine mul_lt_mul_of_pos_left ?_ hPref
  exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
/-- Monotonicity equivalence between `downlinkSE` and `downlinkSINR` when $0 < \tau$ and $\tau_t <
\tau$. -/
theorem downlinkSE_le_iff_downlinkSINR_le {M Kd : ℕ} (N : ℕ) {tau tauT rho : ℝ}
    (hTau : 0 < tau) (hTauT : tauT < tau)
    {a₁ a₂ : Fin M → ℝ} {etaCom₁ etaCom₂ gamma beta : Fin M → Fin Kd → ℝ}
    {etaSen₁ etaSen₂ : Fin M → ℝ} {k₁ k₂ : Fin Kd}
    (hSinr₁ : 0 ≤ downlinkSINR N rho a₁ etaCom₁ gamma beta etaSen₁ k₁)
    (hSinr₂ : 0 ≤ downlinkSINR N rho a₂ etaCom₂ gamma beta etaSen₂ k₂) :
    downlinkSE N tau tauT rho a₁ etaCom₁ gamma beta etaSen₁ k₁ ≤
      downlinkSE N tau tauT rho a₂ etaCom₂ gamma beta etaSen₂ k₂ ↔
    downlinkSINR N rho a₁ etaCom₁ gamma beta etaSen₁ k₁ ≤
      downlinkSINR N rho a₂ etaCom₂ gamma beta etaSen₂ k₂ := by
  unfold downlinkSE
  have hPref : 0 < 1 - tauT / tau := by rw [sub_pos, div_lt_one hTau]; exact hTauT
  rw [mul_le_mul_iff_right₀ hPref]
  unfold Real.logb; have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_div_iff_of_pos_right hLog2,
    Real.log_le_log_iff (by linarith) (by linarith), add_le_add_iff_left]

end Papers.arxiv_2310_09032
