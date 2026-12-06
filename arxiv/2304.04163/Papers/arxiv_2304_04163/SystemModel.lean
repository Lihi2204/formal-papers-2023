module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v1), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model and Problem Formulation for RIS-Integrated Near-Space URLLC

This module formalizes Section II of *Energy-Efficient URLLC Service Provision via a Near-Space
Information Network* (`arXiv:2304.04163v1`), covering uniform linear array (ULA) steering vectors,
the reconfigurable intelligent surface (RIS) diagonal phase shift matrix, the BS-HAP line-of-sight
channel matrix, the HAP-UAV multipath channel vector, received signal and instantaneous SNR models,
the finite-blocklength URLLC maximum achievable coding rate (MAR) and decoding error probability
(DEP) via canonical `ProbabilityTheory.gaussianQ` and
`(ProbabilityTheory.gaussianReal 0 1).quantile`,
two-hop overall DEP, normalized resource variables, robot and system energy efficiency, and the
joint resource allocation feasibility predicates.

## Main declarations

* `Papers.arxiv_2304_04163.ulaSteeringVec`: Uniform linear array steering vector
  $\bm{a}(v) = [1, e^{-j 2\pi \bar{d} \sin v}, \dots, e^{-j 2\pi (d-1)\bar{d}\sin v}]^{\mathrm{T}}$.
* `Papers.arxiv_2304_04163.risPhaseMatrix`: RIS diagonal phase shift matrix
  $\bm{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$ and unitarity identities.
* `Papers.arxiv_2304_04163.bsHapChannel`: BS-HAP line-of-sight channel matrix
  $\bm{H} = \alpha \bm{a}_{\mathrm{RIS}}(\upsilon_{\mathrm{AoD}})
  \bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{AoA}})$.
* `Papers.arxiv_2304_04163.hapUavChannel`: HAP-UAV multipath channel vector
  $\bm{h} = \sum_{l=1}^L \beta_l \bm{a}_{\mathrm{RIS}}(\omega_l)$.
* `Papers.arxiv_2304_04163.cascadedGain`, `Papers.arxiv_2304_04163.uavReceivedSignal`,
  `Papers.arxiv_2304_04163.channelGainFactor`, `Papers.arxiv_2304_04163.uavSnr`: First-hop
  BS-HAP-UAV cascaded scalar gain $\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}$, received signal $y$,
  normalized gain factor $\Delta B = G|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2/\sigma_0^2$,
  and instantaneous SNR $\mathrm{SNR}_u$.
* `Papers.arxiv_2304_04163.robotReceivedSignal`, `Papers.arxiv_2304_04163.robotSnr`: Second-hop
  UAV-to-ground (UtG) received signal $y_k$ and instantaneous SNR $\mathrm{SNR}_k$.
* `Papers.arxiv_2304_04163.channelDispersion`, `Papers.arxiv_2304_04163.codingRate`,
  `Papers.arxiv_2304_04163.marRate`, `Papers.arxiv_2304_04163.urllcScore`,
  `Papers.arxiv_2304_04163.urllcDep`,
  `Papers.arxiv_2304_04163.codingRate_eq_marRate_iff_urllcDep_eq`: Finite-blocklength channel
  dispersion $V = 1 - (1 + \mathrm{SNR})^{-2}$, coding rate $R_* = F_*/b_*$, Polyanskiy-Poor-Verdú
  maximum achievable coding rate (MAR) $R_*$, score argument $f(b_*, \mathrm{SNR}_*)$, decoding
  error probability $\varepsilon_* = Q(f(b_*, \mathrm{SNR}_*))$, and exact inversion between the
  MAR rate formula and DEP expression.
* `Papers.arxiv_2304_04163.overallDep`: Two-hop overall decoding error probability
  $\varepsilon = (1 - \varepsilon_u)\varepsilon_k + \varepsilon_u = \varepsilon_k + \varepsilon_u -
  \varepsilon_u\varepsilon_k < \varepsilon_k + \varepsilon_u$.
* `Papers.arxiv_2304_04163.normPower`, `Papers.arxiv_2304_04163.normDep`,
  `Papers.arxiv_2304_04163.robotEnergyEfficiency`,
  `Papers.arxiv_2304_04163.sysEnergyEfficiency`: Normalized transmit power
  $\bar{p}_* = P_*/P_{\max}$, normalized DEP
  $\epsilon_* = \varepsilon_*/\varepsilon_*^{\mathrm{th}}$, per-robot energy efficiency $\eta_k$,
  and worst-case system energy efficiency $\min_{k \in \mathcal{K}} \eta_k$.
* `Papers.arxiv_2304_04163.IsFeasibleBlocklength`,
  `Papers.arxiv_2304_04163.IsFeasiblePower`, `Papers.arxiv_2304_04163.IsFeasibleRisPhase`,
  `Papers.arxiv_2304_04163.IsFeasibleJointResource`: Feasibility predicates for the joint
  resource optimization problem and benchmark non-vacuity witness.

## Source correspondence

* Section II.A, Eqs. (1)–(2) (lines 392–406):
  `Papers.arxiv_2304_04163.risPhaseMatrix`, `Papers.arxiv_2304_04163.cascadedGain`,
  `Papers.arxiv_2304_04163.uavReceivedSignal`, `Papers.arxiv_2304_04163.uavSnr`,
  `Papers.arxiv_2304_04163.robotReceivedSignal`, `Papers.arxiv_2304_04163.robotSnr`.
* Section II.B, Eq. (3) (line 415):
  `Papers.arxiv_2304_04163.ulaSteeringVec`, `Papers.arxiv_2304_04163.bsHapChannel`.
* Section II.C, Eq. (4) (line 432):
  `Papers.arxiv_2304_04163.hapUavChannel`.
* Section II.D, MAR equation (line 464) and Eq. (5) (lines 469–478):
  `Papers.arxiv_2304_04163.channelDispersion`, `Papers.arxiv_2304_04163.codingRate`,
  `Papers.arxiv_2304_04163.marRate`, `Papers.arxiv_2304_04163.urllcScore`,
  `Papers.arxiv_2304_04163.urllcDep`,
  `Papers.arxiv_2304_04163.codingRate_eq_marRate_iff_urllcDep_eq`.
* Section II.E, Eqs. (6)–(11) and Appendix D (line 1546):
  `Papers.arxiv_2304_04163.overallDep`, `Papers.arxiv_2304_04163.normPower`,
  `Papers.arxiv_2304_04163.normDep`, `Papers.arxiv_2304_04163.robotEnergyEfficiency`,
  `Papers.arxiv_2304_04163.sysEnergyEfficiency`, `Papers.arxiv_2304_04163.channelGainFactor`,
  `Papers.arxiv_2304_04163.IsFeasibleBlocklength`,
  `Papers.arxiv_2304_04163.IsFeasiblePower`, `Papers.arxiv_2304_04163.IsFeasibleRisPhase`,
  `Papers.arxiv_2304_04163.IsFeasibleJointResource`.

## Formalization Notes

* In Section II.A (line 395), the BS precoding vector is typed as
  $\bm{v} \in \mathbb{C}^{N \times 1}$ in prose, whereas the BS has $M$ antenna elements (line 381)
  and $\bm{H} \in \mathbb{C}^{N \times M}$ (line 391), so the product $\bm{H}\bm{v}$ in Eq. (1)
  requires $\bm{v} \in \mathbb{C}^M$. Similarly, in Section II.B (line 418), the dimensions of
  $\bm{a}_{\mathrm{RIS}}$ and $\bm{a}_{\mathrm{BS}}$ are written as $\mathbb{C}^M$ and
  $\mathbb{C}^N$ respectively, swapping $M$ (BS antennas) and $N$ (RIS reflecting elements); in
  Eqs. (3) and (4), $\bm{H} \in \mathbb{C}^{N \times M}$ and $\bm{h} \in \mathbb{C}^N$ require
  $\bm{a}_{\mathrm{RIS}} \in \mathbb{C}^N$ and $\bm{a}_{\mathrm{BS}} \in \mathbb{C}^M$. Our
  formalization parameterizes `ulaSteeringVec` by the array dimension $d$ and assigns
  $\bm{a}_{\mathrm{RIS}} : \mathrm{Fin}\,N \to \mathbb{C}$,
  $\bm{a}_{\mathrm{BS}} : \mathrm{Fin}\,M \to \mathbb{C}$, and
  $\bm{v} : \mathrm{Fin}\,M \to \mathbb{C}$.
* In Section II.B, Eq. (3) (line 416), $\bm{H}$ is printed as
  $\alpha \bm{a}_{\mathrm{RIS}}(\upsilon_{\mathrm{AoD}})
  \bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{AoA}})$, swapping the BS departure angle
  $\upsilon_{\mathrm{AoD}}$ and RIS arrival angle $\upsilon_{\mathrm{AoA}}$ relative to Lemma 1
  and Eqs. (23)–(25) (lines 790, 801, 835). `bsHapChannel` explicitly takes `(υRis υBs : ℝ)`
  so downstream derivations use the consistent RIS and BS angles.
* In Section II.A prose (line 387), RIS phase shifts are described as $\theta_n \in (0, 2\pi]$,
  whereas Eq. (11d) (line 551) writes $\phi_n \in [0, 2\pi)$; `IsFeasibleRisPhase` uses
  $[0, 2\pi)$ matching Eq. (11d).
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2304_04163

/-! ### Section II.A–II.B: ULA Steering Vectors and RIS Diagonal Phase Shift Matrix -/

/-- Uniform linear array (ULA) steering vector of length `d` with wavelength-normalized
inter-element spacing `dBar` and angle `υ`, given by
$n \mapsto \exp(-j 2\pi n \bar{d} \sin \upsilon)$. -/
@[nolint defsWithUnderscore]
noncomputable def ulaSteeringVec (d : ℕ) (dBar υ : ℝ) : Fin d → ℂ :=
  fun n ↦ Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) * dBar * Real.sin υ))

/-- Definitional unfolding of `ulaSteeringVec`. -/
theorem ulaSteeringVec_def (d : ℕ) (dBar υ : ℝ) :
    ulaSteeringVec d dBar υ =
      fun n : Fin d ↦ Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) * dBar * Real.sin υ)) := by
  rfl

/-- Componentwise evaluation of `ulaSteeringVec`. -/
@[simp, grind =]
lemma ulaSteeringVec_apply (d : ℕ) (dBar υ : ℝ) (n : Fin d) :
    ulaSteeringVec d dBar υ n =
      Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) * dBar * Real.sin υ)) := by
  rfl

/-- The initial entry (`n = 0`) of any non-empty ULA steering vector is `1`. -/
lemma ulaSteeringVec_zero (d : ℕ) [NeZero d] (dBar υ : ℝ) :
    ulaSteeringVec d dBar υ 0 = 1 := by
  simp [ulaSteeringVec_apply]

/-- Every entry of a ULA steering vector has unit complex norm. -/
lemma norm_ulaSteeringVec_apply (d : ℕ) (dBar υ : ℝ) (n : Fin d) :
    ‖ulaSteeringVec d dBar υ n‖ = 1 := by
  rw [ulaSteeringVec_apply]
  have h : -Complex.I * (2 * Real.pi * (n : ℝ) * dBar * Real.sin υ) =
      (-(2 * Real.pi * (n : ℝ) * dBar * Real.sin υ) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every entry of a ULA steering vector satisfies $\overline{a_n} a_n = 1$. -/
lemma star_ulaSteeringVec_mul_self (d : ℕ) (dBar υ : ℝ) (n : Fin d) :
    star (ulaSteeringVec d dBar υ n) * ulaSteeringVec d dBar υ n = 1 := by
  rw [Complex.star_def, Complex.conj_mul', norm_ulaSteeringVec_apply]
  simp

/-- The sum of squared magnitudes of a length-`d` ULA steering vector equals `d`. -/
theorem sum_norm_sq_ulaSteeringVec (d : ℕ) (dBar υ : ℝ) :
    (∑ n : Fin d, ‖ulaSteeringVec d dBar υ n‖ ^ 2) = (d : ℝ) := by
  simp only [norm_ulaSteeringVec_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The Hermitian inner product $\bm{a}^{\mathrm{H}}\bm{a}$ of a length-`d` ULA steering vector
with itself equals `d`. -/
theorem dotProduct_star_ulaSteeringVec_self (d : ℕ) (dBar υ : ℝ) :
    dotProduct (star (ulaSteeringVec d dBar υ)) (ulaSteeringVec d dBar υ) = (d : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_ulaSteeringVec_mul_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Diagonal phase shift matrix $\bm{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$
of an `N`-element reconfigurable intelligent surface (RIS). -/
@[nolint defsWithUnderscore]
noncomputable def risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ n : ℂ)))

/-- Definitional unfolding of `risPhaseMatrix`. -/
theorem risPhaseMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseMatrix θ = Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ n : ℂ))) := by
  rfl

/-- Diagonal entry $(n, n)$ of `risPhaseMatrix θ`. -/
@[simp, grind =]
lemma risPhaseMatrix_apply_same {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    risPhaseMatrix θ n n = Complex.exp (Complex.I * (θ n : ℂ)) := by
  simp [risPhaseMatrix]

/-- Off-diagonal entry $(i, j)$ ($i \neq j$) of `risPhaseMatrix θ` is zero. -/
@[simp, grind =]
lemma risPhaseMatrix_apply_ne {N : ℕ} (θ : Fin N → ℝ) {i j : Fin N} (h : i ≠ j) :
    risPhaseMatrix θ i j = 0 := by
  simp [risPhaseMatrix, h]

/-- Each diagonal entry of `risPhaseMatrix θ` has unit norm, modeling passive reflection
without power amplification. -/
lemma norm_risPhaseMatrix_apply_same {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    ‖risPhaseMatrix θ n n‖ = 1 := by
  rw [risPhaseMatrix_apply_same, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The conjugate transpose of `risPhaseMatrix θ` is `risPhaseMatrix (-θ)`. -/
theorem conjTranspose_risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) :
    (risPhaseMatrix θ).conjTranspose = risPhaseMatrix (-θ) := by
  rw [risPhaseMatrix_def, risPhaseMatrix_def, Matrix.diagonal_conjTranspose]
  congr 1
  ext n
  simp [Pi.neg_apply, ← Complex.exp_conj]

/-- The RIS phase shift matrix satisfies $\bm{\Theta}^{\mathrm{H}} \bm{\Theta} = \bm{I}_N$. -/
theorem conjTranspose_mul_risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) :
    (risPhaseMatrix θ).conjTranspose * risPhaseMatrix θ = 1 := by
  rw [conjTranspose_risPhaseMatrix, risPhaseMatrix_def, risPhaseMatrix_def,
    Matrix.diagonal_mul_diagonal]
  suffices (fun i : Fin N ↦ Complex.exp (Complex.I * ((-θ) i : ℂ)) *
      Complex.exp (Complex.I * (θ i : ℂ))) = fun _ ↦ 1 by
    rw [this, Matrix.diagonal_one]
  ext n
  rw [← Complex.exp_add]
  have h : Complex.I * ((-θ) n : ℂ) + Complex.I * (θ n : ℂ) = 0 := by
    simp
  rw [h, Complex.exp_zero]

/-- The RIS phase shift matrix satisfies $\bm{\Theta} \bm{\Theta}^{\mathrm{H}} = \bm{I}_N$. -/
theorem risPhaseMatrix_mul_conjTranspose {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseMatrix θ * (risPhaseMatrix θ).conjTranspose = 1 := by
  rw [conjTranspose_risPhaseMatrix, risPhaseMatrix_def, risPhaseMatrix_def,
    Matrix.diagonal_mul_diagonal]
  suffices (fun i : Fin N ↦ Complex.exp (Complex.I * (θ i : ℂ)) *
      Complex.exp (Complex.I * ((-θ) i : ℂ))) = fun _ ↦ 1 by
    rw [this, Matrix.diagonal_one]
  ext n
  rw [← Complex.exp_add]
  have h : Complex.I * (θ n : ℂ) + Complex.I * ((-θ) n : ℂ) = 0 := by
    simp
  rw [h, Complex.exp_zero]

/-! ### Section II.A–II.C: Channel Models, Received Signals, and Instantaneous SNRs -/

/-- Line-of-sight BS-HAP channel matrix
$\bm{H} = \alpha \bm{a}_{\mathrm{RIS}}(\upsilon_{\mathrm{RIS}})
\bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{BS}}) \in \mathbb{C}^{N \times M}$. -/
@[nolint defsWithUnderscore]
noncomputable def bsHapChannel {N M : ℕ} (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) :
    Matrix (Fin N) (Fin M) ℂ :=
  α • Matrix.vecMulVec (ulaSteeringVec N dBarRis υRis) (star (ulaSteeringVec M dBarBs υBs))

/-- Definitional unfolding of `bsHapChannel`. -/
theorem bsHapChannel_def {N M : ℕ} (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ) :
    bsHapChannel α dBarRis dBarBs υRis υBs =
      α • Matrix.vecMulVec (ulaSteeringVec N dBarRis υRis)
        (star (ulaSteeringVec M dBarBs υBs)) := by
  rfl

/-- Entrywise evaluation of `bsHapChannel`. -/
@[simp, grind =]
lemma bsHapChannel_apply {N M : ℕ} (α : ℂ) (dBarRis dBarBs υRis υBs : ℝ)
    (i : Fin N) (j : Fin M) :
    bsHapChannel α dBarRis dBarBs υRis υBs i j =
      α * (ulaSteeringVec N dBarRis υRis i * star (ulaSteeringVec M dBarBs υBs j)) := by
  simp [bsHapChannel, Matrix.vecMulVec_apply]

/-- Narrowband flat-fading multipath HAP-UAV channel vector
$\bm{h} = \sum_{l=1}^L \beta_l \bm{a}_{\mathrm{RIS}}(\omega_l) \in \mathbb{C}^N$. -/
@[nolint defsWithUnderscore]
noncomputable def hapUavChannel {N L : ℕ} (β : Fin L → ℂ) (dBarRis : ℝ) (ω : Fin L → ℝ) :
    Fin N → ℂ :=
  ∑ l : Fin L, β l • ulaSteeringVec N dBarRis (ω l)

/-- Definitional unfolding of `hapUavChannel`. -/
theorem hapUavChannel_def {N L : ℕ} (β : Fin L → ℂ) (dBarRis : ℝ) (ω : Fin L → ℝ) :
    hapUavChannel β dBarRis ω = ∑ l : Fin L, β l • ulaSteeringVec N dBarRis (ω l) := by
  rfl

/-- Componentwise evaluation of `hapUavChannel`. -/
@[simp, grind =]
lemma hapUavChannel_apply {N L : ℕ} (β : Fin L → ℂ) (dBarRis : ℝ) (ω : Fin L → ℝ) (n : Fin N) :
    hapUavChannel β dBarRis ω n = ∑ l : Fin L, β l * ulaSteeringVec N dBarRis (ω l) n := by
  simp [hapUavChannel]

/-- Effective cascaded complex channel amplitude $\bm{h}^{\mathrm{H}} \bm{\Theta} \bm{H} \bm{v}$
across the BS-HAP-UAV link. -/
@[nolint defsWithUnderscore]
noncomputable def cascadedGain {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) : ℂ :=
  dotProduct (star h) (Θ.mulVec (H.mulVec v))

/-- Definitional unfolding of `cascadedGain`. -/
theorem cascadedGain_def {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    cascadedGain h Θ H v = dotProduct (star h) (Θ.mulVec (H.mulVec v)) := by
  rfl

/-- Signal received at the UAV from the BS via the RIS-mounted HAP relay:
$y = \sqrt{P_b G}\,\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}\,u_1 + n$. -/
@[nolint defsWithUnderscore]
noncomputable def uavReceivedSignal {N M : ℕ} (Pb G : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ)
    (u1 nNoise : ℂ) : ℂ :=
  (Real.sqrt (Pb * G) : ℂ) * cascadedGain h Θ H v * u1 + nNoise

/-- Definitional unfolding of `uavReceivedSignal`. -/
theorem uavReceivedSignal_def {N M : ℕ} (Pb G : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ)
    (u1 nNoise : ℂ) :
    uavReceivedSignal Pb G h Θ H v u1 nNoise =
      (Real.sqrt (Pb * G) : ℂ) * cascadedGain h Θ H v * u1 + nNoise := by
  rfl

/-- Normalized BS-HAP-UAV cascaded power gain factor
$\Delta B = G |\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2 / \sigma_0^2$. -/
@[nolint defsWithUnderscore]
noncomputable def channelGainFactor {N M : ℕ} (G σ0Sq : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) : ℝ :=
  G * ‖cascadedGain h Θ H v‖ ^ 2 / σ0Sq

/-- Definitional unfolding of `channelGainFactor`. -/
theorem channelGainFactor_def {N M : ℕ} (G σ0Sq : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    channelGainFactor G σ0Sq h Θ H v = G * ‖cascadedGain h Θ H v‖ ^ 2 / σ0Sq := by
  rfl

/-- The cascaded power gain factor $\Delta B$ is nonnegative for nonnegative antenna gain `G`
and positive noise variance `σ0Sq`. -/
theorem channelGainFactor_nonneg {N M : ℕ} {G σ0Sq : ℝ} (hG : 0 ≤ G) (hσ : 0 < σ0Sq)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) :
    0 ≤ channelGainFactor G σ0Sq h Θ H v := by
  rw [channelGainFactor_def]
  positivity

/-- Instantaneous SNR experienced by the UAV on the BS-HAP-UAV link:
$\mathrm{SNR}_u = P_b G |\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2 / \sigma_0^2$. -/
@[nolint defsWithUnderscore]
noncomputable def uavSnr {N M : ℕ} (Pb G σ0Sq : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) : ℝ :=
  Pb * G * ‖cascadedGain h Θ H v‖ ^ 2 / σ0Sq

/-- Definitional unfolding of `uavSnr`. -/
theorem uavSnr_def {N M : ℕ} (Pb G σ0Sq : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    uavSnr Pb G σ0Sq h Θ H v = Pb * G * ‖cascadedGain h Θ H v‖ ^ 2 / σ0Sq := by
  rfl

/-- The instantaneous UAV SNR is nonnegative for nonnegative power `Pb`, nonnegative antenna
gain `G`, and positive noise variance `σ0Sq`. -/
theorem uavSnr_nonneg {N M : ℕ} {Pb G σ0Sq : ℝ} (hPb : 0 ≤ Pb) (hG : 0 ≤ G) (hσ : 0 < σ0Sq)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) :
    0 ≤ uavSnr Pb G σ0Sq h Θ H v := by
  rw [uavSnr_def]
  positivity

/-- Factorization of the UAV instantaneous SNR as $\mathrm{SNR}_u = P_b \Delta B$. -/
theorem uavSnr_eq_mul_channelGainFactor {N M : ℕ} (Pb G σ0Sq : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    uavSnr Pb G σ0Sq h Θ H v = Pb * channelGainFactor G σ0Sq h Θ H v := by
  rw [uavSnr_def, channelGainFactor_def]
  ring

/-- Signal received at ground robot `k` from the UAV in the second transmission phase:
$y_k = \sqrt{P_u} g_k u_2 + n_k$. -/
@[nolint defsWithUnderscore]
noncomputable def robotReceivedSignal (Pu : ℝ) (gk u2 nk : ℂ) : ℂ :=
  (Real.sqrt Pu : ℂ) * gk * u2 + nk

/-- Definitional unfolding of `robotReceivedSignal`. -/
theorem robotReceivedSignal_def (Pu : ℝ) (gk u2 nk : ℂ) :
    robotReceivedSignal Pu gk u2 nk = (Real.sqrt Pu : ℂ) * gk * u2 + nk := by
  rfl

/-- Instantaneous SNR experienced by ground robot `k` on the UAV-to-ground (UtG) link:
$\mathrm{SNR}_k = P_u |g_k|^2 / \sigma_k^2$. -/
@[nolint defsWithUnderscore]
noncomputable def robotSnr (Pu : ℝ) (gk : ℂ) (σkSq : ℝ) : ℝ :=
  Pu * ‖gk‖ ^ 2 / σkSq

/-- Definitional unfolding of `robotSnr`. -/
theorem robotSnr_def (Pu : ℝ) (gk : ℂ) (σkSq : ℝ) :
    robotSnr Pu gk σkSq = Pu * ‖gk‖ ^ 2 / σkSq := by
  rfl

/-- The instantaneous SNR at robot `k` is nonnegative for nonnegative UAV power `Pu` and
positive noise variance `σkSq`. -/
theorem robotSnr_nonneg {Pu σkSq : ℝ} (hPu : 0 ≤ Pu) (hσ : 0 < σkSq) (gk : ℂ) :
    0 ≤ robotSnr Pu gk σkSq := by
  rw [robotSnr_def]
  positivity

/-! ### Section II.D: Finite-Blocklength URLLC Coding Rate and Decoding Error Probability -/

/-- Finite-blocklength channel dispersion $V(\mathrm{SNR}) = 1 - (1 + \mathrm{SNR})^{-2}$. -/
@[nolint defsWithUnderscore]
noncomputable def channelDispersion (snr : ℝ) : ℝ :=
  1 - (1 + snr) ^ (-2 : ℤ)

/-- Definitional unfolding of `channelDispersion`. -/
theorem channelDispersion_def (snr : ℝ) :
    channelDispersion snr = 1 - (1 + snr) ^ (-2 : ℤ) := by
  rfl

/-- For strictly positive SNR, the channel dispersion is strictly positive. -/
theorem channelDispersion_pos {snr : ℝ} (h : 0 < snr) :
    0 < channelDispersion snr := by
  rw [channelDispersion_def, _root_.zpow_neg, zpow_two]
  have h1 : 1 < (1 + snr) * (1 + snr) := by nlinarith
  have h2 : ((1 + snr) * (1 + snr))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

/-- For strictly positive SNR, the channel dispersion is strictly less than `1`. -/
theorem channelDispersion_lt_one {snr : ℝ} (h : 0 < snr) :
    channelDispersion snr < 1 := by
  rw [channelDispersion_def]
  have h1 : 0 < 1 + snr := by linarith
  have h2 : 0 < (1 + snr) ^ (-2 : ℤ) := zpow_pos h1 (-2)
  linarith

/-- Channel coding rate $R_* = F_* / b_*$ (bits per symbol) for packet size $F_*$ and
blocklength $b_*$. -/
@[nolint defsWithUnderscore]
noncomputable def codingRate (F b : ℝ) : ℝ :=
  F / b

/-- Definitional unfolding of `codingRate`. -/
theorem codingRate_def (F b : ℝ) :
    codingRate F b = F / b := by
  rfl

/-- The coding rate is strictly positive for positive packet size and positive blocklength. -/
theorem codingRate_pos {F b : ℝ} (hF : 0 < F) (hb : 0 < b) :
    0 < codingRate F b :=
  div_pos hF hb

/-- Polyanskiy-Poor-Verdú finite-blocklength maximum achievable channel coding rate (MAR)
$R_* = \log_2(1 + \mathrm{SNR}_*) - \sqrt{\frac{1 - (1 + \mathrm{SNR}_*)^{-2}}{b_*}}
\frac{Q^{-1}(\varepsilon_*)}{\ln 2}$, where $Q^{-1}(\varepsilon_*)$ is represented via the
canonical standard Gaussian upper quantile `(gaussianReal 0 1).quantile (1 - ε)`. -/
@[nolint defsWithUnderscore]
noncomputable def marRate (snr b ε : ℝ) : ℝ :=
  Real.logb 2 (1 + snr) -
    Real.sqrt (channelDispersion snr / b) *
      ((gaussianReal 0 1).quantile (1 - ε)) / Real.log 2

/-- Definitional unfolding of `marRate`. -/
theorem marRate_def (snr b ε : ℝ) :
    marRate snr b ε =
      Real.logb 2 (1 + snr) -
        Real.sqrt (channelDispersion snr / b) *
          ((gaussianReal 0 1).quantile (1 - ε)) / Real.log 2 := by
  rfl

/-- Closed-form inverse error function representation of `marRate` for $\varepsilon \in (0, 1)$,
using `TauCeti.Probability.quantile_gaussianReal_zero_one`. -/
theorem marRate_eq_erfInv (snr b : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    marRate snr b ε =
      Real.logb 2 (1 + snr) -
        Real.sqrt (channelDispersion snr / b) *
          (Real.sqrt 2 * Real.erfInv (1 - 2 * ε)) / Real.log 2 := by
  have h1 : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
  rw [marRate_def, TauCeti.Probability.quantile_gaussianReal_zero_one h1,
    show 2 * (1 - ε) - 1 = 1 - 2 * ε by ring]

/-- Finite-blocklength argument $f(b_*, \mathrm{SNR}_*) =
\sqrt{\frac{b_*}{1 - (1 + \mathrm{SNR}_*)^{-2}}} (\log_2(1 + \mathrm{SNR}_*) - R_*) \ln 2$
of the Gaussian Q-function in the Polyanskiy-Poor-Verdú normal approximation. -/
@[nolint defsWithUnderscore]
noncomputable def urllcScore (F b snr : ℝ) : ℝ :=
  Real.sqrt (b / channelDispersion snr) * (Real.logb 2 (1 + snr) - codingRate F b) * Real.log 2

/-- Definitional unfolding of `urllcScore`. -/
theorem urllcScore_def (F b snr : ℝ) :
    urllcScore F b snr =
      Real.sqrt (b / channelDispersion snr) *
        (Real.logb 2 (1 + snr) - codingRate F b) * Real.log 2 := by
  rfl

/-- Finite-blocklength URLLC decoding error probability
$\varepsilon_* = Q(f(b_*, \mathrm{SNR}_*))$ using canonical `ProbabilityTheory.gaussianQ`. -/
@[nolint defsWithUnderscore]
noncomputable def urllcDep (F b snr : ℝ) : ℝ :=
  gaussianQ (urllcScore F b snr)

/-- Definitional unfolding of `urllcDep`. -/
theorem urllcDep_def (F b snr : ℝ) :
    urllcDep F b snr = gaussianQ (urllcScore F b snr) := by
  rfl

/-- The finite-blocklength URLLC decoding error probability is strictly positive. -/
theorem urllcDep_pos (F b snr : ℝ) : 0 < urllcDep F b snr :=
  gaussianQ_pos (urllcScore F b snr)

/-- The finite-blocklength URLLC decoding error probability is always nonnegative. -/
theorem urllcDep_nonneg (F b snr : ℝ) : 0 ≤ urllcDep F b snr :=
  gaussianQ_nonneg (urllcScore F b snr)

/-- The finite-blocklength URLLC decoding error probability is strictly less than `1`. -/
theorem urllcDep_lt_one (F b snr : ℝ) : urllcDep F b snr < 1 :=
  gaussianQ_lt_one (urllcScore F b snr)

/-- The finite-blocklength URLLC decoding error probability never exceeds `1`. -/
theorem urllcDep_le_one (F b snr : ℝ) : urllcDep F b snr ≤ 1 :=
  (urllcDep_lt_one F b snr).le

/-- Borel measurability of `channelDispersion`. -/
@[fun_prop]
lemma measurable_channelDispersion : Measurable channelDispersion := by
  unfold channelDispersion
  fun_prop

/-- Borel measurability of `urllcScore F b` in the SNR argument. -/
@[fun_prop]
lemma measurable_urllcScore (F b : ℝ) : Measurable (urllcScore F b) := by
  unfold urllcScore Real.logb
  have h1 : Measurable fun snr : ℝ ↦ Real.sqrt (b / channelDispersion snr) :=
    (measurable_const.div measurable_channelDispersion).sqrt
  have h2 : Measurable fun snr : ℝ ↦ Real.log (1 + snr) / Real.log 2 - codingRate F b :=
    (((measurable_const.add measurable_id).log).div_const _).sub measurable_const
  exact (h1.mul h2).mul measurable_const

/-- Borel measurability of `urllcDep F b` in the SNR argument. -/
@[fun_prop]
lemma measurable_urllcDep (F b : ℝ) : Measurable (urllcDep F b) :=
  continuous_gaussianQ.measurable.comp (measurable_urllcScore F b)

/-- Under any finite measure `P` and `AEMeasurable` UtG channel `gk`, the finite-blocklength URLLC
decoding error probability `urllcDep F b (robotSnr Pu (gk ω) σkSq)` is Bochner integrable. -/
lemma integrable_urllcDep_robotSnr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (F b Pu σkSq : ℝ) {gk : Ω → ℂ} (hgk : AEMeasurable gk P) :
    Integrable (fun ω : Ω ↦ urllcDep F b (robotSnr Pu (gk ω) σkSq)) P := by
  have hmeas : AEMeasurable (fun ω : Ω ↦ urllcDep F b (robotSnr Pu (gk ω) σkSq)) P := by
    have hsnr : AEMeasurable (fun ω : Ω ↦ robotSnr Pu (gk ω) σkSq) P := by
      unfold robotSnr
      exact ((measurable_norm.comp_aemeasurable hgk).pow_const 2 |>.const_mul Pu).div_const σkSq
    exact (measurable_urllcDep F b).comp_aemeasurable hsnr
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (urllcDep_nonneg F b _)]
  exact urllcDep_le_one F b _

/-- Under any probability measure `P` and `AEMeasurable` UtG channel `gk`, the expected URLLC
decoding error probability is strictly positive. -/
theorem urllcDep_robotSnr_integral_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F b Pu σkSq : ℝ) {gk : Ω → ℂ} (hgk : AEMeasurable gk P) :
    0 < ∫ ω : Ω, urllcDep F b (robotSnr Pu (gk ω) σkSq) ∂P := by
  have hint := integrable_urllcDep_robotSnr P F b Pu σkSq hgk
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ urllcDep_nonneg F b _) hint]
  have hsupp : Function.support (fun ω : Ω ↦ urllcDep F b (robotSnr Pu (gk ω) σkSq)) =
      Set.univ := by
    ext ω
    simp [(urllcDep_pos F b _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one


/-- Exact equivalence between the finite-blocklength MAR coding-rate equation
$R_* = \log_2(1 + \mathrm{SNR}_*) - \sqrt{V/b_*}\,Q^{-1}(\varepsilon_*)/\ln 2$ and the URLLC
DEP formula $\varepsilon_* = Q(f(b_*, \mathrm{SNR}_*))$ for `0 < snr`, `0 < b`, and
`ε ∈ Set.Ioo 0 1`. -/
theorem codingRate_eq_marRate_iff_urllcDep_eq {F b snr ε : ℝ}
    (hsnr : 0 < snr) (hb : 0 < b) (hε : ε ∈ Set.Ioo 0 1) :
    codingRate F b = marRate snr b ε ↔ ε = urllcDep F b snr := by
  have hV : 0 < channelDispersion snr := channelDispersion_pos hsnr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod :
      Real.sqrt (b / channelDispersion snr) * Real.sqrt (channelDispersion snr / b) = 1 := by
    rw [← Real.sqrt_mul (div_pos hb hV).le,
      show (b / channelDispersion snr) * (channelDispersion snr / b) = 1 by
        field_simp [hV.ne', hb.ne'], Real.sqrt_one]
  have h1 : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, by linarith [hε.1]⟩
  have hQinv : gaussianQ ((gaussianReal 0 1).quantile (1 - ε)) = ε := by
    rw [gaussianQ_quantile_gaussianReal h1]
    ring
  have hscore : urllcScore F b snr = (gaussianReal 0 1).quantile (1 - ε) ↔
      codingRate F b = marRate snr b ε := by
    rw [urllcScore_def, marRate_def]
    constructor
    · intro h
      have hdiv : Real.logb 2 (1 + snr) - codingRate F b =
          Real.sqrt (channelDispersion snr / b) * ((gaussianReal 0 1).quantile (1 - ε)) /
            Real.log 2 := by
        calc
          Real.logb 2 (1 + snr) - codingRate F b =
              Real.sqrt (channelDispersion snr / b) *
                (Real.sqrt (b / channelDispersion snr) *
                  (Real.logb 2 (1 + snr) - codingRate F b) * Real.log 2) / Real.log 2 := by
            rw [mul_assoc, ← mul_assoc (Real.sqrt (channelDispersion snr / b)),
              mul_comm (Real.sqrt (channelDispersion snr / b)), hprod, one_mul,
              mul_div_cancel_right₀ _ hlog2.ne']
          _ = Real.sqrt (channelDispersion snr / b) * ((gaussianReal 0 1).quantile (1 - ε)) /
                Real.log 2 := by
            rw [h]
      linarith
    · intro h
      have hsub : Real.logb 2 (1 + snr) - codingRate F b =
          Real.sqrt (channelDispersion snr / b) * ((gaussianReal 0 1).quantile (1 - ε)) /
            Real.log 2 := by
        linarith
      rw [hsub]
      calc
        Real.sqrt (b / channelDispersion snr) *
            (Real.sqrt (channelDispersion snr / b) * ((gaussianReal 0 1).quantile (1 - ε)) /
              Real.log 2) * Real.log 2 =
            (Real.sqrt (b / channelDispersion snr) * Real.sqrt (channelDispersion snr / b)) *
              ((gaussianReal 0 1).quantile (1 - ε)) * (Real.log 2 / Real.log 2) := by
          ring
        _ = (gaussianReal 0 1).quantile (1 - ε) := by
          rw [hprod, div_self hlog2.ne', one_mul, mul_one]
  rw [← hscore, urllcDep_def]
  calc
    urllcScore F b snr = (gaussianReal 0 1).quantile (1 - ε) ↔
        gaussianQ (urllcScore F b snr) = gaussianQ ((gaussianReal 0 1).quantile (1 - ε)) :=
      strictAnti_gaussianQ.injective.eq_iff.symm
    _ ↔ ε = gaussianQ (urllcScore F b snr) := by rw [hQinv, eq_comm]

/-- At the Shannon threshold $\mathrm{SNR}_* = 2^{R_*} - 1$, the finite-blocklength score
$f(b_*, 2^{R_*} - 1)$ vanishes. -/
@[simp, grind =]
theorem urllcScore_two_rpow_codingRate_sub_one (F b : ℝ) :
    urllcScore F b ((2 : ℝ) ^ (codingRate F b) - 1) = 0 := by
  rw [urllcScore_def, add_sub_cancel, Real.logb_rpow (by norm_num) (by norm_num), sub_self,
    mul_zero, zero_mul]

/-- At the Shannon threshold $\mathrm{SNR}_* = 2^{R_*} - 1$, the finite-blocklength URLLC
decoding error probability equals $1/2$. -/
@[simp, grind =]
theorem urllcDep_two_rpow_codingRate_sub_one (F b : ℝ) :
    urllcDep F b ((2 : ℝ) ^ (codingRate F b) - 1) = 1 / 2 := by
  rw [urllcDep_def, urllcScore_two_rpow_codingRate_sub_one, gaussianQ_zero]

/-! ### Section II.E: Overall Two-Hop DEP, Energy Efficiency, and Problem Formulation -/

/-- Overall two-hop decoding error probability $\varepsilon = (1 - \varepsilon_u)\varepsilon_k +
\varepsilon_u$ experienced by robot `k` under decode-and-forward relaying at the UAV. -/
@[nolint defsWithUnderscore]
def overallDep (εu εk : ℝ) : ℝ :=
  (1 - εu) * εk + εu

/-- Definitional unfolding of `overallDep`. -/
theorem overallDep_def (εu εk : ℝ) :
    overallDep εu εk = (1 - εu) * εk + εu := by
  rfl

/-- Algebraic expansion $\varepsilon = \varepsilon_k + \varepsilon_u - \varepsilon_u \varepsilon_k$
of the two-hop overall decoding error probability. -/
@[simp, grind =]
lemma overallDep_eq_add_sub_mul (εu εk : ℝ) :
    overallDep εu εk = εk + εu - εu * εk := by
  rw [overallDep_def]
  ring

/-- When both hop decoding error probabilities are strictly positive, the overall DEP is strictly
less than their sum $\varepsilon_k + \varepsilon_u$. -/
theorem overallDep_lt_add {εu εk : ℝ} (hεu : 0 < εu) (hεk : 0 < εk) :
    overallDep εu εk < εk + εu := by
  rw [overallDep_eq_add_sub_mul]
  linarith [mul_pos hεu hεk]

/-- If $\varepsilon_u, \varepsilon_k \in [0, 1]$, then the overall two-hop DEP lies in $[0, 1]$. -/
theorem overallDep_mem_Icc {εu εk : ℝ} (hu : εu ∈ Set.Icc 0 1) (hk : εk ∈ Set.Icc 0 1) :
    overallDep εu εk ∈ Set.Icc 0 1 := by
  rcases hu with ⟨hu0, hu1⟩
  rcases hk with ⟨hk0, hk1⟩
  constructor
  · rw [overallDep_def]
    nlinarith
  · have h : 1 - overallDep εu εk = (1 - εu) * (1 - εk) := by
      rw [overallDep_def]
      ring
    have hprod : 0 ≤ (1 - εu) * (1 - εk) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Normalized transmit power $\bar{p}_* = P_* / P_{\max}$. -/
@[nolint defsWithUnderscore]
noncomputable def normPower (P Pmax : ℝ) : ℝ :=
  P / Pmax

/-- Definitional unfolding of `normPower`. -/
theorem normPower_def (P Pmax : ℝ) :
    normPower P Pmax = P / Pmax := by
  rfl

/-- If $0 < P \le P_{\max}$, then the normalized transmit power lies in $(0, 1]$. -/
theorem normPower_mem_Ioc {P Pmax : ℝ} (hP0 : 0 < P) (hPM : P ≤ Pmax) :
    normPower P Pmax ∈ Set.Ioc 0 1 := by
  have hPmax : 0 < Pmax := lt_of_lt_of_le hP0 hPM
  rw [normPower_def]
  exact ⟨div_pos hP0 hPmax, (div_le_one hPmax).mpr hPM⟩

/-- Normalized decoding error probability $\epsilon_* = \varepsilon_* / \varepsilon_*^{\mathrm{th}}$
relative to the tolerable threshold $\varepsilon_*^{\mathrm{th}}$. -/
@[nolint defsWithUnderscore]
noncomputable def normDep (ε εTh : ℝ) : ℝ :=
  ε / εTh

/-- Definitional unfolding of `normDep`. -/
theorem normDep_def (ε εTh : ℝ) :
    normDep ε εTh = ε / εTh := by
  rfl

/-- For a strictly positive reliability threshold $\varepsilon^{\mathrm{th}} > 0$, the normalized
DEP satisfies $\epsilon \le 1$ if and only if $\varepsilon \le \varepsilon^{\mathrm{th}}$. -/
theorem normDep_le_one_iff {ε εTh : ℝ} (hTh : 0 < εTh) :
    normDep ε εTh ≤ 1 ↔ ε ≤ εTh := by
  rw [normDep_def, div_le_one hTh]

/-- Per-robot energy efficiency
$\eta_k = \frac{R_u(1 - \varepsilon_u/\varepsilon_u^{\mathrm{th}}) +
R_k(1 - \varepsilon_k/\varepsilon_k^{\mathrm{th}})}{P_b/P_B + P_u/P_U}$. -/
@[nolint defsWithUnderscore]
noncomputable def robotEnergyEfficiency (Ru Rk εu εuTh εk εkTh Pb PB Pu PU : ℝ) : ℝ :=
  (Ru * (1 - normDep εu εuTh) + Rk * (1 - normDep εk εkTh)) /
    (normPower Pb PB + normPower Pu PU)

/-- Definitional unfolding of `robotEnergyEfficiency`. -/
theorem robotEnergyEfficiency_def (Ru Rk εu εuTh εk εkTh Pb PB Pu PU : ℝ) :
    robotEnergyEfficiency Ru Rk εu εuTh εk εkTh Pb PB Pu PU =
      (Ru * (1 - normDep εu εuTh) + Rk * (1 - normDep εk εkTh)) /
        (normPower Pb PB + normPower Pu PU) := by
  rfl

/-- Under feasible reliability ($\varepsilon_u \le \varepsilon_u^{\mathrm{th}}$,
$\varepsilon_k \le \varepsilon_k^{\mathrm{th}}$) and positive transmit powers, the per-robot
energy efficiency $\eta_k$ is nonnegative. -/
theorem robotEnergyEfficiency_nonneg {Ru Rk εu εuTh εk εkTh Pb PB Pu PU : ℝ}
    (hRu : 0 ≤ Ru) (hRk : 0 ≤ Rk) (hεu : εu ≤ εuTh) (hεuTh : 0 < εuTh)
    (hεk : εk ≤ εkTh) (hεkTh : 0 < εkTh) (hPb : 0 < Pb) (hPB : 0 < PB)
    (hPu : 0 < Pu) (hPU : 0 < PU) :
    0 ≤ robotEnergyEfficiency Ru Rk εu εuTh εk εkTh Pb PB Pu PU := by
  rw [robotEnergyEfficiency_def]
  have hu : normDep εu εuTh ≤ 1 := (normDep_le_one_iff hεuTh).mpr hεu
  have hk : normDep εk εkTh ≤ 1 := (normDep_le_one_iff hεkTh).mpr hεk
  have hnum : 0 ≤ Ru * (1 - normDep εu εuTh) + Rk * (1 - normDep εk εkTh) :=
    add_nonneg (mul_nonneg hRu (by linarith)) (mul_nonneg hRk (by linarith))
  have hden : 0 < normPower Pb PB + normPower Pu PU := by
    rw [normPower_def, normPower_def]
    positivity
  exact div_nonneg hnum hden.le

/-- Worst-case (minimum over all robots $k \in \mathcal{K}$) system energy efficiency
$\min_{k \in \mathcal{K}} \eta_k$, forming the max-min objective function of the joint resource
optimization problem. -/
@[nolint defsWithUnderscore]
noncomputable def sysEnergyEfficiency {K : Type*} [Fintype K] [Nonempty K]
    (Ru : ℝ) (Rk : K → ℝ) (εu εuTh : ℝ) (εk εkTh : K → ℝ) (Pb PB Pu PU : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k ↦ robotEnergyEfficiency Ru (Rk k) εu εuTh (εk k) (εkTh k) Pb PB Pu PU)

/-- Definitional unfolding of `sysEnergyEfficiency`. -/
theorem sysEnergyEfficiency_def {K : Type*} [Fintype K] [Nonempty K]
    (Ru : ℝ) (Rk : K → ℝ) (εu εuTh : ℝ) (εk εkTh : K → ℝ) (Pb PB Pu PU : ℝ) :
    sysEnergyEfficiency Ru Rk εu εuTh εk εkTh Pb PB Pu PU =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ robotEnergyEfficiency Ru (Rk k) εu εuTh (εk k) (εkTh k) Pb PB Pu PU) := by
  rfl

/-- The system energy efficiency is bounded above by the energy efficiency of each individual
robot $k \in \mathcal{K}$. -/
theorem sysEnergyEfficiency_le_robotEnergyEfficiency {K : Type*} [Fintype K] [Nonempty K]
    (Ru : ℝ) (Rk : K → ℝ) (εu εuTh : ℝ) (εk εkTh : K → ℝ) (Pb PB Pu PU : ℝ) (k : K) :
    sysEnergyEfficiency Ru Rk εu εuTh εk εkTh Pb PB Pu PU ≤
      robotEnergyEfficiency Ru (Rk k) εu εuTh (εk k) (εkTh k) Pb PB Pu PU :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Feasibility of a positive integer blocklength $b \in \mathbb{Z}^+$ within
$[B^{\min}, B^{\max}]$. -/
@[nolint defsWithUnderscore]
def IsFeasibleBlocklength (Bmin Bmax b : ℕ) : Prop :=
  0 < b ∧ Bmin ≤ b ∧ b ≤ Bmax

/-- Definitional unfolding of `IsFeasibleBlocklength`. -/
theorem IsFeasibleBlocklength_def (Bmin Bmax b : ℕ) :
    IsFeasibleBlocklength Bmin Bmax b = (0 < b ∧ Bmin ≤ b ∧ b ≤ Bmax) := by
  rfl

/-- Characterization of `IsFeasibleBlocklength`. -/
lemma isFeasibleBlocklength_iff (Bmin Bmax b : ℕ) :
    IsFeasibleBlocklength Bmin Bmax b ↔ 0 < b ∧ Bmin ≤ b ∧ b ≤ Bmax :=
  Iff.rfl

/-- Feasibility of transmit power $0 < P \le P_{\max}$. -/
@[nolint defsWithUnderscore]
def IsFeasiblePower (Pmax P : ℝ) : Prop :=
  0 < P ∧ P ≤ Pmax

/-- Definitional unfolding of `IsFeasiblePower`. -/
theorem IsFeasiblePower_def (Pmax P : ℝ) :
    IsFeasiblePower Pmax P = (0 < P ∧ P ≤ Pmax) := by
  rfl

/-- Characterization of `IsFeasiblePower`. -/
lemma isFeasiblePower_iff (Pmax P : ℝ) :
    IsFeasiblePower Pmax P ↔ 0 < P ∧ P ≤ Pmax :=
  Iff.rfl

/-- Feasibility of RIS phase shifts $\phi_n \in [0, 2\pi)$ for all $n \in \{1, \dots, N\}$. -/
@[nolint defsWithUnderscore]
def IsFeasibleRisPhase {N : ℕ} (φ : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, φ n ∈ Set.Ico 0 (2 * Real.pi)

/-- Definitional unfolding of `IsFeasibleRisPhase`. -/
theorem IsFeasibleRisPhase_def {N : ℕ} (φ : Fin N → ℝ) :
    IsFeasibleRisPhase φ = (∀ n : Fin N, φ n ∈ Set.Ico 0 (2 * Real.pi)) := by
  rfl

/-- Characterization of `IsFeasibleRisPhase`. -/
@[simp, grind =]
lemma isFeasibleRisPhase_iff {N : ℕ} (φ : Fin N → ℝ) :
    IsFeasibleRisPhase φ ↔ ∀ n : Fin N, φ n ∈ Set.Ico 0 (2 * Real.pi) :=
  Iff.rfl

/-- Coupled feasibility predicate for the joint resource optimization problem (Eq. (11),
together with probability/measurability regularity on `(P, gk)`
and unit-norm BS precoder constraint) over BS precoding vector $\bm{v}$, BS blocklength $b_u$,
UAV-robot blocklengths $\{b_k\}$, transmit powers $P_b, P_u$, and RIS phase shifts $\{\phi_n\}$,
binding `IsProbabilityMeasure P`, `∀ k, AEMeasurable (gk k) P`, $\sum_{m=1}^M |v_m|^2 = 1$,
$\varepsilon_u = Q(f(b_u, \mathrm{SNR}_u)) \le \varepsilon_u^{\mathrm{th}}$, and
$\mathbb{E}[Q(f(b_k, \mathrm{SNR}_k))] \le \varepsilon_k^{\mathrm{th}}$. -/
@[nolint defsWithUnderscore]
def IsFeasibleJointResource {K Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Measure Ω) (BuMin BuMax Bmin Bmax : ℕ) (PB PU FB G σ0Sq εuTh : ℝ)
    (Fk : K → ℝ) (gk : K → Ω → ℂ) (σkSq εkTh : K → ℝ)
    (h : Fin N → ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (bu : ℕ) (bk : K → ℕ) (Pb Pu : ℝ) (φ : Fin N → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ k : K, AEMeasurable (gk k) P) ∧
    (∑ m : Fin M, ‖v m‖ ^ 2) = 1 ∧
    IsFeasibleBlocklength BuMin BuMax bu ∧
    (∀ k : K, IsFeasibleBlocklength Bmin Bmax (bk k)) ∧
    IsFeasiblePower PB Pb ∧
    IsFeasiblePower PU Pu ∧
    IsFeasibleRisPhase φ ∧
    urllcDep FB bu (uavSnr Pb G σ0Sq h (risPhaseMatrix φ) H v) ≤ εuTh ∧
    (∀ k : K,
      (∫ ω : Ω, urllcDep (Fk k) (bk k) (robotSnr Pu (gk k ω) (σkSq k)) ∂P) ≤ εkTh k)

/-- Definitional unfolding of `IsFeasibleJointResource`. -/
theorem IsFeasibleJointResource_def {K Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Measure Ω) (BuMin BuMax Bmin Bmax : ℕ) (PB PU FB G σ0Sq εuTh : ℝ)
    (Fk : K → ℝ) (gk : K → Ω → ℂ) (σkSq εkTh : K → ℝ)
    (h : Fin N → ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (bu : ℕ) (bk : K → ℕ) (Pb Pu : ℝ) (φ : Fin N → ℝ) :
    IsFeasibleJointResource P BuMin BuMax Bmin Bmax PB PU FB G σ0Sq εuTh Fk gk σkSq εkTh
        h H v bu bk Pb Pu φ =
      (IsProbabilityMeasure P ∧
        (∀ k : K, AEMeasurable (gk k) P) ∧
        (∑ m : Fin M, ‖v m‖ ^ 2) = 1 ∧
        IsFeasibleBlocklength BuMin BuMax bu ∧
        (∀ k : K, IsFeasibleBlocklength Bmin Bmax (bk k)) ∧
        IsFeasiblePower PB Pb ∧
        IsFeasiblePower PU Pu ∧
        IsFeasibleRisPhase φ ∧
        urllcDep FB bu (uavSnr Pb G σ0Sq h (risPhaseMatrix φ) H v) ≤ εuTh ∧
        (∀ k : K,
          (∫ ω : Ω, urllcDep (Fk k) (bk k) (robotSnr Pu (gk k ω) (σkSq k)) ∂P) ≤ εkTh k)) := by
  rfl

/-- Characterization of `IsFeasibleJointResource`. -/
lemma isFeasibleJointResource_iff {K Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Measure Ω) (BuMin BuMax Bmin Bmax : ℕ) (PB PU FB G σ0Sq εuTh : ℝ)
    (Fk : K → ℝ) (gk : K → Ω → ℂ) (σkSq εkTh : K → ℝ)
    (h : Fin N → ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (bu : ℕ) (bk : K → ℕ) (Pb Pu : ℝ) (φ : Fin N → ℝ) :
    IsFeasibleJointResource P BuMin BuMax Bmin Bmax PB PU FB G σ0Sq εuTh Fk gk σkSq εkTh
        h H v bu bk Pb Pu φ ↔
      IsProbabilityMeasure P ∧
        (∀ k : K, AEMeasurable (gk k) P) ∧
        (∑ m : Fin M, ‖v m‖ ^ 2) = 1 ∧
        IsFeasibleBlocklength BuMin BuMax bu ∧
        (∀ k : K, IsFeasibleBlocklength Bmin Bmax (bk k)) ∧
        IsFeasiblePower PB Pb ∧
        IsFeasiblePower PU Pu ∧
        IsFeasibleRisPhase φ ∧
        urllcDep FB bu (uavSnr Pb G σ0Sq h (risPhaseMatrix φ) H v) ≤ εuTh ∧
        (∀ k : K,
          (∫ ω : Ω, urllcDep (Fk k) (bk k) (robotSnr Pu (gk k ω) (σkSq k)) ∂P) ≤ εkTh k) :=
  Iff.rfl

private lemma urllcDep_80_100_le {snr : ℝ} (hsnr : 15 ≤ snr) :
    urllcDep 80 100 snr ≤ 1 / 100000 := by
  have hsnr_pos : 0 < snr := by linarith
  have hV_pos : 0 < channelDispersion snr := channelDispersion_pos hsnr_pos
  have hV_lt : channelDispersion snr < 1 := channelDispersion_lt_one hsnr_pos
  have hdiv : (100 : ℝ) ≤ 100 / channelDispersion snr := (le_div_iff₀ hV_pos).mpr (by nlinarith)
  have hsqrt : (10 : ℝ) ≤ Real.sqrt (100 / channelDispersion snr) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10), show (10 : ℝ) ^ 2 = 100 by norm_num]
    exact Real.sqrt_le_sqrt hdiv
  have hlogb : (4 : ℝ) ≤ Real.logb 2 (1 + snr) := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ 1 + snr := by norm_num; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2_pos,
      show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) h16
  have hrate : codingRate 80 100 = 4 / 5 := by
    rw [codingRate_def]
    norm_num
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hscore : (6 : ℝ) ≤ urllcScore 80 100 snr := by
    rw [urllcScore_def, hrate]
    have hdiff : (16 / 5 : ℝ) ≤ Real.logb 2 (1 + snr) - 4 / 5 := by linarith
    have hmul : (16 : ℝ) ≤ Real.sqrt (100 / channelDispersion snr) *
        (Real.logb 2 (1 + snr) - 4 / 5) * Real.log 2 := by
      have h1 : 10 * (16 / 5 : ℝ) ≤
          Real.sqrt (100 / channelDispersion snr) * (Real.logb 2 (1 + snr) - 4 / 5) :=
        mul_le_mul hsqrt hdiff (by norm_num) (Real.sqrt_nonneg _)
      have h2 : 32 * (1 / 2 : ℝ) ≤
          Real.sqrt (100 / channelDispersion snr) * (Real.logb 2 (1 + snr) - 4 / 5) * Real.log 2 :=
        mul_le_mul (by linarith) hlog2 (by norm_num) (by linarith)
      linarith
    linarith
  have hQ : urllcDep 80 100 snr ≤ gaussianQ 6 := antitone_gaussianQ hscore
  have hC : gaussianQ 6 ≤ (1 / 2) * Real.exp (-((6 : ℝ) ^ 2) / 2) :=
    gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp18 : (2 : ℝ) ^ 18 ≤ Real.exp 18 := by
    rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hexp1.le 18
  have hexp_neg : Real.exp (-((6 : ℝ) ^ 2) / 2) ≤ (2 : ℝ)⁻¹ ^ 18 := by
    rw [show -((6 : ℝ) ^ 2) / 2 = -(18 : ℝ) by norm_num, Real.exp_neg, inv_pow]
    exact inv_anti₀ (by positivity) hexp18
  have hbound : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ 18 ≤ 1 / 100000 := by norm_num
  linarith

/-- Non-vacuity of the coupled joint resource optimization problem (Eq. (11)) on the concrete
Section V.A benchmark parameters ($M = 32$, $N = 128$, $L = 8$, $K = 10$,
$B_u^{\min} = B^{\min} = 100 \le B_u^{\max} = B^{\max} = 1000$, $F_B = F_k = 80$,
$P_B = 120\,\mathrm{W}$, $P_U = 1/2\,\mathrm{W}$, $G = 4\,\mathrm{dB}$,
$\sigma_0^2 = -134\,\mathrm{dBm}$, $\sigma_k^2 = -143\,\mathrm{dBm}$, and
$\varepsilon_u^{\mathrm{th}} = \varepsilon_k^{\mathrm{th}} = 5 \times 10^{-5}$), under physical
channels `bsHapChannel`, `hapUavChannel`, and Rayleigh-faded `stdComplexGaussianMeasure`, with
strictly positive first-hop and expected second-hop DEPs. -/
theorem exists_isFeasibleJointResource_benchmark :
    let h := hapUavChannel (N := 128) (L := 8) (fun _ ↦ ((1 / 100000 : ℝ) : ℂ)) (1 / 2)
      (fun _ ↦ 0)
    let H := bsHapChannel (N := 128) (M := 32) ((1 / 100000 : ℝ) : ℂ) (1 / 2) (1 / 2) 0 0
    let G : ℝ := (10 : ℝ) ^ (4 / 10 : ℝ)
    let σ0Sq : ℝ := (10 : ℝ) ^ (-(164 / 10 : ℝ))
    let σkSq : Fin 10 → ℝ := fun _ ↦ (10 : ℝ) ^ (-(173 / 10 : ℝ))
    let gk : Fin 10 → ℂ → ℂ := fun _ z ↦ ((1 / 100000 : ℝ) : ℂ) * z
    ∃ (v : Fin 32 → ℂ) (bu : ℕ) (bk : Fin 10 → ℕ) (Pb Pu : ℝ) (φ : Fin 128 → ℝ),
      0 < urllcDep 80 bu (uavSnr Pb G σ0Sq h (risPhaseMatrix φ) H v) ∧
      (∀ k : Fin 10,
        0 < ∫ z : ℂ, urllcDep 80 (bk k) (robotSnr Pu (gk k z) (σkSq k))
          ∂stdComplexGaussianMeasure) ∧
      IsFeasibleJointResource stdComplexGaussianMeasure 100 1000 100 1000 120 (1 / 2) 80
        G σ0Sq (5 / 100000) (fun _ ↦ 80) gk σkSq (fun _ ↦ 5 / 100000) h H v bu bk Pb Pu φ := by
  intro h H G σ0Sq σkSq gk
  let v : Fin 32 → ℂ := fun m ↦ (Real.sqrt 32 : ℂ)⁻¹ * ulaSteeringVec 32 (1 / 2) 0 m
  refine ⟨v, 100, fun _ ↦ 100, 120, 1 / 2, fun _ ↦ 0, ?_, ?_, ?_⟩
  · exact urllcDep_pos 80 100 _
  · intro k
    have hgk : AEMeasurable (gk k) stdComplexGaussianMeasure := by
      dsimp only [gk]
      fun_prop
    exact urllcDep_robotSnr_integral_pos stdComplexGaussianMeasure 80 100 (1 / 2) (σkSq k) hgk
  · have hv_norm : (∑ m : Fin 32, ‖v m‖ ^ 2) = 1 := by
      have h32 : (0 : ℝ) < 32 := by norm_num
      have hterm : ∀ m : Fin 32, ‖v m‖ ^ 2 = (32 : ℝ)⁻¹ := by
        intro m
        dsimp only [v]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_ulaSteeringVec_apply, mul_one, inv_pow, Real.sq_sqrt h32.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hbu : IsFeasibleBlocklength 100 1000 100 := by
      rw [isFeasibleBlocklength_iff]
      decide
    have hbk : ∀ k : Fin 10, IsFeasibleBlocklength 100 1000 100 := fun _ ↦ hbu
    have hPb : IsFeasiblePower 120 120 := by
      rw [isFeasiblePower_iff]
      norm_num
    have hPu : IsFeasiblePower (1 / 2) (1 / 2) := by
      rw [isFeasiblePower_iff]
      norm_num
    have hφ : IsFeasibleRisPhase (fun _ : Fin 128 ↦ (0 : ℝ)) := by
      rw [isFeasibleRisPhase_iff]
      intro _
      exact ⟨le_rfl, by positivity⟩
    have huav : urllcDep 80 100 (uavSnr 120 G σ0Sq h (risPhaseMatrix (fun _ ↦ 0)) H v) ≤
        5 / 100000 := by
      have hΘ : risPhaseMatrix (N := 128) (fun _ ↦ (0 : ℝ)) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hH_const : ∀ i j, H i j = ((1 / 100000 : ℝ) : ℂ) := by
        intro i j
        simp [H, bsHapChannel_apply]
      have hh_const : ∀ n, h n = 8 * ((1 / 100000 : ℝ) : ℂ) := by
        intro n
        simp [h, hapUavChannel_apply]
      have hv_const : ∀ m, v m = (Real.sqrt 32 : ℂ)⁻¹ := by
        intro m
        simp [v]
      have hgain : cascadedGain h (risPhaseMatrix (fun _ ↦ 0)) H v =
          ((1024 / 10 ^ 10 : ℝ) : ℂ) * (Real.sqrt 32 : ℂ) := by
        rw [cascadedGain_def, hΘ, Matrix.one_mulVec]
        simp only [dotProduct, Matrix.mulVec, hH_const, hh_const, hv_const, Pi.star_apply,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsqrt_inv : (32 : ℂ) * (Real.sqrt 32 : ℂ)⁻¹ = (Real.sqrt 32 : ℂ) := by
          have hne : (Real.sqrt 32 : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hsq : (32 : ℂ) = (Real.sqrt 32 : ℂ) * (Real.sqrt 32 : ℂ) := by
            exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32)).symm
          rw [hsq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
        have hstar : star ((1 / 100000 : ℝ) : ℂ) = ((1 / 100000 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp only [star_mul', hstar, show star (8 : ℂ) = 8 by norm_num]
        calc
          (128 : ℂ) * (8 * ((1 / 100000 : ℝ) : ℂ) *
              ((32 : ℂ) * (((1 / 100000 : ℝ) : ℂ) * (Real.sqrt 32 : ℂ)⁻¹)))
            = ((1024 : ℂ) * ((1 / 100000 : ℝ) : ℂ) * ((1 / 100000 : ℝ) : ℂ)) *
                ((32 : ℂ) * (Real.sqrt 32 : ℂ)⁻¹) := by ring
          _ = ((1024 / 10 ^ 10 : ℝ) : ℂ) * (Real.sqrt 32 : ℂ) := by
                rw [hsqrt_inv]
                push_cast
                ring
      have hgain_sq : ‖cascadedGain h (risPhaseMatrix (fun _ ↦ 0)) H v‖ ^ 2 =
          (1024 / 10 ^ 10 : ℝ) ^ 2 * 32 := by
        rw [hgain, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg 32),
          Real.sq_sqrt (by norm_num)]
      have hG_ge : (1 : ℝ) ≤ G := by
        dsimp only [G]
        simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 4 / 10)
      have hσ0_pos : 0 < σ0Sq := by dsimp only [σ0Sq]; positivity
      have hσ0_le : σ0Sq ≤ (10 : ℝ) ^ (-16 : ℝ) := by
        dsimp only [σ0Sq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hsnr15 : 15 ≤ uavSnr 120 G σ0Sq h (risPhaseMatrix (fun _ ↦ 0)) H v := by
        rw [uavSnr_def, hgain_sq]
        have h1 : (15 : ℝ) ≤ 120 * 1 * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) /
            (10 : ℝ) ^ (-16 : ℝ) := by
          rw [show (10 : ℝ) ^ (-16 : ℝ) = (10 : ℝ) ^ (-16 : ℤ) by norm_cast]
          norm_num
        have h2 : 120 * 1 * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) ≤
            120 * G * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
        have h3 : 120 * G * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) ≤
            120 * G * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / σ0Sq :=
          div_le_div_of_nonneg_left (by positivity) hσ0_pos hσ0_le
        linarith
      exact le_trans (urllcDep_80_100_le hsnr15) (by norm_num)
    have hrobot : ∀ k : Fin 10,
        (∫ z : ℂ, urllcDep 80 100 (robotSnr (1 / 2) (gk k z) (σkSq k))
          ∂stdComplexGaussianMeasure) ≤ 5 / 100000 := by
      intro k
      let μ := stdComplexGaussianMeasure
      let gL : ℂ := ((1 / 100000 : ℝ) : ℂ)
      let f : ℂ → ℝ := fun z ↦ urllcDep 80 100 (robotSnr (1 / 2) (gk k z) (σkSq k))
      let snrBar : ℝ := robotSnr (1 / 2) gL (σkSq k)
      have hσk_pos : 0 < σkSq k := by dsimp only [σkSq]; positivity
      have hσk_le : σkSq k ≤ (10 : ℝ) ^ (-17 : ℝ) := by
        dsimp only [σkSq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hsnrBar_ge : (5 * 10 ^ 6 : ℝ) ≤ snrBar := by
        dsimp only [snrBar]
        rw [robotSnr_def]
        have hg_sq : ‖gL‖ ^ 2 = (1 / 10 ^ 10 : ℝ) := by
          dsimp only [gL]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          norm_num
        rw [hg_sq]
        have h1 : (5 * 10 ^ 6 : ℝ) = (1 / 2 : ℝ) * (1 / 10 ^ 10 : ℝ) / (10 : ℝ) ^ (-17 : ℝ) := by
          rw [show (10 : ℝ) ^ (-17 : ℝ) = (10 : ℝ) ^ (-17 : ℤ) by norm_cast]
          norm_num
        rw [h1]
        exact div_le_div_of_nonneg_left (by positivity) hσk_pos hσk_le
      have hsnrBar_pos : 0 < snrBar := by linarith
      have hid : HasLaw (fun z : ℂ ↦ z) μ μ := ⟨aemeasurable_id, Measure.map_id⟩
      have hlaw : HasLaw (fun z : ℂ ↦ snrBar * ‖z‖ ^ 2) (expMeasure snrBar⁻¹) μ :=
        hasLaw_mul_norm_sq_of_stdComplexGaussian hid hsnrBar_pos
      let A : Set ℂ := {z : ℂ | robotSnr (1 / 2) (gk k z) (σkSq k) ≤ 15}
      have hA_pre : A = (fun z : ℂ ↦ snrBar * ‖z‖ ^ 2) ⁻¹' Set.Iic 15 := by
        ext z
        simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, snrBar, gk, robotSnr_def,
          norm_mul, mul_pow]
        have heq : (1 / 2 : ℝ) * (‖gL‖ ^ 2 * ‖z‖ ^ 2) / σkSq k =
            (1 / 2 : ℝ) * ‖gL‖ ^ 2 / σkSq k * ‖z‖ ^ 2 := by ring
        change _ ≤ 15 ↔ _ ≤ 15
        rw [heq]
      have hA_meas : MeasurableSet A := by
        rw [hA_pre]
        exact measurableSet_Iic.preimage (by fun_prop)
      have hA_prob : μ.real A ≤ 3 / 10 ^ 6 := by
        have _ : IsProbabilityMeasure (expMeasure snrBar⁻¹) :=
          isProbabilityMeasure_expMeasure (inv_pos.mpr hsnrBar_pos)
        have hmap_real : μ.real A = (expMeasure snrBar⁻¹).real (Set.Iic 15) := by
          rw [hA_pre]
          exact hlaw.measureReal_eq measurableSet_Iic
        have hcdf : (expMeasure snrBar⁻¹).real (Set.Iic 15) =
            1 - Real.exp (-(snrBar⁻¹ * 15)) := by
          rw [← cdf_eq_real, cdf_expMeasure_eq (inv_pos.mpr hsnrBar_pos)]
          simp
        rw [hmap_real, hcdf]
        have hexp : 1 - Real.exp (-(snrBar⁻¹ * 15)) ≤ snrBar⁻¹ * 15 := by
          linarith [Real.add_one_le_exp (-(snrBar⁻¹ * 15))]
        have hinv : snrBar⁻¹ * 15 ≤ 3 / 10 ^ 6 := by
          rw [inv_mul_eq_div, div_le_iff₀ hsnrBar_pos]
          nlinarith
        linarith
      have hint : Integrable f μ :=
        integrable_urllcDep_robotSnr μ 80 100 (1 / 2) (σkSq k) (by dsimp only [gk]; fun_prop)
      have hsplit : ∫ z : ℂ, f z ∂μ = (∫ z in A, f z ∂μ) + ∫ z in Aᶜ, f z ∂μ :=
        (integral_add_compl hA_meas hint).symm
      have hint_A : ∫ z in A, f z ∂μ ≤ 3 / 10 ^ 6 := by
        have hle1 : ∫ z in A, f z ∂μ ≤ ∫ _z in A, (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn integrableOn_const hA_meas ?_
          intro z _
          exact urllcDep_le_one 80 100 _
        have hone : ∫ _z in A, (1 : ℝ) ∂μ = μ.real A := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        linarith
      have hint_Ac : ∫ z in Aᶜ, f z ∂μ ≤ 1 / 100000 := by
        have hle_const : ∫ z in Aᶜ, f z ∂μ ≤ ∫ _z in Aᶜ, (1 / 100000 : ℝ) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn integrableOn_const hA_meas.compl ?_
          intro z hz
          have hgt : 15 ≤ robotSnr (1 / 2) (gk k z) (σkSq k) :=
            le_of_lt (not_le.mp hz)
          exact urllcDep_80_100_le hgt
        have hvol : ∫ _z in Aᶜ, (1 / 100000 : ℝ) ∂μ ≤ 1 / 100000 := by
          rw [setIntegral_const, smul_eq_mul]
          have hle1 : μ.real Aᶜ ≤ 1 := measureReal_le_one
          nlinarith
        exact le_trans hle_const hvol
      dsimp only [f] at hsplit hint_A hint_Ac
      linarith
    exact ⟨inferInstance, fun k ↦ by dsimp only [gk]; fun_prop,
      hv_norm, hbu, hbk, hPb, hPu, hφ, huav, hrobot⟩

end Papers.arxiv_2304_04163
end
