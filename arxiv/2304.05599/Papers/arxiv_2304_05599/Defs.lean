module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, Halim
   Yanikomeroglu, Chan-Tong Lam, Ben K. Ng, "Bit-Interleaved Multiple Access: Improved Fairness,
   Reliability, and Latency for Massive IoT Networks", arXiv:2304.05599 (v1),
   https://arxiv.org/abs/2304.05599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05599/README.md.
-/

public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Exponential

/-!
# System, Channel, Constellation, Fairness, and Complexity Definitions

Core mathematical definitions and API lemmas for downlink Conventional Non-Orthogonal Multiple
Access (NOMA) and Bit-Interleaved Multiple Access (BIMA) over flat-fading Rayleigh and complex
additive white Gaussian noise (AWGN) channels.

## Main declarations

- `Papers.arxiv_2304_05599.pamHalfSpacing`, `pamMaxAmplitude`, `qamPoint`, `qamConstellation`:
  unit-average-energy square $M$-QAM constellations in $\mathbb{C}$ and PAM geometry.
- `Papers.arxiv_2304_05599.superpositionSymbol`, `receivedSignal`, `IsMLDetected`,
  `IsUniquelyMLDetected`, `mlDetect`, `sicResidual`, `sicDetectedSymbol`, `ValidPowerAllocation`,
  `convSINR`: conventional NOMA transmitter, ML/SIC receiver recursion, detectability constraint,
  and SINR.
- `Papers.arxiv_2304_05599.bimaModulationOrder`, `totalBits`, `multiaccessInterleave`,
  `multiaccessDeinterleave`, `bimaSNR`, `bimaAchievableRate`, `complexGaussianMeasure`,
  `complexAWGNKernel`, `icoGainMeasure`, `scoGainMeasure`: BIMA multiaccess bit interleaving,
  complex Gaussian / AWGN channel kernel, and ICO / SCO channel gain probability measures.
- `Papers.arxiv_2304_05599.bimaErgodicCapacity`, `bimaOutageThreshold`, `bimaOutageProb`,
  `qamBERPrefactor`, `bimaCondBER`, `bimaCondBERPrinted`, `bimaAvgBER`, `convAchievableRate`,
  `convOutageProb`, `convCondBER`, `convAvgBER`: information-theoretic and finite-alphabet KPIs.
- `Papers.arxiv_2304_05599.jainFairness`, `jainFairnessOP`, `unnormalizedJainOP`,
  `jainFairnessBER`, `unnormalizedJainBER`, `propFairness`, `propFairnessOP`, `propFairnessBER`:
  Jain and proportional fairness indices across all KPIs.
- `Papers.arxiv_2304_05599.mlComplexity`, `bimaDeviceComplexity`, `bimaTotalComplexity`,
  `sicStepComplexity`, `convDeviceComplexity`, `convTotalComplexity`: receiver ML and SIC
  operation counts.

## Source correspondence

- `main.tex` (`arXiv:2304.05599v1`), Section II (Eqs. (1)–(13)),
  Section III (Eqs. (14)–(36), Theorems 2–3), Section IV (Eqs. (37)–(42), Propositions 1–5),
  Section VI (Eqs. (43)–(48)), and Appendix A (Theorem 1, Eqs. (A.3)–(A.5)).

## Formalization notes

Statement discrepancies in Eq. (24) (omitted square root inside $Q(\cdot)$), Eqs. (27), (29), and
(D.3) (intermediate MGF sign flips), Eq. (34) (spurious $\gamma_i$ factor and non-positive
denominator branch), Eqs. (38)–(39) (omitted $1/L$ Jain normalization factor), and Section V
Remarks 1 and 4 are documented with counterexamples in `Papers/arxiv_2304_05599/README.md`
(`## Formalization Notes` and `## Refuted Key Results`).
-/

public section

namespace Papers.arxiv_2304_05599

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

/-! ### Square $M$-QAM Constellations and PAM Geometry -/

/-- Half-distance $d_M = \sqrt{3 / (2(M - 1))}$ between adjacent points along each real axis of a
unit-average-energy square $M$-QAM constellation. -/
@[expose]
noncomputable def pamHalfSpacing (M : ℕ) : ℝ :=
  Real.sqrt (3 / (2 * ((M : ℝ) - 1)))

/-- Maximum coordinate magnitude $d_{M,\max} = (\sqrt{M} - 1) d_M$ along each real axis of a
unit-average-energy square $M$-QAM constellation. -/
@[expose]
noncomputable def pamMaxAmplitude (M : ℕ) : ℝ :=
  (Real.sqrt (M : ℝ) - 1) * pamHalfSpacing M

/-- Signed odd-integer grid level $2a - (2k - 1)$ for a symmetric $2k$-PAM alphabet. -/
@[expose]
def pamGridLevel (k : ℕ) (a : Fin (2 * k)) : ℝ :=
  2 * (a : ℝ) - (2 * (k : ℝ) - 1)

lemma pamGridLevel_apply (k : ℕ) (a : Fin (2 * k)) :
    pamGridLevel k a = 2 * (a : ℝ) - (2 * (k : ℝ) - 1) := by rfl

/-- Constellation point in $\mathbb{C}$ of a unit-average-energy square $(2k)^2$-QAM alphabet
indexed by in-phase and quadrature grid coordinates $(a, b)$. -/
@[expose]
noncomputable def qamPoint (k : ℕ) (ab : Fin (2 * k) × Fin (2 * k)) : ℂ :=
  let d := pamHalfSpacing ((2 * k) ^ 2)
  ((pamGridLevel k ab.1 * d : ℝ) : ℂ) + ((pamGridLevel k ab.2 * d : ℝ) : ℂ) * Complex.I

@[simp]
lemma qamPoint_re (k : ℕ) (ab : Fin (2 * k) × Fin (2 * k)) :
    (qamPoint k ab).re = pamGridLevel k ab.1 * pamHalfSpacing ((2 * k) ^ 2) := by
  simp [qamPoint]

@[simp]
lemma qamPoint_im (k : ℕ) (ab : Fin (2 * k) × Fin (2 * k)) :
    (qamPoint k ab).im = pamGridLevel k ab.2 * pamHalfSpacing ((2 * k) ^ 2) := by
  simp [qamPoint]

/-- Finite square $(2k)^2$-QAM constellation in $\mathbb{C}$. -/
@[expose]
noncomputable def qamConstellation (k : ℕ) : Finset ℂ :=
  Finset.univ.image (qamPoint k)

lemma mem_qamConstellation_iff {k : ℕ} {z : ℂ} :
    z ∈ qamConstellation k ↔ ∃ ab : Fin (2 * k) × Fin (2 * k), qamPoint k ab = z := by
  simp [qamConstellation]

/-! ### Conventional NOMA Transceiver, ML/SIC Decoding, and PA Constraint -/

/-- Superposition-coded transmit symbol $\sum_{i=1}^L \sqrt{\alpha_i} x_i$ across $L$ devices. -/
@[expose]
noncomputable def superpositionSymbol {L : ℕ} (α : Fin L → ℝ) (x : Fin L → ℂ) : ℂ :=
  ∑ i : Fin L, (Real.sqrt (α i) : ℂ) * x i

/-- Baseband received signal $\sqrt{P} s h + n$ over a flat-fading channel with additive noise. -/
@[expose]
noncomputable def receivedSignal (P : ℝ) (s h n : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * s * h + n

lemma receivedSignal_apply (P : ℝ) (s h n : ℂ) :
    receivedSignal P s h n = (Real.sqrt P : ℂ) * s * h + n := by rfl

/-- Maximum-likelihood optimality predicate stating that $\hat{x} \in C$ minimizes squared
Euclidean distance $\|y - a h c\|^2$ over a finite constellation $C \subset \mathbb{C}$. -/
@[expose]
def IsMLDetected (y : ℂ) (scale : ℝ) (h : ℂ) (C : Finset ℂ) (xHat : ℂ) : Prop :=
  xHat ∈ C ∧ ∀ c ∈ C, ‖y - (scale : ℂ) * h * xHat‖ ^ 2 ≤ ‖y - (scale : ℂ) * h * c‖ ^ 2

lemma isMLDetected_iff {y : ℂ} {scale : ℝ} {h : ℂ} {C : Finset ℂ} {xHat : ℂ} :
    IsMLDetected y scale h C xHat ↔
      xHat ∈ C ∧ ∀ c ∈ C, ‖y - (scale : ℂ) * h * xHat‖ ^ 2 ≤ ‖y - (scale : ℂ) * h * c‖ ^ 2 := by
  rfl

/-- Strict maximum-likelihood detectability stating that $\hat{x} \in C$ is the unique strict
global minimizer of $\|y - a h c\|^2$ over $c \in C$. -/
@[expose]
def IsUniquelyMLDetected (y : ℂ) (scale : ℝ) (h : ℂ) (C : Finset ℂ) (xHat : ℂ) : Prop :=
  xHat ∈ C ∧ ∀ c ∈ C, c ≠ xHat → ‖y - (scale : ℂ) * h * xHat‖ ^ 2 < ‖y - (scale : ℂ) * h * c‖ ^ 2

lemma isUniquelyMLDetected_iff {y : ℂ} {scale : ℝ} {h : ℂ} {C : Finset ℂ} {xHat : ℂ} :
    IsUniquelyMLDetected y scale h C xHat ↔
      xHat ∈ C ∧
        ∀ c ∈ C, c ≠ xHat → ‖y - (scale : ℂ) * h * xHat‖ ^ 2 < ‖y - (scale : ℂ) * h * c‖ ^ 2 := by
  rfl

/-- Maximum-likelihood constellation detector selecting a global minimizer of
$c \mapsto \|y - a h c\|^2$ on a nonempty finite constellation $C \subset \mathbb{C}$. -/
noncomputable def mlDetect (y : ℂ) (scale : ℝ) (h : ℂ) (C : Finset ℂ) (hC : C.Nonempty) : ℂ :=
  (Finset.exists_min_image C (fun c : ℂ ↦ ‖y - (scale : ℂ) * h * c‖ ^ 2) hC).choose

/-- Every output of `mlDetect` satisfies `IsMLDetected` on the target constellation. -/
lemma mlDetect_spec (y : ℂ) (scale : ℝ) (h : ℂ) (C : Finset ℂ) (hC : C.Nonempty) :
    IsMLDetected y scale h C (mlDetect y scale h C hC) :=
  (Finset.exists_min_image C (fun c : ℂ ↦ ‖y - (scale : ℂ) * h * c‖ ^ 2) hC).choose_spec

/-- Every output of `mlDetect` belongs to the target constellation. -/
lemma mlDetect_mem (y : ℂ) (scale : ℝ) (h : ℂ) (C : Finset ℂ) (hC : C.Nonempty) :
    mlDetect y scale h C hC ∈ C :=
  (mlDetect_spec y scale h C hC).1

/-- Whenever a symbol is strictly uniquely ML-detectable, `mlDetect` returns that exact symbol. -/
lemma mlDetect_eq_of_unique {y : ℂ} {scale : ℝ} {h : ℂ} {C : Finset ℂ} (hC : C.Nonempty)
    {xHat : ℂ} (hu : IsUniquelyMLDetected y scale h C xHat) :
    mlDetect y scale h C hC = xHat := by
  by_contra hne
  have hspec := mlDetect_spec y scale h C hC
  exact lt_irrefl _ ((hu.2 _ hspec.1 hne).trans_le (hspec.2 _ hu.1))

/-- Downward successive interference cancellation (SIC) residual signal after cancelling `s`
highest-power devices ($j = L - 1, \dots, L - s$) from received signal `y`. -/
noncomputable def sicResidual {L : ℕ} (P : ℝ) (α : Fin L → ℝ) (C : Fin L → Finset ℂ)
    (hC : ∀ j : Fin L, (C j).Nonempty) (y h : ℂ) : ∀ s : ℕ, s ≤ L → ℂ
  | 0, _ => y
  | s + 1, hs =>
    let j : Fin L := ⟨L - 1 - s, by omega⟩
    let yPrev := sicResidual P α C hC y h s (by omega)
    let xHat := mlDetect yPrev (Real.sqrt (P * α j)) h (C j) (hC j)
    yPrev - (Real.sqrt P : ℂ) * h * (Real.sqrt (α j) : ℂ) * xHat

@[simp]
lemma sicResidual_zero {L : ℕ} (P : ℝ) (α : Fin L → ℝ) (C : Fin L → Finset ℂ)
    (hC : ∀ j : Fin L, (C j).Nonempty) (y h : ℂ) (h0 : 0 ≤ L) :
    sicResidual P α C hC y h 0 h0 = y := by rfl

lemma sicResidual_succ {L : ℕ} (P : ℝ) (α : Fin L → ℝ) (C : Fin L → Finset ℂ)
    (hC : ∀ j : Fin L, (C j).Nonempty) (y h : ℂ) (s : ℕ) (hs : s + 1 ≤ L) :
    sicResidual P α C hC y h (s + 1) hs =
      let j : Fin L := ⟨L - 1 - s, by omega⟩
      let yPrev := sicResidual P α C hC y h s (by omega)
      yPrev - (Real.sqrt P : ℂ) * h * (Real.sqrt (α j) : ℂ) *
        mlDetect yPrev (Real.sqrt (P * α j)) h (C j) (hC j) := by rfl

/-- Iterative SIC symbol estimate for user `i`, obtained by cancelling the $L - 1 - i$
higher-power users and applying ML detection on $C_i$. -/
@[expose]
noncomputable def sicDetectedSymbol {L : ℕ} (P : ℝ) (α : Fin L → ℝ) (C : Fin L → Finset ℂ)
    (hC : ∀ j : Fin L, (C j).Nonempty) (y h : ℂ) (i : Fin L) : ℂ :=
  let yStage := sicResidual P α C hC y h (L - 1 - i.1) (by omega)
  mlDetect yStage (Real.sqrt (P * α i)) h (C i) (hC i)

/-- Finite-alphabet detectable power allocation constraint for $L$-user downlink NOMA with
modulation orders $M_i$, positivity $\alpha_1 > 0$, and unit total power $\sum_i \alpha_i = 1$. -/
@[expose]
def ValidPowerAllocation {L : ℕ} (M : Fin L → ℕ) (α : Fin L → ℝ) : Prop :=
  (∀ i : Fin L,
    ((M i : ℝ) - 1) *
      (∑ j ∈ Finset.Iio i,
        Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)) ^ 2 < α i) ∧
  (∀ hL : 0 < L, 0 < α ⟨0, hL⟩) ∧
  ∑ i : Fin L, α i = 1

/-- Signal-to-interference-plus-noise ratio for device `i` in conventional NOMA under residual
SIC error vector $\delta_j = \|x_j - \hat{x}_j\|^2$ and lower-order multiuser interference. -/
@[expose]
noncomputable def convSINR {L : ℕ} (ρ : ℝ) (α : Fin L → ℝ) (γ : ℝ) (δ : Fin L → ℝ)
    (i : Fin L) : ℝ :=
  ρ * α i * γ /
    (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j + ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1)

/-! ### Bit-Interleaved Multiple Access (BIMA) and Channel Models -/

/-- Aggregate BIMA constellation size $M_{bw} = \prod_{i=1}^L M_i$. -/
@[expose]
def bimaModulationOrder {L : ℕ} (M : Fin L → ℕ) : ℕ :=
  ∏ i : Fin L, M i

lemma bimaModulationOrder_apply {L : ℕ} (M : Fin L → ℕ) :
    bimaModulationOrder M = ∏ i : Fin L, M i := by rfl

/-- Total interleaved bit-frame length $\sum_{i=1}^L k_i$ across $L$ devices. -/
abbrev totalBits {L : ℕ} (k : Fin L → ℕ) : ℕ :=
  ∑ i : Fin L, k i

/-- Bitwise multiaccess interleaver concatenating $L$ device bit vectors and permuting bit
positions by $\pi$. -/
@[expose]
def multiaccessInterleave {L : ℕ} {k : Fin L → ℕ} (π : Equiv.Perm (Fin (totalBits k)))
    (b : ∀ i : Fin L, Fin (k i) → Bool) : Fin (totalBits k) → Bool :=
  fun idx ↦
    let p := finSigmaFinEquiv.symm (π.symm idx)
    b p.1 p.2

/-- Bitwise multiaccess deinterleaver extracting device `i`'s bit vector from an interleaved
bit frame using the inverse permutation of $\pi$. -/
@[expose]
def multiaccessDeinterleave {L : ℕ} {k : Fin L → ℕ} (π : Equiv.Perm (Fin (totalBits k)))
    (bHat : Fin (totalBits k) → Bool) (i : Fin L) : Fin (k i) → Bool :=
  fun j ↦ bHat (π (finSigmaFinEquiv ⟨i, j⟩))

@[simp]
lemma multiaccessDeinterleave_multiaccessInterleave {L : ℕ} {k : Fin L → ℕ}
    (π : Equiv.Perm (Fin (totalBits k))) (b : ∀ i : Fin L, Fin (k i) → Bool) (i : Fin L) :
    multiaccessDeinterleave π (multiaccessInterleave π b) i = b i := by
  funext j
  simp only [multiaccessDeinterleave, multiaccessInterleave]
  rw [π.symm_apply_apply, finSigmaFinEquiv.symm_apply_apply]

@[simp]
lemma multiaccessInterleave_multiaccessDeinterleave {L : ℕ} {k : Fin L → ℕ}
    (π : Equiv.Perm (Fin (totalBits k))) (bHat : Fin (totalBits k) → Bool) :
    multiaccessInterleave π (multiaccessDeinterleave π bHat) = bHat := by
  funext idx
  simp only [multiaccessDeinterleave, multiaccessInterleave]
  have heta : (⟨(finSigmaFinEquiv.symm (π.symm idx)).1,
      (finSigmaFinEquiv.symm (π.symm idx)).2⟩ : (i : Fin L) × Fin (k i)) =
      finSigmaFinEquiv.symm (π.symm idx) := Sigma.eta _
  rw [heta, finSigmaFinEquiv.apply_symm_apply, π.apply_symm_apply]

/-- Bundled equivalence between per-device bit tuples and interleaved BIMA bit frames. -/
def multiaccessInterleaveEquiv {L : ℕ} {k : Fin L → ℕ} (π : Equiv.Perm (Fin (totalBits k))) :
    (∀ i : Fin L, Fin (k i) → Bool) ≃ (Fin (totalBits k) → Bool) where
  toFun := multiaccessInterleave π
  invFun := multiaccessDeinterleave π
  left_inv b := funext (multiaccessDeinterleave_multiaccessInterleave π b)
  right_inv := multiaccessInterleave_multiaccessDeinterleave π

@[simp]
lemma multiaccessInterleaveEquiv_apply {L : ℕ} {k : Fin L → ℕ}
    (π : Equiv.Perm (Fin (totalBits k))) (b : ∀ i : Fin L, Fin (k i) → Bool) :
    multiaccessInterleaveEquiv π b = multiaccessInterleave π b := by rfl

@[simp]
lemma multiaccessInterleaveEquiv_symm_apply {L : ℕ} {k : Fin L → ℕ}
    (π : Equiv.Perm (Fin (totalBits k))) (bHat : Fin (totalBits k) → Bool) :
    (multiaccessInterleaveEquiv π).symm bHat = multiaccessDeinterleave π bHat := by rfl

/-- Interference-free received signal-to-noise ratio $\rho \gamma$ in BIMA. -/
@[expose]
def bimaSNR (ρ γ : ℝ) : ℝ := ρ * γ

lemma bimaSNR_apply (ρ γ : ℝ) : bimaSNR ρ γ = ρ * γ := by rfl

/-- Instantaneous achievable rate $\frac{\log_2 M_i}{\log_2 M_{bw}} \log_2(1 + \mathrm{snr})$ of
device `i` in BIMA. -/
@[expose]
noncomputable def bimaAchievableRate {L : ℕ} (M : Fin L → ℕ) (snr : ℝ) (i : Fin L) : ℝ :=
  (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) * Real.logb 2 (1 + snr)

/-- Circularly symmetric complex Gaussian distribution $\mathcal{CN}(\mu, \sigma^2)$ on
$\mathbb{C}$, defined as the canonical `InformationTheory.complexGaussian1D` carrier. -/
noncomputable abbrev complexGaussianMeasure (μ : ℂ) (σSq : ℝ≥0) : Measure ℂ :=
  InformationTheory.complexGaussian1D μ (σSq : ℝ)

/-- Complex flat-fading AWGN Markov kernel mapping transmit symbol $x \in \mathbb{C}$ to the law of
$\sqrt{P} x h + n$ with $n \sim \mathcal{CN}(0, N_0)$, defined as the canonical
`InformationTheory.complexAWGNKernel` carrier. -/
noncomputable abbrev complexAWGNKernel (P : ℝ) (h : ℂ) (N₀ : ℝ≥0) : Kernel ℂ ℂ :=
  InformationTheory.complexAWGNKernel ((Real.sqrt P : ℂ) * h) (N₀ : ℝ)

/-- Probability law of $\gamma_i = \|h_i\|^2$ under Instantaneous Channel Ordering (ICO): the
$(i + 1)$-th largest order statistic of $L$ i.i.d. $\mathrm{Exp}(1/\sigma^2)$ power gains. -/
@[expose]
noncomputable def icoGainMeasure (L : ℕ) (σSq : ℝ) (i : Fin L) : Measure ℝ :=
  (Measure.pi fun _ : Fin L ↦ expMeasure (1 / σSq)).map
    (TauCeti.orderStatistic ⟨L - 1 - i.1, by omega⟩)

/-- Probability law of $\gamma_i = \|h_i\|^2$ under Statistical Channel Ordering (SCO):
exponential distribution $\mathrm{Exp}(1/\sigma_i^2)$. -/
@[expose]
noncomputable def scoGainMeasure {L : ℕ} (σSq : Fin L → ℝ) (i : Fin L) : Measure ℝ :=
  expMeasure (1 / σSq i)

/-! ### Key Performance Indicator (KPI) Definitions -/

/-- Ergodic capacity $\int R_i(\rho \gamma) \, d\mu_\gamma(\gamma)$ of device `i` in BIMA with
respect to channel-gain measure $\mu_\gamma$. -/
@[expose]
noncomputable def bimaErgodicCapacity {L : ℕ} (M : Fin L → ℕ) (ρ : ℝ) (μγ : Measure ℝ)
    (i : Fin L) : ℝ :=
  ∫ γ : ℝ, bimaAchievableRate M (bimaSNR ρ γ) i ∂μγ

/-- Outage channel-gain threshold
$\phi_i = \frac{1}{\rho}(2^{\frac{\log_2 M_{bw} R_{\mathrm{target},i}}{\log_2 M_i}} - 1)$
in BIMA. -/
@[expose]
noncomputable def bimaOutageThreshold {L : ℕ} (M : Fin L → ℕ) (ρ : ℝ) (Rtarget : Fin L → ℝ)
    (i : Fin L) : ℝ :=
  (1 / ρ) * ((2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
    Real.logb 2 (M i : ℝ)) - 1)

/-- Outage probability $\mu_\gamma\{\gamma \mid R_i(\rho \gamma) < R_{\mathrm{target},i}\}$ of
device `i` in BIMA. -/
@[expose]
noncomputable def bimaOutageProb {L : ℕ} (M : Fin L → ℕ) (ρ : ℝ) (Rtarget : Fin L → ℝ)
    (μγ : Measure ℝ) (i : Fin L) : ℝ :=
  μγ.real {γ : ℝ | bimaAchievableRate M (bimaSNR ρ γ) i < Rtarget i}

/-- Predicate stating that $M_{bw}$ is an integer power of $4$, selecting square $M_{bw}$-QAM. -/
@[expose]
def IsPowerOfFour (Mbw : ℕ) : Prop :=
  ∃ m : ℕ, 4 ^ m = Mbw

lemma isPowerOfFour_iff {Mbw : ℕ} : IsPowerOfFour Mbw ↔ ∃ m : ℕ, 4 ^ m = Mbw := by rfl

/-- Constellation bit-error prefactor equal to
$\frac{4(\sqrt{M_{bw}} - 1)}{\sqrt{M_{bw}}\log_2 M_{bw}}$ when $M_{bw}$ is a power of $4$ and
$\frac{4}{\log_2 M_{bw}}$ otherwise. -/
noncomputable def qamBERPrefactor (Mbw : ℕ) : ℝ := by
  classical
  exact if IsPowerOfFour Mbw then
    4 * (Real.sqrt (Mbw : ℝ) - 1) / (Real.sqrt (Mbw : ℝ) * Real.logb 2 (Mbw : ℝ))
  else
    4 / Real.logb 2 (Mbw : ℝ)

lemma qamBERPrefactor_of_isPowerOfFour {Mbw : ℕ} (h : IsPowerOfFour Mbw) :
    qamBERPrefactor Mbw =
      4 * (Real.sqrt (Mbw : ℝ) - 1) / (Real.sqrt (Mbw : ℝ) * Real.logb 2 (Mbw : ℝ)) := by
  rw [qamBERPrefactor]
  split_ifs
  rfl

lemma qamBERPrefactor_of_not_isPowerOfFour {Mbw : ℕ} (h : ¬ IsPowerOfFour Mbw) :
    qamBERPrefactor Mbw = 4 / Real.logb 2 (Mbw : ℝ) := by
  rw [qamBERPrefactor]
  split_ifs
  rfl

/-- Modulation distance scaling factor $g = \frac{3\rho}{2(M_{bw} - 1)}$ for $M_{bw}$-QAM. -/
@[expose]
noncomputable def bimaModulationGain (Mbw : ℕ) (ρ : ℝ) : ℝ :=
  3 * ρ / (2 * ((Mbw : ℝ) - 1))

/-- Conditional Gray-coded $M_{bw}$-QAM bit error probability
$\Xi \cdot Q(\sqrt{3\rho\gamma / (M_{bw} - 1)})$ in BIMA. -/
@[expose]
noncomputable def bimaCondBER (Mbw : ℕ) (ρ γ : ℝ) : ℝ :=
  qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)))

/-- Un-square-rooted conditional BER expression $\Xi \cdot Q(3\rho\gamma / (M_{bw} - 1))$ used to
exhibit the missing radical discrepancy in the printed conditional BER formula. -/
@[expose]
noncomputable def bimaCondBERPrinted (Mbw : ℕ) (ρ γ : ℝ) : ℝ :=
  qamBERPrefactor Mbw * gaussianQ (3 * ρ * γ / ((Mbw : ℝ) - 1))

/-- Average bit error probability $\int P_i(e \mid \gamma) \, d\mu_\gamma(\gamma)$ in BIMA. -/
@[expose]
noncomputable def bimaAvgBER (Mbw : ℕ) (ρ : ℝ) (μγ : Measure ℝ) : ℝ :=
  ∫ γ : ℝ, bimaCondBER Mbw ρ γ ∂μγ

/-- Instantaneous achievable rate $\log_2(1 + \mathrm{SINR}_i)$ in conventional NOMA. -/
@[expose]
noncomputable def convAchievableRate {L : ℕ} (ρ : ℝ) (α : Fin L → ℝ) (γ : ℝ) (δ : Fin L → ℝ)
    (i : Fin L) : ℝ :=
  Real.logb 2 (1 + convSINR ρ α γ δ i)

/-- Ergodic achievable rate $\int R_i^{(\mathrm{conv})} \, d\mu_\gamma(\gamma)$ in conventional
NOMA conditioned on residual SIC error vector $\delta$. -/
@[expose]
noncomputable def convErgodicCapacity {L : ℕ} (ρ : ℝ) (α : Fin L → ℝ) (δ : Fin L → ℝ)
    (μγ : Measure ℝ) (i : Fin L) : ℝ :=
  ∫ γ : ℝ, convAchievableRate ρ α γ δ i ∂μγ

/-- Outage probability $\mu_\gamma\{\gamma \mid R_i^{(\mathrm{conv})} < R_{\mathrm{target},i}\}$
in conventional NOMA conditioned on residual SIC error vector $\delta$. -/
@[expose]
noncomputable def convOutageProb {L : ℕ} (ρ : ℝ) (α : Fin L → ℝ) (δ : Fin L → ℝ)
    (Rtarget : Fin L → ℝ) (μγ : Measure ℝ) (i : Fin L) : ℝ :=
  μγ.real {γ : ℝ | convAchievableRate ρ α γ δ i < Rtarget i}

/-- Conditional bit error probability
$\sum_{\lambda} \nu_\lambda Q(\sqrt{\varsigma_\lambda \rho \gamma})$ in conventional NOMA as a
finite linear combination of Gaussian tail terms. -/
@[expose]
noncomputable def convCondBER {K : ℕ} (ν ς : Fin K → ℝ) (ρ γ : ℝ) : ℝ :=
  ∑ idx : Fin K, ν idx * gaussianQ (Real.sqrt (ς idx * ρ * γ))

/-- Average bit error probability $\int P_i^{(\mathrm{conv})}(e \mid \gamma) \, d\mu_\gamma(\gamma)$
in conventional NOMA. -/
@[expose]
noncomputable def convAvgBER {K : ℕ} (ν ς : Fin K → ℝ) (ρ : ℝ) (μγ : Measure ℝ) : ℝ :=
  ∫ γ : ℝ, convCondBER ν ς ρ γ ∂μγ

/-! ### Fairness Indices -/

/-- Jain's fairness index $\frac{(\sum_{i=1}^L x_i)^2}{L \sum_{i=1}^L x_i^2}$ across $L$ devices. -/
@[expose]
noncomputable def jainFairness {L : ℕ} (x : Fin L → ℝ) : ℝ :=
  (∑ i : Fin L, x i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, x i ^ 2)

/-- Normalized outage-weighted Jain fairness index across $L$ devices with target rates
$R_{\mathrm{target},i}$ and outage probabilities $P_{\mathrm{out},i}$. -/
@[expose]
noncomputable def jainFairnessOP {L : ℕ} (Pout Rtarget : Fin L → ℝ) : ℝ :=
  (∑ i : Fin L, (1 - Pout i) * Rtarget i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2)

/-- Unnormalized outage-weighted ratio omitting the denominator factor $L$. -/
@[expose]
noncomputable def unnormalizedJainOP {L : ℕ} (Pout Rtarget : Fin L → ℝ) : ℝ :=
  (∑ i : Fin L, (1 - Pout i) * Rtarget i) ^ 2 / ∑ i : Fin L, Rtarget i ^ 2

/-- Normalized BER-weighted Jain fairness index
$\frac{(\sum_{i=1}^L (1 - P_{e,i}) \log_2 M_i)^2}{L \sum_{i=1}^L (\log_2 M_i)^2}$. -/
@[expose]
noncomputable def jainFairnessBER {L : ℕ} (Pe : Fin L → ℝ) (M : Fin L → ℕ) : ℝ :=
  (∑ i : Fin L, (1 - Pe i) * Real.logb 2 (M i : ℝ)) ^ 2 /
    ((L : ℝ) * ∑ i : Fin L, Real.logb 2 (M i : ℝ) ^ 2)

/-- Unnormalized BER-weighted ratio omitting the denominator factor $L$. -/
@[expose]
noncomputable def unnormalizedJainBER {L : ℕ} (Pe : Fin L → ℝ) (M : Fin L → ℕ) : ℝ :=
  (∑ i : Fin L, (1 - Pe i) * Real.logb 2 (M i : ℝ)) ^ 2 /
    ∑ i : Fin L, Real.logb 2 (M i : ℝ) ^ 2

/-- Proportional fairness index $1 - \frac{\max_i x_i - \min_i x_i}{\max_i x_i + \min_i x_i}$
comparing best and worst device metrics across $L \ge 1$ devices. -/
@[expose]
noncomputable def propFairness {L : ℕ} [NeZero L] (x : Fin L → ℝ) : ℝ :=
  let xmax := Finset.univ.sup' Finset.univ_nonempty x
  let xmin := Finset.univ.inf' Finset.univ_nonempty x
  1 - (xmax - xmin) / (xmax + xmin)

/-- Outage-reliability proportional fairness index across $1 - P_{\mathrm{out},i}$. -/
@[expose]
noncomputable def propFairnessOP {L : ℕ} [NeZero L] (Pout : Fin L → ℝ) : ℝ :=
  propFairness (fun i ↦ 1 - Pout i)

/-- Bit-detection proportional fairness index across $1 - P_{e,i}$. -/
@[expose]
noncomputable def propFairnessBER {L : ℕ} [NeZero L] (Pe : Fin L → ℝ) : ℝ :=
  propFairness (fun i ↦ 1 - Pe i)

/-! ### Receiver Complexity Definitions -/

/-- Complex-operation count $4 M_{\mathrm{ary}}$ of an $M_{\mathrm{ary}}$-ary ML detector. -/
@[expose]
def mlComplexity (Mary : ℕ) : ℕ := 4 * Mary

lemma mlComplexity_apply (Mary : ℕ) : mlComplexity Mary = 4 * Mary := by rfl

/-- Per-device BIMA receiver complexity $4 M_{bw}$. -/
@[expose]
def bimaDeviceComplexity {L : ℕ} (M : Fin L → ℕ) (_i : Fin L) : ℕ :=
  4 * bimaModulationOrder M

lemma bimaDeviceComplexity_apply {L : ℕ} (M : Fin L → ℕ) (i : Fin L) :
    bimaDeviceComplexity M i = 4 * bimaModulationOrder M := by rfl

/-- Total BIMA receiver complexity $4 L M_{bw}$ summed across all $L$ devices. -/
@[expose]
def bimaTotalComplexity {L : ℕ} (M : Fin L → ℕ) : ℕ :=
  4 * L * bimaModulationOrder M

lemma bimaTotalComplexity_apply {L : ℕ} (M : Fin L → ℕ) :
    bimaTotalComplexity M = 4 * L * bimaModulationOrder M := by rfl

/-- Complex-operation count $4 M_{\mathrm{ary}} + 2$ of one SIC cancellation stage. -/
@[expose]
def sicStepComplexity (Mary : ℕ) : ℕ := 4 * Mary + 2

lemma sicStepComplexity_apply (Mary : ℕ) : sicStepComplexity Mary = 4 * Mary + 2 := by rfl

/-- Per-device conventional NOMA receiver complexity $4 M_i + \sum_{j > i} (4 M_j + 2)$. -/
@[expose]
def convDeviceComplexity {L : ℕ} (M : Fin L → ℕ) (i : Fin L) : ℕ :=
  4 * M i + ∑ j ∈ Finset.Ioi i, sicStepComplexity (M j)

lemma convDeviceComplexity_apply {L : ℕ} (M : Fin L → ℕ) (i : Fin L) :
    convDeviceComplexity M i = 4 * M i + ∑ j ∈ Finset.Ioi i, sicStepComplexity (M j) := by rfl

/-- Total conventional NOMA receiver complexity $\sum_{i=1}^L \mathcal{O}_i^{(\mathrm{conv})}$. -/
@[expose]
def convTotalComplexity {L : ℕ} (M : Fin L → ℕ) : ℕ :=
  ∑ i : Fin L, convDeviceComplexity M i

lemma convTotalComplexity_apply {L : ℕ} (M : Fin L → ℕ) :
    convTotalComplexity M = ∑ i : Fin L, convDeviceComplexity M i := by rfl

end Papers.arxiv_2304_05599
