module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Luca Barletta, Stefano
   Bregni, Maurizio Magarini, "Achievable Information Rate Analysis in Diffusive Channels with
   Memory and Markov Source", arXiv:2308.03042 (v1), https://arxiv.org/abs/2308.03042. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Diffusive Molecular Communication Channel Model and Threshold Detection

Formalizes the physical propagation model, reset-counting channel impulse response (CIR),
effective memory duration criterion, multinomial covariance and Gaussian approximation conditions,
and memoryless threshold detector transition probabilities from Sections 1.4 and 2 of Vakilipoor,
Barletta, Bregni, and Magarini, *Achievable Information Rate Analysis in Diffusive Channels with
Memory and Markov Source* (`arXiv:2308.03042v1`).

## Main declarations
- `binEntropy2`, `hammingWeight`, `posPart`: base-2 binary entropy $H_2$, Hamming weight $w_H$,
  and positive part $\{\cdot\}^+$.
- `cumulativeAbsorbed`, `cirCoeff`, `residualBinProb`: expected cumulative absorbed particles
  $N(t)$ and reset-counting CIR coefficients $h_i$.
- `absorptionIncrement`, `IsEffectiveMemoryTime`, `effectiveMemoryLength`: $\alpha$-threshold
  memory duration equation and effective memory length
  $M = \lceil T_\alpha / T_{\mathrm{sym}} \rceil$.
- `multinomialVar`, `multinomialCov`, `diagonalDominance_ratio`, `gaussianValidApprox_iff`:
  multinomial bin covariance, diagonal dominance ratio, and the $\mu > 3\sigma$ Gaussian
  approximation threshold criterion.
- `isiMean`, `isiVar`, `receivedMean`, `receivedVar`, `channelDetectProbOne`,
  `channelTransProb`, `gaussianReal_Ici_eq_gaussianQ`: Gaussian ISI model and memoryless
  threshold detector transition probabilities $P_{\hat{S}_i \mid S_{i-M+1}^{i-1}, S_i}$.

## Source correspondence
In `MAIN_double.tex` (`arXiv:2308.03042v1`):
- Section 1.4 (`Notations`): `hammingWeight`, `posPart`, `ProbabilityTheory.gaussianQ` via
  `ProbabilityTheory.gaussianQ_eq_erfc_div_two`, and `binEntropy2`.
- Section 2.1 (`\label{eq:CNAP}`, `\label{eq:pi}`): `cumulativeAbsorbed`, `cirCoeff`,
  `cirCoeff_eq_cumulativeAbsorbed_diff`, `sum_cirCoeff_eq`, `sum_cirCoeff_le_one`.
- Section 2.2 (`\label{eq:alpha_criterion}`): `absorptionIncrement`, `IsEffectiveMemoryTime`,
  `effectiveMemoryLength`, `exists_effectiveMemoryTime`.
- Section 2.3 (`\label{eq:dominantDiag}`, `\label{eq:valid_apx}`): `multinomialVar`,
  `multinomialCov`, `diagonalDominance_ratio`, `gaussianValidApprox_iff`.
- Section 2.3 (`\label{eq:detect}` and Eqs. 20–23): `isiMean`, `isiVar`,
  `receivedMean`, `receivedVar`, `channelDetectProbOne`, `channelTransProb`,
  `channelTransProb_sum_one`, `gaussianReal_Ici_eq_gaussianQ`,
  `channelDetectProbOne_eq_gaussianReal_Ici`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2308_03042

/-! ### Base-2 Binary Entropy, Hamming Weight, and Positive Part -/

/-- Base-2 binary entropy function $H_2(x) = -x \log_2 x - (1 - x) \log_2(1 - x)$,
expressed via `Real.binEntropy x / Real.log 2`. -/
def binEntropy2 (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- Definitional unfolding of `binEntropy2`. -/
theorem binEntropy2_def (x : ℝ) :
    binEntropy2 x = Real.binEntropy x / Real.log 2 := by
  unfold binEntropy2; rfl

/-- Base-2 binary entropy at `0` vanishes. -/
@[simp, grind =]
theorem binEntropy2_zero : binEntropy2 0 = 0 := by
  simp [binEntropy2_def]

/-- Base-2 binary entropy at `1` vanishes. -/
@[simp, grind =]
theorem binEntropy2_one : binEntropy2 1 = 0 := by
  simp [binEntropy2_def]

/-- Base-2 binary entropy at `2⁻¹` equals `1` bit. -/
@[simp, grind =]
theorem binEntropy2_half : binEntropy2 (2⁻¹ : ℝ) = 1 := by
  have h1 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1]
  simp only [Real.negMulLog_def, Real.log_inv]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog]
  ring

/-- Symmetry $H_2(1 - x) = H_2(x)$. -/
theorem binEntropy2_one_sub (x : ℝ) : binEntropy2 (1 - x) = binEntropy2 x := by
  simp [binEntropy2_def, Real.binEntropy_one_sub]

/-- Non-negativity of $H_2(x)$ on $[0, 1]$. -/
theorem binEntropy2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binEntropy2 x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_nonneg one_le_two)

/-- Upper bound $H_2(x) \le 1$ bit for all $x \in \mathbb{R}$. -/
theorem binEntropy2_le_one (x : ℝ) : binEntropy2 x ≤ 1 := by
  rw [binEntropy2_def, div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

/-- Expansion of `binEntropy2` in terms of `Real.logb 2`. -/
theorem binEntropy2_eq_neg_mul_logb (x : ℝ) :
    binEntropy2 x = -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x)) := by
  simp only [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def, Real.logb]
  ring

/-- Hamming weight $w_H(s)$ counting the number of `true` (`"1"`) entries in a binary vector. -/
def hammingWeight {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ s i = true).card

/-- Definitional unfolding of `hammingWeight`. -/
theorem hammingWeight_def {n : ℕ} (s : Fin n → Bool) :
    hammingWeight s = (Finset.univ.filter fun i ↦ s i = true).card := by
  unfold hammingWeight; rfl

/-- The Hamming weight of a length-`n` binary vector is at most `n`. -/
theorem hammingWeight_le {n : ℕ} (s : Fin n → Bool) : hammingWeight s ≤ n := by
  simpa [hammingWeight_def] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ s i = true))

/-- Hamming weight of the all-`false` vector is `0`. -/
@[simp, grind =]
theorem hammingWeight_const_false (n : ℕ) :
    hammingWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [hammingWeight_def]

/-- Hamming weight of the all-`true` vector is `n`. -/
@[simp, grind =]
theorem hammingWeight_const_true (n : ℕ) :
    hammingWeight (fun _ : Fin n ↦ true) = n := by
  simp [hammingWeight_def]

private lemma sum_univ_castSucc_filter_card {m : ℕ} (t : Fin (m + 1) → Bool) :
    (Finset.univ.filter fun i ↦ t i = true).card =
      (Finset.univ.filter fun i : Fin m ↦ t i.castSucc = true).card +
        if t (Fin.last m) = true then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]

/-- Hamming weight under `Fin.snoc`. -/
theorem hammingWeight_snoc {n : ℕ} (s : Fin n → Bool) (b : Bool) :
    hammingWeight (Fin.snoc s b) = hammingWeight s + if b then 1 else 0 := by
  rw [hammingWeight_def, sum_univ_castSucc_filter_card]
  simp [hammingWeight_def, Fin.snoc_castSucc, Fin.snoc_last]

/-- Positive part $\{f\}^+ = \max\{0, f\}$. -/
def posPart (f : ℝ) : ℝ :=
  max 0 f

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (f : ℝ) : posPart f = max 0 f := by
  unfold posPart; rfl

/-- `posPart` is always non-negative. -/
theorem posPart_nonneg (f : ℝ) : 0 ≤ posPart f :=
  le_max_left 0 f

/-- `posPart f = f` when `0 ≤ f`. -/
theorem posPart_eq_self_of_nonneg {f : ℝ} (hf : 0 ≤ f) : posPart f = f :=
  max_eq_right hf

/-- `posPart f = 0` when `f ≤ 0`. -/
theorem posPart_eq_zero_of_nonpos {f : ℝ} (hf : f ≤ 0) : posPart f = 0 :=
  max_eq_left hf

/-- Monotonicity of `posPart`. -/
theorem posPart_mono {f g : ℝ} (hfg : f ≤ g) : posPart f ≤ posPart g :=
  max_le_max_left 0 hfg

/-! ### Expected Cumulative Absorbed Particles and Channel Impulse Response -/

/-- Expected cumulative number of absorbed particles $N(t)$ at a fully absorbing spherical
receiver of radius $R$ at distance $d$ with diffusion coefficient $D$ and release count
$N_{\mathrm{T}}$ (zero for $t \le 0$):
$$N(t) = \frac{N_{\mathrm{T}} R}{d}\mathrm{erfc}\!\left(\frac{d - R}{2\sqrt{Dt}}\right).$$ -/
def cumulativeAbsorbed (N_T R d D t : ℝ) : ℝ :=
  if 0 < t then (N_T * R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t))) else 0

/-- Evaluates `cumulativeAbsorbed` for $t \le 0$. -/
@[simp, grind =]
theorem cumulativeAbsorbed_of_nonpos {N_T R d D t : ℝ} (ht : t ≤ 0) :
    cumulativeAbsorbed N_T R d D t = 0 := by
  simp [cumulativeAbsorbed, not_lt.mpr ht]

/-- Evaluates `cumulativeAbsorbed` for $t > 0$. -/
theorem cumulativeAbsorbed_of_pos {N_T R d D t : ℝ} (ht : 0 < t) :
    cumulativeAbsorbed N_T R d D t =
      (N_T * R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t))) := by
  simp [cumulativeAbsorbed, ht]

/-- Non-negativity of `cumulativeAbsorbed` for positive physical parameters. -/
theorem cumulativeAbsorbed_nonneg {N_T R d D t : ℝ} (hN : 0 ≤ N_T) (hR : 0 ≤ R) (hd : 0 < d) :
    0 ≤ cumulativeAbsorbed N_T R d D t := by
  by_cases ht : 0 < t
  · rw [cumulativeAbsorbed_of_pos ht]
    exact mul_nonneg (div_nonneg (mul_nonneg hN hR) hd.le) (TauCeti.Real.erfc_pos _).le
  · simp [cumulativeAbsorbed, ht]

/-- Upper bound $N(t) \le N_{\mathrm{T}} R / d$ when $0 \le R \le d$. -/
theorem cumulativeAbsorbed_le_limit {N_T R d D t : ℝ}
    (hN : 0 ≤ N_T) (hR : 0 ≤ R) (hRd : R ≤ d) (hd : 0 < d) :
    cumulativeAbsorbed N_T R d D t ≤ N_T * R / d := by
  have hcoef : 0 ≤ N_T * R / d := div_nonneg (mul_nonneg hN hR) hd.le
  by_cases ht : 0 < t
  · rw [cumulativeAbsorbed_of_pos ht]
    have harg : 0 ≤ (d - R) / (2 * Real.sqrt (D * t)) :=
      div_nonneg (sub_nonneg.mpr hRd) (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
    have herfc : TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t))) ≤ 1 := by
      rw [TauCeti.Real.erfc_def]
      linarith [TauCeti.Real.erf_nonneg harg]
    nlinarith
  · rw [cumulativeAbsorbed_of_nonpos (not_lt.mp ht)]
    exact hcoef

/-- Strict monotonicity of $N(t)$ on $(0, \infty)$ for $N_{\mathrm{T}} > 0$, $0 < R < d$,
and $D > 0$. -/
theorem cumulativeAbsorbed_strictMonoOn {N_T R d D : ℝ}
    (hN : 0 < N_T) (hR : 0 < R) (hRd : R < d) (hD : 0 < D) :
    StrictMonoOn (cumulativeAbsorbed N_T R d D) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [cumulativeAbsorbed_of_pos ht₁, cumulativeAbsorbed_of_pos ht₂]
  have hd : 0 < d := hR.trans hRd
  have hcoef : 0 < N_T * R / d := div_pos (mul_pos hN hR) hd
  refine mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc ?_) hcoef
  refine div_lt_div_of_pos_left (sub_pos.mpr hRd)
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hD ht₁))) ?_
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (mul_pos hD ht₁).le
    (mul_lt_mul_of_pos_left hlt hD)) two_pos

/-- Asymptotic limit $\lim_{t \to \infty} N(t) = N_{\mathrm{T}} R / d$ for $D > 0$. -/
theorem tendsto_cumulativeAbsorbed_atTop {N_T R d D : ℝ} (hD : 0 < D) :
    Tendsto (cumulativeAbsorbed N_T R d D) atTop (𝓝 (N_T * R / d)) := by
  have h1 : Tendsto (fun t : ℝ ↦ (d - R) / (2 * Real.sqrt (D * t))) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun t : ℝ ↦ (D * t) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (Tendsto.const_mul_atTop hD tendsto_id)
    have hsqrt : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (D * t)) atTop atTop := by
      refine Tendsto.const_mul_atTop two_pos ?_
      simpa [Real.sqrt_eq_rpow] using hrpow
    exact tendsto_const_nhds.div_atTop hsqrt
  have h2 : Tendsto (fun t : ℝ ↦
      (N_T * R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t))))
      atTop (𝓝 (N_T * R / d)) := by
    simpa [TauCeti.Real.erfc_zero] using
      tendsto_const_nhds.mul ((TauCeti.Real.continuous_erfc.tendsto 0).comp h1)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (cumulativeAbsorbed_of_pos ht).symm

/-- Channel impulse response (CIR) coefficient $h_i$ for the $i$-th symbol time interval
($i \ge 1$; zero at $i = 0$):
$$h_i = \frac{N(i T_{\mathrm{sym}}) - N((i - 1) T_{\mathrm{sym}})}{N_{\mathrm{T}}}.$$ -/
def cirCoeff (R d D T_sym : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else cumulativeAbsorbed 1 R d D (i * T_sym) - cumulativeAbsorbed 1 R d D ((i - 1 : ℕ) * T_sym)

/-- CIR coefficient at `0` vanishes. -/
@[simp, grind =]
theorem cirCoeff_zero (R d D T_sym : ℝ) : cirCoeff R d D T_sym 0 = 0 := by
  simp [cirCoeff]

/-- Expression of $h_i$ for $i \ge 1$ in terms of $N(t)$ and $N_{\mathrm{T}} \ne 0$. -/
theorem cirCoeff_eq_cumulativeAbsorbed_diff {N_T R d D T_sym : ℝ} (hN : N_T ≠ 0)
    {i : ℕ} (hi : 1 ≤ i) :
    cirCoeff R d D T_sym i =
      (cumulativeAbsorbed N_T R d D (i * T_sym) -
        cumulativeAbsorbed N_T R d D ((i - 1 : ℕ) * T_sym)) / N_T := by
  have hi0 : i ≠ 0 := by omega
  simp only [cirCoeff, hi0, ↓reduceIte]
  have hscale : ∀ t : ℝ,
      cumulativeAbsorbed N_T R d D t = N_T * cumulativeAbsorbed 1 R d D t := by
    intro t
    by_cases ht : 0 < t
    · rw [cumulativeAbsorbed_of_pos ht, cumulativeAbsorbed_of_pos ht]; ring
    · simp [cumulativeAbsorbed, ht]
  rw [hscale, hscale, ← mul_sub, mul_div_cancel_left₀ _ hN]

/-- Non-negativity of CIR coefficients $h_i \ge 0$ for $0 < R < d$, $D > 0$,
and $T_{\mathrm{sym}} > 0$. -/
theorem cirCoeff_nonneg {R d D T_sym : ℝ}
    (hR : 0 < R) (hRd : R < d) (hD : 0 < D) (hT : 0 < T_sym) (i : ℕ) :
    0 ≤ cirCoeff R d D T_sym i := by
  by_cases hi : i = 0
  · simp [hi]
  · simp only [cirCoeff, hi, ↓reduceIte]
    by_cases hi_eq : i = 1
    · subst hi_eq
      simp only [Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, zero_mul,
        cumulativeAbsorbed_of_nonpos le_rfl, sub_zero]
      exact cumulativeAbsorbed_nonneg zero_le_one hR.le (hR.trans hRd)
    · have hpos1 : 0 < ((i - 1 : ℕ) : ℝ) * T_sym :=
        mul_pos (Nat.cast_pos.mpr (by omega)) hT
      have hpos2 : 0 < (i : ℝ) * T_sym := mul_pos (Nat.cast_pos.mpr (by omega)) hT
      have hlt : ((i - 1 : ℕ) : ℝ) * T_sym < (i : ℝ) * T_sym :=
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hT
      exact sub_nonneg.mpr
        ((cumulativeAbsorbed_strictMonoOn zero_lt_one hR hRd hD).monotoneOn hpos1 hpos2 hlt.le)

/-- Telescoping sum of the first $M$ CIR coefficients:
$$\sum_{j=1}^{M} h_j =
  \frac{R}{d}\mathrm{erfc}\!\left(\frac{d - R}{2\sqrt{D M T_{\mathrm{sym}}}}\right).$$ -/
theorem sum_cirCoeff_eq {R d D T_sym : ℝ} (hT : 0 < T_sym) {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, cirCoeff R d D T_sym j =
      (R / d) * TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * (M * T_sym)))) := by
  have htel : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.Icc 1 k, cirCoeff R d D T_sym j =
        cumulativeAbsorbed 1 R d D (k * T_sym) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [cirCoeff]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp [cirCoeff]
  rw [htel M hM, cumulativeAbsorbed_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hT)]
  ring

/-- The sum of the first $M$ CIR coefficients is at most $1$ when $0 < R \le d$ and
$T_{\mathrm{sym}} > 0$. -/
theorem sum_cirCoeff_le_one {R d D T_sym : ℝ}
    (hR : 0 < R) (hRd : R ≤ d) (hT : 0 < T_sym) {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, cirCoeff R d D T_sym j ≤ 1 := by
  rw [sum_cirCoeff_eq hT hM]
  have hd : 0 < d := hR.trans_le hRd
  have h1 : cumulativeAbsorbed 1 R d D (M * T_sym) ≤ 1 * R / d :=
    cumulativeAbsorbed_le_limit zero_le_one hR.le hRd hd
  rw [cumulativeAbsorbed_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hT), one_mul] at h1
  exact h1.trans ((div_le_one hd).mpr hRd)

/-- Probability of the $(M+1)$-st residual bin (particles not absorbed within $M$ STIs):
$h_{M+1} = 1 - \sum_{j=1}^M h_j$. -/
def residualBinProb (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.Icc 1 M, h j

/-- Non-negativity of the residual bin probability $h_{M+1} \ge 0$. -/
theorem residualBinProb_nonneg {R d D T_sym : ℝ}
    (hR : 0 < R) (hRd : R ≤ d) (hT : 0 < T_sym) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ residualBinProb (cirCoeff R d D T_sym) M :=
  sub_nonneg.mpr (sum_cirCoeff_le_one hR hRd hT hM)

/-! ### Effective Memory Duration Characterization -/

/-- Absorption probability increment over an STI starting at time $t$:
$$\Delta_{\mathrm{abs}}(t) = \frac{R}{d}\left(
  \mathrm{erfc}\!\left(\frac{d-R}{2\sqrt{D(t + T_{\mathrm{sym}})}}\right) -
  \mathrm{erfc}\!\left(\frac{d-R}{2\sqrt{Dt}}\right)\right).$$ -/
def absorptionIncrement (R d D T_sym t : ℝ) : ℝ :=
  (R / d) * (TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * (t + T_sym)))) -
    TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t))))

/-- Relation between `absorptionIncrement` and `cumulativeAbsorbed` for $t > 0$ and
$T_{\mathrm{sym}} > 0$. -/
theorem absorptionIncrement_eq_cumulativeAbsorbed_diff {R d D T_sym t : ℝ}
    (ht : 0 < t) (hT : 0 < T_sym) :
    absorptionIncrement R d D T_sym t =
      cumulativeAbsorbed 1 R d D (t + T_sym) - cumulativeAbsorbed 1 R d D t := by
  rw [absorptionIncrement, cumulativeAbsorbed_of_pos (add_pos ht hT), cumulativeAbsorbed_of_pos ht]
  ring

/-- Positivity of `absorptionIncrement` for $0 < R < d$, $D > 0$, $T_{\mathrm{sym}} > 0$,
and $t > 0$. -/
theorem absorptionIncrement_pos {R d D T_sym t : ℝ}
    (hR : 0 < R) (hRd : R < d) (hD : 0 < D) (hT : 0 < T_sym) (ht : 0 < t) :
    0 < absorptionIncrement R d D T_sym t := by
  rw [absorptionIncrement_eq_cumulativeAbsorbed_diff ht hT]
  exact sub_pos.mpr
    (cumulativeAbsorbed_strictMonoOn zero_lt_one hR hRd hD ht
      (add_pos ht hT) (lt_add_of_pos_right t hT))

/-- Strict monotonicity of `absorptionIncrement` in the symbol time interval $T_{\mathrm{sym}}$
for $0 < R < d$, $D > 0$, and $t > 0$ (Sec. 2.2, Fig. 2). -/
theorem absorptionIncrement_strictMono_T_sym {R d D t T₁ T₂ : ℝ}
    (hR : 0 < R) (hRd : R < d) (hD : 0 < D) (ht : 0 < t)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hlt : T₁ < T₂) :
    absorptionIncrement R d D T₁ t < absorptionIncrement R d D T₂ t := by
  rw [absorptionIncrement_eq_cumulativeAbsorbed_diff ht hT₁,
    absorptionIncrement_eq_cumulativeAbsorbed_diff ht hT₂]
  refine sub_lt_sub_right ?_ _
  exact cumulativeAbsorbed_strictMonoOn zero_lt_one hR hRd hD
    (add_pos ht hT₁) (add_pos ht hT₂) (by linarith)

/-- As $t \to \infty$, `absorptionIncrement` vanishes. -/
theorem tendsto_absorptionIncrement_atTop {R d D T_sym : ℝ} (hD : 0 < D) :
    Tendsto (absorptionIncrement R d D T_sym) atTop (𝓝 0) := by
  have hbase : Tendsto (cumulativeAbsorbed 1 R d D) atTop (𝓝 (1 * R / d)) :=
    tendsto_cumulativeAbsorbed_atTop hD
  have hshift :
      Tendsto (fun t : ℝ ↦ cumulativeAbsorbed 1 R d D (t + T_sym)) atTop (𝓝 (1 * R / d)) :=
    hbase.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hdiff : Tendsto (fun t : ℝ ↦
      cumulativeAbsorbed 1 R d D (t + T_sym) - cumulativeAbsorbed 1 R d D t) atTop (𝓝 0) := by
    simpa using hshift.sub hbase
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-T_sym))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htT : 0 < t + T_sym := by linarith [lt_of_le_of_lt (le_max_right _ _) ht]
  rw [absorptionIncrement, cumulativeAbsorbed_of_pos htT, cumulativeAbsorbed_of_pos ht0]
  ring

/-- The $\alpha$-threshold condition for the memory time $T_\alpha > 0$:
`absorptionIncrement R d D T_sym T_alpha = α`. -/
def IsEffectiveMemoryTime (R d D T_sym α T_alpha : ℝ) : Prop :=
  0 < T_alpha ∧ absorptionIncrement R d D T_sym T_alpha = α

/-- Effective memory length in integer multiples of the symbol time interval:
$M = \lceil T_\alpha / T_{\mathrm{sym}} \rceil$. -/
def effectiveMemoryLength (T_alpha T_sym : ℝ) : ℕ :=
  ⌈T_alpha / T_sym⌉₊

/-- Positivity of `effectiveMemoryLength` when $T_\alpha > 0$ and $T_{\mathrm{sym}} > 0$. -/
theorem one_le_effectiveMemoryLength {T_alpha T_sym : ℝ} (hTa : 0 < T_alpha) (hT : 0 < T_sym) :
    1 ≤ effectiveMemoryLength T_alpha T_sym :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hTa hT)).ne'

/-- Existence of a positive solution $T_\alpha > t_0$ to the $\alpha$-threshold equation
whenever $0 < \alpha < \Delta_{\mathrm{abs}}(t_0)$ for some $t_0 > 0$. -/
theorem exists_effectiveMemoryTime {R d D T_sym α t₀ : ℝ}
    (hD : 0 < D) (hT : 0 < T_sym) (ht₀ : 0 < t₀)
    (hα0 : 0 < α) (hα1 : α < absorptionIncrement R d D T_sym t₀) :
    ∃ T_alpha > t₀, IsEffectiveMemoryTime R d D T_sym α T_alpha := by
  have hcont : ContinuousOn (absorptionIncrement R d D T_sym) (Set.Ici t₀) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have htT_pos : 0 < t + T_sym := add_pos ht_pos hT
    have hc1 : ContinuousAt (fun x : ℝ ↦ (d - R) / (2 * Real.sqrt (D * (x + T_sym)))) t := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.mul (continuousAt_id.add continuousAt_const)))) ?_
      exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hD htT_pos)).ne'
    have hc2 : ContinuousAt (fun x : ℝ ↦ (d - R) / (2 * Real.sqrt (D * x))) t := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))) ?_
      exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hD ht_pos)).ne'
    exact ((continuousAt_const.mul
      ((TauCeti.Real.continuous_erfc.continuousAt.comp hc1).sub
        (TauCeti.Real.continuous_erfc.continuousAt.comp hc2)))).continuousWithinAt
  have hlim := tendsto_absorptionIncrement_atTop (R := R) (d := d) (T_sym := T_sym) hD
  obtain ⟨t₁, ht₁_ge, ht₁_lt⟩ :=
    ((tendsto_order.mp hlim).2 α hα0).and (eventually_gt_atTop t₀) |>.exists
  have hivt := intermediate_value_Icc' ht₁_lt.le
    (hcont.mono Set.Icc_subset_Ici_self) ⟨ht₁_ge.le, hα1.le⟩
  obtain ⟨T_alpha, ⟨hTa_lo, _⟩, hTa_eq⟩ := hivt
  have hTa_ne : T_alpha ≠ t₀ := by
    intro heq
    subst heq
    linarith
  exact ⟨T_alpha, lt_of_le_of_ne hTa_lo (Ne.symm hTa_ne),
    lt_of_lt_of_le ht₀ hTa_lo, hTa_eq⟩

/-! ### Multinomial Covariance and Gaussian Approximation Validity -/

/-- Multinomial diagonal variance $\mathrm{Var}(N_i) = N_{\mathrm{T}} h_i (1 - h_i)$. -/
def multinomialVar (N_T h : ℝ) : ℝ :=
  N_T * h * (1 - h)

/-- Multinomial off-diagonal covariance
$\mathrm{Cov}(N_i, N_j) = -N_{\mathrm{T}} h_i h_j$ ($i \ne j$). -/
def multinomialCov (N_T h_i h_j : ℝ) : ℝ :=
  -N_T * h_i * h_j

/-- Diagonal dominance ratio $\mathrm{Var}(N_i) / |\mathrm{Cov}(N_i, N_j)| = (1 - h_i) / h_j$
for $N_{\mathrm{T}} > 0$ and $h_i, h_j > 0$. -/
theorem diagonalDominance_ratio {N_T h_i h_j : ℝ}
    (hN : 0 < N_T) (hi : 0 < h_i) (hj : 0 < h_j) :
    multinomialVar N_T h_i / |multinomialCov N_T h_i h_j| = (1 - h_i) / h_j := by
  have hcov : multinomialCov N_T h_i h_j < 0 := by
    unfold multinomialCov
    have : 0 < N_T * h_i * h_j := mul_pos (mul_pos hN hi) hj
    linarith
  rw [multinomialVar, abs_of_neg hcov]
  unfold multinomialCov
  field_simp [hN.ne', hi.ne', hj.ne']

/-- Gaussian non-negativity validity condition
$\mu > 3\sigma \iff \frac{N_{\mathrm{T}} h_i}{1 - h_i} > 9$
for $N_{\mathrm{T}} > 0$ and $0 < h_i < 1$. -/
theorem gaussianValidApprox_iff {N_T h : ℝ} (hN : 0 < N_T) (hh0 : 0 < h) (hh1 : h < 1) :
    3 * Real.sqrt (multinomialVar N_T h) < N_T * h ↔ 9 < N_T * h / (1 - h) := by
  have h1m : 0 < 1 - h := sub_pos.mpr hh1
  have hvar : 0 ≤ multinomialVar N_T h := by
    unfold multinomialVar; exact mul_nonneg (mul_nonneg hN.le hh0.le) h1m.le
  constructor
  · intro hlt
    have hsq : (3 * Real.sqrt (multinomialVar N_T h)) ^ 2 < (N_T * h) ^ 2 :=
      pow_lt_pow_left₀ hlt (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hvar] at hsq
    unfold multinomialVar at hsq
    rw [lt_div_iff₀ h1m]
    nlinarith [mul_pos hN hh0]
  · intro hgt
    rw [lt_div_iff₀ h1m] at hgt
    have hsq : (3 * Real.sqrt (multinomialVar N_T h)) ^ 2 < (N_T * h) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hvar]
      unfold multinomialVar
      nlinarith [mul_pos hN hh0]
    nlinarith [Real.sqrt_nonneg (multinomialVar N_T h), mul_pos hN hh0]

/-! ### Gaussian ISI Channel and Memoryless Threshold Detector -/

/-- Mean of past ISI particles $\mathtt{P}_i$ given the $M - 1$ preceding symbols
$s_{i-M+1}^{i-1}$ in chronological order (`sPast j` $= s_{i-M+1+j}$, weighted by $h_{M-j}$):
$N_{\mathrm{T}} \sum_{j=2}^M s_{i-j+1} h_j$. -/
def isiMean (N_T : ℝ) (h : ℕ → ℝ) {M : ℕ} (sPast : Fin (M - 1) → Bool) : ℝ :=
  N_T * ∑ j : Fin (M - 1), (if sPast j then (1 : ℝ) else 0) * h (M - j.val)

/-- Variance of past ISI particles $\mathtt{P}_i$ given $s_{i-M+1}^{i-1}$ in chronological
order (`sPast j` $= s_{i-M+1+j}$, weighted by $h_{M-j}(1 - h_{M-j})$):
$N_{\mathrm{T}} \sum_{j=2}^M s_{i-j+1} h_j (1 - h_j)$. -/
def isiVar (N_T : ℝ) (h : ℕ → ℝ) {M : ℕ} (sPast : Fin (M - 1) → Bool) : ℝ :=
  N_T * ∑ j : Fin (M - 1),
    (if sPast j then (1 : ℝ) else 0) * (h (M - j.val) * (1 - h (M - j.val)))

/-- Conditional mean of received signal $\mathtt{R}_i = \mathtt{C}_i + \mathtt{P}_i + \mathtt{E}$
given $(s_{i-M+1}^{i-1}, s_i)$. -/
def receivedMean (N_T μ_E : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) : ℝ :=
  μ_E + (if sCurr then N_T * h 1 else 0) + isiMean N_T h sPast

/-- Conditional variance of received signal
$\mathtt{R}_i = \mathtt{C}_i + \mathtt{P}_i + \mathtt{E}$ given $(s_{i-M+1}^{i-1}, s_i)$. -/
def receivedVar (N_T σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) : ℝ :=
  σ_E_sq + (if sCurr then N_T * (h 1 * (1 - h 1)) else 0) + isiVar N_T h sPast

/-- Positivity of `receivedVar` when external noise variance $\sigma_{\mathrm{E}}^2 > 0$,
$N_{\mathrm{T}} \ge 0$, and $0 \le h_j \le 1$. -/
theorem receivedVar_pos {N_T σ_E_sq : ℝ} (hN : 0 ≤ N_T) (hσ : 0 < σ_E_sq)
    {h : ℕ → ℝ} (hh0 : ∀ j, 0 ≤ h j) (hh1 : ∀ j, h j ≤ 1)
    {M : ℕ} (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    0 < receivedVar N_T σ_E_sq h sPast sCurr := by
  unfold receivedVar isiVar
  have h1 : 0 ≤ (if sCurr then N_T * (h 1 * (1 - h 1)) else 0) := by
    split_ifs
    · exact mul_nonneg hN (mul_nonneg (hh0 1) (sub_nonneg.mpr (hh1 1)))
    · exact le_rfl
  have h2 : 0 ≤ N_T * ∑ j : Fin (M - 1),
      (if sPast j then (1 : ℝ) else 0) * (h (M - j.val) * (1 - h (M - j.val))) := by
    refine mul_nonneg hN (Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs
    · simpa using mul_nonneg (hh0 (M - j.val)) (sub_nonneg.mpr (hh1 (M - j.val)))
    · simp
  linarith

/-- Probability $P_{\hat{S}_i \mid S_{i-M+1}^{i-1}, S_i}(1 \mid s_{i-M+1}^{i-1}, s_i)$ that the
threshold detector outputs `true` (`"1"`), given by the Gaussian $Q$-function. -/
def channelDetectProbOne (τ N_T μ_E σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) : ℝ :=
  ProbabilityTheory.gaussianQ
    ((τ - receivedMean N_T μ_E h sPast sCurr) /
      Real.sqrt (receivedVar N_T σ_E_sq h sPast sCurr))

/-- Binary channel transition probability
$P_{\hat{S}_i \mid S_{i-M+1}^{i-1}, S_i}(\hat{s}_i \mid s_{i-M+1}^{i-1}, s_i)$
for the memoryless threshold detector $\hat{S}_i = \mathbb{I}[\mathtt{R}_i \ge \tau]$. -/
def channelTransProb (τ N_T μ_E σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr sHat : Bool) : ℝ :=
  if sHat then channelDetectProbOne τ N_T μ_E σ_E_sq h sPast sCurr
  else 1 - channelDetectProbOne τ N_T μ_E σ_E_sq h sPast sCurr

/-- `channelTransProb` is strictly between `0` and `1` (in particular, non-negative). -/
theorem channelTransProb_pos (τ N_T μ_E σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr sHat : Bool) :
    0 < channelTransProb τ N_T μ_E σ_E_sq h sPast sCurr sHat := by
  unfold channelTransProb channelDetectProbOne
  cases sHat
  · exact sub_pos.mpr (ProbabilityTheory.gaussianQ_lt_one _)
  · exact ProbabilityTheory.gaussianQ_pos _

/-- `channelTransProb` is strictly less than `1`. -/
theorem channelTransProb_lt_one (τ N_T μ_E σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr sHat : Bool) :
    channelTransProb τ N_T μ_E σ_E_sq h sPast sCurr sHat < 1 := by
  unfold channelTransProb channelDetectProbOne
  cases sHat
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [ProbabilityTheory.gaussianQ_pos
      ((τ - receivedMean N_T μ_E h sPast sCurr) /
        Real.sqrt (receivedVar N_T σ_E_sq h sPast sCurr))]
  · exact ProbabilityTheory.gaussianQ_lt_one _

/-- Binary channel transition probabilities sum to `1` over $\hat{s}_i \in \{0, 1\}$. -/
theorem channelTransProb_sum_one (τ N_T μ_E σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    ∑ sHat : Bool, channelTransProb τ N_T μ_E σ_E_sq h sPast sCurr sHat = 1 := by
  unfold channelTransProb
  simp

/-- Exact Gaussian tail probability under `ProbabilityTheory.gaussianReal`:
for variance $v > 0$,
$\mathbb{P}_{X \sim \mathcal{N}(\mu, v)}[X \ge \tau] = Q((\tau - \mu)/\sqrt{v})$,
connecting the threshold rule $\hat{S}_i = \mathbb{I}[\mathtt{R}_i \ge \tau]$ to
`channelDetectProbOne`. -/
theorem gaussianReal_Ici_eq_gaussianQ (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (τ : ℝ) :
    (ProbabilityTheory.gaussianReal μ v).real (Set.Ici τ) =
      ProbabilityTheory.gaussianQ ((τ - μ) / Real.sqrt (v : ℝ)) := by
  have hIci : (ProbabilityTheory.gaussianReal μ v).real (Set.Ici τ) =
      (ProbabilityTheory.gaussianReal μ v).real (Set.Ioi τ) := by
    have hunion : Set.Ici τ = {τ} ∪ Set.Ioi τ := by
      ext x
      simp [le_iff_lt_or_eq]
    have hatom : (ProbabilityTheory.gaussianReal μ v) {τ} = 0 :=
      (ProbabilityTheory.gaussianReal_absolutelyContinuous μ hv) Real.volume_singleton
    have hmeas : (ProbabilityTheory.gaussianReal μ v) (Set.Ici τ) =
        (ProbabilityTheory.gaussianReal μ v) (Set.Ioi τ) := by
      rw [hunion]
      refine le_antisymm ?_ (MeasureTheory.measure_mono Set.subset_union_right)
      calc
        (ProbabilityTheory.gaussianReal μ v) ({τ} ∪ Set.Ioi τ)
          ≤ (ProbabilityTheory.gaussianReal μ v) {τ} +
              (ProbabilityTheory.gaussianReal μ v) (Set.Ioi τ) :=
            MeasureTheory.measure_union_le _ _
        _ = (ProbabilityTheory.gaussianReal μ v) (Set.Ioi τ) := by simp [hatom]
    simp [Measure.real, hmeas]
  rw [hIci, TauCeti.Probability.measureReal_Ioi_gaussianReal μ hv τ,
    ProbabilityTheory.gaussianQ_eq_erfc_div_two]
  congr 1
  have hsq : Real.sqrt (2 * (v : ℝ)) = Real.sqrt 2 * Real.sqrt (v : ℝ) :=
    Real.sqrt_mul two_pos.le (v : ℝ)
  rw [hsq, div_div, mul_comm (Real.sqrt 2)]

/-- Definitional unfolding of `residualBinProb`. -/
theorem residualBinProb_def (h : ℕ → ℝ) (M : ℕ) :
    residualBinProb h M = 1 - ∑ j ∈ Finset.Icc 1 M, h j := by
  unfold residualBinProb; rfl

/-- Definitional unfolding of `absorptionIncrement`. -/
theorem absorptionIncrement_def (R d D T_sym t : ℝ) :
    absorptionIncrement R d D T_sym t =
      (R / d) * (TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * (t + T_sym)))) -
        TauCeti.Real.erfc ((d - R) / (2 * Real.sqrt (D * t)))) := by
  unfold absorptionIncrement; rfl

/-- Definitional unfolding of `multinomialVar`. -/
theorem multinomialVar_def (N_T h : ℝ) :
    multinomialVar N_T h = N_T * h * (1 - h) := by
  unfold multinomialVar; rfl

/-- Definitional unfolding of `multinomialCov`. -/
theorem multinomialCov_def (N_T h_i h_j : ℝ) :
    multinomialCov N_T h_i h_j = -N_T * h_i * h_j := by
  unfold multinomialCov; rfl

/-- Definitional unfolding of `isiMean`. -/
theorem isiMean_def (N_T : ℝ) (h : ℕ → ℝ) {M : ℕ} (sPast : Fin (M - 1) → Bool) :
    isiMean N_T h sPast =
      N_T * ∑ j : Fin (M - 1), (if sPast j then (1 : ℝ) else 0) * h (M - j.val) := by
  unfold isiMean; rfl

/-- Definitional unfolding of `isiVar`. -/
theorem isiVar_def (N_T : ℝ) (h : ℕ → ℝ) {M : ℕ} (sPast : Fin (M - 1) → Bool) :
    isiVar N_T h sPast = N_T * ∑ j : Fin (M - 1),
      (if sPast j then (1 : ℝ) else 0) * (h (M - j.val) * (1 - h (M - j.val))) := by
  unfold isiVar; rfl

/-- Definitional unfolding of `receivedMean`. -/
theorem receivedMean_def (N_T μ_E : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    receivedMean N_T μ_E h sPast sCurr =
      μ_E + (if sCurr then N_T * h 1 else 0) + isiMean N_T h sPast := by
  unfold receivedMean; rfl

/-- Definitional unfolding of `receivedVar`. -/
theorem receivedVar_def (N_T σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    receivedVar N_T σ_E_sq h sPast sCurr =
      σ_E_sq + (if sCurr then N_T * (h 1 * (1 - h 1)) else 0) + isiVar N_T h sPast := by
  unfold receivedVar; rfl

/-- Definitional unfolding of `channelDetectProbOne`. -/
theorem channelDetectProbOne_def (τ N_T μ_E σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    channelDetectProbOne τ N_T μ_E σ_E_sq h sPast sCurr =
      ProbabilityTheory.gaussianQ
        ((τ - receivedMean N_T μ_E h sPast sCurr) /
          Real.sqrt (receivedVar N_T σ_E_sq h sPast sCurr)) := by
  unfold channelDetectProbOne; rfl

/-- Definitional unfolding of `channelTransProb`. -/
theorem channelTransProb_def (τ N_T μ_E σ_E_sq : ℝ) (h : ℕ → ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr sHat : Bool) :
    channelTransProb τ N_T μ_E σ_E_sq h sPast sCurr sHat =
      if sHat then channelDetectProbOne τ N_T μ_E σ_E_sq h sPast sCurr
      else 1 - channelDetectProbOne τ N_T μ_E σ_E_sq h sPast sCurr := by
  unfold channelTransProb; rfl

/-- Connects `channelDetectProbOne` directly to the Gaussian measure $\mathcal{N}(\mu, v)$ tail
event $[\tau, \infty)$ under the memoryless threshold detector rule (Eqs. 14, 20, 22). -/
theorem channelDetectProbOne_eq_gaussianReal_Ici {τ N_T μ_E σ_E_sq : ℝ}
    (hN : 0 ≤ N_T) (hσ : 0 < σ_E_sq) {h : ℕ → ℝ} (hh0 : ∀ j, 0 ≤ h j) (hh1 : ∀ j, h j ≤ 1)
    {M : ℕ} (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    let v : ℝ≥0 := ⟨receivedVar N_T σ_E_sq h sPast sCurr,
      (receivedVar_pos hN hσ hh0 hh1 sPast sCurr).le⟩
    (ProbabilityTheory.gaussianReal (receivedMean N_T μ_E h sPast sCurr) v).real (Set.Ici τ) =
      channelDetectProbOne τ N_T μ_E σ_E_sq h sPast sCurr := by
  intro v
  have hv : v ≠ 0 := by
    intro hv0
    have hval : receivedVar N_T σ_E_sq h sPast sCurr = 0 := congrArg NNReal.toReal hv0
    exact (receivedVar_pos hN hσ hh0 hh1 sPast sCurr).ne' hval
  rw [gaussianReal_Ici_eq_gaussianQ _ hv τ, channelDetectProbOne_def]
  rfl

end Papers.arxiv_2308_03042
