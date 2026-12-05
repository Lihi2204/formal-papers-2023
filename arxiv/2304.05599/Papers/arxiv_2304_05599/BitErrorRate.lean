module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, Halim
   Yanikomeroglu, Chan-Tong Lam, Ben K. Ng, "Bit-Interleaved Multiple Access: Improved Fairness,
   Reliability, and Latency for Massive IoT Networks", arXiv:2304.05599 (v1),
   https://arxiv.org/abs/2304.05599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05599/README.md. -/
public import Papers.arxiv_2304_05599.Defs

import PaperLib.Probability.Distributions.ComplexGaussianFading
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2304_05599.CapacityOutage
/-!
# Bit Error Probability Analysis, Craig's Integral, and Order-Statistic MGFs
Exact maximum-likelihood (ML) bit error probability for Gray-coded 4-QAM over flat-fading complex
AWGN channels, Craig's trigonometric representation of the Gaussian tail function, MGF integral
representations, and closed-form average bit error rates for Bit-Interleaved Multiple Access
(BIMA) and conventional NOMA under Instantaneous Channel Ordering (ICO) and Statistical Channel
Ordering (SCO).
## Main declarations
- `Papers.arxiv_2304_05599.qpskModulate`, `qpskDemodulate`,
  `isUniquelyMLDetected_qpskModulate_qpskDemodulate`, `multiaccessDeinterleave_ne_iff`,
  `qpsk_exact_condBER_eq_bimaCondBER`, `qpsk_residual_normSq_mem`, `pam_axis_error_prob_average`:
  Gray-coded 4-QAM bit modulation, phase-aligned quadrant ML demodulation, equivalence with
  Euclidean `mlDetect`, bitwise interleaving error invariance, exact conditional BER matching
  `bimaCondBER 4 ρ ‖h‖^2`, 4-QAM residual distance set $\{0, 2, 4\}$, and general $2k$-PAM
  nearest-neighbor error averaging.
- `Papers.arxiv_2304_05599.bimaCondBERPrinted_ne_exact`,
  `errata_integral_bimaCondBERPrinted_ne_bimaAvgBER`:
  counterexamples separating `bimaCondBERPrinted` from `bimaCondBER` pointwise and under fading.
- `Papers.arxiv_2304_05599.gaussianQ_eq_craig_integral`, `gaussianQ_eq_craig_intervalIntegral`,
  `bimaAvgBER_eq_mgf_integral`, `craig_rational_integral`:
  Craig's trigonometric integral identity, MGF integral representation of `bimaAvgBER`, and exact
  rational sine integral.
- `Papers.arxiv_2304_05599.mgf_icoGainMeasure_eq_sum_integral`, `mgf_icoGainMeasure_eq`,
  `bimaAvgBER_ico_eq_integral`, `bimaAvgBER_ico_eq`, `mgf_scoGainMeasure_eq`,
  `bimaAvgBER_sco_eq`:
  ICO and SCO channel-gain MGFs and closed-form BIMA bit error probabilities, with
  sign-discrepancy witnesses `errata_mgf_ico_printed_ne` and `errata_mgf_sco_printed_ne`.
- `Papers.arxiv_2304_05599.convAvgBER_eq_mgf_integral`, `convAvgBER_sco_eq`,
  `convAvgBER_ico_eq`, `convCondBER_two_qpsk_user2_exact`,
  `convCondBER_two_qpsk_user1_exact`, `errata_convCondBER_two_qpsk_printed_ne`:
  MGF integral and closed-form SCO/ICO evaluations for conventional NOMA, exact two-user 4-QAM
  conditional BER for users 1 and 2, and counterexamples for the swapped
  $\nu_\lambda / \varsigma_\lambda$ weights in Section III-D.
## Source correspondence
- `main.tex` (`arXiv:2304.05599v1`), Section III-C (Theorem 3,
  Eqs. (24)–(30)), Section III-D (Eqs. (35)–(36)), and Appendix D (Eqs. (D.1)–(D.3)).
## Formalization notes
- In `arXiv:2304.05599v1` Section III-C Theorem 3 Eq. (24), the Gaussian tail argument omits the
  square root around $3\rho\gamma_i / (M_{bw} - 1)$, whereas Eqs. (26), (28), and (30) correspond
  to `bimaCondBER` with the square root present; `bimaCondBERPrinted_ne_exact` and
  `errata_integral_bimaCondBERPrinted_ne_bimaAvgBER` witness both pointwise and integrated
  non-equivalence.
- In Appendix D Eq. (D.3), Section III-C Eq. (27), and Eq. (29), intermediate MGF expressions
  carry flipped signs ($+s\sigma^2$ in Eq. (D.3), $-g\sigma^2/\sin^2\theta$ in Eq. (27), and
  $(1+s)^{-1}$ without $\sigma_i^2$ in Eq. (29)), whereas Eqs. (28) and (30) evaluate the true
  MGFs; see `errata_mgf_ico_printed_ne` and `errata_mgf_sco_printed_ne`.
- In Section III-D (`main.tex:838`), the two-user 4-QAM parameters swap $\nu_\lambda$ and
  $\varsigma_\lambda$ (printing $\varsigma_\lambda = \frac{1}{2}$ for user 2 and negative entries
  $\varsigma_\lambda = \frac{1}{2}[-1, 1, 2, 1, -1]$ with unnormalized $\nu_\lambda$ for user 1)
  see `convCondBER_two_qpsk_user1_exact`, `convCondBER_two_qpsk_user2_exact`, and
  `errata_convCondBER_two_qpsk_printed_ne`. -/

public section

namespace Papers.arxiv_2304_05599
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology Interval
/-! ### Gray-Coded 4-QAM ML Demodulation and Exact Conditional Bit Error Rate -/
private def bitToPamIndex (b : Bool) : Fin (2 * 1) := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
private lemma pamGridLevel_bitToPamIndex (b : Bool) :
    pamGridLevel 1 (bitToPamIndex b) = if b then 1 else -1 := by
  cases b <;> simp [bitToPamIndex, pamGridLevel_apply]; norm_num
private lemma pamHalfSpacing_four : pamHalfSpacing 4 = (Real.sqrt 2)⁻¹ := by
  have hd : pamHalfSpacing 4 = Real.sqrt (3 / (2 * (((4 : ℕ) : ℝ) - 1))) := rfl
  rw [hd, show (3 : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1)) = 2⁻¹ by norm_num, Real.sqrt_inv]
/-- Gray-coded unit-average-energy 4-QAM symbol mapper assigning bit pair `(b₀, b₁)` to the
constellation point with in-phase sign `b₀` and quadrature sign `b₁`. -/
noncomputable def qpskModulate (b : Bool × Bool) : ℂ :=
  qamPoint 1 (bitToPamIndex b.1, bitToPamIndex b.2)
/-- Coordinate description of `qpskModulate` in real and imaginary parts. -/
lemma qpskModulate_re (b : Bool × Bool) :
    (qpskModulate b).re = (if b.1 then 1 else -1) * pamHalfSpacing 4 := by
  simp only [qpskModulate, qamPoint_re, pamGridLevel_bitToPamIndex]; norm_num
/-- Quadrature coordinate description of `qpskModulate`. -/
lemma qpskModulate_im (b : Bool × Bool) :
    (qpskModulate b).im = (if b.2 then 1 else -1) * pamHalfSpacing 4 := by
  simp only [qpskModulate, qamPoint_im, pamGridLevel_bitToPamIndex]; norm_num
/-- Every Gray-coded 4-QAM symbol belongs to `qamConstellation 1`. -/
lemma qpskModulate_mem_qamConstellation (b : Bool × Bool) :
    qpskModulate b ∈ qamConstellation 1 := by
  rw [mem_qamConstellation_iff]; exact ⟨(bitToPamIndex b.1, bitToPamIndex b.2), rfl⟩
/-- Nonemptiness of the unit-energy 4-QAM constellation `qamConstellation 1`. -/
lemma qamConstellation_one_nonempty : (qamConstellation 1).Nonempty :=
  ⟨qpskModulate (false, false), qpskModulate_mem_qamConstellation (false, false)⟩
/-- Injectivity of the Gray-coded 4-QAM symbol map `qpskModulate`. -/
lemma qpskModulate_injective : Function.Injective qpskModulate := by
  intro ⟨b₁1, b₁2⟩ ⟨b₂1, b₂2⟩ h
  have hd : 0 < pamHalfSpacing 4 := by rw [pamHalfSpacing_four]; positivity
  have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
  rw [qpskModulate_re, qpskModulate_re, mul_left_inj' hd.ne'] at hre
  rw [qpskModulate_im, qpskModulate_im, mul_left_inj' hd.ne'] at him; ext
  · cases b₁1 <;> cases b₂1 <;> simp at hre ⊢ <;> norm_num at hre
  · cases b₁2 <;> cases b₂2 <;> simp at him ⊢ <;> norm_num at him
/-- Phase-aligned quadrant hard-decision bit demodulator decoding the two Gray-coded 4-QAM bits
from the signs of the real and imaginary parts of `y / h`. -/
noncomputable def qpskDemodulate (h y : ℂ) : Bool × Bool :=
  (decide (0 ≤ (y / h).re), decide (0 ≤ (y / h).im))
/-- Evaluation rule for `qpskDemodulate`. -/
lemma qpskDemodulate_def (h y : ℂ) :
    qpskDemodulate h y = (decide (0 ≤ (y / h).re), decide (0 ≤ (y / h).im)) := by
  rw [qpskDemodulate]
/-- Bitwise multiaccess interleaving and deinterleaving preserve per-bit error events:
deinterleaved bit `(i, j)` differs from transmitted bit `b i j` iff the corresponding
interleaved frame entry differs at index `π (finSigmaFinEquiv ⟨i, j⟩)`. -/
theorem multiaccessDeinterleave_ne_iff {L : ℕ} {k : Fin L → ℕ}
    (π : Equiv.Perm (Fin (totalBits k))) (b : ∀ i : Fin L, Fin (k i) → Bool)
    (bHat : Fin (totalBits k) → Bool) (i : Fin L) (j : Fin (k i)) :
    multiaccessDeinterleave π bHat i j ≠ b i j ↔
      bHat (π (finSigmaFinEquiv ⟨i, j⟩)) ≠
        multiaccessInterleave π b (π (finSigmaFinEquiv ⟨i, j⟩)) := by
  have hb : b i j = multiaccessInterleave π b (π (finSigmaFinEquiv ⟨i, j⟩)) :=
    (congr_fun (multiaccessDeinterleave_multiaccessInterleave π b i) j).symm
  rw [← hb]; rfl
private lemma fin_two_mul_one_eq_bitToPamIndex (a : Fin (2 * 1)) :
    ∃ b : Bool, a = bitToPamIndex b := by fin_cases a <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]
/-- Off the zero-measure decision axes `(y / h).re = 0` and `(y / h).im = 0`, the symbol mapped
from `qpskDemodulate h y` is the strict unique Euclidean maximum-likelihood point in
`qamConstellation 1`. -/
theorem isUniquelyMLDetected_qpskModulate_qpskDemodulate {P : ℝ} (hP : 0 < P) {h y : ℂ}
    (hh : h ≠ 0) (hre : (y / h).re ≠ 0) (him : (y / h).im ≠ 0) :
    IsUniquelyMLDetected y (Real.sqrt P) h (qamConstellation 1)
      (qpskModulate (qpskDemodulate h y)) := by
  rw [isUniquelyMLDetected_iff]; refine ⟨qpskModulate_mem_qamConstellation _, fun c hc hcne ↦ ?_⟩
  rw [mem_qamConstellation_iff] at hc; obtain ⟨⟨a₁, a₂⟩, rfl⟩ := hc
  obtain ⟨b₁, rfl⟩ := fin_two_mul_one_eq_bitToPamIndex a₁
  obtain ⟨b₂, rfl⟩ := fin_two_mul_one_eq_bitToPamIndex a₂
  change qpskModulate (b₁, b₂) ≠ _ at hcne
  change _ < ‖y - (Real.sqrt P : ℂ) * h * qpskModulate (b₁, b₂)‖ ^ 2
  have hbne : (b₁, b₂) ≠ qpskDemodulate h y := fun heq ↦ hcne (congr_arg qpskModulate heq)
  set z : ℂ := y / h; have hy : y = h * z := (mul_div_cancel₀ y hh).symm
  have hnorm_eq : ∀ q : ℂ, ‖y - (Real.sqrt P : ℂ) * h * q‖ ^ 2 =
      ‖h‖ ^ 2 * ((z.re - Real.sqrt P * q.re) ^ 2 + (z.im - Real.sqrt P * q.im) ^ 2) := fun q ↦ by
    rw [show y - (Real.sqrt P : ℂ) * h * q = h * (z - (Real.sqrt P : ℂ) * q) by rw [hy]; ring,
      norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (z - (Real.sqrt P : ℂ) * q),
      Complex.normSq_apply]; simp [sq]
  rw [hnorm_eq, hnorm_eq]; refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos (norm_pos_iff.mpr hh))
  have hd : 0 < pamHalfSpacing 4 := by rw [pamHalfSpacing_four]; positivity
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hcoord_le : ∀ (u : ℝ) (_ : u ≠ 0) (b : Bool),
      (u - Real.sqrt P * ((if decide (0 ≤ u) then (1 : ℝ) else -1) * pamHalfSpacing 4)) ^ 2 ≤
        (u - Real.sqrt P * ((if b then (1 : ℝ) else -1) * pamHalfSpacing 4)) ^ 2 ∧
      (b ≠ decide (0 ≤ u) →
        (u - Real.sqrt P * ((if decide (0 ≤ u) then (1 : ℝ) else -1) * pamHalfSpacing 4)) ^ 2 <
          (u - Real.sqrt P * ((if b then (1 : ℝ) else -1) * pamHalfSpacing 4)) ^ 2) := by
    intro u hu b; by_cases h0 : 0 ≤ u
    · have _ : 0 < u := lt_of_le_of_ne h0 hu.symm
      rw [decide_eq_true h0]; cases b
      · have _ : 0 < 4 * u * Real.sqrt P * pamHalfSpacing 4 := by positivity
        simp only [↓reduceIte, Bool.false_eq_true]; exact ⟨by linarith, fun _ ↦ by linarith⟩
      · exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
    · have _ : 0 < -u := neg_pos.mpr (not_le.mp h0)
      rw [decide_eq_false h0]; cases b
      · exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
      · have _ : 0 < 4 * (-u) * Real.sqrt P * pamHalfSpacing 4 := by positivity
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith, fun _ ↦ by linarith⟩
  have h1 := hcoord_le (y / h).re hre b₁; have h2 := hcoord_le (y / h).im him b₂
  simp only [qpskModulate_re, qpskModulate_im, qpskDemodulate_def]; change _ < _; dsimp only [z]
  by_cases hb1 : b₁ = decide (0 ≤ (y / h).re)
  · have hb2 : b₂ ≠ decide (0 ≤ (y / h).im) :=
      fun hb2 ↦ hbne (by rw [qpskDemodulate_def, hb1, hb2]); linarith [h1.1, h2.2 hb2]
  · linarith [h1.2 hb1, h2.1]
/-- Off the decision axes `(y / h).re = 0` and `(y / h).im = 0`, `mlDetect` on
`qamConstellation 1` coincides with `qpskModulate (qpskDemodulate h y)`. -/
theorem mlDetect_qamConstellation_one_eq_qpskDemodulate {P : ℝ} (hP : 0 < P) {h y : ℂ}
    (hh : h ≠ 0) (hre : (y / h).re ≠ 0) (him : (y / h).im ≠ 0) :
    mlDetect y (Real.sqrt P) h (qamConstellation 1) qamConstellation_one_nonempty =
      qpskModulate (qpskDemodulate h y) :=
  mlDetect_eq_of_unique qamConstellation_one_nonempty
    (isUniquelyMLDetected_qpskModulate_qpskDemodulate hP hh hre him)
private lemma map_div_re_complexGaussianMeasure (N₀ : ℝ≥0) {h : ℂ} (hh : h ≠ 0) :
    (complexGaussianMeasure 0 N₀).map (fun n : ℂ ↦ (n / h).re) =
      gaussianReal 0 ((N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _)) := by
  rw [show (fun n : ℂ ↦ (n / h).re) = Complex.re ∘ (· / h) from rfl,
    ← Measure.map_map Complex.continuous_re.measurable (by fun_prop : Measurable fun n : ℂ ↦ n / h),
    InformationTheory.map_div_complexGaussian1D h 0 hh N₀.coe_nonneg, zero_div,
    InformationTheory.map_re_complexGaussian1D 0 (div_nonneg N₀.coe_nonneg (sq_nonneg _)),
    Complex.zero_re]
  congr 1; ext; simp [Real.coe_toNNReal _ (by positivity : 0 ≤ (N₀ : ℝ) / ‖h‖ ^ 2 / 2)]; ring
private lemma map_div_im_complexGaussianMeasure (N₀ : ℝ≥0) {h : ℂ} (hh : h ≠ 0) :
    (complexGaussianMeasure 0 N₀).map (fun n : ℂ ↦ (n / h).im) =
      gaussianReal 0 ((N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _)) := by
  rw [show (fun n : ℂ ↦ (n / h).im) = Complex.im ∘ (· / h) from rfl,
    ← Measure.map_map Complex.continuous_im.measurable (by fun_prop : Measurable fun n : ℂ ↦ n / h),
    InformationTheory.map_div_complexGaussian1D h 0 hh N₀.coe_nonneg, zero_div,
    InformationTheory.map_im_complexGaussian1D 0 (div_nonneg N₀.coe_nonneg (sq_nonneg _)),
    Complex.zero_im]
  congr 1; ext; simp [Real.coe_toNNReal _ (by positivity : 0 ≤ (N₀ : ℝ) / ‖h‖ ^ 2 / 2)]; ring
private lemma gaussianReal_Ioi_prob {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    (gaussianReal 0 v).real (Ioi Δ) = gaussianQ (Δ / Real.sqrt (v : ℝ)) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set σ : ℝ := Real.sqrt (v : ℝ); have hσpos : 0 < σ := Real.sqrt_pos.mpr hvpos
  have hscale : (gaussianReal 0 v).map (fun w : ℝ ↦ w / σ) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]; congr 1
    rw [show NNReal.mk (σ ^ 2) (sq_nonneg _) = v from by ext; exact Real.sq_sqrt hvpos.le,
      div_self hv]
  rw [gaussianQ_eq_measureReal_Ioi, ← hscale,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    show (fun w : ℝ ↦ w / σ) ⁻¹' Ioi (Δ / σ) = Ioi Δ from
      by ext w; simp [div_lt_div_iff_of_pos_right hσpos] ]
private lemma gaussianReal_Iio_neg_prob {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    (gaussianReal 0 v).real (Iio (-Δ)) = gaussianQ (Δ / Real.sqrt (v : ℝ)) := by
  have hpre : (fun w : ℝ ↦ -w) ⁻¹' Ioi Δ = Iio (-Δ) :=
    by ext w; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro hw <;> linarith
  have hneg : (gaussianReal 0 v).map (fun w : ℝ ↦ -w) = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := v))
  rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi, hneg,
    gaussianReal_Ioi_prob hv Δ]
private lemma gaussianReal_Ici_prob {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    (gaussianReal 0 v).real (Ici Δ) = gaussianQ (Δ / Real.sqrt (v : ℝ)) := by
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 v) (a := Δ)).symm,
    gaussianReal_Ioi_prob hv Δ]
private lemma gaussianReal_Ico_pos_prob {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ico a b) =
      gaussianQ (a / Real.sqrt (v : ℝ)) - gaussianQ (b / Real.sqrt (v : ℝ)) := by
  rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.mpr hab) measurableSet_Ici,
    gaussianReal_Ici_prob hv a, gaussianReal_Ici_prob hv b]
private lemma gaussianReal_Ico_neg_prob {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ico a b) =
      gaussianQ (-b / Real.sqrt (v : ℝ)) - gaussianQ (-a / Real.sqrt (v : ℝ)) := by
  have hdiff : Iio b \ Iio a = Ico a b :=
    by ext w; simp only [Set.mem_sdiff, mem_Iio, mem_Ico, not_lt]; exact and_comm
  rw [← hdiff, measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio]
  simpa [neg_neg] using congr_arg₂ (· - ·)
    (gaussianReal_Iio_neg_prob hv (-b)) (gaussianReal_Iio_neg_prob hv (-a))
private lemma gaussianReal_abs_gt_prob {v : ℝ≥0} (hv : v ≠ 0) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (gaussianReal 0 v).real {w : ℝ | Δ < |w|} = 2 * gaussianQ (Δ / Real.sqrt (v : ℝ)) := by
  have hsplit : {w : ℝ | Δ < |w|} = Iio (-Δ) ∪ Ioi Δ := by
    ext w; simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hdisj : Disjoint (Iio (-Δ)) (Ioi Δ) :=
    Set.disjoint_iff.mpr fun w ⟨h1, h2⟩ ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, gaussianReal_Iio_neg_prob hv Δ,
    gaussianReal_Ioi_prob hv Δ]; ring
private lemma gaussianReal_sign_error_prob {v : ℝ≥0} (hv : v ≠ 0) {Δ : ℝ} (b : Bool) :
    (gaussianReal 0 v).real {w : ℝ | decide (0 ≤ (if b then Δ else -Δ) + w) ≠ b} =
      gaussianQ (Δ / Real.sqrt (v : ℝ)) := by
  cases b
  · rw [show {w : ℝ | decide (0 ≤ (if false then Δ else -Δ) + w) ≠ false} = Ici Δ from by
        ext w; simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, ne_eq,
          decide_eq_false_iff_not, not_not, mem_Ici]; constructor <;> intro hw <;> linarith,
      gaussianReal_Ici_prob hv Δ]
  · rw [show {w : ℝ | decide (0 ≤ (if true then Δ else -Δ) + w) ≠ true} = Iio (-Δ) from by
        ext w; simp only [↓reduceIte, Set.mem_ofPred_eq, ne_eq, decide_eq_true_eq, not_le,
          mem_Iio]; constructor <;> intro hw <;> linarith,
      gaussianReal_Iio_neg_prob hv Δ]
private lemma complexGaussian_coord_sign_prob {N₀ : ℝ≥0} {h : ℂ} (hh : h ≠ 0) (hN₀ : N₀ ≠ 0)
    (f : ℂ → ℝ) (hf_meas : Measurable f) (hf_map : (complexGaussianMeasure 0 N₀).map f =
      gaussianReal 0 ((N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _)))
    (z₀ : ℝ) (b : Bool) (Δ : ℝ) (hz : z₀ = if b then Δ else -Δ) :
    (complexGaussianMeasure 0 N₀).real {n : ℂ | decide (0 ≤ z₀ + f n) ≠ b} =
      gaussianQ (Δ / Real.sqrt ((N₀ : ℝ) / (2 * ‖h‖ ^ 2))) := by
  set v : ℝ≥0 := (N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _)
  have hvcoe : (v : ℝ) = (N₀ : ℝ) / (2 * ‖h‖ ^ 2) := by
    simp only [v, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_mk]; ring
  have hv : v ≠ 0 := (NNReal.coe_pos.mp (by rw [hvcoe]; positivity)).ne'
  have hmeas : MeasurableSet {w : ℝ | decide (0 ≤ (if b then Δ else -Δ) + w) ≠ b} := by
    cases b <;> simp only [ne_eq, decide_eq_false_iff_not, decide_eq_true_eq, not_le, not_lt]
    · exact measurableSet_Ici.preimage (measurable_const_add _)
    · exact measurableSet_Iio.preimage (measurable_const_add _)
  rw [show {n : ℂ | decide (0 ≤ z₀ + f n) ≠ b} =
      f ⁻¹' {w : ℝ | decide (0 ≤ (if b then Δ else -Δ) + w) ≠ b} from by ext n; simp [hz],
    ← map_measureReal_apply hf_meas hmeas, hf_map, gaussianReal_sign_error_prob hv b, hvcoe]
/-- The prefactor `qamBERPrefactor 4` of unit-energy 4-QAM equals `1`. -/
lemma qamBERPrefactor_four : qamBERPrefactor 4 = 1 := by
  rw [qamBERPrefactor_of_isPowerOfFour ((isPowerOfFour_iff).mpr ⟨1, by norm_num⟩),
    show Real.sqrt ((4 : ℕ) : ℝ) = 2 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
    show Real.logb 2 ((4 : ℕ) : ℝ) = 2 by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num]; norm_num
/-- At $M_{bw} = 4$, `bimaCondBER 4 ρ γ` simplifies to `gaussianQ (Real.sqrt (ρ * γ))`. -/
lemma bimaCondBER_four (ρ γ : ℝ) : bimaCondBER 4 ρ γ = gaussianQ (Real.sqrt (ρ * γ)) := by
  change qamBERPrefactor 4 * gaussianQ (Real.sqrt (3 * ρ * γ / (((4 : ℕ) : ℝ) - 1))) = _
  rw [qamBERPrefactor_four, one_mul]; congr 2; ring
/-- Applying `complexAWGNKernel P h N₀` to transmit symbol `x` yields the pushforward of
`complexGaussianMeasure 0 N₀` along `receivedSignal P x h`. -/
lemma complexAWGNKernel_eq_map_receivedSignal (P : ℝ) (h : ℂ) (N₀ : ℝ≥0) (x : ℂ) :
    complexAWGNKernel P h N₀ x = (complexGaussianMeasure 0 N₀).map (receivedSignal P x h) := by
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
  let m : ℂ := (Real.sqrt P : ℂ) * x * h
  rw [InformationTheory.complexAWGNKernel_apply,
    show (Real.sqrt P : ℂ) * h * x = m by dsimp [m]; ring]
  apply e.map_measurableEquiv_injective
  have he : (e : ℂ → ℝ × ℝ) = fun z : ℂ ↦ (z.re, z.im) := rfl
  have hcomp : (e : ℂ → ℝ × ℝ) ∘ receivedSignal P x h =
      Prod.map (m.re + ·) (m.im + ·) ∘ (e : ℂ → ℝ × ℝ) := by
    ext n <;> simp [e, m, receivedSignal_apply]
  rw [he, InformationTheory.map_re_im_complexGaussian1D m N₀.coe_nonneg, ← he,
    Measure.map_map e.measurable (by
      rw [show receivedSignal P x h = fun n ↦ (Real.sqrt P : ℂ) * x * h + n from
        funext fun n ↦ receivedSignal_apply P x h n]; fun_prop),
    hcomp, ← Measure.map_map (by fun_prop) e.measurable, he,
    InformationTheory.map_re_im_complexGaussian1D 0 N₀.coe_nonneg, Complex.zero_re, Complex.zero_im,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]
/-- Exact maximum-likelihood bit error probability for Gray-coded 4-QAM over a flat-fading complex
AWGN channel: for every transmitted bit pair `b : Bool × Bool` and either bit coordinate `bitIdx`,
under $n \sim \mathcal{CN}(0, N_0)$ with $N_0 \ne 0$, $P > 0$, and $h \ne 0$, the exact bit error
probability equals `gaussianQ (Real.sqrt ((P / N₀) * ‖h‖ ^ 2))`, matching `bimaCondBER 4`. -/
theorem qpsk_exact_condBER_eq_bimaCondBER {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0)
    {N₀ : ℝ≥0} (hN₀ : N₀ ≠ 0) (b : Bool × Bool) (bitIdx : Fin 2) :
    (complexGaussianMeasure 0 N₀).real {n : ℂ |
        (let y := receivedSignal P (qpskModulate b) h n
         if bitIdx.1 = 0 then (qpskDemodulate h y).1 ≠ b.1 else (qpskDemodulate h y).2 ≠ b.2)} =
      gaussianQ (Real.sqrt ((P / (N₀ : ℝ)) * ‖h‖ ^ 2)) ∧
    bimaCondBER 4 (P / (N₀ : ℝ)) (‖h‖ ^ 2) =
      gaussianQ (Real.sqrt ((P / (N₀ : ℝ)) * ‖h‖ ^ 2)) := by
  refine ⟨?_, bimaCondBER_four _ _⟩
  have hNpos : 0 < (N₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN₀)
  have hhpos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  set Δ := Real.sqrt P * pamHalfSpacing 4
  have hquot : Δ / Real.sqrt ((N₀ : ℝ) / (2 * ‖h‖ ^ 2)) = Real.sqrt ((P / (N₀ : ℝ)) * ‖h‖ ^ 2) := by
    rw [show Δ = Real.sqrt (P / 2) by
        dsimp [Δ]; rw [pamHalfSpacing_four, ← Real.sqrt_inv, ← Real.sqrt_mul hP.le,
          div_eq_mul_inv],
      ← Real.sqrt_div (by positivity : 0 ≤ P / 2)]; congr 1; field_simp [hNpos.ne', hhpos.ne']
  have hdiv : ∀ n : ℂ, receivedSignal P (qpskModulate b) h n / h =
      (Real.sqrt P : ℂ) * qpskModulate b + n / h := fun n ↦ by
    rw [receivedSignal_apply, add_div, mul_div_cancel_right₀ _ hh]
  fin_cases bitIdx
  · simp only [↓reduceIte, qpskDemodulate_def, hdiv, Complex.add_re]
    rw [complexGaussian_coord_sign_prob hh hN₀ _ (by fun_prop)
      (map_div_re_complexGaussianMeasure N₀ hh) _ b.1 Δ (by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          qpskModulate_re]; cases b.1 <;> simp [Δ]), hquot]
  · simp only [one_ne_zero, ↓reduceIte, qpskDemodulate_def, hdiv, Complex.add_im]
    rw [complexGaussian_coord_sign_prob hh hN₀ _ (by fun_prop)
      (map_div_im_complexGaussianMeasure N₀ hh) _ b.2 Δ (by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          qpskModulate_im]; cases b.2 <;> simp [Δ]), hquot]
/-- Pointwise separation between the un-square-rooted expression `bimaCondBERPrinted` and the
exact 4-QAM conditional bit error probability `bimaCondBER`: at $M_{bw} = 4$, $\rho = 4$, and
$\gamma = 1$, `bimaCondBER 4 4 1 = gaussianQ 2` vs. `bimaCondBERPrinted 4 4 1 = gaussianQ 4`. -/
theorem bimaCondBERPrinted_ne_exact :
    bimaCondBER 4 4 1 = gaussianQ 2 ∧
      bimaCondBERPrinted 4 4 1 = gaussianQ 4 ∧
      bimaCondBERPrinted 4 4 1 ≠ bimaCondBER 4 4 1 := by
  have h1 : bimaCondBER 4 4 1 = gaussianQ 2 := by
    rw [bimaCondBER_four, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : bimaCondBERPrinted 4 4 1 = gaussianQ 4 := by
    change qamBERPrefactor 4 * gaussianQ (3 * 4 * 1 / (((4 : ℕ) : ℝ) - 1)) = _
    rw [qamBERPrefactor_four, one_mul]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; exact (strictAnti_gaussianQ (by norm_num : (2 : ℝ) < 4)).ne⟩
/-! ### 4-QAM Residual Distance Set and General $2k$-PAM Nearest-Neighbor Averaging -/
/-- Every pairwise squared distance $\delta_j = \|x - \hat{x}\|^2$ between symbols of
unit-energy 4-QAM `qamConstellation 1` lies in $\{0, 2, 4\}$. -/
theorem qpsk_residual_normSq_mem {x xHat : ℂ} (hx : x ∈ qamConstellation 1)
    (hxHat : xHat ∈ qamConstellation 1) :
    ‖x - xHat‖ ^ 2 = 0 ∨ ‖x - xHat‖ ^ 2 = 2 ∨ ‖x - xHat‖ ^ 2 = 4 := by
  rw [mem_qamConstellation_iff] at hx hxHat
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := hx; obtain ⟨⟨a₂, b₂⟩, rfl⟩ := hxHat; have hgrid : ∀ u v : Fin (2 * 1),
      (pamGridLevel 1 u - pamGridLevel 1 v) ^ 2 = 0 ∨
        (pamGridLevel 1 u - pamGridLevel 1 v) ^ 2 = 4 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [pamGridLevel_apply] <;> norm_num
  rw [show ‖qamPoint 1 (a₁, b₁) - qamPoint 1 (a₂, b₂)‖ ^ 2 =
      ((pamGridLevel 1 a₁ - pamGridLevel 1 a₂) ^ 2 +
        (pamGridLevel 1 b₁ - pamGridLevel 1 b₂) ^ 2) * pamHalfSpacing ((2 * 1) ^ 2) ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, qamPoint_re, qamPoint_im]; ring,
    show pamHalfSpacing ((2 * 1) ^ 2) ^ 2 = 2⁻¹ by
      rw [show (2 * 1) ^ 2 = 4 by rfl, pamHalfSpacing_four, inv_pow,
        Real.sq_sqrt (by norm_num)] ]
  rcases hgrid a₁ a₂ with h1 | h1 <;> rcases hgrid b₁ b₂ with h2 | h2 <;>
    · rw [h1, h2]; norm_num
/-- Nearest-neighbor decision-boundary error set for level `a` of a symmetric $2k$-PAM axis
with half-spacing $\Delta$: one-sided tail for the outer symbols $a = 0$ and $a = 2k - 1$, and
two-sided tail $\{w \mid \Delta < |w|\}$ for interior symbols. -/
def pamAxisErrorEvent (k : ℕ) (Δ : ℝ) (a : Fin (2 * k)) : Set ℝ :=
  if a.1 = 0 then Ioi Δ else if a.1 + 1 = 2 * k then Iio (-Δ)
  else {w : ℝ | Δ < |w|}
@[simp]
lemma pamAxisErrorEvent_apply (k : ℕ) (Δ : ℝ) (a : Fin (2 * k)) : pamAxisErrorEvent k Δ a =
    if a.1 = 0 then Ioi Δ else if a.1 + 1 = 2 * k then Iio (-Δ) else {w : ℝ | Δ < |w|} := by
  rw [pamAxisErrorEvent]
/-- General $2k$-PAM ($k \ge 1$) nearest-neighbor error probability averaged over all $2k$ symbols
along one coordinate axis under zero-mean Gaussian noise of variance $v \ne 0$. -/
theorem pam_axis_error_prob_average {k : ℕ} (hk : 1 ≤ k) {v : ℝ≥0} (hv : v ≠ 0)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (1 / (2 * (k : ℝ))) * ∑ a : Fin (2 * k),
        (gaussianReal 0 v).real (pamAxisErrorEvent k Δ a) =
      2 * (Real.sqrt (((2 * k) ^ 2 : ℕ) : ℝ) - 1) / Real.sqrt (((2 * k) ^ 2 : ℕ) : ℝ) *
        gaussianQ (Δ / Real.sqrt (v : ℝ)) := by
  set q : ℝ := gaussianQ (Δ / Real.sqrt (v : ℝ))
  have hlen : 2 * k = (2 * k - 2 + 1) + 1 := by omega
  rw [show (∑ a : Fin (2 * k), (gaussianReal 0 v).real (pamAxisErrorEvent k Δ a)) =
      ∑ a : Fin ((2 * k - 2 + 1) + 1),
        (gaussianReal 0 v).real (pamAxisErrorEvent k Δ (finCongr hlen.symm a)) from
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ by simp,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hfirst : (gaussianReal 0 v).real (pamAxisErrorEvent k Δ (finCongr hlen.symm 0)) = q := by
    simp only [pamAxisErrorEvent_apply, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte,
      gaussianReal_Ioi_prob hv Δ]; rfl
  have hfinal : (gaussianReal 0 v).real
      (pamAxisErrorEvent k Δ (finCongr hlen.symm (Fin.last (2 * k - 2)).succ)) = q := by
    have h2 : (finCongr hlen.symm (Fin.last (2 * k - 2)).succ).1 + 1 = 2 * k := by simp; omega
    simp only [pamAxisErrorEvent_apply, (by simp : (finCongr hlen.symm (Fin.last _).succ).1 ≠ 0),
      ↓reduceIte, h2, gaussianReal_Iio_neg_prob hv Δ]; rfl
  have hmid : (∑ j : Fin (2 * k - 2),
      (gaussianReal 0 v).real (pamAxisErrorEvent k Δ (finCongr hlen.symm j.castSucc.succ))) =
      ((2 * k - 2 : ℕ) : ℝ) * (2 * q) := by
    have hterm : ∀ j : Fin (2 * k - 2), (gaussianReal 0 v).real
        (pamAxisErrorEvent k Δ (finCongr hlen.symm j.castSucc.succ)) = 2 * q := fun j ↦ by
      have h2 : (finCongr hlen.symm j.castSucc.succ).1 + 1 ≠ 2 * k := by simp; omega
      simp only [pamAxisErrorEvent_apply, (by simp : (finCongr hlen.symm j.castSucc.succ).1 ≠ 0),
        ↓reduceIte, h2, gaussianReal_abs_gt_prob hv hΔ]; rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfirst, hfinal, hmid, show ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring,
    show Real.sqrt (((2 * k) ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_sq (by positivity)] ]
  field_simp [(by exact_mod_cast hk : (0 : ℝ) < k).ne']; ring
/-! ### Craig's Integral Representation and MGF Averaging -/
private noncomputable def craigKernel (x θ : ℝ) : ℝ :=
  if Real.sin θ = 0 then 0 else Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
private noncomputable def craigF (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), craigKernel x θ
private lemma sin_pos_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
private lemma craigKernel_eq_exp {x θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    craigKernel x θ = Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (sin_pos_of_mem_Ioc hθ).ne'
private lemma measurable_craigKernel (x : ℝ) : Measurable (craigKernel x) :=
  Measurable.ite (Real.continuous_sin.measurable (measurableSet_singleton 0)) measurable_const
    (by change Measurable fun θ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)); fun_prop)
private lemma craigKernel_norm_le_one (x θ : ℝ) : ‖craigKernel x θ‖ ≤ 1 := by
  by_cases hsin : Real.sin θ = 0
  · simp [craigKernel, hsin]
  · simp only [craigKernel, hsin, ↓reduceIte, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
private lemma craigF_zero : craigF 0 = 1 / 2 := by
  have heq : EqOn (craigKernel 0) (fun _ ↦ (1 : ℝ)) (Ioc 0 (Real.pi / 2)) :=
    fun θ hθ ↦ by rw [craigKernel_eq_exp hθ]; simp
  rw [craigF, intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; field_simp [Real.pi_ne_zero]
private lemma craigF_eq_intervalIntegral (x : ℝ) :
    craigF x = (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rw [craigF, intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]
  exact congr_arg _ (setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ craigKernel_eq_exp hθ)
private lemma continuousAt_craigF_zero : ContinuousAt craigF 0 := by
  refine continuousAt_const.mul (intervalIntegral.continuousAt_of_dominated_interval
    (Eventually.of_forall fun x ↦ (measurable_craigKernel x).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ Eventually.of_forall fun θ _ ↦ craigKernel_norm_le_one x θ)
    intervalIntegrable_const ?_); filter_upwards with θ hθ
  rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ
  exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
    |>.continuousAt.congr (Eventually.of_forall fun x ↦ (craigKernel_eq_exp hθ).symm)
private lemma craig_deriv_bound {x₀ x θ : ℝ} (hx₀ : 0 < x₀) (hx : x ∈ Metric.ball x₀ (x₀ / 2))
    (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    ‖-(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))‖ ≤ 4 / x₀ := by
  have hx_gt : x₀ / 2 < x := by linarith [(abs_lt.mp (Metric.mem_ball.mp hx)).1]
  have hx_pos : 0 < x := by linarith
  have hsin2 : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (sin_pos_of_mem_Ioc hθ)
  set u : ℝ := x ^ 2 / Real.sin θ ^ 2; have hexp_bound : u * Real.exp (-u / 2) ≤ 2 := by
    have h2 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  rw [neg_mul, norm_neg, Real.norm_of_nonneg (by positivity),
    show (x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) =
      (1 / x) * (u * Real.exp (-u / 2)) by
      dsimp [u]; rw [show -x ^ 2 / (2 * Real.sin θ ^ 2) = -(x ^ 2 / Real.sin θ ^ 2) / 2 by ring]
      field_simp [hx_pos.ne'] ]
  have hdiv : 1 / x ≤ 2 / x₀ := by rw [div_le_div_iff₀ hx_pos hx₀]; linarith
  exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans
    ((mul_le_mul_of_nonneg_left hexp_bound (by positivity)).trans_eq (by ring))
private lemma tendsto_mul_cos_div_sin_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun ε : ℝ ↦ x₀ * Real.cos ε / Real.sin ε) (𝓝[>] 0) atTop := by
  have hcos : Tendsto (fun ε : ℝ ↦ x₀ * Real.cos ε) (𝓝[>] 0) (𝓝 x₀) := by
    simpa [Real.cos_zero] using
      ((by fun_prop : Continuous fun ε ↦ x₀ * Real.cos ε).tendsto 0).mono_left nhdsWithin_le_nhds
  have hsin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sin
      (by simpa [Real.sin_zero] using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
          exact Real.sin_pos_of_pos_of_lt_pi hε.1 hε.2)
  simpa [div_eq_mul_inv] using hcos.pos_mul_atTop hx₀ (tendsto_inv_nhdsGT_zero.comp hsin_gt)
private lemma hasDerivAt_craigF {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt craigF (-gaussianPDFReal 0 1 x₀) x₀ := by
  let F' : ℝ → ℝ → ℝ :=
    fun x θ ↦ -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
  have hF_int : IntervalIntegrable (craigKernel x₀) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const.mono_fun' (measurable_craigKernel x₀).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by simpa using craigKernel_norm_le_one x₀ θ)
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (Real.pi / 2) →
      ∀ x ∈ Metric.ball x₀ (x₀ / 2), ‖F' x θ‖ ≤ 4 / x₀ :=
    Eventually.of_forall fun θ hθ x hx ↦ by
      rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ; exact craig_deriv_bound hx₀ hx hθ
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (Real.pi / 2) →
      ∀ x ∈ Metric.ball x₀ (x₀ / 2), HasDerivAt (fun y ↦ craigKernel y θ) (F' x θ) x :=
    Eventually.of_forall fun θ hθ x _ ↦ by
      rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ
      have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 (sin_pos_of_mem_Ioc hθ).ne'
      have hd1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * Real.sin θ ^ 2))
          (-(2 * x) / (2 * Real.sin θ ^ 2)) x := by
        simpa using (((hasDerivAt_pow 2 x).neg).div_const (2 * Real.sin θ ^ 2))
      refine (hd1.exp.congr_deriv (by dsimp [F']; field_simp [hsin2])).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ craigKernel_eq_exp hθ)
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ (half_pos hx₀))
    (Eventually.of_forall fun x ↦ (measurable_craigKernel x).aestronglyMeasurable)
    hF_int (by dsimp [F']; fun_prop : Measurable (F' x₀)).aestronglyMeasurable
    h_bound intervalIntegrable_const h_diff).2
  let G : ℝ → ℝ := fun θ ↦ ∫ t in (0 : ℝ)..(x₀ * Real.cos θ / Real.sin θ), Real.exp (-t ^ 2 / 2)
  have hG_eq : ∀ ε ∈ Ioo 0 (Real.pi / 2),
      ∫ θ in ε..(Real.pi / 2), F' x₀ θ = -Real.exp (-x₀ ^ 2 / 2) * G ε := fun ε hε ↦ by
    have hsin_ne : ∀ θ ∈ Icc ε (Real.pi / 2), Real.sin θ ≠ 0 := fun θ hθ ↦
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε.1 hθ.1)
        (by linarith [hθ.2, Real.pi_pos])).ne'; have hG_deriv : ∀ θ ∈ uIcc ε (Real.pi / 2),
        HasDerivAt G (Real.exp (x₀ ^ 2 / 2) * F' x₀ θ) θ := fun θ hθ ↦ by
      rw [uIcc_of_le hε.2.le] at hθ; have hsn := hsin_ne θ hθ
      have hu : HasDerivAt (fun z ↦ x₀ * Real.cos z / Real.sin z) (-x₀ / Real.sin θ ^ 2) θ :=
        (((Real.hasDerivAt_cos θ).const_mul x₀).div (Real.hasDerivAt_sin θ) hsn).congr_deriv (by
          rw [show -x₀ / Real.sin θ ^ 2 = -x₀ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) /
            Real.sin θ ^ 2 by rw [Real.sin_sq_add_cos_sq, mul_one] ]; ring)
      have hint_deriv := ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
        |>.integral_hasStrictDerivAt 0 (x₀ * Real.cos θ / Real.sin θ)).hasDerivAt
      refine (hint_deriv.comp θ hu).congr_deriv ?_
      rw [show Real.exp (-(x₀ * Real.cos θ / Real.sin θ) ^ 2 / 2) =
          Real.exp (x₀ ^ 2 / 2) * Real.exp (-x₀ ^ 2 / (2 * Real.sin θ ^ 2)) by
        rw [← Real.exp_add]; congr 1; rw [div_pow, mul_pow, Real.cos_sq' θ]
        field_simp [hsn]; ring]; dsimp [F']; ring
    have hcont_on : ContinuousOn (fun θ ↦ Real.exp (x₀ ^ 2 / 2) * F' x₀ θ)
        (Icc ε (Real.pi / 2)) := by
      dsimp [F']; fun_prop (disch := intro θ hθ; simp [hsin_ne θ hθ])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hcont_on.intervalIntegrable_of_Icc hε.2.le)
    rw [show G (Real.pi / 2) = 0 by simp [G, Real.cos_pi_div_two], zero_sub,
      intervalIntegral.integral_const_mul] at hftc
    rw [← one_mul (∫ θ in ε..(Real.pi / 2), F' x₀ θ), ← Real.exp_zero,
      show (0 : ℝ) = -x₀ ^ 2 / 2 + x₀ ^ 2 / 2 by ring, Real.exp_add, mul_assoc, hftc]; ring
  have htend_rhs : Tendsto (fun ε : ℝ ↦ -Real.exp (-x₀ ^ 2 / 2) * G ε) (𝓝[>] 0)
      (𝓝 (-Real.exp (-x₀ ^ 2 / 2) * (Real.sqrt (2 * Real.pi) / 2))) := by
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have ht : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * Real.pi) *
          (1 / 2 - gaussianQ (x₀ * Real.cos ε / Real.sin ε)))
        (𝓝[>] 0) (𝓝 (Real.sqrt (2 * Real.pi) / 2)) := by
      rw [show Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (2 * Real.pi) * (1 / 2 - 0) by ring]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_gaussianQ_atTop.comp (tendsto_mul_cos_div_sin_atTop hx₀)))
    refine tendsto_const_nhds.mul (ht.congr fun ε ↦ ?_)
    dsimp [G]; rw [gaussianQ_eq_half_sub_intervalIntegral]; field_simp [hsq_pos.ne']; ring
  have htend_lhs : Tendsto (fun ε : ℝ ↦ ∫ θ in ε..(Real.pi / 2), F' x₀ θ) (𝓝[>] 0)
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), F' x₀ θ)) := by
    have h_eq : (fun ε : ℝ ↦ ∫ θ in ε..(Real.pi / 2), F' x₀ θ) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Ioc ε (Real.pi / 2)).indicator (F' x₀) θ := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
      rw [intervalIntegral.integral_of_le hε.2.le,
        intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
        setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, sup_of_le_right hε.1.le, inf_idem]
    refine Tendsto.congr' h_eq.symm
      (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 4 / x₀)
        (Eventually.of_forall fun ε ↦ ((by dsimp [F']; fun_prop : Measurable (F' x₀)).indicator
          measurableSet_Ioc).aestronglyMeasurable)
        (Eventually.of_forall fun ε ↦ Eventually.of_forall fun θ hθ ↦ by
          rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ; by_cases hmem : θ ∈ Ioc ε (Real.pi / 2)
          · rw [Set.indicator_of_mem hmem]
            exact craig_deriv_bound hx₀ (Metric.mem_ball_self (half_pos hx₀)) hθ
          · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity)
        intervalIntegrable_const (Eventually.of_forall fun θ hθ ↦ tendsto_const_nhds.congr' (by
          rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ
          filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
          exact (Set.indicator_of_mem (⟨hε.2, hθ.2⟩ : θ ∈ Ioc ε (Real.pi / 2)) (F' x₀)).symm)))
  have heval : ∫ θ in (0 : ℝ)..(Real.pi / 2), F' x₀ θ =
      -Real.exp (-x₀ ^ 2 / 2) * (Real.sqrt (2 * Real.pi) / 2) :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε; exact (hG_eq ε hε).symm))
  refine (hderiv_int.const_mul (1 / Real.pi)).congr_deriv ?_
  rw [heval, gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp [Real.pi_ne_zero, hsq_pos.ne']; rw [Real.sq_sqrt (by positivity)]
/-- Craig's trigonometric integral formula (interval integral form): for every $x \ge 0$,
$Q(x) = \frac{1}{\pi} \int_0^{\pi/2} \exp\left(-\frac{x^2}{2\sin^2\theta}\right) d\theta$. -/
theorem gaussianQ_eq_craig_intervalIntegral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x = (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  let d : ℝ → ℝ := craigF - gaussianQ; have hd_cont : ContinuousOn d (Icc 0 x) := fun t ht ↦ by
    rcases (mem_Icc.mp ht).1.eq_or_lt with rfl | ht_pos
    · exact (continuousAt_craigF_zero.sub continuous_gaussianQ.continuousAt).continuousWithinAt
    · exact ((hasDerivAt_craigF ht_pos).continuousAt.sub
        continuous_gaussianQ.continuousAt).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hd_cont
    (fun t ht ↦ by simpa using (hasDerivAt_craigF ht.1).sub (hasDerivAt_gaussianQ t))
    intervalIntegrable_const; rw [intervalIntegral.integral_zero] at hftc
  have hd0 : d 0 = 0 := by simp [d, craigF_zero, gaussianQ_zero]
  rw [← sub_eq_zero.mp (by linarith : d x = 0), craigF_eq_intervalIntegral]
/-- Craig's trigonometric integral formula (open-interval Lebesgue form): for every $x \ge 0$,
$Q(x) = \frac{1}{\pi} \int_{(0, \pi/2)} \exp\left(-\frac{x^2}{2\sin^2\theta}\right) d\theta$. -/
theorem gaussianQ_eq_craig_integral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x = (1 / Real.pi) *
      ∫ θ in Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rw [gaussianQ_eq_craig_intervalIntegral hx,
    intervalIntegral.integral_of_le (half_pos Real.pi_pos).le, setIntegral_congr_set Ioo_ae_eq_Ioc]
private lemma integral_gaussianQ_sqrt_mul_eq_mgf_integral {c : ℝ} (hc : 0 ≤ c)
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] (hsupp : μγ (Set.Iio 0) = 0) :
    ∫ γ : ℝ, gaussianQ (Real.sqrt (c * γ)) ∂μγ = (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), mgf id μγ (-(c / (2 * Real.sin θ ^ 2))) := by
  let f : ℝ → ℝ → ℝ := fun θ γ ↦ Real.exp (-(c / (2 * Real.sin θ ^ 2)) * γ)
  have heq_ae : (fun γ : ℝ ↦ gaussianQ (Real.sqrt (c * γ))) =ᵐ[μγ]
      fun γ : ℝ ↦ (1 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ γ := by
    filter_upwards [show ∀ᵐ γ ∂μγ, 0 ≤ γ from by
      rw [ae_iff, show {γ : ℝ | ¬ 0 ≤ γ} = Iio 0 from by ext γ; simp]; exact hsupp] with γ hγ
    rw [gaussianQ_eq_craig_intervalIntegral (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hc hγ)]
    exact congr_arg _ (intervalIntegral.integral_congr fun θ _ ↦ by dsimp [f]; ring_nf)
  have _ : IsFiniteMeasure (volume.restrict (Ι 0 (Real.pi / 2))) := by
    rw [uIoc_of_le (half_pos Real.pi_pos).le]; exact ⟨by simp⟩
  have h_int : Integrable (Function.uncurry f) ((volume.restrict (Ι 0 (Real.pi / 2))).prod μγ) := by
    refine Integrable.of_mem_Icc (a := 0) (b := 1)
      (by change Measurable fun p : ℝ × ℝ ↦ Real.exp (-(c / (2 * Real.sin p.1 ^ 2)) * p.2)
          fun_prop : Measurable (Function.uncurry f)).aemeasurable ?_
    filter_upwards [show ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ι 0 (Real.pi / 2))).prod μγ, 0 ≤ p.2 from
      by rw [ae_iff, show {p : ℝ × ℝ | ¬ 0 ≤ p.2} = univ ×ˢ Iio 0 from by ext p; simp,
        Measure.prod_prod, hsupp, mul_zero] ] with p hp
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hp)⟩
  rw [integral_congr_ae heq_ae, integral_const_mul,
    ← MeasureTheory.intervalIntegral_integral_swap h_int]; simp only [mgf, id_eq]; rfl
private lemma bimaModulationGain_nonneg {Mbw : ℕ} (hM : 2 ≤ Mbw) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ bimaModulationGain Mbw ρ := by
  have _ : (0 : ℝ) < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  change 0 ≤ 3 * ρ / (2 * ((Mbw : ℝ) - 1)); positivity
/-- MGF integral representation of the average BIMA bit error probability (Eq. (26)):
for $M_{bw} \ge 2$, $\rho \ge 0$, and any probability law $\mu_\gamma$ supported on $[0, \infty)$,
`bimaAvgBER Mbw ρ μγ` equals the Craig integral of `mgf id μγ (-g / sin^2 θ)`. -/
theorem bimaAvgBER_eq_mgf_integral {Mbw : ℕ} (hM : 2 ≤ Mbw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] (hsupp : μγ (Set.Iio 0) = 0) :
    bimaAvgBER Mbw ρ μγ = qamBERPrefactor Mbw * (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), mgf id μγ (-(bimaModulationGain Mbw ρ / Real.sin θ ^ 2)) := by
  have hMgt : (0 : ℝ) < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  have hc : ∀ γ : ℝ, bimaCondBER Mbw ρ γ =
      qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1))) := fun _ ↦ rfl
  have hg : bimaModulationGain Mbw ρ = 3 * ρ / (2 * ((Mbw : ℝ) - 1)) := rfl
  change ∫ γ : ℝ, bimaCondBER Mbw ρ γ ∂μγ = _; simp_rw [hc, integral_const_mul]
  rw [show (fun γ : ℝ ↦ gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)))) =
      fun γ : ℝ ↦ gaussianQ (Real.sqrt ((3 * ρ / ((Mbw : ℝ) - 1)) * γ)) from by ext γ; ring_nf,
    integral_gaussianQ_sqrt_mul_eq_mgf_integral (div_nonneg (by positivity) hMgt.le) μγ hsupp,
    mul_assoc]; refine congr_arg _ (congr_arg _ (intervalIntegral.integral_congr fun θ _ ↦ ?_))
  rw [hg]; congr 2; field_simp [hMgt.ne']
/-- Exact rational Craig sine integral for every $c \ge 0$:
$\frac{1}{\pi}\int_0^{\pi/2} (1 + c / \sin^2\theta)^{-1} d\theta =
\frac{1}{2}\left(1 - \sqrt{\frac{c}{1+c}}\right)$. -/
theorem craig_rational_integral {c : ℝ} (hc : 0 ≤ c) :
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 + c / Real.sin θ ^ 2)⁻¹ =
      (1 / 2) * (1 - Real.sqrt (c / (1 + c))) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [intervalIntegral.integral_const]; field_simp [Real.pi_ne_zero]
  · set s : ℝ := Real.sqrt (c / (1 + c)); set k : ℝ := Real.sqrt ((1 + c) / c)
    have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity); have hsk : s * k = 1 := by
      dsimp [s, k]; rw [← Real.sqrt_mul (by positivity),
        show c / (1 + c) * ((1 + c) / c) = 1 by field_simp [hc_pos.ne'], Real.sqrt_one]
    have hk_sq : k ^ 2 = (1 + c) / c := Real.sq_sqrt (by positivity)
    let g : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c)
    have hg_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 + c / Real.sin θ ^ 2)⁻¹ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
      rw [intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
        intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 (sin_pos_of_mem_Ioc hθ).ne'
      rw [show 1 + c / Real.sin θ ^ 2 = (Real.sin θ ^ 2 + c) / Real.sin θ ^ 2 by
        rw [add_div, div_self hsin2], inv_div]
    let H : ℝ → ℝ := fun θ ↦ θ - s * Real.arctan (k * Real.tan θ)
    have hH_deriv : ∀ θ ∈ Ioo 0 (Real.pi / 2), HasDerivAt H (g θ) θ := fun θ hθ ↦ by
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have htan : HasDerivAt (fun z ↦ k * Real.tan z) (k * (1 / Real.cos θ ^ 2)) θ :=
        (Real.hasDerivAt_tan hcos_pos.ne').const_mul k; refine ((hasDerivAt_id' θ).sub
        (((Real.hasDerivAt_arctan' (k * Real.tan θ)).comp θ htan).const_mul s)).congr_deriv ?_
      have h1 : (1 + (1 + c) / c * (Real.sin θ / Real.cos θ) ^ 2) * Real.cos θ ^ 2 =
          (Real.sin θ ^ 2 + c) / c := by
        field_simp [hc_pos.ne', hcos_pos.ne']; linear_combination c * Real.sin_sq_add_cos_sq θ
      rw [show s * ((1 + (k * Real.tan θ) ^ 2)⁻¹ * (k * (1 / Real.cos θ ^ 2))) =
          c / (Real.sin θ ^ 2 + c) by
        rw [mul_pow, hk_sq, Real.tan_eq_sin_div_cos,
          show s * ((1 + (1 + c) / c * (Real.sin θ / Real.cos θ) ^ 2)⁻¹ *
              (k * (1 / Real.cos θ ^ 2))) =
            (s * k) * (((1 + (1 + c) / c * (Real.sin θ / Real.cos θ) ^ 2) *
              Real.cos θ ^ 2)⁻¹) by rw [mul_inv]; ring,
          hsk, one_mul, h1, inv_div] ]
      dsimp [g]; field_simp [ne_of_gt (by positivity : 0 < Real.sin θ ^ 2 + c)]; ring
    have ha : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      have htan0 : ContinuousAt (fun θ : ℝ ↦ k * Real.tan θ) 0 :=
        continuousAt_const.mul (Real.hasDerivAt_tan (by norm_num [Real.cos_zero])).continuousAt
      have hcont0 : ContinuousAt H 0 := continuousAt_id.sub
        (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp htan0))
      simpa [H] using hcont0.tendsto.mono_left nhdsWithin_le_nhds
    have hb : Tendsto H (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2 * (1 - s))) := by
      have harc : Tendsto (fun θ : ℝ ↦ Real.arctan (k * Real.tan θ)) (𝓝[<] (Real.pi / 2))
          (𝓝 (Real.pi / 2)) := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Real.tendsto_tan_pi_div_two.const_mul_atTop hk_pos)
      rw [show Real.pi / 2 * (1 - s) = Real.pi / 2 - s * (Real.pi / 2) by ring]
      exact (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds.mul harc)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (half_pos Real.pi_pos)
      hH_deriv ((Continuous.div (Real.continuous_sin.pow 2)
        ((Real.continuous_sin.pow 2).add continuous_const)
        fun θ ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hc_pos)).intervalIntegrable
        0 (Real.pi / 2)) ha hb; rw [hg_eq, heval, sub_zero]; field_simp [Real.pi_ne_zero]
/-! ### ICO & SCO Moment-Generating Functions, Closed-Form BIMA BER, and Errata Witnesses -/
private lemma integrableOn_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun γ : ℝ ↦ Real.exp (-(lam * γ))) (Ioi 0) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have hexp := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam
    (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ)); simp only [smul_eq_mul, mul_one] at hexp
  exact IntegrableOn.congr_fun (Integrable.const_mul hexp lam⁻¹)
    (fun γ _ ↦ inv_mul_cancel_left₀ hlam.ne' _) measurableSet_Ioi
private lemma integral_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ γ in Ioi 0, Real.exp (-(lam * γ)) = lam⁻¹ := by
  have _ := isProbabilityMeasure_expMeasure hlam; have hexp_eval :=
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam (fun _ : ℝ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at hexp_eval
  rw [show ∫ γ in Ioi 0, Real.exp (-(lam * γ)) =
      lam⁻¹ * ∫ γ in Ioi 0, lam * Real.exp (-(lam * γ)) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ by field_simp [hlam.ne'],
    ← hexp_eval, mul_one]
/-- Integral sum expansion of the ICO channel-gain MGF `mgf id (icoGainMeasure L σSq i) s` via
`icoGainPDF_eq_sum` and exponential Laplace integrals on $(0, \infty)$. -/
theorem mgf_icoGainMeasure_eq_sum_integral {L : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L)
    {s : ℝ} (hs : s < ((i.1 + 1 : ℕ) : ℝ) / σSq) :
    mgf id (icoGainMeasure L σSq i) s =
      (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
          (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / σSq) *
            ∫ γ in Ioi 0, Real.exp (-((((i.1 + 1 + p : ℕ) : ℝ) / σSq - s) * γ)) := by
  have hmeas_pdf : Measurable (icoGainPDF L σSq i) := by
    rw [funext (icoGainPDF_def L σSq i)]
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  rw [mgf, icoGainMeasure_eq_withDensity L hσ i,
    TauCeti.Probability.integral_withDensity_ofReal hmeas_pdf.aemeasurable
      (Eventually.of_forall (icoGainPDF_nonneg L hσ i))]; simp_rw [id_eq, smul_eq_mul]
  have hIoi : (∫ γ : ℝ, icoGainPDF L σSq i γ * Real.exp (s * γ)) =
      ∫ γ in Ioi 0, icoGainPDF L σSq i γ * Real.exp (s * γ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) fun γ hγ ↦ by
        simp [icoGainPDF_of_neg L σSq i (not_le.mp hγ)],
      setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  let m := L - 1 - i.1
  let term : ℕ → ℝ → ℝ := fun p γ ↦ ((-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / σSq)) *
    Real.exp (-((((i.1 + 1 + p : ℕ) : ℝ) / σSq - s) * γ))
  have heq_on : EqOn (fun γ ↦ icoGainPDF L σSq i γ * Real.exp (s * γ))
      (fun γ ↦ ((L : ℝ) * (Nat.choose (L - 1) m : ℝ)) * ∑ p ∈ Finset.range (m + 1), term p γ)
      (Ioi 0) := fun γ (hγ : 0 < γ) ↦ by
    dsimp only; rw [icoGainPDF_eq_sum L σSq i hγ.le, mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [term]; rw [mul_assoc, ← Real.exp_add]; congr 1; push_cast; ring_nf
  have hterm_int : ∀ p ∈ Finset.range (m + 1), IntegrableOn (term p) (Ioi 0) := fun p _ ↦ by
    have hle : ((i.1 + 1 : ℕ) : ℝ) / σSq ≤ ((i.1 + 1 + p : ℕ) : ℝ) / σSq :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right (i.1 + 1) p) hσ.le
    exact Integrable.const_mul (integrableOn_exp_neg_Ioi (sub_pos.mpr (lt_of_lt_of_le hs hle))) _
  rw [hIoi, setIntegral_congr_fun measurableSet_Ioi heq_on, integral_const_mul,
    MeasureTheory.integral_finsetSum _ hterm_int]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp [term]; rw [integral_const_mul]
/-- Closed-form MGF of the ICO channel-gain distribution `icoGainMeasure L σSq i` for
$s < (i + 1) / \sigma^2$ (repaired Eq. (D.3)). -/
theorem mgf_icoGainMeasure_eq {L : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L)
    {s : ℝ} (hs : s < ((i.1 + 1 : ℕ) : ℝ) / σSq) :
    mgf id (icoGainMeasure L σSq i) s =
      (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
          (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) /
            (((i.1 + 1 + p : ℕ) : ℝ) - s * σSq) := by
  rw [mgf_icoGainMeasure_eq_sum_integral hσ i hs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hle : ((i.1 + 1 : ℕ) : ℝ) / σSq ≤ ((i.1 + 1 + p : ℕ) : ℝ) / σSq :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right (i.1 + 1) p) hσ.le
  have hlam : 0 < ((i.1 + 1 + p : ℕ) : ℝ) / σSq - s := sub_pos.mpr (lt_of_lt_of_le hs hle)
  have hden : ((i.1 + 1 + p : ℕ) : ℝ) - s * σSq ≠ 0 := fun h0 ↦ by
    have : ((i.1 + 1 + p : ℕ) : ℝ) / σSq - s = 0 := by field_simp [hσ.ne']; linear_combination h0
    linarith
  rw [integral_exp_neg_Ioi hlam]; field_simp [hσ.ne', hlam.ne', hden]
private lemma icoGainMeasure_isProb_and_supp {L : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    IsProbabilityMeasure (icoGainMeasure L σSq i) ∧ icoGainMeasure L σSq i (Set.Iio 0) = 0 := by
  have _ := isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  refine ⟨(Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance, ?_⟩
  rw [icoGainMeasure_eq_withDensity L hσ i, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun γ hγ ↦ by simp [icoGainPDF_of_neg L σSq i hγ]
private lemma integral_mgf_ico_craig {L : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L)
    {c : ℝ} (hc : 0 ≤ c) :
    (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), mgf id (icoGainMeasure L σSq i) (-(c / Real.sin θ ^ 2)) =
      ((L : ℝ) / 2) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
        ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
          (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) *
            (1 - Real.sqrt ((c * σSq / ((i.1 + 1 + p : ℕ) : ℝ)) /
              (1 + c * σSq / ((i.1 + 1 + p : ℕ) : ℝ)))) := by
  let m := L - 1 - i.1; let term : ℕ → ℝ → ℝ := fun p θ ↦
    ((-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ))) *
      (1 + (c * σSq / ((i.1 + 1 + p : ℕ) : ℝ)) / Real.sin θ ^ 2)⁻¹
  have hm_pos : ∀ p : ℕ, (0 : ℝ) < ((i.1 + 1 + p : ℕ) : ℝ) := fun p ↦ by
    exact_mod_cast (by omega : 0 < i.1 + 1 + p)
  have heq_on : EqOn (fun θ ↦ mgf id (icoGainMeasure L σSq i) (-(c / Real.sin θ ^ 2)))
      (fun θ ↦ ((L : ℝ) * (Nat.choose (L - 1) m : ℝ)) * ∑ p ∈ Finset.range (m + 1), term p θ)
      (Ioc 0 (Real.pi / 2)) := fun θ _ ↦ by
    have hs_lt : -(c / Real.sin θ ^ 2) < ((i.1 + 1 : ℕ) : ℝ) / σSq := lt_of_le_of_lt
      (neg_nonpos.mpr (by positivity)) (div_pos (by exact_mod_cast Nat.succ_pos i.1) hσ)
    dsimp only; rw [mgf_icoGainMeasure_eq hσ i hs_lt]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp [term, m]
    rw [one_div, mul_assoc, ← mul_inv, mul_add, mul_one, ← mul_div_assoc,
      mul_div_cancel₀ _ (hm_pos p).ne', div_eq_mul_inv, neg_mul, sub_neg_eq_add,
      div_mul_eq_mul_div]
  have hterm_int : ∀ p ∈ Finset.range (m + 1),
      IntegrableOn (term p) (Ioc 0 (Real.pi / 2)) := fun p _ ↦ by
    have _ := hm_pos p; refine Integrable.mono' (integrableOn_const
      (C := |(-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ))|)
      (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top))
      (by dsimp [term]; fun_prop : Measurable (term p)).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ ?_)
    dsimp [term]; rw [abs_mul]; nth_rw 2 [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  rw [intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    setIntegral_congr_fun measurableSet_Ioc heq_on, integral_const_mul,
    MeasureTheory.integral_finsetSum _ hterm_int, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; have _ := hm_pos p; dsimp [term, m]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]
  have h1 := craig_rational_integral (c := c * σSq / ((i.1 + 1 + p : ℕ) : ℝ)) (by positivity)
  linear_combination (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
    ((-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ))) * h1
/-- Integral representation of the average BIMA bit error probability under ICO (repaired Eq. (27)
with $+ g\sigma^2 / \sin^2\theta$). -/
theorem bimaAvgBER_ico_eq_integral {L Mbw : ℕ} (hM : 2 ≤ Mbw) {ρ σSq : ℝ} (hρ : 0 ≤ ρ)
    (hσ : 0 < σSq) (i : Fin L) :
    bimaAvgBER Mbw ρ (icoGainMeasure L σSq i) =
      qamBERPrefactor Mbw * (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) / Real.pi *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
            (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) /
              (((i.1 + 1 + p : ℕ) : ℝ) + bimaModulationGain Mbw ρ * σSq / Real.sin θ ^ 2) := by
  obtain ⟨_, hsupp⟩ := icoGainMeasure_isProb_and_supp hσ i
  have hg : 0 ≤ bimaModulationGain Mbw ρ := bimaModulationGain_nonneg hM hρ; have heq : EqOn
      (fun θ ↦ mgf id (icoGainMeasure L σSq i) (-(bimaModulationGain Mbw ρ / Real.sin θ ^ 2)))
      (fun θ ↦ (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
        ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
          (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) /
            (((i.1 + 1 + p : ℕ) : ℝ) + bimaModulationGain Mbw ρ * σSq / Real.sin θ ^ 2))
      (Ioc 0 (Real.pi / 2)) := fun θ _ ↦ by
    have hs_lt : -(bimaModulationGain Mbw ρ / Real.sin θ ^ 2) < ((i.1 + 1 : ℕ) : ℝ) / σSq :=
      lt_of_le_of_lt (neg_nonpos.mpr (by positivity))
        (div_pos (by exact_mod_cast Nat.succ_pos i.1) hσ)
    dsimp only; rw [mgf_icoGainMeasure_eq hσ i hs_lt]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ congr_arg _ (by ring)
  rw [bimaAvgBER_eq_mgf_integral hM hρ _ hsupp,
    intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    intervalIntegral.integral_const_mul]; ring
/-- Closed-form average BIMA bit error probability under Instantaneous Channel Ordering
(Eq. (28)). -/
theorem bimaAvgBER_ico_eq {L Mbw : ℕ} (hM : 2 ≤ Mbw) {ρ σSq : ℝ} (hρ : 0 ≤ ρ)
    (hσ : 0 < σSq) (i : Fin L) :
    bimaAvgBER Mbw ρ (icoGainMeasure L σSq i) =
      (qamBERPrefactor Mbw * (L : ℝ) / 2) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
        ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
          (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) *
            (1 - Real.sqrt (bimaModulationGain Mbw ρ * σSq / ((i.1 + 1 + p : ℕ) : ℝ) /
              (1 + bimaModulationGain Mbw ρ * σSq / ((i.1 + 1 + p : ℕ) : ℝ)))) := by
  obtain ⟨_, hsupp⟩ := icoGainMeasure_isProb_and_supp hσ i
  rw [bimaAvgBER_eq_mgf_integral hM hρ _ hsupp, mul_assoc,
    integral_mgf_ico_craig hσ i (bimaModulationGain_nonneg hM hρ)]; ring
/-- Closed-form MGF of the SCO channel-gain distribution `scoGainMeasure σSq i` for
$s < 1 / \sigma_i^2$. -/
theorem mgf_scoGainMeasure_eq {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i)
    {s : ℝ} (hs : s < 1 / σSq i) :
    mgf id (scoGainMeasure σSq i) s = (1 - s * σSq i)⁻¹ := by
  have hsco : scoGainMeasure σSq i = expMeasure (1 / σSq i) := rfl
  rw [hsco, TauCeti.Probability.mgf_id_expMeasure (one_div_pos.mpr hσ) hs]
  have hden : 1 - s * σSq i ≠ 0 := fun h0 ↦ by
    have : 1 / σSq i - s = 0 := by field_simp [hσ.ne']; linear_combination h0
    linarith
  field_simp [hσ.ne', hden]
private lemma scoGainMeasure_isProb_and_supp {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L)
    (hσ : 0 < σSq i) :
    IsProbabilityMeasure (scoGainMeasure σSq i) ∧ scoGainMeasure σSq i (Set.Iio 0) = 0 := by
  have hsco : scoGainMeasure σSq i = expMeasure (1 / σSq i) := rfl
  refine ⟨by rw [hsco]; exact isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ), ?_⟩
  rw [hsco, TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl
private lemma integral_mgf_sco_craig {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i)
    {c : ℝ} (hc : 0 ≤ c) :
    (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), mgf id (scoGainMeasure σSq i) (-(c / Real.sin θ ^ 2)) =
      (1 / 2) * (1 - Real.sqrt (c * σSq i / (1 + c * σSq i))) := by
  have heq : EqOn (fun θ ↦ mgf id (scoGainMeasure σSq i) (-(c / Real.sin θ ^ 2)))
      (fun θ ↦ (1 + (c * σSq i) / Real.sin θ ^ 2)⁻¹) (Ioc 0 (Real.pi / 2)) := fun θ _ ↦ by
    have hs_lt : -(c / Real.sin θ ^ 2) < 1 / σSq i :=
      lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) (one_div_pos.mpr hσ)
    dsimp only; rw [mgf_scoGainMeasure_eq i hσ hs_lt]; congr 1; ring
  rw [intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
    setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]
  exact craig_rational_integral (mul_nonneg hc hσ.le)
/-- Closed-form average BIMA bit error probability under Statistical Channel Ordering
(Eq. (30)). -/
theorem bimaAvgBER_sco_eq {L Mbw : ℕ} (hM : 2 ≤ Mbw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) :
    bimaAvgBER Mbw ρ (scoGainMeasure σSq i) =
      (qamBERPrefactor Mbw / 2) * (1 - Real.sqrt (bimaModulationGain Mbw ρ * σSq i /
          (1 + bimaModulationGain Mbw ρ * σSq i))) := by
  obtain ⟨_, hsupp⟩ := scoGainMeasure_isProb_and_supp i hσ
  rw [bimaAvgBER_eq_mgf_integral hM hρ _ hsupp, mul_assoc,
    integral_mgf_sco_craig i hσ (bimaModulationGain_nonneg hM hρ)]; ring
/-- Integrated Rayleigh fading separation between `bimaCondBERPrinted` and `bimaAvgBER`:
under unit-mean Rayleigh fading $\gamma \sim \mathrm{Exp}(1)$ at $M_{bw} = 4$, $\rho = 1/100$,
the true `bimaAvgBER` is strictly less than $7/15$, whereas integrating `bimaCondBERPrinted`
exceeds $7/15$. -/
theorem errata_integral_bimaCondBERPrinted_ne_bimaAvgBER :
    bimaAvgBER 4 (1 / 100) (expMeasure 1) < 7 / 15 ∧
      7 / 15 < ∫ γ : ℝ, bimaCondBERPrinted 4 (1 / 100) γ ∂expMeasure 1 ∧
      ∫ γ : ℝ, bimaCondBERPrinted 4 (1 / 100) γ ∂expMeasure 1 ≠
        bimaAvgBER 4 (1 / 100) (expMeasure 1) := by
  have hlt : bimaAvgBER 4 (1 / 100) (expMeasure 1) < 7 / 15 := by
    have hsco : (expMeasure 1 : Measure ℝ) = scoGainMeasure (fun _ : Fin 1 ↦ (1 : ℝ)) 0 := by
      change expMeasure 1 = expMeasure (1 / 1); rw [div_one]
    have hg : bimaModulationGain 4 (1 / 100) = 1 / 200 := by
      change 3 * (1 / 100 : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1)) = 1 / 200; norm_num
    rw [hsco,
      @bimaAvgBER_sco_eq 1 4 (by norm_num) (1 / 100) (by norm_num) (fun _ ↦ 1) 0 (by norm_num),
      qamBERPrefactor_four, hg, show (1 / 200 : ℝ) * 1 / (1 + 1 / 200 * 1) = 1 / 201 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq : Real.sqrt 201 < 15 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1)
      (Real.sqrt_pos.mpr (by norm_num)) hsq]
  have _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have _ := TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hp : ∀ γ : ℝ, bimaCondBERPrinted 4 (1 / 100) γ =
      gaussianQ (3 * (1 / 100) * γ / (((4 : ℕ) : ℝ) - 1)) := fun γ ↦ by
    change qamBERPrefactor 4 * gaussianQ (3 * (1 / 100) * γ / (((4 : ℕ) : ℝ) - 1)) = _
    rw [qamBERPrefactor_four, one_mul]
  have hprinted_int :
      Integrable (fun γ : ℝ ↦ bimaCondBERPrinted 4 (1 / 100) γ) (expMeasure 1) := by
    simp_rw [hp]
    exact Integrable.of_mem_Icc (a := 0) (b := 1)
      (continuous_gaussianQ.measurable.comp (by fun_prop)).aemeasurable
      (Eventually.of_forall fun γ ↦ ⟨gaussianQ_nonneg _, (gaussianQ_lt_one _).le⟩)
  have hq_lb : (12 / 25 : ℝ) ≤ gaussianQ (1 / 25) := by
    rw [gaussianQ_eq_half_sub_intervalIntegral]
    have hint_le : ∫ u in (0 : ℝ)..(1 / 25 : ℝ), Real.exp (-u ^ 2 / 2) ≤ 1 / 25 :=
      (intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable _ _)
        intervalIntegrable_const fun u _ ↦ Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by norm_num))).trans_eq
        (by simp); have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num)
        ((Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])))
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 25 : ℝ), Real.exp (-u ^ 2 / 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (Real.exp_pos _).le
    linarith [mul_le_mul hinv_le hint_le hint_nn (by norm_num)]
  have hmeas_Ioo : (49 / 50 : ℝ) < (expMeasure (1 : ℝ)).real (Ioo 0 4) := by
    rw [measureReal_congr Ioo_ae_eq_Ioc, ← show Ioi (0 : ℝ) \ Ioi 4 = Ioc 0 4 by ext x; simp,
      MeasureTheory.measureReal_sdiff (Ioi_subset_Ioi (by norm_num)) measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) 0,
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) 4]
    simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero,
      show (0 : ℝ) ≤ 4 by norm_num]; have hexp4 : (50 : ℝ) < Real.exp 4 := by
      have h4 : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by gcongr; linarith [Real.exp_one_gt_d9]
      rw [← Real.exp_nat_mul] at h4; norm_num at h4 ⊢; linarith
    rw [Real.exp_neg]
    linarith [inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 50) (by norm_num; exact hexp4)]
  have hgt : 7 / 15 < ∫ γ : ℝ, bimaCondBERPrinted 4 (1 / 100) γ ∂expMeasure 1 := by
    have hmono1 : ∫ γ in Ioo (0 : ℝ) 4, bimaCondBERPrinted 4 (1 / 100) γ ∂expMeasure 1 ≤
        ∫ γ : ℝ, bimaCondBERPrinted 4 (1 / 100) γ ∂expMeasure 1 :=
      setIntegral_le_integral hprinted_int (Eventually.of_forall fun γ ↦ by
        rw [hp]; exact gaussianQ_nonneg _)
    have hmono2 : (expMeasure (1 : ℝ)).real (Ioo 0 4) * (12 / 25) ≤
        ∫ γ in Ioo (0 : ℝ) 4, bimaCondBERPrinted 4 (1 / 100) γ ∂expMeasure 1 := by
      rw [← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on integrableOn_const hprinted_int.integrableOn
        measurableSet_Ioo fun γ hγ ↦ ?_
      rw [hp]
      exact hq_lb.trans (antitone_gaussianQ (by have : γ < 4 := hγ.2; norm_num; linarith))
    linarith [mul_lt_mul_of_pos_right hmeas_Ioo (by norm_num : (0 : ℝ) < 12 / 25)]
  exact ⟨hlt, hgt, ne_of_gt (hlt.trans hgt)⟩
/-- Sign-discrepancy witnesses for ICO MGF and integrand formulas:
(1) at $L = 1$, $i = 0$, $\sigma^2 = 1$, $s = -1$, true `mgf id (icoGainMeasure 1 1 0) (-1) = 1/2`
whereas printed Eq. (D.3) $(1 + s\sigma^2)^{-1} = 0$
(2) at $M_{bw} = 4$, $\rho = 1$, $\sigma^2 = 1$, $L = 1$, $i = 0$, $\theta = \pi/4$, the repaired
Eq. (27) integrand equals $1/2$ whereas the printed Eq. (27) integrand equals $0$ (and at
$\theta = \pi/6$ equals $-1 < 0$). -/
theorem errata_mgf_ico_printed_ne :
    mgf id (icoGainMeasure 1 1 0) (-1) = 1 / 2 ∧
      (1 + (-1 : ℝ) * 1)⁻¹ = 0 ∧
      mgf id (icoGainMeasure 1 1 0) (-1) ≠ (1 + (-1 : ℝ) * 1)⁻¹ ∧
      (1 + bimaModulationGain 4 1 * 1 / Real.sin (Real.pi / 4) ^ 2)⁻¹ = 1 / 2 ∧
      (1 - bimaModulationGain 4 1 * 1 / Real.sin (Real.pi / 4) ^ 2)⁻¹ = 0 ∧
      (1 - bimaModulationGain 4 1 * 1 / Real.sin (Real.pi / 6) ^ 2)⁻¹ = -1 := by
  have hmgf : mgf id (icoGainMeasure 1 1 0) (-1) = 1 / 2 := by
    rw [@mgf_icoGainMeasure_eq 1 1 (by norm_num) 0 _ (by norm_num)]; norm_num
  have hg : bimaModulationGain 4 1 = 1 / 2 := by
    change 3 * 1 / (2 * (((4 : ℕ) : ℝ) - 1)) = 1 / 2; norm_num
  have hsin4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin6 : Real.sin (Real.pi / 6) ^ 2 = 1 / 4 := by rw [Real.sin_pi_div_six]; norm_num
  refine ⟨hmgf, by norm_num, by rw [hmgf]; norm_num,
    by rw [hg, hsin4]; norm_num, by rw [hg, hsin4]; norm_num, by rw [hg, hsin6]; norm_num⟩
/-- Sign-and-scale discrepancy witness for printed SCO MGF Eq. (29): at $L = 1$, $i = 0$,
$\sigma^2 = ![2]$, the true MGF evaluates to $1/3$ at $s = -1$ and $2$ at $s = 1/4$, whereas the
printed Eq. (29) expression $(1 + s)^{-1}$ evaluates to $0$ and $4/5$, respectively. -/
theorem errata_mgf_sco_printed_ne :
    let σSq : Fin 1 → ℝ := ![2]; mgf id (scoGainMeasure σSq 0) (-1) = 1 / 3 ∧
      (1 + (-1 : ℝ))⁻¹ = 0 ∧
      mgf id (scoGainMeasure σSq 0) (-1) ≠ (1 + (-1 : ℝ))⁻¹ ∧
      mgf id (scoGainMeasure σSq 0) (1 / 4) = 2 ∧
      (1 + (1 / 4 : ℝ))⁻¹ = 4 / 5 ∧
      mgf id (scoGainMeasure σSq 0) (1 / 4) ≠ (1 + (1 / 4 : ℝ))⁻¹ := by
  intro σSq; have hσ : 0 < σSq 0 := by norm_num [σSq]
  have h1 : mgf id (scoGainMeasure σSq 0) (-1) = 1 / 3 := by
    rw [mgf_scoGainMeasure_eq (σSq := σSq) 0 hσ (by norm_num [σSq])]; norm_num [σSq]
  have h2 : mgf id (scoGainMeasure σSq 0) (1 / 4) = 2 := by
    rw [mgf_scoGainMeasure_eq (σSq := σSq) 0 hσ (by norm_num [σSq])]; norm_num [σSq]
  refine ⟨h1, by norm_num, by rw [h1]; norm_num, h2, by norm_num, by rw [h2]; norm_num⟩
/-! ### Conventional NOMA Average BER and Two-User 4-QAM Erratum -/
/-- MGF integral representation of the conventional NOMA average bit error probability
(Eq. (36)). -/
theorem convAvgBER_eq_mgf_integral {K : ℕ} (ν ς : Fin K → ℝ) (hς : ∀ idx : Fin K, 0 ≤ ς idx)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μγ : Measure ℝ) [IsProbabilityMeasure μγ]
    (hsupp : μγ (Set.Iio 0) = 0) :
    convAvgBER ν ς ρ μγ =
      ∑ idx : Fin K, ν idx * (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), mgf id μγ (-(ς idx * ρ / (2 * Real.sin θ ^ 2))) := by
  have hcond : ∀ γ : ℝ, convCondBER ν ς ρ γ =
      ∑ idx : Fin K, ν idx * gaussianQ (Real.sqrt (ς idx * ρ * γ)) := fun _ ↦ rfl
  change ∫ γ : ℝ, convCondBER ν ς ρ γ ∂μγ = _; simp_rw [hcond]
  have hint : ∀ idx ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun γ : ℝ ↦ ν idx * gaussianQ (Real.sqrt (ς idx * ρ * γ))) μγ := fun idx _ ↦
    (Integrable.of_mem_Icc (a := 0) (b := 1)
      (continuous_gaussianQ.measurable.comp (by fun_prop)).aemeasurable
      (Eventually.of_forall fun γ ↦ ⟨gaussianQ_nonneg _, (gaussianQ_lt_one _).le⟩)).const_mul _
  rw [MeasureTheory.integral_finsetSum _ hint]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [integral_const_mul,
    integral_gaussianQ_sqrt_mul_eq_mgf_integral (mul_nonneg (hς idx) hρ) μγ hsupp, mul_assoc]
/-- Closed-form conventional NOMA average bit error probability under SCO fading. -/
theorem convAvgBER_sco_eq {K L : ℕ} (ν ς : Fin K → ℝ) (hς : ∀ idx : Fin K, 0 ≤ ς idx)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) :
    convAvgBER ν ς ρ (scoGainMeasure σSq i) =
      ∑ idx : Fin K, (ν idx / 2) *
        (1 - Real.sqrt ((ς idx * ρ * σSq i / 2) / (1 + ς idx * ρ * σSq i / 2))) := by
  obtain ⟨_, hsupp⟩ := scoGainMeasure_isProb_and_supp i hσ
  rw [convAvgBER_eq_mgf_integral ν ς hς hρ _ hsupp]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mul_assoc, show (fun θ : ℝ ↦ mgf id (scoGainMeasure σSq i)
        (-(ς idx * ρ / (2 * Real.sin θ ^ 2)))) =
      fun θ ↦ mgf id (scoGainMeasure σSq i) (-((ς idx * ρ / 2) / Real.sin θ ^ 2)) by
        ext θ; ring_nf,
    integral_mgf_sco_craig i hσ (div_nonneg (mul_nonneg (hς idx) hρ) (by norm_num)),
    show ς idx * ρ / 2 * σSq i = ς idx * ρ * σSq i / 2 by ring]; ring
/-- Closed-form conventional NOMA average bit error probability under ICO fading. -/
theorem convAvgBER_ico_eq {K L : ℕ} (ν ς : Fin K → ℝ) (hς : ∀ idx : Fin K, 0 ≤ ς idx)
    {ρ σSq : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 < σSq) (i : Fin L) :
    convAvgBER ν ς ρ (icoGainMeasure L σSq i) =
      ∑ idx : Fin K, (ν idx * (L : ℝ) / 2) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
        ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
          (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) *
            (1 - Real.sqrt (((ς idx * ρ * σSq / 2) / ((i.1 + 1 + p : ℕ) : ℝ)) /
              (1 + (ς idx * ρ * σSq / 2) / ((i.1 + 1 + p : ℕ) : ℝ)))) := by
  obtain ⟨_, hsupp⟩ := icoGainMeasure_isProb_and_supp hσ i
  rw [convAvgBER_eq_mgf_integral ν ς hς hρ _ hsupp]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mul_assoc, show (fun θ : ℝ ↦ mgf id (icoGainMeasure L σSq i)
        (-(ς idx * ρ / (2 * Real.sin θ ^ 2)))) =
      fun θ ↦ mgf id (icoGainMeasure L σSq i) (-((ς idx * ρ / 2) / Real.sin θ ^ 2)) by
        ext θ; ring_nf,
    integral_mgf_ico_craig hσ i (div_nonneg (mul_nonneg (hς idx) hρ) (by norm_num)),
    show ς idx * ρ / 2 * σSq = ς idx * ρ * σSq / 2 by ring]; ring
private lemma sqrt_four : Real.sqrt (4 : ℝ) = 2 :=
  by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma validPowerAllocation_two_qpsk_bounds {α₀ α₁ : ℝ}
    (hpa : ValidPowerAllocation ![4, 4] ![α₀, α₁]) :
    0 < α₀ ∧ α₀ < α₁ ∧ α₀ + α₁ = 1 := by
  have h0 : 0 < α₀ := by simpa using hpa.2.1 (by decide)
  have h1 := hpa.1 1; rw [show Finset.Iio (1 : Fin 2) = {0} by decide, Finset.sum_singleton] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h1
  rw [sqrt_four, show (4 : ℝ) - 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
    Real.sq_sqrt (div_nonneg h0.le (by norm_num))] at h1
  have hsum := hpa.2.2; rw [Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum; exact ⟨h0, by linarith, hsum⟩
private lemma qpsk_snr_sqrt_div {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0)
    {N₀ : ℝ≥0} (hN₀ : N₀ ≠ 0) {sval : ℝ} (hsval : 0 ≤ sval) :
    (Real.sqrt P * sval * pamHalfSpacing 4) / Real.sqrt ((N₀ : ℝ) / (2 * ‖h‖ ^ 2)) =
      Real.sqrt (sval ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2) := by
  have hNpos : 0 < (N₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN₀)
  have hhpos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  rw [show Real.sqrt P * sval * pamHalfSpacing 4 = Real.sqrt (P * sval ^ 2 / 2) by
      rw [pamHalfSpacing_four]; nth_rw 1 [← Real.sqrt_sq hsval]
      rw [← Real.sqrt_inv, ← Real.sqrt_mul hP.le, ← Real.sqrt_mul (by positivity),
        div_eq_mul_inv], ← Real.sqrt_div (by positivity)]
  congr 1; field_simp [hNpos.ne', hhpos.ne']
private lemma two_qpsk_superposition_div {P : ℝ} {h : ℂ} (hh : h ≠ 0) (α₀ α₁ : ℝ)
    (b₀ b₁ : Bool × Bool) (n : ℂ) :
    receivedSignal P (superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁]) h n / h =
      (Real.sqrt P : ℂ) *
        ((Real.sqrt α₀ : ℂ) * qpskModulate b₀ + (Real.sqrt α₁ : ℂ) * qpskModulate b₁) + n / h := by
  have hsup : superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁] =
      ∑ i : Fin 2, (Real.sqrt (![α₀, α₁] i) : ℂ) * ![qpskModulate b₀, qpskModulate b₁] i := rfl
  rw [receivedSignal_apply, hsup, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_div, mul_div_cancel_right₀ _ hh]
/-- Exact conditional ML bit error probability for user 2 ($i = 1$) in two-user 4-QAM
conventional NOMA under `ValidPowerAllocation ![4, 4] ![α₀, α₁]`, averaged over equiprobable
user-1 symbols $b_0 \in \{0, 1\}^2$: equals `convCondBER ![1/2, 1/2] ![(√α₁ + √α₀)^2,
(√α₁ - √α₀)^2] (P / N₀) ‖h‖^2`. -/
theorem convCondBER_two_qpsk_user2_exact {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0)
    {N₀ : ℝ≥0} (hN₀ : N₀ ≠ 0) {α₀ α₁ : ℝ} (hpa : ValidPowerAllocation ![4, 4] ![α₀, α₁])
    (b₁ : Bool × Bool) (bitIdx : Fin 2) :
    (1 / 4 : ℝ) * ∑ b₀ : Bool × Bool,
      (complexGaussianMeasure 0 N₀).real {n : ℂ |
          (let s := superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁]
           let y := receivedSignal P s h n; if bitIdx.1 = 0 then (qpskDemodulate h y).1 ≠ b₁.1
           else (qpskDemodulate h y).2 ≠ b₁.2)} =
      convCondBER ![1 / 2, 1 / 2]
        ![(Real.sqrt α₁ + Real.sqrt α₀) ^ 2, (Real.sqrt α₁ - Real.sqrt α₀) ^ 2]
        (P / (N₀ : ℝ)) (‖h‖ ^ 2) := by
  obtain ⟨_, hα_lt, _⟩ := validPowerAllocation_two_qpsk_bounds hpa
  set Δp : ℝ := Real.sqrt P * (Real.sqrt α₁ + Real.sqrt α₀) * pamHalfSpacing 4
  set Δm : ℝ := Real.sqrt P * (Real.sqrt α₁ - Real.sqrt α₀) * pamHalfSpacing 4
  have hq_p := qpsk_snr_sqrt_div hP hh hN₀ (by positivity : 0 ≤ Real.sqrt α₁ + Real.sqrt α₀)
  have hq_m := qpsk_snr_sqrt_div hP hh hN₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hα_lt.le))
  set qp := gaussianQ (Real.sqrt ((Real.sqrt α₁ + Real.sqrt α₀) ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2))
  set qm := gaussianQ (Real.sqrt ((Real.sqrt α₁ - Real.sqrt α₀) ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2))
  let u₁ : Bool := if bitIdx.1 = 0 then b₁.1 else b₁.2
  let f : ℂ → ℝ := if bitIdx.1 = 0 then fun n ↦ (n / h).re else fun n ↦ (n / h).im
  have hf_meas : Measurable f := by fin_cases bitIdx <;> dsimp [f] <;> fun_prop
  have hf_map : (complexGaussianMeasure 0 N₀).map f =
      gaussianReal 0 ((N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _)) := by
    fin_cases bitIdx <;> dsimp [f]
    · exact map_div_re_complexGaussianMeasure N₀ hh
    · exact map_div_im_complexGaussianMeasure N₀ hh
  have hbit : ∀ b₀ : Bool × Bool, (complexGaussianMeasure 0 N₀).real {n : ℂ |
      (let s := superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁]
       let y := receivedSignal P s h n; if bitIdx.1 = 0 then (qpskDemodulate h y).1 ≠ b₁.1
       else (qpskDemodulate h y).2 ≠ b₁.2)} =
      if (if bitIdx.1 = 0 then b₀.1 else b₀.2) = u₁ then qp else qm := by
    intro b₀; let u₀ : Bool := if bitIdx.1 = 0 then b₀.1 else b₀.2; have hcoord : {n : ℂ |
        (let s := superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁]
         let y := receivedSignal P s h n; if bitIdx.1 = 0 then (qpskDemodulate h y).1 ≠ b₁.1
         else (qpskDemodulate h y).2 ≠ b₁.2)} =
        {n : ℂ | decide (0 ≤ ((if u₀ = u₁ then
          (if u₁ then Δp else -Δp) else (if u₁ then Δm else -Δm)) + f n)) ≠ u₁} := by
      ext n; simp only [Set.mem_ofPred_eq]; fin_cases bitIdx
      · simp only [↓reduceIte, qpskDemodulate_def, two_qpsk_superposition_div hh, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          qpskModulate_re, u₀, u₁, f]; cases b₀.1 <;> cases b₁.1 <;>
          simp only [Δp, Δm, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_mul,
            one_mul, mul_neg, ne_eq, decide_eq_false_iff_not, decide_eq_true_eq, not_le, not_lt] <;>
          constructor <;> intro h <;> linarith
      · simp only [one_ne_zero, ↓reduceIte, qpskDemodulate_def, two_qpsk_superposition_div hh,
          Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          qpskModulate_im, u₀, u₁, f]; cases b₀.2 <;> cases b₁.2 <;>
          simp only [Δp, Δm, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_mul,
            one_mul, mul_neg, ne_eq, decide_eq_false_iff_not, decide_eq_true_eq, not_le, not_lt] <;>
          constructor <;> intro h <;> linarith
    rw [hcoord, complexGaussian_coord_sign_prob hh hN₀ f hf_meas hf_map _ u₁
      (if u₀ = u₁ then Δp else Δm) (by cases u₀ <;> cases u₁ <;> simp)]
    split_ifs <;> [rw [hq_p]; rw [hq_m] ]
  have hconv : ∀ (ν ς : Fin 2 → ℝ) (ρ γ : ℝ),
      convCondBER ν ς ρ γ = ∑ idx : Fin 2, ν idx * gaussianQ (Real.sqrt (ς idx * ρ * γ)) :=
    fun _ _ _ _ ↦ rfl
  rw [hconv, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [hbit, Fintype.sum_prod_type]; dsimp [qp, qm]
  fin_cases bitIdx <;> simp only [↓reduceIte, one_ne_zero, u₁] <;>
    [cases b₁.1; cases b₁.2] <;> simp <;> ring
private lemma ae_coord_ne {N₀ : ℝ≥0} (hN₀ : N₀ ≠ 0) {h : ℂ} (hh : h ≠ 0)
    (f : ℂ → ℝ) (hf_meas : Measurable f) (hf_map : (complexGaussianMeasure 0 N₀).map f =
      gaussianReal 0 ((N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _))) (r : ℝ) :
    ∀ᵐ n ∂complexGaussianMeasure 0 N₀, f n ≠ r := by
  have hv : (N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _) ≠ 0 :=
    (NNReal.coe_pos.mp (by simp [pos_iff_ne_zero.mpr hN₀, norm_pos_iff.mpr hh])).ne'
  have _ : NullSingletonClass (gaussianReal (0 : ℝ) ((N₀ / 2) / NNReal.mk (‖h‖ ^ 2) _)) :=
    nullSingletonClass_gaussianReal hv
  rw [ae_iff, show {a : ℂ | ¬f a ≠ r} = f ⁻¹' {r} from by ext a; simp,
    ← Measure.map_apply hf_meas (measurableSet_singleton r), hf_map, measure_singleton]
private noncomputable def sicUser1Coord (s₀ s₁ : ℝ) (u₀ u₁ : Bool) (w : ℝ) : ℝ :=
  let z := s₀ * (if u₀ then 1 else -1) + s₁ * (if u₁ then 1 else -1) + w
  z - s₁ * (if decide (0 ≤ z) then 1 else -1)
private lemma measurable_sicUser1Coord (s₀ s₁ : ℝ) (u₀ u₁ : Bool) :
    Measurable (sicUser1Coord s₀ s₁ u₀ u₁) := by
  have hz : Measurable fun w : ℝ ↦
      s₀ * (if u₀ then 1 else -1) + s₁ * (if u₁ then 1 else -1) + w := by fun_prop
  have hset : {w : ℝ | decide (0 ≤ s₀ * (if u₀ then 1 else -1) + s₁ * (if u₁ then 1 else -1) + w) =
      true} = (fun w : ℝ ↦ s₀ * (if u₀ then 1 else -1) + s₁ * (if u₁ then 1 else -1) + w) ⁻¹'
      Ici 0 := by ext w; simp only [Set.mem_ofPred_eq, decide_eq_true_eq, mem_preimage, mem_Ici]
  exact hz.sub (measurable_const.mul
    (Measurable.ite (hset ▸ measurableSet_Ici.preimage hz) measurable_const measurable_const))
private lemma gaussianReal_sic_pos_branch {v : ℝ≥0} (hv : v ≠ 0) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (posTail : Bool) :
    (gaussianReal 0 v).real (if posTail then Ico a b ∪ Ici c else Iio (-c) ∪ Ico (-b) (-a)) =
      gaussianQ (a / Real.sqrt (v : ℝ)) - gaussianQ (b / Real.sqrt (v : ℝ)) +
        gaussianQ (c / Real.sqrt (v : ℝ)) := by
  cases posTail <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hd : Disjoint (Iio (-c)) (Ico (-b) (-a)) :=
      Set.disjoint_iff.mpr fun w ⟨h1, h2⟩ ↦ by linarith [mem_Iio.mp h1, (mem_Ico.mp h2).1]
    rw [measureReal_union hd measurableSet_Ico, gaussianReal_Iio_neg_prob hv c,
      gaussianReal_Ico_neg_prob hv (by linarith), neg_neg, neg_neg]; ring
  · have hd : Disjoint (Ico a b) (Ici c) :=
      Set.disjoint_iff.mpr fun w ⟨h1, h2⟩ ↦ by linarith [(mem_Ico.mp h1).2, mem_Ici.mp h2]
    rw [measureReal_union hd measurableSet_Ici, gaussianReal_Ico_pos_prob hv hab,
      gaussianReal_Ici_prob hv c]
private lemma gaussianReal_sic_neg_branch {v : ℝ≥0} (hv : v ≠ 0) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b ≤ c) (posTail : Bool) :
    (gaussianReal 0 v).real (if posTail then Ico (-c) (-b) ∪ Ici a else Iio (-a) ∪ Ico b c) =
      gaussianQ (a / Real.sqrt (v : ℝ)) + gaussianQ (b / Real.sqrt (v : ℝ)) -
        gaussianQ (c / Real.sqrt (v : ℝ)) := by
  cases posTail <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hd : Disjoint (Iio (-a)) (Ico b c) :=
      Set.disjoint_iff.mpr fun w ⟨h1, h2⟩ ↦ by linarith [mem_Iio.mp h1, (mem_Ico.mp h2).1]
    rw [measureReal_union hd measurableSet_Ico, gaussianReal_Iio_neg_prob hv a,
      gaussianReal_Ico_pos_prob hv hbc]; ring
  · have hd : Disjoint (Ico (-c) (-b)) (Ici a) :=
      Set.disjoint_iff.mpr fun w ⟨h1, h2⟩ ↦ by linarith [(mem_Ico.mp h1).2, mem_Ici.mp h2]
    rw [measureReal_union hd measurableSet_Ici, gaussianReal_Ico_neg_prob hv (by linarith),
      gaussianReal_Ici_prob hv a, neg_neg, neg_neg]; ring
private lemma sicUser1Coord_mem_iff {s₀ s₁ : ℝ} (hs₁ : 0 ≤ s₁) (p q : Bool) (w : ℝ) :
    (decide (0 ≤ sicUser1Coord s₀ s₁ p q w) ≠ p) ↔
      match p, q with
      | false, false => (s₀ ≤ w ∧ w < s₁ + s₀) ∨ 2 * s₁ + s₀ ≤ w
      | false, true => (-(2 * s₁ - s₀) ≤ w ∧ w < -(s₁ - s₀)) ∨ s₀ ≤ w
      | true, false => w < -s₀ ∨ (s₁ - s₀ ≤ w ∧ w < 2 * s₁ - s₀)
      | true, true => w < -(2 * s₁ + s₀) ∨ (-(s₁ + s₀) ≤ w ∧ w < -s₀) := by
  cases p <;> cases q <;> simp only [sicUser1Coord, Bool.false_eq_true, ↓reduceIte, mul_neg,
    mul_one, ne_eq, decide_eq_false_iff_not, decide_eq_true_eq, not_le]
  all_goals split_ifs with h0
  all_goals exact ⟨fun _ ↦ by
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith) |
        exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩,
    fun h ↦ by
      cases h with
      | inl h1 => (try obtain ⟨_, _⟩ := h1); linarith
      | inr h2 => (try obtain ⟨_, _⟩ := h2); linarith⟩
private lemma gaussianReal_sicUser1_error_prob {v : ℝ≥0} (hv : v ≠ 0) {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs₀₁ : s₀ < s₁) (u₀ u₁ : Bool) :
    (gaussianReal 0 v).real {w : ℝ | decide (0 ≤ sicUser1Coord s₀ s₁ u₀ u₁ w) ≠ u₀} =
      if u₀ = u₁ then
        gaussianQ (s₀ / Real.sqrt (v : ℝ)) - gaussianQ ((s₁ + s₀) / Real.sqrt (v : ℝ)) +
          gaussianQ ((2 * s₁ + s₀) / Real.sqrt (v : ℝ))
      else
        gaussianQ (s₀ / Real.sqrt (v : ℝ)) + gaussianQ ((s₁ - s₀) / Real.sqrt (v : ℝ)) -
          gaussianQ ((2 * s₁ - s₀) / Real.sqrt (v : ℝ)) := by
  have h1 : s₀ ≤ s₁ + s₀ := by linarith
  have h2 : s₁ + s₀ ≤ 2 * s₁ + s₀ := by linarith
  have h3 : 0 ≤ s₁ - s₀ := by linarith
  have h4 : s₁ - s₀ ≤ 2 * s₁ - s₀ := by linarith
  have hs₁ : 0 ≤ s₁ := (hs₀.trans hs₀₁).le
  cases u₀ <;> cases u₁
  · rw [show {w : ℝ | decide (0 ≤ sicUser1Coord s₀ s₁ false false w) ≠ false} =
        Ico s₀ (s₁ + s₀) ∪ Ici (2 * s₁ + s₀) from by
        ext w; exact sicUser1Coord_mem_iff hs₁ false false w]
    simpa using gaussianReal_sic_pos_branch hv h1 h2 true
  · rw [show {w : ℝ | decide (0 ≤ sicUser1Coord s₀ s₁ false true w) ≠ false} =
        Ico (-(2 * s₁ - s₀)) (-(s₁ - s₀)) ∪ Ici s₀ from by
        ext w; exact sicUser1Coord_mem_iff hs₁ false true w]
    simpa using gaussianReal_sic_neg_branch hv hs₀.le h3 h4 true
  · rw [show {w : ℝ | decide (0 ≤ sicUser1Coord s₀ s₁ true false w) ≠ true} =
        Iio (-s₀) ∪ Ico (s₁ - s₀) (2 * s₁ - s₀) from by
        ext w; exact sicUser1Coord_mem_iff hs₁ true false w]
    simpa using gaussianReal_sic_neg_branch hv hs₀.le h3 h4 false
  · rw [show {w : ℝ | decide (0 ≤ sicUser1Coord s₀ s₁ true true w) ≠ true} =
        Iio (-(2 * s₁ + s₀)) ∪ Ico (-(s₁ + s₀)) (-s₀) from by
        ext w; exact sicUser1Coord_mem_iff hs₁ true true w]
    simpa using gaussianReal_sic_pos_branch hv h1 h2 false
/-- Exact conditional ML/SIC bit error probability for user 1 ($i = 0$) in two-user 4-QAM
conventional NOMA under `ValidPowerAllocation ![4, 4] ![α₀, α₁]`, averaged over equiprobable
user-2 symbols $b_1 \in \{0, 1\}^2$ (repaired formula for `main.tex:838`). -/
theorem convCondBER_two_qpsk_user1_exact {P : ℝ} (hP : 0 < P) {h : ℂ} (hh : h ≠ 0)
    {N₀ : ℝ≥0} (hN₀ : N₀ ≠ 0) {α₀ α₁ : ℝ} (hpa : ValidPowerAllocation ![4, 4] ![α₀, α₁])
    (b₀ : Bool × Bool) (bitIdx : Fin 2) :
    (1 / 4 : ℝ) * ∑ b₁ : Bool × Bool,
      (complexGaussianMeasure 0 N₀).real {n : ℂ |
          (let s := superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁]
           let y := receivedSignal P s h n
           let y₁ := sicResidual P ![α₀, α₁] (fun _ ↦ qamConstellation 1)
             (fun _ ↦ qamConstellation_one_nonempty) y h 1 (by omega)
           if bitIdx.1 = 0 then (qpskDemodulate h y₁).1 ≠ b₀.1
           else (qpskDemodulate h y₁).2 ≠ b₀.2)} =
      convCondBER ![-(1 / 2), 1 / 2, 1, 1 / 2, -(1 / 2)]
        ![(Real.sqrt α₁ + Real.sqrt α₀) ^ 2, (Real.sqrt α₁ - Real.sqrt α₀) ^ 2, α₀,
          (2 * Real.sqrt α₁ + Real.sqrt α₀) ^ 2, (2 * Real.sqrt α₁ - Real.sqrt α₀) ^ 2]
        (P / (N₀ : ℝ)) (‖h‖ ^ 2) := by
  obtain ⟨hα₀, hα_lt, _⟩ := validPowerAllocation_two_qpsk_bounds hpa
  have hα₁ : 0 < α₁ := lt_trans hα₀ hα_lt
  set v : ℝ≥0 := (N₀ / 2) / NNReal.mk (‖h‖ ^ 2) (sq_nonneg _)
  have hvcoe : (v : ℝ) = (N₀ : ℝ) / (2 * ‖h‖ ^ 2) := by
    simp only [v, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_mk]; ring
  have hv : v ≠ 0 := (NNReal.coe_pos.mp (by rw [hvcoe]; positivity)).ne'
  set s₀ : ℝ := Real.sqrt P * pamHalfSpacing 4 * Real.sqrt α₀
  set s₁ : ℝ := Real.sqrt P * pamHalfSpacing 4 * Real.sqrt α₁; have hs₀ : 0 < s₀ := by
    have : 0 < pamHalfSpacing 4 := by rw [pamHalfSpacing_four]; positivity
    positivity
  have hs₀₁ : s₀ < s₁ := by
    have : 0 < pamHalfSpacing 4 := by rw [pamHalfSpacing_four]; positivity
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hα₀.le hα_lt) (by positivity)
  have hq (c : ℝ) (hc : 0 ≤ c) :
      gaussianQ ((Real.sqrt P * pamHalfSpacing 4 * c) / Real.sqrt (v : ℝ)) =
        gaussianQ (Real.sqrt (c ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2)) := by
    rw [hvcoe, show Real.sqrt P * pamHalfSpacing 4 * c = Real.sqrt P * c * pamHalfSpacing 4 by ring,
      qpsk_snr_sqrt_div hP hh hN₀ hc]
  let coord : ℂ → ℝ := if bitIdx.1 = 0 then Complex.re else Complex.im
  let bitOf : Bool × Bool → Bool := if bitIdx.1 = 0 then Prod.fst else Prod.snd
  have hqpsk_coord : ∀ b : Bool × Bool,
      coord (qpskModulate b) = (if bitOf b then 1 else -1) * pamHalfSpacing 4 := fun b ↦ by
    fin_cases bitIdx
    · exact qpskModulate_re b
    · exact qpskModulate_im b
  have hdemod_coord : ∀ z : ℂ,
      (if bitIdx.1 = 0 then (qpskDemodulate h z).1 ≠ b₀.1 else (qpskDemodulate h z).2 ≠ b₀.2) ↔
      (decide (0 ≤ coord (z / h)) ≠ bitOf b₀) := fun z ↦ by
    fin_cases bitIdx <;> simp [qpskDemodulate_def, coord, bitOf]
  have hcoord_add : ∀ x y : ℂ, coord (x + y) = coord x + coord y :=
    fun x y ↦ by fin_cases bitIdx <;> simp [coord]
  have hcoord_sub : ∀ x y : ℂ, coord (x - y) = coord x - coord y :=
    fun x y ↦ by fin_cases bitIdx <;> simp [coord]
  have hcoord_ofReal_mul : ∀ (r : ℝ) (x : ℂ), coord ((r : ℂ) * x) = r * coord x :=
    fun r x ↦ by fin_cases bitIdx <;> simp [coord]
  let f : ℂ → ℝ := fun n ↦ coord (n / h)
  have hf_meas : Measurable f := by fin_cases bitIdx <;> dsimp [f, coord] <;> fun_prop
  have hf_map : (complexGaussianMeasure 0 N₀).map f = gaussianReal 0 v := by
    fin_cases bitIdx <;> dsimp [f, coord]
    · exact map_div_re_complexGaussianMeasure N₀ hh
    · exact map_div_im_complexGaussianMeasure N₀ hh
  have hprob_b1 : ∀ b₁ : Bool × Bool,
      (complexGaussianMeasure 0 N₀).real {n : ℂ |
          (let s := superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁]
           let y := receivedSignal P s h n
           let y₁ := sicResidual P ![α₀, α₁] (fun _ ↦ qamConstellation 1)
             (fun _ ↦ qamConstellation_one_nonempty) y h 1 (by omega)
           if bitIdx.1 = 0 then (qpskDemodulate h y₁).1 ≠ b₀.1
           else (qpskDemodulate h y₁).2 ≠ b₀.2)} =
      (if bitOf b₀ = bitOf b₁ then
        gaussianQ (Real.sqrt (α₀ * (P / (N₀ : ℝ)) * ‖h‖ ^ 2)) -
          gaussianQ (Real.sqrt ((Real.sqrt α₁ + Real.sqrt α₀) ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2)) +
          gaussianQ (Real.sqrt ((2 * Real.sqrt α₁ + Real.sqrt α₀) ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2))
      else
        gaussianQ (Real.sqrt (α₀ * (P / (N₀ : ℝ)) * ‖h‖ ^ 2)) +
          gaussianQ (Real.sqrt ((Real.sqrt α₁ - Real.sqrt α₀) ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2)) -
          gaussianQ (Real.sqrt
            ((2 * Real.sqrt α₁ - Real.sqrt α₀) ^ 2 * (P / (N₀ : ℝ)) * ‖h‖ ^ 2))) := by
    intro b₁; let s := superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁]
    let c : ℂ := (Real.sqrt P : ℂ) * s; have hae : {n : ℂ |
        (let y := receivedSignal P s h n
         let y₁ := sicResidual P ![α₀, α₁] (fun _ ↦ qamConstellation 1)
           (fun _ ↦ qamConstellation_one_nonempty) y h 1 (by omega)
         if bitIdx.1 = 0 then (qpskDemodulate h y₁).1 ≠ b₀.1
         else (qpskDemodulate h y₁).2 ≠ b₀.2)} =ᵐ[complexGaussianMeasure 0 N₀]
        {n : ℂ | decide (0 ≤ sicUser1Coord s₀ s₁ (bitOf b₀) (bitOf b₁) (f n)) ≠ bitOf b₀} := by
      filter_upwards [ae_coord_ne hN₀ hh _ (by fun_prop)
          (map_div_re_complexGaussianMeasure N₀ hh) (-c.re),
        ae_coord_ne hN₀ hh _ (by fun_prop)
          (map_div_im_complexGaussianMeasure N₀ hh) (-c.im)] with n hnre hnim
      dsimp only [Set.mem_ofPred_eq]; let y := receivedSignal P s h n
      let y₁ := sicResidual P ![α₀, α₁] (fun _ ↦ qamConstellation 1)
        (fun _ ↦ qamConstellation_one_nonempty) y h 1 (by omega)
      change (if bitIdx.1 = 0 then (qpskDemodulate h y₁).1 ≠ b₀.1
        else (qpskDemodulate h y₁).2 ≠ b₀.2) ↔
        (decide (0 ≤ sicUser1Coord s₀ s₁ (bitOf b₀) (bitOf b₁) (f n)) ≠ bitOf b₀)
      rw [hdemod_coord y₁]; have hy_div : y / h = c + n / h := by
        simp only [y, c, receivedSignal_apply, add_div, mul_div_cancel_right₀ _ hh]
      have hml : mlDetect y (Real.sqrt (P * α₁)) h (qamConstellation 1)
          qamConstellation_one_nonempty = qpskModulate (qpskDemodulate h y) :=
        mlDetect_qamConstellation_one_eq_qpskDemodulate (mul_pos hP hα₁) hh
          (by rw [hy_div, Complex.add_re]; exact fun h0 ↦ hnre (by linarith))
          (by rw [hy_div, Complex.add_im]; exact fun h0 ↦ hnim (by linarith))
      have hy₁_div : y₁ / h = y / h - ((Real.sqrt P * Real.sqrt α₁ : ℝ) : ℂ) *
          qpskModulate (qpskDemodulate h y) := by
        have hstep := sicResidual_succ P ![α₀, α₁] (fun _ ↦ qamConstellation 1)
          (fun _ ↦ qamConstellation_one_nonempty) y h 0 (by omega)
        have hval : ![α₀, α₁] ⟨2 - 1 - 0, by omega⟩ = α₁ := rfl; change y₁ = _ at hstep
        simp only [sicResidual_zero, hval] at hstep; rw [hstep, hml, sub_div, Complex.ofReal_mul,
          show (Real.sqrt P : ℂ) * h * (Real.sqrt α₁ : ℂ) * qpskModulate (qpskDemodulate h y) =
            ((Real.sqrt P : ℂ) * (Real.sqrt α₁ : ℂ) *
              qpskModulate (qpskDemodulate h y)) * h by ring,
          mul_div_cancel_right₀ _ hh]
      have hy_coord : coord (y / h) = s₀ * (if bitOf b₀ then 1 else -1) +
          s₁ * (if bitOf b₁ then 1 else -1) + f n := by
        have hsup : superpositionSymbol ![α₀, α₁] ![qpskModulate b₀, qpskModulate b₁] =
            ∑ i : Fin 2,
              (Real.sqrt (![α₀, α₁] i) : ℂ) * ![qpskModulate b₀, qpskModulate b₁] i := rfl
        rw [hy_div, hcoord_add]
        simp only [c, s, hsup, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_add, ← mul_assoc, ← Complex.ofReal_mul, hcoord_add,
          hcoord_ofReal_mul, hqpsk_coord, f, s₀, s₁]; ring
      have hml_coord : coord (qpskModulate (qpskDemodulate h y)) =
          (if decide (0 ≤ coord (y / h)) then 1 else -1) * pamHalfSpacing 4 := by
        rw [hqpsk_coord]; fin_cases bitIdx <;> simp [qpskDemodulate_def, coord, bitOf]
      have hy₁_coord : coord (y₁ / h) = sicUser1Coord s₀ s₁ (bitOf b₀) (bitOf b₁) (f n) := by
        rw [hy₁_div, hcoord_sub, hcoord_ofReal_mul, hml_coord, hy_coord]
        simp only [sicUser1Coord, s₀, s₁]; ring_nf
      rw [hy₁_coord]
    have hmeas : MeasurableSet
        {w : ℝ | decide (0 ≤ sicUser1Coord s₀ s₁ (bitOf b₀) (bitOf b₁) w) ≠ bitOf b₀} := by
      cases hbit : bitOf b₀ <;>
        simp only [ne_eq, decide_eq_false_iff_not, decide_eq_true_eq, not_le, not_lt]
      · exact measurableSet_Ici.preimage (measurable_sicUser1Coord s₀ s₁ false (bitOf b₁))
      · exact measurableSet_Iio.preimage (measurable_sicUser1Coord s₀ s₁ true (bitOf b₁))
    rw [measureReal_congr hae,
      show {n : ℂ | decide (0 ≤ sicUser1Coord s₀ s₁ (bitOf b₀) (bitOf b₁) (f n)) ≠ bitOf b₀} =
        f ⁻¹' {w : ℝ | decide (0 ≤ sicUser1Coord s₀ s₁ (bitOf b₀) (bitOf b₁) w) ≠ bitOf b₀}
        from rfl,
      ← map_measureReal_apply hf_meas hmeas, hf_map,
      gaussianReal_sicUser1_error_prob hv hs₀ hs₀₁ (bitOf b₀) (bitOf b₁)]
    have hs1 : s₁ + s₀ = Real.sqrt P * pamHalfSpacing 4 * (Real.sqrt α₁ + Real.sqrt α₀) := by ring
    have hs2 : 2 * s₁ + s₀ =
        Real.sqrt P * pamHalfSpacing 4 * (2 * Real.sqrt α₁ + Real.sqrt α₀) := by ring
    have hs3 : s₁ - s₀ = Real.sqrt P * pamHalfSpacing 4 * (Real.sqrt α₁ - Real.sqrt α₀) := by ring
    have hs4 : 2 * s₁ - s₀ =
        Real.sqrt P * pamHalfSpacing 4 * (2 * Real.sqrt α₁ - Real.sqrt α₀) := by ring
    rw [show s₀ = Real.sqrt P * pamHalfSpacing 4 * Real.sqrt α₀ from rfl, hs1, hs2, hs3, hs4,
      hq _ (Real.sqrt_nonneg _), Real.sq_sqrt hα₀.le, hq _ (by positivity),
      hq _ (by positivity), hq _ (sub_nonneg.mpr (Real.sqrt_le_sqrt hα_lt.le)),
      hq _ (by linarith [Real.sqrt_le_sqrt hα_lt.le, Real.sqrt_nonneg α₀])]
  have hconv : ∀ (ν ς : Fin 5 → ℝ) (ρ γ : ℝ),
      convCondBER ν ς ρ γ = ∑ idx : Fin 5, ν idx * gaussianQ (Real.sqrt (ς idx * ρ * γ)) :=
    fun _ _ _ _ ↦ rfl
  simp_rw [hprob_b1, Fintype.sum_prod_type]; rw [hconv, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  fin_cases bitIdx <;> simp only [↓reduceIte, one_ne_zero, bitOf] <;>
    [cases b₀.1; cases b₀.2] <;> simp <;> ring
/-- Counterexample witnessing the $\nu_\lambda / \varsigma_\lambda$ parameter swap in Section
III-D (`main.tex:838`) at the valid two-user 4-QAM power allocation $(\alpha_0, \alpha_1) =
(1/5, 4/5)$:
(1) for user 2 ($K = 2$), the printed parameters
$\nu_\lambda = [(\sqrt{\alpha_1}+\sqrt{\alpha_0})^2, (\sqrt{\alpha_1}-\sqrt{\alpha_0})^2]$,
$\varsigma_\lambda = [1/2, 1/2]$ evaluate to $1 > 1/2$ at $\gamma = 0$ while the true conditional
BER equals $1/2$; (2) for user 1 ($K = 5$), the printed $\varsigma_\lambda =
\frac{1}{2}[-1, 1, 2, 1, -1]$ has negative entry $\varsigma_0 = -1/2 < 0$ and the printed
`convCondBER` exceeds $1$ at $\rho = 1, \gamma = 1$. -/
theorem errata_convCondBER_two_qpsk_printed_ne :
    let α₀ : ℝ := 1 / 5; let α₁ : ℝ := 4 / 5
    let ν₂_true : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let ς₂_true : Fin 2 → ℝ :=
      ![(Real.sqrt α₁ + Real.sqrt α₀) ^ 2, (Real.sqrt α₁ - Real.sqrt α₀) ^ 2]
    let ν₂_printed : Fin 2 → ℝ := ς₂_true; let ς₂_printed : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ν₁_printed : Fin 5 → ℝ := ![(Real.sqrt α₁ + Real.sqrt α₀) ^ 2,
      (Real.sqrt α₁ - Real.sqrt α₀) ^ 2, α₀, (2 * Real.sqrt α₁ + Real.sqrt α₀) ^ 2,
      (2 * Real.sqrt α₁ - Real.sqrt α₀) ^ 2]
    let ς₁_printed : Fin 5 → ℝ := ![-1 / 2, 1 / 2, 1, 1 / 2, -1 / 2]
    ValidPowerAllocation ![4, 4] ![α₀, α₁] ∧
      convCondBER ν₂_true ς₂_true 1 0 = 1 / 2 ∧
      convCondBER ν₂_printed ς₂_printed 1 0 = 1 ∧
      1 / 2 < convCondBER ν₂_printed ς₂_printed 1 0 ∧
      ς₁_printed 0 < 0 ∧
      1 < convCondBER ν₁_printed ς₁_printed 1 1 := by
  intro α₀ α₁ ν₂_true ς₂_true ν₂_printed ς₂_printed ν₁_printed ς₁_printed
  have hconv : ∀ {K : ℕ} (ν ς : Fin K → ℝ) (ρ γ : ℝ),
      convCondBER ν ς ρ γ = ∑ idx : Fin K, ν idx * gaussianQ (Real.sqrt (ς idx * ρ * γ)) :=
    fun _ _ _ _ ↦ rfl
  have hpa : ValidPowerAllocation ![4, 4] ![α₀, α₁] := by
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, fun _ ↦ by norm_num [α₀],
      by rw [Fin.sum_univ_two]; norm_num [α₀, α₁]⟩
    · rw [show Finset.Iio (0 : Fin 2) = ∅ by decide, Finset.sum_empty]; norm_num [α₀]
    · rw [show Finset.Iio (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      rw [sqrt_four, show (4 : ℝ) - 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
        Real.sq_sqrt (by norm_num [α₀])]; norm_num [α₀, α₁]
  have h2_true : convCondBER ν₂_true ς₂_true 1 0 = 1 / 2 := by
    rw [hconv, Fin.sum_univ_two]
    simp [ν₂_true, Matrix.cons_val_zero, Matrix.cons_val_one, gaussianQ_zero]; norm_num
  have h2_print : convCondBER ν₂_printed ς₂_printed 1 0 = 1 := by
    rw [hconv, Fin.sum_univ_two]
    simp only [ν₂_printed, ς₂_true, ς₂_printed, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, Real.sqrt_zero, gaussianQ_zero]
    linear_combination Real.sq_sqrt (by norm_num [α₀] : 0 ≤ α₀) +
      Real.sq_sqrt (by norm_num [α₁] : 0 ≤ α₁)
  have h1_gt : 1 < convCondBER ν₁_printed ς₁_printed 1 1 := by
    rw [hconv, Fin.sum_univ_five]; have hsq4 : Real.sqrt α₁ = 2 * Real.sqrt α₀ := by
      rw [show α₁ = 2 ^ 2 * α₀ by norm_num [α₀, α₁], Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hsq0 : Real.sqrt α₀ ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num [α₀])
    have hν0 : ν₁_printed 0 = 9 / 5 := by dsimp [ν₁_printed]; rw [hsq4]; nlinarith [hsq0]
    have hν4 : ν₁_printed 4 = 9 / 5 := by dsimp [ν₁_printed]; rw [hsq4]; nlinarith [hsq0]
    have hterm04 : ν₁_printed 0 * gaussianQ (Real.sqrt (ς₁_printed 0 * 1 * 1)) +
        ν₁_printed 4 * gaussianQ (Real.sqrt (ς₁_printed 4 * 1 * 1)) = 9 / 5 := by
      rw [hν0, hν4, show ς₁_printed 0 * 1 * 1 = -1 / 2 by norm_num [ς₁_printed],
        show ς₁_printed 4 * 1 * 1 = -1 / 2 by norm_num [ς₁_printed],
        Real.sqrt_eq_zero_of_nonpos (by norm_num), gaussianQ_zero]; norm_num
    have hp1 : 0 ≤ ν₁_printed 1 * gaussianQ (Real.sqrt (ς₁_printed 1 * 1 * 1)) :=
      mul_nonneg (by dsimp [ν₁_printed]; positivity) (gaussianQ_nonneg _)
    have hp2 : 0 ≤ ν₁_printed 2 * gaussianQ (Real.sqrt (ς₁_printed 2 * 1 * 1)) :=
      mul_nonneg (by dsimp [ν₁_printed, α₀]; positivity) (gaussianQ_nonneg _)
    have hp3 : 0 ≤ ν₁_printed 3 * gaussianQ (Real.sqrt (ς₁_printed 3 * 1 * 1)) :=
      mul_nonneg (by dsimp [ν₁_printed]; positivity) (gaussianQ_nonneg _)
    linarith
  exact ⟨hpa, h2_true, h2_print, by linarith, by norm_num [ς₁_printed], h1_gt⟩
end Papers.arxiv_2304_05599
