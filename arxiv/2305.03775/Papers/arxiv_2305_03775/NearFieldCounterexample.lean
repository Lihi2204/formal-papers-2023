module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Simultaneous Wireless Information and Power Transfer in Near-Field
   Communications", arXiv:2305.03775 (v1), https://arxiv.org/abs/2305.03775. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03775.RankOneSDR
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Sharpness Counterexample at `L = 3` on Near-Field Spherical-Wave Channels

Explicit multi-path near-field spherical-wave SWIPT configuration (`M = 8` ULA antennas,
`M_RF = 4` RF chains, `K = 1` information decoder, `L = 3` energy harvesters, `C = 2` clusters,
sub-wavelength spacing `d = 1 = λ / 4` at `f = 1, c = 4`, aperture `D = 7`, Rayleigh distance
`d_R = 49 / 2`) refuting unrestricted rank-one optimality at `V = 0` and `Lbar = 0` at `L = 3`:
1. Spherical-wave endfire array responses (`θ = ±π / 2`), orthogonal unit-modulus precoder
   `counterexampleAnalogPrecoder` (`analogGram P = 8 • 1`), and near-field Saleh–Valenzuela
   channels `counterexampleIDChannel`, `counterexampleEHChannel` (`IsInNearField`,
   `HasFreeSpaceGain`).
2. Rank-`2` primal–dual optimality (`counterexamplePrimalOpt`, `counterexampleDualOpt`) for
   `(P1.3)` and `(P1.4)` at transmit power `16`, matched at `Lbar = 1` via `prop1Mat` and
   `prop1EnergyMat` and folded back via `prop2Mat`.
3. Quantitative Hopf-sphere lower bound proving that every rank-one `V = 0` feasible solution of
   `(P1.2)` and every `Lbar = 0` feasible beamformer of `(P1.1)` exceeds transmit power `88 / 5`.

## Main declarations

- `Papers.arxiv_2305_03775.{counterexampleAnalogPrecoder,counterexampleIDChannel}`
- `Papers.arxiv_2305_03775.{counterexampleEHChannel,counterexamplePrimalOpt}`
- `Papers.arxiv_2305_03775.{counterexampleDualOpt,isUnitModulus_counterexampleAnalogPrecoder}`
- `Papers.arxiv_2305_03775.{counterexample_channels_in_nearField}`
- `Papers.arxiv_2305_03775.{isOptimalP13_counterexamplePrimalOpt}`
- `Papers.arxiv_2305_03775.{lt_objP12_zero_of_isFeasibleP12Relaxed_rank_le_one}`
- `Papers.arxiv_2305_03775.{lt_txPower_zero_of_isFeasibleP11_counterexample}`
- `Papers.arxiv_2305_03775.{proposition_three_counterexample_nearField_L_eq_three}`

## Source correspondence

Corresponds to `NF_SWIPT.tex` (`arXiv:2305.03775v1`):
- Section II: spherical-wave ULA channel and hybrid SWIPT signal model
  `\label{1}`–`\label{12d}` (`L212–309`).
- Section III-B: Proposition 3 (`\label{Proposition_3}`, `L479–545`),
  `(P1.3)`/`(P1.4)` (`\label{18a}`–`\label{21c}`, `L485–510`), and `\bar{L}^* = 0` (`L564–573`).

## Formalization Notes

Proposition 3 (`\label{Proposition_3}`, `NF_SWIPT.tex:479–481`) and its proof (`L522–530`) count
the real dimension of $b_k \times b_k$ Hermitian perturbation matrices against $b_k$ rather than
$K + L$, claiming rank-one recovery and $\bar{L}^* = 0$ (`L572–573`) for arbitrary $L$. At
$K = 1, L = 3$ ($K + L = 4 = 2^2$), the four effective channel matrices span $\mathbb{H}^2$ on the
$2$-dimensional optimal range: `counterexamplePrimalOpt` attains optimal power `16` (matched at
`Lbar = 1`), whereas every rank-one `V = 0` or `Lbar = 0` feasible point exceeds `88 / 5`.
-/

public section
open scoped ComplexConjugate ComplexOrder Matrix
namespace Papers.arxiv_2305_03775

/-! ### Explicit `M = 8, M_RF = 4, K = 1, L = 3` Near-Field Spherical-Wave Construction -/

/-- Orthogonal unit-modulus `8 × 4` analog precoder with spatial frequencies $-i, i, 1, -1$. -/
noncomputable def counterexampleAnalogPrecoder : Matrix (Fin 8) (Fin 4) ℂ :=
  Matrix.of fun (i : Fin 8) (j : Fin 4) ↦
    if j = 0 then (-Complex.I) ^ i.1 else if j = 1 then Complex.I ^ i.1
    else if j = 2 then 1 else (-1 : ℂ) ^ i.1
lemma counterexampleAnalogPrecoder_apply (i : Fin 8) (j : Fin 4) :
    counterexampleAnalogPrecoder i j =
      if j = 0 then (-Complex.I) ^ i.1 else if j = 1 then Complex.I ^ i.1
      else if j = 2 then 1 else (-1 : ℂ) ^ i.1 := by rfl

/-- Radial distances $d_c \in \{10, 12\}$ of the `C = 2` Saleh–Valenzuela scattering clusters. -/
def counterexampleClusterDist : Fin 2 → ℝ := ![10, 12]
lemma counterexampleClusterDist_def : counterexampleClusterDist = ![10, 12] := by rfl

/-- Endfire azimuth angles $\theta_c \in \{\pi / 2, -\pi / 2\}$ of the `C = 2` clusters. -/
noncomputable def counterexampleClusterAngle : Fin 2 → ℝ := ![Real.pi / 2, -Real.pi / 2]
lemma counterexampleClusterAngle_def :
    counterexampleClusterAngle = ![Real.pi / 2, -Real.pi / 2] := by rfl

/-- Radial distance $d_{\mathrm{ID}, 0} = 6$ of the single information decoding user. -/
def counterexampleIDDist : Fin 1 → ℝ := ![6]
lemma counterexampleIDDist_def : counterexampleIDDist = ![6] := by rfl

/-- Free-space LoS complex gain $g_{\mathrm{ID}, 0} = 4 / (4 \pi d_{\mathrm{ID}, 0})$. -/
noncomputable def counterexampleIDLoSGain (k : Fin 1) : ℂ :=
  ((4 / (4 * Real.pi * 1 * counterexampleIDDist k) : ℝ) : ℂ)
lemma counterexampleIDLoSGain_apply (k : Fin 1) :
    counterexampleIDLoSGain k = ((4 / (4 * Real.pi * 1 * counterexampleIDDist k) : ℝ) : ℂ) := by
  rfl

/-- Radial distances $d_{\mathrm{EH}} = (8, 14, 16)$ of the `L = 3` energy harvesting users. -/
def counterexampleEHDist : Fin 3 → ℝ := ![8, 14, 16]
lemma counterexampleEHDist_def : counterexampleEHDist = ![8, 14, 16] := by rfl

/-- Free-space LoS complex gains $g_{\mathrm{EH}, l} = 4 / (4 \pi d_{\mathrm{EH}, l})$. -/
noncomputable def counterexampleEHLoSGain (l : Fin 3) : ℂ :=
  ((4 / (4 * Real.pi * 1 * counterexampleEHDist l) : ℝ) : ℂ)
lemma counterexampleEHLoSGain_apply (l : Fin 3) :
    counterexampleEHLoSGain l = ((4 / (4 * Real.pi * 1 * counterexampleEHDist l) : ℝ) : ℂ) := by
  rfl

/-- Complex NLoS scattering gains $g_{c, k}$ of the `C = 2` clusters for the ID user. -/
noncomputable def counterexampleIDClusterGain (k : Fin 1) : Fin 2 → ℂ :=
  ![(8 * Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹ - counterexampleIDLoSGain k,
    (8 * Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹]
lemma counterexampleIDClusterGain_def (k : Fin 1) :
    counterexampleIDClusterGain k =
      ![(8 * Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹ - counterexampleIDLoSGain k,
        (8 * Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹] := by rfl

/-- Complex NLoS scattering gains $g_{c, l}$ of the `C = 2` clusters for the `L = 3` EHs. -/
noncomputable def counterexampleEHClusterGain (l : Fin 3) : Fin 2 → ℂ :=
  let κ : ℂ := ((√(1 / (2 : ℝ)) : ℝ) : ℂ)
  ![κ⁻¹ * ((8 * Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹ -
      counterexampleEHLoSGain l),
    κ⁻¹ * ((![-Complex.I, 0, -1 + Complex.I] : Fin 3 → ℂ) l *
      (8 * Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹)]
lemma counterexampleEHClusterGain_def (l : Fin 3) :
    counterexampleEHClusterGain l =
      ![(((√(1 / (2 : ℝ)) : ℝ) : ℂ))⁻¹ *
          ((8 * Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹ -
            counterexampleEHLoSGain l),
        (((√(1 / (2 : ℝ)) : ℝ) : ℂ))⁻¹ *
          ((![-Complex.I, 0, -1 + Complex.I] : Fin 3 → ℂ) l *
            (8 * Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)))⁻¹)] := by rfl

/-- Multi-path near-field spherical-wave ID channel (`M = 8, C = 2, d = 1, f = 1, c = 4`). -/
noncomputable def counterexampleIDChannel (k : Fin 1) : Fin 8 → ℂ :=
  idChannel 8 2 1 1 4 (counterexampleIDDist k) (Real.pi / 2) (counterexampleIDLoSGain k)
    counterexampleClusterDist counterexampleClusterAngle (counterexampleIDClusterGain k)
lemma counterexampleIDChannel_apply (k : Fin 1) :
    counterexampleIDChannel k =
      idChannel 8 2 1 1 4 (counterexampleIDDist k) (Real.pi / 2) (counterexampleIDLoSGain k)
        counterexampleClusterDist counterexampleClusterAngle (counterexampleIDClusterGain k) := by
  rfl

/-- Multi-path near-field spherical-wave EH channels (`M = 8, C = 2, d = 1, f = 1, c = 4`). -/
noncomputable def counterexampleEHChannel (l : Fin 3) : Fin 8 → ℂ :=
  ehChannel 8 2 1 1 4 (counterexampleEHDist l) (Real.pi / 2) (counterexampleEHLoSGain l)
    counterexampleClusterDist counterexampleClusterAngle (counterexampleEHClusterGain l)
lemma counterexampleEHChannel_apply (l : Fin 3) :
    counterexampleEHChannel l =
      ehChannel 8 2 1 1 4 (counterexampleEHDist l) (Real.pi / 2) (counterexampleEHLoSGain l)
        counterexampleClusterDist counterexampleClusterAngle (counterexampleEHClusterGain l) := by
  rfl

/-- Target information rate $\bar{C}_0 = 1$ bit/s/Hz (`sinrThresh 1 = 1`). -/
def counterexampleRateTarget : Fin 1 → ℝ := ![1]
lemma counterexampleRateTarget_def : counterexampleRateTarget = ![1] := by rfl

/-- Target harvested RF power thresholds $\bar{Q} = (1, 1 / 2, 3 / 2)$ at $\eta = 1 / 2$. -/
noncomputable def counterexamplePowerTarget : Fin 3 → ℝ := ![1, 1 / 2, 3 / 2]
lemma counterexamplePowerTarget_def : counterexamplePowerTarget = ![1, 1 / 2, 3 / 2] := by rfl

/-- Rank-`2` primal optimal covariance $\tilde{\mathbf{W}}_0 = \mathrm{diag}(1, 1, 0, 0)$ of
`(P1.3)`. -/
def counterexamplePrimalOpt : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun _ ↦ Matrix.diagonal ![1, 1, 0, 0]
lemma counterexamplePrimalOpt_apply (k : Fin 1) :
    counterexamplePrimalOpt k = Matrix.diagonal ![1, 1, 0, 0] := by rfl

/-- Dual optimal multiplier vector $y^* = (2, 2, 2, 2)$ of `(P1.4)`. -/
def counterexampleDualOpt : Fin 1 ⊕ Fin 3 → ℝ := fun _ ↦ 2
lemma counterexampleDualOpt_apply (m : Fin 1 ⊕ Fin 3) : counterexampleDualOpt m = 2 := by rfl

/-! ### Near-Field Geometry, Unit-Modulus Precoder, and Effective Baseband Channels -/

/-- Every entry of `counterexampleAnalogPrecoder` has unit complex modulus. -/
theorem isUnitModulus_counterexampleAnalogPrecoder :
    IsUnitModulus counterexampleAnalogPrecoder := by
  rw [isUnitModulus_iff]; intro i j; rw [counterexampleAnalogPrecoder_apply]; fin_cases j <;> simp

/-- Columns of `counterexampleAnalogPrecoder` are mutually orthogonal with squared norm `8`. -/
theorem analogGram_counterexampleAnalogPrecoder :
    analogGram counterexampleAnalogPrecoder = (8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [analogGram_def]; ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, counterexampleAnalogPrecoder_apply,
    Fin.sum_univ_eight, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
    show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
    show (7 : Fin 8).1 = 7 from rfl, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  fin_cases j₁ <;> fin_cases j₂ <;> simp [pow_succ, Complex.I_mul_I] <;> norm_num

/-- The analog Gram matrix of `counterexampleAnalogPrecoder` is strictly positive definite. -/
theorem posDef_analogGram_counterexampleAnalogPrecoder :
    (analogGram counterexampleAnalogPrecoder).PosDef := by
  rw [analogGram_counterexampleAnalogPrecoder,
    show (8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.diagonal (fun _ ↦ (8 : ℂ)) from by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.real_smul]]
  exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num

/-- All user and cluster distances lie strictly inside the near-field Rayleigh region
$(0, d_{\mathrm{R}})$ with $d_{\mathrm{R}} = 49 / 2$, sub-wavelength spacing $d = \lambda / 4 = 1$,
and exact free-space LoS path-loss magnitudes. -/
theorem counterexample_channels_in_nearField :
    wavelength 1 4 = 4 ∧ rayleighDist 7 1 4 = 49 / 2 ∧
    (∀ cl : Fin 2, IsInNearField 7 1 4 (counterexampleClusterDist cl)) ∧
    (∀ k : Fin 1, IsInNearField 7 1 4 (counterexampleIDDist k) ∧
      HasFreeSpaceGain 1 4 (counterexampleIDDist k) (counterexampleIDLoSGain k)) ∧
    (∀ l : Fin 3, IsInNearField 7 1 4 (counterexampleEHDist l) ∧
      HasFreeSpaceGain 1 4 (counterexampleEHDist l) (counterexampleEHLoSGain l)) := by
  have hw : wavelength 1 4 = 4 := by rw [wavelength_def]; norm_num
  have hr : rayleighDist 7 1 4 = 49 / 2 := by rw [rayleighDist_def, hw]; norm_num
  have hgain (r : ℝ) (hr_pos : 0 < r) :
      HasFreeSpaceGain 1 4 r ((4 / (4 * Real.pi * 1 * r) : ℝ) : ℂ) := by
    rw [hasFreeSpaceGain_iff, Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (by norm_num) (by positivity)
  refine ⟨hw, hr, fun cl ↦ ?_, Fin.forall_fin_one.mpr ?_, fun l ↦ ?_⟩
  · fin_cases cl <;> (rw [isInNearField_iff, hr, counterexampleClusterDist_def]; norm_num)
  · refine ⟨by rw [isInNearField_iff, hr, counterexampleIDDist_def]; norm_num, ?_⟩
    rw [counterexampleIDLoSGain_apply]; exact hgain _ (by rw [counterexampleIDDist_def]; norm_num)
  · fin_cases l <;>
    · refine ⟨by rw [isInNearField_iff, hr, counterexampleEHDist_def]; norm_num, ?_⟩
      rw [counterexampleEHLoSGain_apply]; exact hgain _ (by rw [counterexampleEHDist_def]; norm_num)

private lemma ulaOffset_eight_one_bounds (m : Fin 8) :
    -(7 / 2 : ℝ) ≤ ulaOffset 8 1 m ∧ ulaOffset 8 1 m ≤ 7 / 2 := by
  rw [ulaOffset_def]
  have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
  have hm7 : (m.1 : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ m.2
  constructor <;> linarith

private lemma effVec_arrayResponse_pos {r : ℝ} (hr : 7 / 2 ≤ r) :
    effVec counterexampleAnalogPrecoder (arrayResponse 8 1 1 4 r (Real.pi / 2)) =
      ![8 * Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)), 0, 0, 0] := by
  have hexp : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  have ha (m : Fin 8) : arrayResponse 8 1 1 4 r (Real.pi / 2) m =
      Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) * counterexampleAnalogPrecoder m 0 := by
    have hb := ulaOffset_eight_one_bounds m
    have hd := antennaDist_of_sin_eq_one (M := 8) (d := 1) (r := r) (m := m)
      Real.sin_pi_div_two (by linarith)
    have harg : -Complex.I * ((2 * Real.pi * 1 / 4 * (antennaDist 8 1 r (Real.pi / 2) m - r) : ℝ) :
        ℂ) = Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ) +
          (m.1 : ℂ) * (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [hd, ulaOffset_def]; push_cast; ring
    rw [arrayResponse_apply, harg, Complex.exp_add, Complex.exp_nat_mul, hexp,
      counterexampleAnalogPrecoder_apply]; simp
  have hcol (j : Fin 4) : effVec counterexampleAnalogPrecoder
      (arrayResponse 8 1 1 4 r (Real.pi / 2)) j =
      Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) *
        analogGram counterexampleAnalogPrecoder j 0 := by
    rw [effVec_apply, analogGram_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [ha m, Matrix.conjTranspose_apply]; ring
  ext j; rw [hcol j, analogGram_counterexampleAnalogPrecoder]
  fin_cases j <;> simp [Complex.real_smul, mul_comm]

private lemma effVec_arrayResponse_neg {r : ℝ} (hr : 7 / 2 ≤ r) :
    effVec counterexampleAnalogPrecoder (arrayResponse 8 1 1 4 r (-Real.pi / 2)) =
      ![0, 8 * Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)), 0, 0] := by
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have ha (m : Fin 8) : arrayResponse 8 1 1 4 r (-Real.pi / 2) m =
      Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) *
        counterexampleAnalogPrecoder m 1 := by
    have hb := ulaOffset_eight_one_bounds m
    have hd := antennaDist_of_sin_eq_neg_one (M := 8) (d := 1) (r := r) (m := m) hsin (by linarith)
    have harg : -Complex.I * ((2 * Real.pi * 1 / 4 * (antennaDist 8 1 r (-Real.pi / 2) m - r) : ℝ) :
        ℂ) = -Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ) +
          (m.1 : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [hd, ulaOffset_def]; push_cast; ring
    rw [arrayResponse_apply, harg, Complex.exp_add, Complex.exp_nat_mul, hexp,
      counterexampleAnalogPrecoder_apply]; simp
  have hcol (j : Fin 4) : effVec counterexampleAnalogPrecoder
      (arrayResponse 8 1 1 4 r (-Real.pi / 2)) j =
      Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) *
        analogGram counterexampleAnalogPrecoder j 1 := by
    rw [effVec_apply, analogGram_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [ha m, Matrix.conjTranspose_apply]; ring
  ext j; rw [hcol j, analogGram_counterexampleAnalogPrecoder]
  fin_cases j <;> simp [Complex.real_smul, mul_comm]

private lemma effVec_add {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (h₁ h₂ : Fin M → ℂ) :
    effVec P (h₁ + h₂) = effVec P h₁ + effVec P h₂ := by
  rw [effVec_def, effVec_def, effVec_def, Matrix.mulVec_add]

private lemma effVec_smul {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (z : ℂ) (h : Fin M → ℂ) :
    effVec P (z • h) = z • effVec P h := by
  rw [effVec_def, effVec_def, Matrix.mulVec_smul]

/-- Effective baseband channel vector of the ID user under `counterexampleAnalogPrecoder`. -/
theorem effVec_counterexampleIDChannel :
    effVec counterexampleAnalogPrecoder (counterexampleIDChannel 0) = ![1, 1, 0, 0] := by
  rw [counterexampleIDChannel_apply, idChannel_def, losChannel_def, nlosChannelID_def,
    Fin.sum_univ_two, effVec_add, effVec_add, effVec_smul, effVec_smul, effVec_smul,
    counterexampleIDDist_def, counterexampleClusterDist_def, counterexampleClusterAngle_def,
    counterexampleIDClusterGain_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [effVec_arrayResponse_pos (by norm_num), effVec_arrayResponse_pos (by norm_num),
    effVec_arrayResponse_neg (by norm_num)]
  have hp : Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hn : Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  ext j; fin_cases j
  · dsimp; field_simp; ring
  · dsimp; field_simp; ring
  · simp
  · simp

/-- Effective baseband channel vectors of the `L = 3` energy harvesters under
`counterexampleAnalogPrecoder`. -/
theorem effVec_counterexampleEHChannel :
    effVec counterexampleAnalogPrecoder (counterexampleEHChannel 0) = ![1, -Complex.I, 0, 0] ∧
    effVec counterexampleAnalogPrecoder (counterexampleEHChannel 1) = ![1, 0, 0, 0] ∧
    effVec counterexampleAnalogPrecoder (counterexampleEHChannel 2) =
      ![1, -1 + Complex.I, 0, 0] := by
  have hp : Complex.exp (Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hn : Complex.exp (-Complex.I * ((7 * Real.pi / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hs2 : ((√(1 / (2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heval (l : Fin 3) : effVec counterexampleAnalogPrecoder (counterexampleEHChannel l) =
      ![1, (![-Complex.I, 0, -1 + Complex.I] : Fin 3 → ℂ) l, 0, 0] := by
    have hr : (7 / 2 : ℝ) ≤ counterexampleEHDist l := by
      fin_cases l <;> (rw [counterexampleEHDist_def]; norm_num)
    rw [counterexampleEHChannel_apply, ehChannel_def, losChannel_def, nlosChannelID_def,
      Fin.sum_univ_two, effVec_add, effVec_smul, effVec_smul, effVec_add, effVec_smul, effVec_smul,
      counterexampleClusterDist_def, counterexampleClusterAngle_def,
      counterexampleEHClusterGain_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [effVec_arrayResponse_pos hr, effVec_arrayResponse_pos (by norm_num),
      effVec_arrayResponse_neg (by norm_num)]
    ext j; fin_cases j
    · dsimp; field_simp; ring
    · dsimp; field_simp; ring
    · simp
    · simp
  exact ⟨by simpa using heval 0, by simpa using heval 1, by simpa using heval 2⟩

/-! ### Exact Rank-2 Primal–Dual Optimality of `(P1.3)` / `(P1.4)` at Objective Value `16` -/

/-- Matrix rank of `counterexamplePrimalOpt 0` equals `2`. -/
theorem rank_counterexamplePrimalOpt : (counterexamplePrimalOpt 0).rank = 2 := by
  classical
  rw [counterexamplePrimalOpt_apply, Matrix.rank_diagonal, Fintype.card_subtype,
    Finset.card_filter, Fin.sum_univ_four]; norm_num

private lemma sinrThresh_counterexampleRateTarget :
    sinrThresh (counterexampleRateTarget 0) = 1 := by
  rw [counterexampleRateTarget_def, sinrThresh_def]; norm_num

private lemma hermTraceInner_effMat_primalOpt {h : Fin 8 → ℂ} {a b : ℂ}
    (heff : effVec counterexampleAnalogPrecoder h = ![a, b, 0, 0]) :
    Matrix.hermTraceInner (effMat counterexampleAnalogPrecoder h) (counterexamplePrimalOpt 0) =
      Complex.normSq a + Complex.normSq b := by
  rw [Matrix.hermTraceInner_comm, effMat_def, Matrix.hermTraceInner_vecMulVec_self_star, heff,
    counterexamplePrimalOpt_apply]
  simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four, Complex.normSq_apply, mul_comm]

/-- Primal–dual optimality of `counterexamplePrimalOpt` and `counterexampleDualOpt` for `(P1.3)`,
`(P1.4)`, and rank-relaxed `(P1.2)` at `V = 0`, with common optimal value `16`. -/
theorem isOptimalP13_counterexamplePrimalOpt :
    IsOptimalP13 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexamplePrimalOpt ∧
    IsOptimalP14 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexampleDualOpt ∧
    IsOptimalP12Relaxed counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexamplePrimalOpt 0 ∧
    (sdpP13 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget
      counterexampleAnalogPrecoder).primalObjective counterexamplePrimalOpt = 16 ∧
    objP12 counterexampleAnalogPrecoder counterexamplePrimalOpt 0 = 16 ∧
    dualObjP14 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexampleDualOpt = 16 := by
  have heh := effVec_counterexampleEHChannel
  have hFeasRel : IsFeasibleP12Relaxed counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexamplePrimalOpt 0 := by
    rw [isFeasibleP12Relaxed_iff]
    refine ⟨fun _ ↦ ?_, Matrix.PosSemidef.zero, Fin.forall_fin_one.mpr ?_, fun l ↦ ?_⟩
    · rw [counterexamplePrimalOpt_apply, Matrix.posSemidef_diagonal_iff]
      intro j; fin_cases j <;> norm_num
    · rw [qosMarginP12_def, sinrThresh_counterexampleRateTarget,
        hermTraceInner_effMat_primalOpt effVec_counterexampleIDChannel,
        show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty,
        Matrix.hermTraceInner_zero_right]; norm_num
    · rw [ehPowerP12_def, Fin.sum_univ_one, Matrix.hermTraceInner_zero_right, add_zero,
        counterexamplePowerTarget_def]
      fin_cases l <;> dsimp
      · rw [hermTraceInner_effMat_primalOpt heh.1]; norm_num
      · rw [hermTraceInner_effMat_primalOpt heh.2.1]; norm_num
      · rw [hermTraceInner_effMat_primalOpt heh.2.2]; simp [Complex.normSq_apply]; norm_num
  have hFeas13 := isFeasibleP13_iff_isFeasibleP12Relaxed_zero.mpr hFeasRel
  have hObj12 : objP12 counterexampleAnalogPrecoder counterexamplePrimalOpt 0 = 16 := by
    rw [objP12_zero_energy, Fin.sum_univ_one, analogGram_counterexampleAnalogPrecoder,
      counterexamplePrimalOpt_apply, Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_def,
      Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_four]; norm_num
  have hObj13 : (sdpP13 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget
      counterexampleAnalogPrecoder).primalObjective counterexamplePrimalOpt = 16 := by
    rw [primalObjective_sdpP13_eq_objP12_zero, hObj12]
  have hSlack : dualSlackP14 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexampleDualOpt 0 = Matrix.diagonal ![0, 0, 8, 8] := by
    rw [dualSlackP14_def, Optimization.SeparableHermitianSDP.dualSlack_def, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_three]
    simp only [sdpP13_cost, analogGram_counterexampleAnalogPrecoder, counterexampleDualOpt_apply,
      sdpP13_constraint, constraintMatP13_inl, ↓reduceIte, sinrThresh_counterexampleRateTarget,
      inv_one, one_smul, constraintMatP13_inr, effMat_def, effVec_counterexampleIDChannel,
      heh.1, heh.2.1, heh.2.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.real_smul]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf; simp [Complex.I_sq]
  have hFeas14 : IsFeasibleP14 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexampleDualOpt := by
    rw [isFeasibleP14_iff, Optimization.SeparableHermitianSDP.isDualFeasible_iff]
    refine ⟨fun _ ↦ by rw [counterexampleDualOpt_apply]; norm_num, Fin.forall_fin_one.mpr ?_⟩
    rw [← dualSlackP14_def, hSlack, Matrix.posSemidef_diagonal_iff]
    intro j; fin_cases j <;> norm_num
  have hDualObj : dualObjP14 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexampleDualOpt = 16 := by
    rw [dualObjP14_def, Optimization.SeparableHermitianSDP.dualObjective_def, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_three]
    simp only [sdpP13_rhs, rhsP13_inl, rhsP13_inr, counterexampleDualOpt_apply,
      counterexamplePowerTarget_def]; norm_num
  have hPD := Optimization.SeparableHermitianSDP.isPrimalOptimal_and_isDualOptimal_of_eq
    (isFeasibleP13_iff.mp hFeas13) (isFeasibleP14_iff.mp hFeas14)
    (by rw [hObj13, ← dualObjP14_def, hDualObj])
  have hOpt13 := isOptimalP13_iff.mpr hPD.1
  exact ⟨hOpt13, isOptimalP14_iff.mpr hPD.2,
    isOptimalP12Relaxed_zero_of_isOptimalP13 zero_lt_one
      (Fin.forall_fin_one.mpr (by rw [counterexampleRateTarget_def]; norm_num)) hOpt13,
    hObj13, hObj12, hDualObj⟩

/-! ### Quantitative Rank-One No-Energy-Beam Gap (`> 88 / 5 > 16`) and Master Counterexample -/

private lemma hopf_sphere_lower_bound {a b : ℂ}
    (h1 : 2 ≤ Complex.normSq (a + b)) (h2 : 2 ≤ Complex.normSq (a + Complex.I * b))
    (h3 : 1 ≤ Complex.normSq a) (h4 : 3 ≤ Complex.normSq (a + (-1 - Complex.I) * b)) :
    11 / 5 < Complex.normSq a + Complex.normSq b := by
  set t : ℝ := Complex.normSq a + Complex.normSq b
  set x : ℝ := 2 * (a.re * b.re + a.im * b.im)
  set y : ℝ := 2 * (a.im * b.re - a.re * b.im)
  set z : ℝ := Complex.normSq a - Complex.normSq b
  have hsphere : x ^ 2 + y ^ 2 + z ^ 2 = t ^ 2 := by
    simp only [t, x, y, z, Complex.normSq_apply]; ring
  have heq1 : Complex.normSq (a + b) = t + x := by simp [t, x, Complex.normSq_apply]; ring
  have heq2 : Complex.normSq (a + Complex.I * b) = t + y := by
    simp [t, y, Complex.normSq_apply]; ring
  have heq3 : 2 * Complex.normSq a = t + z := by simp [t, z]; ring
  have heq4 : 2 * Complex.normSq (a + (-1 - Complex.I) * b) = 3 * t - z - 2 * x - 2 * y := by
    simp [t, x, y, z, Complex.normSq_apply]; ring
  by_contra hle; push Not at hle
  have ht_lo : 2 ≤ t := by linarith
  have hx_sq : x ^ 2 ≤ 9 / 25 := by
    nlinarith [show -3 / 5 ≤ x by linarith, show x ≤ 3 / 5 by linarith]
  have hy_sq : y ^ 2 ≤ 9 / 25 := by
    nlinarith [show -3 / 5 ≤ y by linarith, show y ≤ 3 / 5 by linarith]
  have hz_sq : z ^ 2 ≤ 49 / 25 := by
    nlinarith [show -7 / 5 ≤ z by linarith, show z ≤ 7 / 5 by linarith]
  have ht_sq : 4 ≤ t ^ 2 := by nlinarith
  linarith

/-- Every `V = 0` feasible matrix `W` of rank-relaxed `(P1.2)` with `(W 0).rank ≤ 1` incurs
objective value strictly greater than `88 / 5`. -/
theorem lt_objP12_zero_of_isFeasibleP12Relaxed_rank_le_one
    {W : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ}
    (hFeas : IsFeasibleP12Relaxed counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder W 0)
    (hrank : (W 0).rank ≤ 1) :
    88 / 5 < objP12 counterexampleAnalogPrecoder W 0 := by
  classical
  obtain ⟨hW, _, hqos, heh⟩ := isFeasibleP12Relaxed_iff.mp hFeas
  obtain ⟨A, hA⟩ := (hW 0).exists_eq_conjTranspose_mul_self_of_rank_le
    (m := Fin 1) (by simpa using hrank)
  let w : Fin 4 → ℂ := fun j ↦ star (A 0 j)
  have hW0 : W 0 = Matrix.vecMulVec w (star w) := by
    rw [hA]; ext i j
    simp [w, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]
  have hdot {h : Fin 8 → ℂ} {c : ℂ}
      (heff : effVec counterexampleAnalogPrecoder h = ![1, c, 0, 0]) :
      Matrix.hermTraceInner (effMat counterexampleAnalogPrecoder h) (W 0) =
        Complex.normSq (w 0 + star c * w 1) := by
    rw [hW0, hermTraceInner_effMat_vecMulVec, linkGainSq_def, ← effVec_dotProduct_eq, heff]
    simp [dotProduct, Fin.sum_univ_four]
  have heh_vec := effVec_counterexampleEHChannel
  have h1 : 2 ≤ Complex.normSq (w 0 + w 1) := by
    have hk := hqos 0
    rw [qosMarginP12_def, sinrThresh_counterexampleRateTarget,
      hdot effVec_counterexampleIDChannel, show Finset.univ.erase (0 : Fin 1) = ∅ by decide,
      Finset.sum_empty, Matrix.hermTraceInner_zero_right] at hk; simpa using hk
  have h2 : 2 ≤ Complex.normSq (w 0 + Complex.I * w 1) := by
    have hl := heh 0
    rw [ehPowerP12_def, Fin.sum_univ_one, Matrix.hermTraceInner_zero_right, add_zero,
      hdot heh_vec.1, counterexamplePowerTarget_def] at hl; norm_num at hl; simpa using hl
  have h3 : 1 ≤ Complex.normSq (w 0) := by
    have hl := heh 1
    rw [ehPowerP12_def, Fin.sum_univ_one, Matrix.hermTraceInner_zero_right, add_zero,
      hdot heh_vec.2.1, counterexamplePowerTarget_def] at hl; norm_num at hl; simpa using hl
  have h4 : 3 ≤ Complex.normSq (w 0 + (-1 - Complex.I) * w 1) := by
    have hl := heh 2
    rw [ehPowerP12_def, Fin.sum_univ_one, Matrix.hermTraceInner_zero_right, add_zero,
      hdot heh_vec.2.2, counterexamplePowerTarget_def] at hl
    norm_num at hl; simpa [sub_eq_add_neg, add_comm] using hl
  have hgap := hopf_sphere_lower_bound h1 h2 h3 h4
  have hobj : objP12 counterexampleAnalogPrecoder W 0 = 8 * ∑ j : Fin 4, Complex.normSq (w j) := by
    rw [objP12_zero_energy, Fin.sum_univ_one, hW0, analogGram_counterexampleAnalogPrecoder,
      Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_vecMulVec_self_star,
      Matrix.one_mulVec]; congr 1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hobj, Fin.sum_univ_four]
  linarith [Complex.normSq_nonneg (w 2), Complex.normSq_nonneg (w 3)]

/-- Every no-dedicated-energy-beam (`Lbar = 0`) feasible digital beamformer of `(P1.1)` requires
total transmit power strictly exceeding `88 / 5`. -/
theorem lt_txPower_zero_of_isFeasibleP11_counterexample {w : Fin 1 → Fin 4 → ℂ}
    (hFeas : IsFeasibleP11 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder 0 w ![]) :
    88 / 5 < txPower counterexampleAnalogPrecoder w ![] := by
  have hC : ∀ k : Fin 1, 0 < counterexampleRateTarget k :=
    Fin.forall_fin_one.mpr (by rw [counterexampleRateTarget_def]; norm_num)
  have hP12 := (isFeasibleP11_iff_isFeasibleP12_vecMulVec (by norm_num) (by norm_num) hC).mp hFeas
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hP12
  have hpow := objP12_vecMulVec_eq_txPower counterexampleAnalogPrecoder w (![] : Fin 0 → Fin 4 → ℂ)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hpow; rw [← hpow]
  obtain ⟨hRel, hRank⟩ := isFeasibleP12_iff.mp hP12
  exact lt_objP12_zero_of_isFeasibleP12Relaxed_rank_le_one hRel (hRank 0).le

/-- Sharpness counterexample at `K = 1, L = 3` on genuine near-field spherical-wave channels:
all standing physical and unit-modulus constraints hold; `(What, Vhat)` from `prop1Mat` and
`prop1EnergyMat` is globally optimal for `(P1.2)` with `Vhat.rank = 1` and folds via `prop2Mat`
into the rank-`2` `(P1.3)`-optimal covariance `counterexamplePrimalOpt` of power `16`; yet no
rank-one `V = 0` solution of `(P1.2)` achieves power `≤ 16`, every `Lbar = 0` feasible solution of
`(P1.1)` exceeds power `88 / 5`, and `Lbar = 0` cannot attain global optimality in `(P1.1)`. -/
theorem proposition_three_counterexample_nearField_L_eq_three :
    let What := prop1Mat counterexamplePrimalOpt counterexampleAnalogPrecoder
      counterexampleIDChannel
    let Vhat := prop1EnergyMat counterexamplePrimalOpt 0 counterexampleAnalogPrecoder
      counterexampleIDChannel
    (IsUnitModulus counterexampleAnalogPrecoder ∧
      (∀ cl : Fin 2, IsInNearField 7 1 4 (counterexampleClusterDist cl)) ∧
      (∀ k : Fin 1, IsInNearField 7 1 4 (counterexampleIDDist k) ∧
        HasFreeSpaceGain 1 4 (counterexampleIDDist k) (counterexampleIDLoSGain k)) ∧
      (∀ l : Fin 3, IsInNearField 7 1 4 (counterexampleEHDist l) ∧
        HasFreeSpaceGain 1 4 (counterexampleEHDist l) (counterexampleEHLoSGain l))) ∧
    (IsOptimalP12 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder What Vhat ∧
      Vhat.rank = 1 ∧ prop2Mat What Vhat (fun _ ↦ 1) = counterexamplePrimalOpt) ∧
    (IsOptimalP13 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
      counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
      counterexamplePrimalOpt ∧
      (counterexamplePrimalOpt 0).rank = 2 ∧
      objP12 counterexampleAnalogPrecoder counterexamplePrimalOpt 0 = 16) ∧
    (¬ ∃ Wbreve : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ,
      IsFeasibleP12 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
        counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder Wbreve 0 ∧
      objP12 counterexampleAnalogPrecoder Wbreve 0 ≤
        objP12 counterexampleAnalogPrecoder counterexamplePrimalOpt 0) ∧
    ((∃ (what : Fin 1 → Fin 4 → ℂ) (vhat : Fin 1 → Fin 4 → ℂ),
      IsOptimalP11 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
        counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
        1 what vhat ∧ txPower counterexampleAnalogPrecoder what vhat = 16) ∧
      (∀ w : Fin 1 → Fin 4 → ℂ,
        IsFeasibleP11 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
          counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
          0 w ![] → 88 / 5 < txPower counterexampleAnalogPrecoder w ![])) ∧
    (¬ ∃ w : Fin 1 → Fin 4 → ℂ,
      IsOptimalP11 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
        counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
        0 w ![]) := by
  intro What Vhat
  have hnf := counterexample_channels_in_nearField
  obtain ⟨hOpt13, _, hOptRel, _, hObj16, _⟩ := isOptimalP13_counterexamplePrimalOpt
  have hC : ∀ k : Fin 1, 0 < counterexampleRateTarget k :=
    Fin.forall_fin_one.mpr (by rw [counterexampleRateTarget_def]; norm_num)
  obtain ⟨hOpt12, _, hObjWhat⟩ := proposition_one (by norm_num) hC hOptRel
  have hVhat_eq : Vhat = counterexamplePrimalOpt 0 -
      Matrix.PosSemidef.rankOneProj (counterexamplePrimalOpt 0)
        (effVec counterexampleAnalogPrecoder (counterexampleIDChannel 0)) := by
    dsimp [Vhat]
    rw [prop1EnergyMat_def, Fin.sum_univ_one, Fin.sum_univ_one, add_zero, prop1Mat_def]
  have hFeasRel := (isOptimalP12Relaxed_iff.mp hOptRel).1
  have hVhat_lt : Vhat.rank < 2 := by
    rw [← rank_counterexamplePrimalOpt, hVhat_eq]
    exact Matrix.PosSemidef.rank_sub_rankOneProj_lt ((isFeasibleP12Relaxed_iff.mp hFeasRel).1 0)
      (re_effVec_mulVec_pos_of_isFeasibleP12Relaxed hFeasRel (by norm_num) (hC 0))
  have hVhat_ne_zero : Vhat.rank ≠ 0 := by
    intro hr0
    have hV0 : Vhat = 0 := by
      ext i j
      have hmem : Vhat *ᵥ Pi.single j 1 ∈ LinearMap.range Vhat.mulVecLin := ⟨_, rfl⟩
      rw [Submodule.finrank_eq_zero.mp hr0, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec_single_one] using congrFun hmem i
    have hFeasWhat0 : IsFeasibleP12 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
        counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder What 0 :=
      hV0 ▸ (isOptimalP12_iff.mp hOpt12).1
    obtain ⟨hRelWhat, hRankWhat⟩ := isFeasibleP12_iff.mp hFeasWhat0
    have hgt := lt_objP12_zero_of_isFeasibleP12Relaxed_rank_le_one hRelWhat (hRankWhat 0).le
    have heq : objP12 counterexampleAnalogPrecoder What 0 = 16 := by
      rw [← hV0, hObjWhat, hObj16]
    linarith
  have hVhat_rank : Vhat.rank = 1 := by omega
  have hfold : prop2Mat What Vhat (fun _ ↦ 1) = counterexamplePrimalOpt := by
    ext k i j; fin_cases k; dsimp [What, Vhat]
    rw [prop2Mat_def, prop1EnergyMat_def, Fin.sum_univ_one, Fin.sum_univ_one, add_zero, one_smul,
      add_sub_cancel]
  have hno_p12 : ¬ ∃ Wbreve : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ,
      IsFeasibleP12 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
        counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder Wbreve 0 ∧
      objP12 counterexampleAnalogPrecoder Wbreve 0 ≤
        objP12 counterexampleAnalogPrecoder counterexamplePrimalOpt 0 := by
    rintro ⟨Wbreve, hF, hle⟩
    obtain ⟨hRel, hRank⟩ := isFeasibleP12_iff.mp hF
    linarith [lt_objP12_zero_of_isFeasibleP12Relaxed_rank_le_one hRel (hRank 0).le, hObj16]
  have hdecomp := proposition_one_energy_decomposition (by norm_num) (by norm_num) hC hOptRel
  rw [show (prop1EnergyMat counterexamplePrimalOpt 0 counterexampleAnalogPrecoder
    counterexampleIDChannel).rank = 1 from hVhat_rank] at hdecomp
  obtain ⟨vhat, _, hOpt11, hPow⟩ := hdecomp
  have hex_p11 : ∃ (what : Fin 1 → Fin 4 → ℂ) (vhat : Fin 1 → Fin 4 → ℂ),
      IsOptimalP11 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
        counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
        1 what vhat ∧ txPower counterexampleAnalogPrecoder what vhat = 16 :=
    ⟨_, vhat, hOpt11, by rw [hPow, hObj16]⟩
  have hno_p11 : ¬ ∃ w : Fin 1 → Fin 4 → ℂ,
      IsOptimalP11 counterexampleIDChannel counterexampleEHChannel 2 (1 / 2)
        counterexampleRateTarget counterexamplePowerTarget counterexampleAnalogPrecoder
        0 w ![] := by
    rintro ⟨w, hOpt0⟩
    have hle := (isOptimalP11_iff.mp hOpt0).2 1 _ vhat (isOptimalP11_iff.mp hOpt11).1
    have hgt := lt_txPower_zero_of_isFeasibleP11_counterexample (isOptimalP11_iff.mp hOpt0).1
    linarith [hPow, hObj16]
  exact ⟨⟨isUnitModulus_counterexampleAnalogPrecoder, hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2⟩,
    ⟨hOpt12, hVhat_rank, hfold⟩, ⟨hOpt13, rank_counterexamplePrimalOpt, hObj16⟩,
    hno_p12, ⟨hex_p11, fun _ ↦ lt_txPower_zero_of_isFeasibleP11_counterexample⟩, hno_p11⟩

end Papers.arxiv_2305_03775
