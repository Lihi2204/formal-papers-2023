module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v2), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Channel Carriers, Signal Transmission, SNR Identities, and Power Consumption

Foundational carriers and signal/power definitions for Section 2 (System Model) and Section 5
(deployment geometry and passive-RIS benchmark model) of Bin Lyu, Chao Zhou, Shimin Gong,
Dinh Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for Active RIS Enabled
Symbiotic Radio Multicast Communications*, `arXiv:2304.02398v2` (`FINAL_VERSION.tex`),
formalized under standard Lean axioms.

## Main declarations

- **Channel, noise, threshold, and geometry carriers**: `ChannelWeights`, `NoiseVariances`,
  `PowerThresholds`, `NodePositions`.
- **Euclidean and outer-product primitives**: `l2NormSq`, `outerProd`, `reflectionVector`,
  `reflectionDiag`, `IsRisAmplitudePhase`, `risNormBound`, `risNormBound_iff_exists_polar`,
  `risNormSqBound_iff`.
- **Signal transmission and SNR equations**: `receivedPrimarySignal`, `suPostSicSignal`,
  `instPrimarySnr`, `avgBpskSnr`, `puSnr`, `eveSnr`, `suPrimarySnr`, `suSecondarySnrExact`,
  `suSecondarySnr`, `avgBpskSnr_eq_half_instSnr`, `avgBpskSnr_eq_parallelogram`,
  `integral_suSecondarySnrExact`.
- **Power consumption and passive-RIS specialization**: `ptPower`, `risCircuitPower`,
  `risOutputPower`, `risPowerActive`, `totalPowerActive`, `totalPowerActive_ge_circuitPower`,
  `totalPowerPassive`, plus passive-RIS (`σISq = 0`, `η = 1`) identities.

## Source correspondence

- Section 2 (`\label{sysmod}`, `FINAL_VERSION.tex` lines 117–227): carriers, signals `(1)`, `(3)`,
  `(5)`, post-SIC signal, SNRs `(2)`, `(4)`, `(6)`, `(7)` (`\eqref{SNRPU}`–`\eqref{SNRSC}`), and
  power `(8)–(10)`.
- Section 5.1 (`FINAL_VERSION.tex` lines 696–710): `NodePositions`.
- Section 5.2 (`\label{SectionBechmark}`, `FINAL_VERSION.tex` lines 746–755): `totalPowerPassive`
  `(35)` and passive-RIS specialization (`σISq = 0`, `η = 1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ComplexConjugate Matrix

namespace Papers.arxiv_2304_02398

/-! ### 1. Channel, Noise, Threshold, and Geometry Carriers -/

/-- Channel matrices and vectors for an active-RIS symbiotic radio multicast system with `N` PT
antennas, `M` RIS elements, `K` primary users, one secondary user, and `Q` eavesdroppers. -/
@[ext]
structure ChannelWeights (N M K Q : ℕ) where
  /-- PT-to-RIS channel matrix $\bm{G} \in \mathbb{C}^{M \times N}$. -/
  G : Matrix (Fin M) (Fin N) ℂ
  /-- Conjugated PT-to-PU direct channels $\bm{h}_{p,k} \in \mathbb{C}^N$. -/
  hPU : Fin K → (Fin N → ℂ)
  /-- Conjugated PT-to-SU direct channel $\bm{h}_s \in \mathbb{C}^N$. -/
  hSU : Fin N → ℂ
  /-- Estimated conjugated PT-to-Eve channels $\hat{\bm{h}}_{e,q} \in \mathbb{C}^N$. -/
  hEveHat : Fin Q → (Fin N → ℂ)
  /-- Conjugated RIS-to-PU channels $\bm{g}_{p,k} \in \mathbb{C}^M$. -/
  gPU : Fin K → (Fin M → ℂ)
  /-- Conjugated RIS-to-SU channel $\bm{g}_s \in \mathbb{C}^M$. -/
  gSU : Fin M → ℂ
  /-- Estimated conjugated RIS-to-Eve channels $\hat{\bm{g}}_{e,q} \in \mathbb{C}^M$. -/
  gEveHat : Fin Q → (Fin M → ℂ)

/-- Receiver AWGN variances and active-RIS amplifier thermal noise variance. -/
@[ext]
structure NoiseVariances (K Q : ℕ) where
  /-- AWGN variance $\sigma_{p,k}^2$ at the $k$-th PU. -/
  σpSq : Fin K → ℝ
  /-- AWGN variance $\sigma_s^2$ at the SU. -/
  σsSq : ℝ
  /-- AWGN variance $\sigma_{e,q}^2$ at the $q$-th Eve. -/
  σeSq : Fin Q → ℝ
  /-- Active-RIS thermal noise variance $\sigma_I^2$. -/
  σISq : ℝ

/-- Target SNR thresholds, amplification bound, circuit power parameters, and frame length. -/
@[ext]
structure PowerThresholds where
  /-- Minimum SNR threshold $\gamma_s$ for decoding the primary signal $s(l)$. -/
  γs : ℝ
  /-- Minimum SNR threshold $\gamma_c$ for decoding the secondary BPSK symbol $c$. -/
  γc : ℝ
  /-- Maximum tolerable SNR threshold $\gamma_e$ at each eavesdropper. -/
  γe : ℝ
  /-- Maximum RIS amplitude amplification factor $\eta$. -/
  η : ℝ
  /-- Switching and control power $P_{\mathrm{SW}}$ per RIS element. -/
  PSW : ℝ
  /-- DC biasing power $P_{\mathrm{DC}}$ per active RIS element. -/
  PDC : ℝ
  /-- Number $L$ of primary symbols per secondary symbol period. -/
  L : ℕ

/-- 2D Cartesian node coordinates for the SU, RIS, PU/Eve cluster centers, PUs, and Eves. -/
@[ext]
structure NodePositions (K Q : ℕ) where
  /-- Horizontal coordinate $x_s$ of the secondary user $(x_s, 0)$. -/
  xs : ℝ
  /-- Horizontal coordinate $x_r$ of the active RIS $(x_r, y_r)$. -/
  xr : ℝ
  /-- Vertical coordinate $y_r$ of the active RIS $(x_r, y_r)$. -/
  yr : ℝ
  /-- Horizontal coordinate $x_p$ of the PU cluster disk center $(x_p, 5)$. -/
  xp : ℝ
  /-- Horizontal coordinate $x_e$ of the Eve cluster disk center $(x_e, -5)$. -/
  xe : ℝ
  /-- Cartesian coordinates of the $K$ primary users. -/
  puPos : Fin K → ℝ × ℝ
  /-- Cartesian coordinates of the $Q$ eavesdroppers. -/
  evePos : Fin Q → ℝ × ℝ

/-! ### 2. Vector/Matrix Primitives and Polar RIS Representation -/

/-- Squared Euclidean $\ell_2$-norm $\|x\|_2^2$ on `Fin n → ℂ`. -/
def l2NormSq {n : ℕ} (x : Fin n → ℂ) : ℝ := ‖WithLp.toLp 2 x‖ ^ 2

/-- Definitional formula for `l2NormSq`. -/
theorem l2NormSq_def {n : ℕ} (x : Fin n → ℂ) : l2NormSq x = ‖WithLp.toLp 2 x‖ ^ 2 := rfl

/-- Coordinate sum formula `l2NormSq x = ∑ i, ‖x i‖ ^ 2`. -/
theorem l2NormSq_eq_sum {n : ℕ} (x : Fin n → ℂ) : l2NormSq x = ∑ i : Fin n, ‖x i‖ ^ 2 := by
  rw [l2NormSq_def, PiLp.norm_sq_eq_of_L2]

/-- Inner-product identity `l2NormSq x = (star x ⬝ᵥ x).re`. -/
theorem l2NormSq_eq_re_dotProduct {n : ℕ} (x : Fin n → ℂ) : l2NormSq x = (star x ⬝ᵥ x).re := by
  rw [l2NormSq_eq_sum, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Complex cast of `l2NormSq x` equals `star x ⬝ᵥ x`. -/
theorem ofReal_l2NormSq {n : ℕ} (x : Fin n → ℂ) : ((l2NormSq x : ℝ) : ℂ) = star x ⬝ᵥ x := by
  rw [l2NormSq_eq_sum, Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Nonnegativity of `l2NormSq`. -/
@[simp] theorem l2NormSq_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ l2NormSq x := by
  rw [l2NormSq_def]; positivity

/-- Squared Euclidean norm of the zero vector vanishes. -/
@[simp] theorem l2NormSq_zero {n : ℕ} : l2NormSq (0 : Fin n → ℂ) = 0 := by
  simp [l2NormSq_eq_sum]

/-- Squared Euclidean norm vanishes iff the vector is zero. -/
@[simp] theorem l2NormSq_eq_zero_iff {n : ℕ} {x : Fin n → ℂ} : l2NormSq x = 0 ↔ x = 0 := by
  rw [l2NormSq_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [funext_iff]

/-- Scaling property `l2NormSq (c • x) = ‖c‖ ^ 2 * l2NormSq x`. -/
@[simp] theorem l2NormSq_smul {n : ℕ} (c : ℂ) (x : Fin n → ℂ) :
    l2NormSq (c • x) = ‖c‖ ^ 2 * l2NormSq x := by
  simp only [l2NormSq_eq_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Negation invariance `l2NormSq (-x) = l2NormSq x`. -/
@[simp] theorem l2NormSq_neg {n : ℕ} (x : Fin n → ℂ) : l2NormSq (-x) = l2NormSq x := by
  simp only [l2NormSq_eq_sum, Pi.neg_apply, norm_neg]

/-- Rank-one Hermitian outer product `u uᴴ = vecMulVec u (star u)`. -/
def outerProd {n : ℕ} (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec u (star u)

/-- Definitional formula for `outerProd`. -/
theorem outerProd_def {n : ℕ} (u : Fin n → ℂ) : outerProd u = Matrix.vecMulVec u (star u) := rfl

/-- Entrywise formula for `outerProd`. -/
@[simp, grind =] theorem outerProd_apply {n : ℕ} (u : Fin n → ℂ) (i j : Fin n) :
    outerProd u i j = u i * star (u j) := rfl

/-- Every `outerProd u` is Hermitian. -/
theorem outerProd_isHermitian {n : ℕ} (u : Fin n → ℂ) : (outerProd u).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Every `outerProd u` is positive semidefinite. -/
theorem outerProd_posSemidef {n : ℕ} (u : Fin n → ℂ) : (outerProd u).PosSemidef := by
  rw [outerProd_def]; exact Matrix.posSemidef_vecMulVec_self_star u

/-- The rank of `outerProd u` is at most one. -/
theorem outerProd_rank_le_one {n : ℕ} (u : Fin n → ℂ) : (outerProd u).rank ≤ 1 := by
  rw [outerProd_def]; exact Matrix.rank_vecMulVec_le u (star u)

/-- A nonzero vector generates a rank-one outer product. -/
theorem outerProd_rank_eq_one {n : ℕ} {u : Fin n → ℂ} (hu : u ≠ 0) : (outerProd u).rank = 1 := by
  refine le_antisymm (outerProd_rank_le_one u) ?_
  by_contra hlt
  have hzero : (outerProd u).rank = 0 := by omega
  have hmv : outerProd u *ᵥ u = 0 := by
    have hmem : (outerProd u).mulVecLin u ∈ LinearMap.range (outerProd u).mulVecLin :=
      LinearMap.mem_range_self _ u
    rw [Submodule.finrank_eq_zero.mp hzero, Submodule.mem_bot] at hmem; exact hmem
  have hval : outerProd u *ᵥ u = (star u ⬝ᵥ u) • u := by
    ext i
    simp only [Matrix.mulVec, dotProduct, outerProd_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot : star u ⬝ᵥ u ≠ 0 := by
    rw [← ofReal_l2NormSq]
    exact Complex.ofReal_ne_zero.mpr (mt l2NormSq_eq_zero_iff.mp hu)
  exact hu ((smul_eq_zero.mp (hval.symm.trans hmv)).resolve_left hdot)

/-- Trace of `outerProd u` equals `(l2NormSq u : ℂ)`. -/
theorem trace_outerProd {n : ℕ} (u : Fin n → ℂ) : (outerProd u).trace = (l2NormSq u : ℂ) := by
  rw [Matrix.trace, l2NormSq_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, outerProd_apply, RCLike.star_def, Complex.mul_conj',
    Complex.ofReal_pow]

/-- Real trace of `outerProd u` equals `l2NormSq u`. -/
theorem re_trace_outerProd {n : ℕ} (u : Fin n → ℂ) : ((outerProd u).trace).re = l2NormSq u := by
  rw [trace_outerProd, Complex.ofReal_re]

/-- Quadratic form of `outerProd u` equals `‖star u ⬝ᵥ x‖ ^ 2`. -/
theorem re_dotProduct_outerProd_mulVec {n : ℕ} (u x : Fin n → ℂ) :
    (star x ⬝ᵥ (outerProd u *ᵥ x)).re = ‖star u ⬝ᵥ x‖ ^ 2 := by
  have hcomplex : star x ⬝ᵥ (outerProd u *ᵥ x) = star (star u ⬝ᵥ x) * (star u ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, outerProd_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomplex, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Trace pairing `((A * outerProd u).trace)` equals `star u ⬝ᵥ (A *ᵥ u)`. -/
theorem trace_mul_outerProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    (A * outerProd u).trace = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Real trace pairing `((A * outerProd u).trace).re` equals `(star u ⬝ᵥ (A *ᵥ u)).re`. -/
theorem re_trace_mul_outerProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ((A * outerProd u).trace).re = (star u ⬝ᵥ (A *ᵥ u)).re := by rw [trace_mul_outerProd]

/-- Polar RIS reflection vector $v_m = \beta_m e^{j \theta_m}$. -/
def reflectionVector {M : ℕ} (β θ : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ (β m : ℂ) * Complex.exp (Complex.I * (θ m : ℂ))

/-- Definitional formula for `reflectionVector`. -/
theorem reflectionVector_def {M : ℕ} (β θ : Fin M → ℝ) :
    reflectionVector β θ = fun m ↦ (β m : ℂ) * Complex.exp (Complex.I * (θ m : ℂ)) := rfl

/-- Entrywise formula for `reflectionVector`. -/
@[simp, grind =] theorem reflectionVector_apply {M : ℕ} (β θ : Fin M → ℝ) (m : Fin M) :
    reflectionVector β θ m = (β m : ℂ) * Complex.exp (Complex.I * (θ m : ℂ)) := rfl

/-- Diagonal RIS reflection matrix $\bm{\Phi} = \mathrm{diag}(\bm{v})$. -/
def reflectionDiag {M : ℕ} (v : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal v

/-- Definitional formula for `reflectionDiag`. -/
theorem reflectionDiag_def {M : ℕ} (v : Fin M → ℂ) : reflectionDiag v = Matrix.diagonal v := rfl

/-- Entrywise formula for `reflectionDiag`. -/
@[simp, grind =] theorem reflectionDiag_apply {M : ℕ} (v : Fin M → ℂ) (i j : Fin M) :
    reflectionDiag v i j = if i = j then v i else 0 := by
  simp only [reflectionDiag_def, Matrix.diagonal_apply]

/-- Polar expansion of the diagonal reflection matrix `reflectionDiag (reflectionVector β θ)`. -/
theorem reflectionDiag_reflectionVector {M : ℕ} (β θ : Fin M → ℝ) :
    reflectionDiag (reflectionVector β θ) =
      Matrix.diagonal (fun m ↦ (β m : ℂ) * Complex.exp (Complex.I * (θ m : ℂ))) := rfl

/-- Squared $\ell_2$-norm of the cascaded RIS noise channel `star g ᵥ* reflectionDiag v`. -/
theorem l2NormSq_vecMul_reflectionDiag {M : ℕ} (g v : Fin M → ℂ) :
    l2NormSq (star g ᵥ* reflectionDiag v) = ∑ m : Fin M, ‖g m‖ ^ 2 * ‖v m‖ ^ 2 := by
  rw [l2NormSq_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcoord : (star g ᵥ* reflectionDiag v) m = star (g m) * v m := by
    simp only [Matrix.vecMul, dotProduct, reflectionDiag_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.star_apply]
  rw [hcoord, norm_mul, norm_star, mul_pow]

/-- Squared Frobenius entry sum of `reflectionDiag v` equals `l2NormSq v`. -/
theorem frobenius_normSq_reflectionDiag {M : ℕ} (v : Fin M → ℂ) :
    ∑ m : Fin M, ∑ m' : Fin M, ‖reflectionDiag v m m'‖ ^ 2 = l2NormSq v := by
  rw [l2NormSq_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp only [reflectionDiag_apply, ↓reduceIte]
  · intro m' _ hm'; simp [reflectionDiag_apply, hm'.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

/-- Amplitude and phase bounds $0 \le \beta_m \le \eta$ and $0 \le \theta_m < 2\pi$. -/
def IsRisAmplitudePhase {M : ℕ} (η : ℝ) (β θ : Fin M → ℝ) : Prop :=
  ∀ m : Fin M, 0 ≤ β m ∧ β m ≤ η ∧ 0 ≤ θ m ∧ θ m < 2 * Real.pi

/-- Definitional characterization of `IsRisAmplitudePhase`. -/
theorem isRisAmplitudePhase_def {M : ℕ} (η : ℝ) (β θ : Fin M → ℝ) :
    IsRisAmplitudePhase η β θ ↔
      ∀ m : Fin M, 0 ≤ β m ∧ β m ≤ η ∧ 0 ≤ θ m ∧ θ m < 2 * Real.pi := Iff.rfl

/-- Elementwise modulus bound $\|v_m\| \le \eta$ on the RIS reflection vector. -/
def risNormBound {M : ℕ} (η : ℝ) (v : Fin M → ℂ) : Prop := ∀ m : Fin M, ‖v m‖ ≤ η

/-- Definitional characterization of `risNormBound`. -/
theorem risNormBound_def {M : ℕ} (η : ℝ) (v : Fin M → ℂ) :
    risNormBound η v ↔ ∀ m : Fin M, ‖v m‖ ≤ η := Iff.rfl

/-- Equivalence between `risNormBound η v` and existence of polar coordinates `(β, θ)` in
`[0, η] × [0, 2π)`. -/
theorem risNormBound_iff_exists_polar {M : ℕ} (η : ℝ) (v : Fin M → ℂ) :
    risNormBound η v ↔
      ∃ β θ : Fin M → ℝ, IsRisAmplitudePhase η β θ ∧ v = reflectionVector β θ := by
  constructor
  · intro hv
    refine ⟨fun m ↦ ‖v m‖,
      fun m ↦ if 0 ≤ (v m).arg then (v m).arg else (v m).arg + 2 * Real.pi, fun m ↦ ?_,
      funext fun m ↦ ?_⟩
    · refine ⟨norm_nonneg (v m), hv m, ?_⟩
      by_cases harg : 0 ≤ (v m).arg
      · simp only [harg, ↓reduceIte, true_and]
        exact (Complex.arg_le_pi (v m)).trans_lt (by linarith [Real.pi_pos])
      · simp only [harg, ↓reduceIte]
        have hlt : (v m).arg < 0 := lt_of_not_ge harg
        have hgt : -Real.pi < (v m).arg := Complex.neg_pi_lt_arg (v m)
        exact ⟨by linarith [Real.pi_pos], by linarith⟩
    · rw [reflectionVector_apply]
      by_cases harg : 0 ≤ (v m).arg
      · simp only [harg, ↓reduceIte]
        rw [mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I]
      · simp only [harg, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hexp : Complex.exp (Complex.I * ((v m).arg + 2 * Real.pi)) =
            Complex.exp ((v m).arg * Complex.I) := by
          have hmul : Complex.I * (((v m).arg : ℂ) + 2 * (Real.pi : ℂ)) =
              ((v m).arg : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by ring
          rw [hmul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [hexp, Complex.norm_mul_exp_arg_mul_I]
  · rintro ⟨β, θ, hvalid, rfl⟩ m
    obtain ⟨hβ0, hβη, _, _⟩ := hvalid m
    rw [reflectionVector_apply, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_of_nonneg hβ0]
    exact hβη

/-- Equivalence between squared modulus bounds `‖v m‖ ^ 2 ≤ η ^ 2` and `risNormBound η v` for
$0 \le \eta$. -/
theorem risNormSqBound_iff {M : ℕ} {η : ℝ} (hη : 0 ≤ η) (v : Fin M → ℂ) :
    (∀ m : Fin M, ‖v m‖ ^ 2 ≤ η ^ 2) ↔ risNormBound η v :=
  forall_congr' fun m ↦ sq_le_sq₀ (norm_nonneg (v m)) hη

/-! ### 3. Signal Transmission and SNR Equations -/

/-- Received primary signal $y(l)$ at a PU, Eve, or the SU. -/
def receivedPrimarySignal {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (c s : ℂ) (nI : Fin M → ℂ) (n : ℂ) : ℂ :=
  ((star h + (star g ᵥ* (c • Φ)) ᵥ* G) ⬝ᵥ w) * s + (star g ᵥ* (c • Φ)) ⬝ᵥ nI + n

/-- Definitional formula for `receivedPrimarySignal`. -/
theorem receivedPrimarySignal_def {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (c s : ℂ) (nI : Fin M → ℂ) (n : ℂ) :
    receivedPrimarySignal h g G Φ w c s nI n =
      ((star h + (star g ᵥ* (c • Φ)) ᵥ* G) ⬝ᵥ w) * s + (star g ᵥ* (c • Φ)) ⬝ᵥ nI + n := rfl

/-- Post-SIC intermediate signal vector $\hat{\bm{y}}_s$ at the SU over `L` primary symbols. -/
def suPostSicSignal {N M L : ℕ} (gSU : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (c : ℂ) (s : Fin L → ℂ)
    (nI : Fin L → Fin M → ℂ) (n : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))) * s l * c + (star gSU ⬝ᵥ (Φ *ᵥ nI l)) * c + n l

/-- Definitional formula for `suPostSicSignal`. -/
theorem suPostSicSignal_def {N M L : ℕ} (gSU : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (c : ℂ) (s : Fin L → ℂ)
    (nI : Fin L → Fin M → ℂ) (n : Fin L → ℂ) : suPostSicSignal gSU G Φ w c s nI n =
    fun l ↦ (star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))) * s l * c + (star gSU ⬝ᵥ (Φ *ᵥ nI l)) * c + n l := rfl

/-- Post-SIC signal equals `receivedPrimarySignal` minus the cancelled direct link. -/
theorem suPostSicSignal_eq_sub_direct {N M L : ℕ} (hSU : Fin N → ℂ) (gSU : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (c : ℂ) (s : Fin L → ℂ) (nI : Fin L → Fin M → ℂ) (n : Fin L → ℂ) (l : Fin L) :
    suPostSicSignal gSU G Φ w c s nI n l =
      receivedPrimarySignal hSU gSU G Φ w c (s l) (nI l) (n l) - (star hSU ⬝ᵥ w) * s l := by
  rw [suPostSicSignal_def, receivedPrimarySignal_def]
  dsimp only
  rw [add_dotProduct, add_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_smul, Matrix.smul_vecMul,
    smul_dotProduct, smul_dotProduct, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Instantaneous SNR $\bar{\gamma}(c)$ for decoding $s(l)$ at fixed secondary symbol $c$. -/
def instPrimarySnr {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq σISq : ℝ) (c : ℂ) : ℝ :=
  ‖(star h + (star g ᵥ* (c • Φ)) ᵥ* G) ⬝ᵥ w‖ ^ 2 /
    (σSq + σISq * l2NormSq (star g ᵥ* (c • Φ)))

/-- Definitional formula for `instPrimarySnr`. -/
theorem instPrimarySnr_def {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq σISq : ℝ) (c : ℂ) :
    instPrimarySnr h g G Φ w σSq σISq c =
      ‖(star h + (star g ᵥ* (c • Φ)) ᵥ* G) ⬝ᵥ w‖ ^ 2 /
        (σSq + σISq * l2NormSq (star g ᵥ* (c • Φ))) := rfl

/-- Average BPSK primary-signal decoding SNR across equiprobable $c \in \{-1, 1\}$. -/
def avgBpskSnr {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq σISq : ℝ) : ℝ :=
  ‖(star h + (star g ᵥ* Φ) ᵥ* G) ⬝ᵥ w‖ ^ 2 / (2 * (σSq + σISq * l2NormSq (star g ᵥ* Φ))) +
    ‖(star h - (star g ᵥ* Φ) ᵥ* G) ⬝ᵥ w‖ ^ 2 / (2 * (σSq + σISq * l2NormSq (star g ᵥ* Φ)))

/-- Definitional formula for `avgBpskSnr`. -/
theorem avgBpskSnr_def {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq σISq : ℝ) :
    avgBpskSnr h g G Φ w σSq σISq =
      ‖(star h + (star g ᵥ* Φ) ᵥ* G) ⬝ᵥ w‖ ^ 2 / (2 * (σSq + σISq * l2NormSq (star g ᵥ* Φ))) +
        ‖(star h - (star g ᵥ* Φ) ᵥ* G) ⬝ᵥ w‖ ^ 2 /
          (2 * (σSq + σISq * l2NormSq (star g ᵥ* Φ))) := rfl

/-- `avgBpskSnr` equals `(1 / 2) * (instPrimarySnr ... 1 + instPrimarySnr ... (-1))`. -/
theorem avgBpskSnr_eq_half_instSnr {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq σISq : ℝ) :
    avgBpskSnr h g G Φ w σSq σISq =
      (1 / 2 : ℝ) *
        (instPrimarySnr h g G Φ w σSq σISq 1 + instPrimarySnr h g G Φ w σSq σISq (-1)) := by
  rw [avgBpskSnr_def, instPrimarySnr_def, instPrimarySnr_def]
  have hneg : star g ᵥ* ((-1 : ℂ) • Φ) = -(star g ᵥ* Φ) := by
    rw [neg_one_smul, Matrix.vecMul_neg]
  rw [one_smul, hneg, l2NormSq_neg, Matrix.neg_vecMul, ← sub_eq_add_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Parallelogram simplification of `avgBpskSnr`. -/
theorem avgBpskSnr_eq_parallelogram {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq σISq : ℝ) :
    avgBpskSnr h g G Φ w σSq σISq =
      (‖star h ⬝ᵥ w‖ ^ 2 + ‖star g ⬝ᵥ (Φ *ᵥ (G *ᵥ w))‖ ^ 2) /
        (σSq + σISq * l2NormSq (star g ᵥ* Φ)) := by
  rw [avgBpskSnr_def]
  set u : ℂ := star h ⬝ᵥ w
  set v : ℂ := star g ⬝ᵥ (Φ *ᵥ (G *ᵥ w))
  have hplus : (star h + (star g ᵥ* Φ) ᵥ* G) ⬝ᵥ w = u + v := by
    rw [add_dotProduct, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
  have hminus : (star h - (star g ᵥ* Φ) ᵥ* G) ⬝ᵥ w = u - v := by
    rw [sub_dotProduct, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
  rw [hplus, hminus]
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    simpa only [sq] using parallelogram_law_with_norm ℂ u v
  set d : ℝ := σSq + σISq * l2NormSq (star g ᵥ* Φ)
  calc
    ‖u + v‖ ^ 2 / (2 * d) + ‖u - v‖ ^ 2 / (2 * d)
        = (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) / (2 * d) := (add_div _ _ _).symm
    _ = (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) / (2 * d) := by rw [hpar]
    _ = (‖u‖ ^ 2 + ‖v‖ ^ 2) / d := mul_div_mul_left _ _ two_ne_zero

/-- Primary user average SNR $\gamma_{p,k}$. -/
def puSnr {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (k : Fin K) : ℝ :=
  avgBpskSnr (ch.hPU k) (ch.gPU k) ch.G Φ w (nc.σpSq k) nc.σISq

/-- Definitional formula for `puSnr`. -/
theorem puSnr_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (k : Fin K) :
    puSnr ch nc Φ w k = avgBpskSnr (ch.hPU k) (ch.gPU k) ch.G Φ w (nc.σpSq k) nc.σISq := rfl

/-- Eavesdropper average SNR $\gamma_{e,q}$ under CSI errors `(Δh, Δg)`. -/
def eveSnr {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (q : Fin Q)
    (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) : ℝ :=
  avgBpskSnr (ch.hEveHat q + Δh) (ch.gEveHat q + Δg) ch.G Φ w (nc.σeSq q) nc.σISq

/-- Definitional formula for `eveSnr`. -/
theorem eveSnr_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (q : Fin Q)
    (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) :
    eveSnr ch nc Φ w q Δh Δg =
      avgBpskSnr (ch.hEveHat q + Δh) (ch.gEveHat q + Δg) ch.G Φ w (nc.σeSq q) nc.σISq := rfl

/-- Secondary user average SNR $\gamma_s^{(s)}$ for decoding $s(l)$. -/
def suPrimarySnr {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) : ℝ :=
  avgBpskSnr ch.hSU ch.gSU ch.G Φ w nc.σsSq nc.σISq

/-- Definitional formula for `suPrimarySnr`. -/
theorem suPrimarySnr_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) :
    suPrimarySnr ch nc Φ w = avgBpskSnr ch.hSU ch.gSU ch.G Φ w nc.σsSq nc.σISq := rfl

/-- Exact secondary-symbol decoding SNR $\gamma_s^{(c)}$ for primary symbols `s`. -/
def suSecondarySnrExact {N M L : ℕ} (gSU : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σsSq σISq : ℝ) (s : Fin L → ℂ) : ℝ :=
  (∑ l : Fin L, ‖(star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))) * s l‖ ^ 2) /
    (σsSq + σISq * l2NormSq (star gSU ᵥ* Φ))

/-- Definitional formula for `suSecondarySnrExact`. -/
theorem suSecondarySnrExact_def {N M L : ℕ} (gSU : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σsSq σISq : ℝ) (s : Fin L → ℂ) :
    suSecondarySnrExact gSU G Φ w σsSq σISq s =
      (∑ l : Fin L, ‖(star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))) * s l‖ ^ 2) /
        (σsSq + σISq * l2NormSq (star gSU ᵥ* Φ)) := rfl

/-- Large-block deterministic SNR $\gamma_s^{(c)}$ for decoding $c$ at the SU. -/
def suSecondarySnr {N M : ℕ} (L : ℕ) (gSU : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σsSq σISq : ℝ) : ℝ :=
  ((L : ℝ) * ‖star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))‖ ^ 2) /
    (σsSq + σISq * l2NormSq (star gSU ᵥ* Φ))

/-- Definitional formula for `suSecondarySnr`. -/
theorem suSecondarySnr_def {N M : ℕ} (L : ℕ) (gSU : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σsSq σISq : ℝ) :
    suSecondarySnr L gSU G Φ w σsSq σISq =
      ((L : ℝ) * ‖star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))‖ ^ 2) /
        (σsSq + σISq * l2NormSq (star gSU ᵥ* Φ)) := rfl

/-- Expectation of `suSecondarySnrExact` under standard complex Gaussian primary symbols
$s(l) \sim \mathcal{CN}(0, 1)$ equals `suSecondarySnr` (under `0 < σsSq` and `0 ≤ σISq` ensuring a
positive denominator). -/
theorem integral_suSecondarySnrExact {N M L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (gSU : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) {σsSq σISq : ℝ}
    (hσs : 0 < σsSq) (hσI : 0 ≤ σISq) (s : Fin L → Ω → (Fin 1 → ℂ))
    (hs : ∀ l : Fin L,
      HasLaw (s l) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    ∫ ω, suSecondarySnrExact gSU G Φ w σsSq σISq (fun l ↦ s l ω 0) ∂P =
      suSecondarySnr L gSU G Φ w σsSq σISq := by
  set α : ℝ := ‖star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))‖ ^ 2
  set d : ℝ := σsSq + σISq * l2NormSq (star gSU ᵥ* Φ)
  have hd : d ≠ 0 :=
    (add_pos_of_pos_of_nonneg hσs (mul_nonneg hσI (l2NormSq_nonneg _))).ne'
  have hexpand :
      (fun ω ↦ suSecondarySnrExact gSU G Φ w σsSq σISq (fun l ↦ s l ω 0)) =
        fun ω ↦ ∑ l : Fin L, (α / d) * ‖s l ω 0‖ ^ 2 := by
    ext ω; rw [suSecondarySnrExact_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [norm_mul, mul_pow]
    change α * ‖s l ω 0‖ ^ 2 / d = (α / d) * ‖s l ω 0‖ ^ 2; field_simp [hd]
  rw [hexpand]
  have h0' : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0
  have hint : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      Integrable (fun ω ↦ (α / d) * ‖s l ω 0‖ ^ 2) P :=
    fun l _ ↦ ((hs l).integrable_fun_comp h0').const_mul (α / d)
  rw [integral_finsetSum _ hint]
  have hterm : ∀ l : Fin L, (∫ ω, (α / d) * ‖s l ω 0‖ ^ 2 ∂P) = α / d := by
    intro l; rw [integral_const_mul]
    have hcomp : (∫ ω, ‖s l ω 0‖ ^ 2 ∂P) =
        ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
      change (∫ ω, (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) (s l ω) ∂P) = _
      exact (hs l).integral_comp h0'.aestronglyMeasurable
    have hmean :
        (∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1)) = 1 := by
      have hm := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef) 0
      simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] using hm
    rw [hcomp, hmean, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [suSecondarySnr_def]; change (L : ℝ) * (α / d) = (L : ℝ) * α / d; field_simp [hd]

/-! ### 4. System Power Consumption and Passive-RIS Benchmark -/

/-- PT transmit power $P_{\mathrm{PT}} = \|\bm{w}\|_2^2$. -/
def ptPower {N : ℕ} (w : Fin N → ℂ) : ℝ := l2NormSq w

/-- Definitional formula for `ptPower`. -/
theorem ptPower_def {N : ℕ} (w : Fin N → ℂ) : ptPower w = l2NormSq w := rfl

/-- RIS switching and DC biasing circuit power $M (P_{\mathrm{SW}} + P_{\mathrm{DC}})$. -/
def risCircuitPower (M : ℕ) (PSW PDC : ℝ) : ℝ := (M : ℝ) * (PSW + PDC)

/-- Definitional formula for `risCircuitPower`. -/
theorem risCircuitPower_def (M : ℕ) (PSW PDC : ℝ) :
    risCircuitPower M PSW PDC = (M : ℝ) * (PSW + PDC) := rfl

/-- Active-RIS output power $P_{\mathrm{out}}^{\mathrm{active}} =
\|\bm{\Phi}\bm{G}\bm{w}\|_2^2 + \sigma_I^2 \|\bm{\Phi}\|_F^2$. -/
def risOutputPower {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σISq : ℝ) : ℝ :=
  l2NormSq (Φ *ᵥ (G *ᵥ w)) + σISq * ∑ m : Fin M, ∑ m' : Fin M, ‖Φ m m'‖ ^ 2

/-- Definitional formula for `risOutputPower`. -/
theorem risOutputPower_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σISq : ℝ) :
    risOutputPower G Φ w σISq =
      l2NormSq (Φ *ᵥ (G *ᵥ w)) + σISq * ∑ m : Fin M, ∑ m' : Fin M, ‖Φ m m'‖ ^ 2 := rfl

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm form of `risOutputPower`. -/
theorem risOutputPower_eq_frobenius {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σISq : ℝ) :
    risOutputPower G Φ w σISq = l2NormSq (Φ *ᵥ (G *ᵥ w)) + σISq * ‖Φ‖ ^ 2 := by
  rw [risOutputPower_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]

/-- Specialization of `risOutputPower` to a diagonal reflection matrix `reflectionDiag v`. -/
theorem risOutputPower_reflectionDiag {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (w : Fin N → ℂ) (σISq : ℝ) : risOutputPower G (reflectionDiag v) w σISq =
    l2NormSq (reflectionDiag v *ᵥ (G *ᵥ w)) + σISq * l2NormSq v := by
  rw [risOutputPower_def, frobenius_normSq_reflectionDiag]

/-- Active-RIS total device power consumption
$P_{\mathrm{RIS}}^{\mathrm{active}} = M P_{\mathrm{SW}} + M P_{\mathrm{DC}} +
P_{\mathrm{out}}^{\mathrm{active}}$. -/
def risPowerActive {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σISq PSW PDC : ℝ) : ℝ :=
  risCircuitPower M PSW PDC + risOutputPower G Φ w σISq

/-- Definitional formula for `risPowerActive`. -/
theorem risPowerActive_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σISq PSW PDC : ℝ) :
    risPowerActive G Φ w σISq PSW PDC =
      risCircuitPower M PSW PDC + risOutputPower G Φ w σISq := rfl

/-- Total active-RIS system power consumption $P_{\mathrm{tol}}^{\mathrm{active}}$. -/
def totalPowerActive {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σISq PSW PDC : ℝ) : ℝ :=
  ptPower w + risCircuitPower M PSW PDC + risOutputPower G Φ w σISq

/-- Definitional formula for `totalPowerActive`. -/
theorem totalPowerActive_def {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (σISq PSW PDC : ℝ) :
    totalPowerActive G Φ w σISq PSW PDC =
      ptPower w + risCircuitPower M PSW PDC + risOutputPower G Φ w σISq := rfl

/-- Decomposition $P_{\mathrm{tol}}^{\mathrm{active}} = P_{\mathrm{PT}} +
P_{\mathrm{RIS}}^{\mathrm{active}}$. -/
theorem totalPowerActive_eq_ptPower_add_risPowerActive {N M : ℕ}
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin N → ℂ) (σISq PSW PDC : ℝ) :
    totalPowerActive G Φ w σISq PSW PDC = ptPower w + risPowerActive G Φ w σISq PSW PDC := by
  rw [totalPowerActive_def, risPowerActive_def, add_assoc]

/-- Whenever `0 ≤ σISq`, `totalPowerActive` is bounded below by the fixed RIS circuit power
`risCircuitPower M PSW PDC`. -/
theorem totalPowerActive_ge_circuitPower {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) {σISq : ℝ} (hσI : 0 ≤ σISq) (PSW PDC : ℝ) :
    risCircuitPower M PSW PDC ≤ totalPowerActive G Φ w σISq PSW PDC := by
  rw [totalPowerActive_def, ptPower_def, risOutputPower_def]
  have h1 : 0 ≤ l2NormSq w := l2NormSq_nonneg w
  have h2 : 0 ≤ l2NormSq (Φ *ᵥ (G *ᵥ w)) := l2NormSq_nonneg _
  have h3 : 0 ≤ σISq * ∑ m : Fin M, ∑ m' : Fin M, ‖Φ m m'‖ ^ 2 :=
    mul_nonneg hσI (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Total passive-RIS system power consumption $P_{\mathrm{tol}}^{\mathrm{passive}}$. -/
def totalPowerPassive {N : ℕ} (M : ℕ) (w : Fin N → ℂ) (PSW : ℝ) : ℝ :=
  ptPower w + (M : ℝ) * PSW

/-- Definitional formula for `totalPowerPassive`. -/
theorem totalPowerPassive_def {N : ℕ} (M : ℕ) (w : Fin N → ℂ) (PSW : ℝ) :
    totalPowerPassive M w PSW = ptPower w + (M : ℝ) * PSW := rfl

/-- Passive-RIS specialization (`σISq = 0`) of `instPrimarySnr`. -/
theorem instPrimarySnr_passive {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq : ℝ) (c : ℂ) : instPrimarySnr h g G Φ w σSq 0 c =
    ‖(star h + (star g ᵥ* (c • Φ)) ᵥ* G) ⬝ᵥ w‖ ^ 2 / σSq := by
  simp only [instPrimarySnr_def, zero_mul, add_zero]

/-- Passive-RIS specialization (`σISq = 0`) of `avgBpskSnr`. -/
theorem avgBpskSnr_passive {N M : ℕ} (h : Fin N → ℂ) (g : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σSq : ℝ) : avgBpskSnr h g G Φ w σSq 0 =
    (‖star h ⬝ᵥ w‖ ^ 2 + ‖star g ⬝ᵥ (Φ *ᵥ (G *ᵥ w))‖ ^ 2) / σSq := by
  rw [avgBpskSnr_eq_parallelogram, zero_mul, add_zero]

/-- Passive-RIS specialization (`σISq = 0`) of `puSnr`. -/
theorem puSnr_passive {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (h0 : nc.σISq = 0) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (k : Fin K) :
    puSnr ch nc Φ w k = (‖star (ch.hPU k) ⬝ᵥ w‖ ^ 2 +
      ‖star (ch.gPU k) ⬝ᵥ (Φ *ᵥ (ch.G *ᵥ w))‖ ^ 2) / nc.σpSq k := by
  rw [puSnr_def, h0, avgBpskSnr_passive]

/-- Passive-RIS specialization (`σISq = 0`) of `eveSnr`. -/
theorem eveSnr_passive {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (h0 : nc.σISq = 0) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) (q : Fin Q)
    (Δh : Fin N → ℂ) (Δg : Fin M → ℂ) : eveSnr ch nc Φ w q Δh Δg =
    (‖star (ch.hEveHat q + Δh) ⬝ᵥ w‖ ^ 2 +
      ‖star (ch.gEveHat q + Δg) ⬝ᵥ (Φ *ᵥ (ch.G *ᵥ w))‖ ^ 2) / nc.σeSq q := by
  rw [eveSnr_def, h0, avgBpskSnr_passive]

/-- Passive-RIS specialization (`σISq = 0`) of `suPrimarySnr`. -/
theorem suPrimarySnr_passive {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
    (h0 : nc.σISq = 0) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ) :
    suPrimarySnr ch nc Φ w =
      (‖star ch.hSU ⬝ᵥ w‖ ^ 2 + ‖star ch.gSU ⬝ᵥ (Φ *ᵥ (ch.G *ᵥ w))‖ ^ 2) / nc.σsSq := by
  rw [suPrimarySnr_def, h0, avgBpskSnr_passive]

/-- Passive-RIS specialization (`σISq = 0`) of `suSecondarySnrExact`. -/
theorem suSecondarySnrExact_passive {N M L : ℕ} (gSU : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σsSq : ℝ) (s : Fin L → ℂ) : suSecondarySnrExact gSU G Φ w σsSq 0 s =
    (∑ l : Fin L, ‖(star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))) * s l‖ ^ 2) / σsSq := by
  simp only [suSecondarySnrExact_def, zero_mul, add_zero]

/-- Passive-RIS specialization (`σISq = 0`) of `suSecondarySnr`. -/
theorem suSecondarySnr_passive {N M : ℕ} (L : ℕ) (gSU : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin M) (Fin M) ℂ) (w : Fin N → ℂ)
    (σsSq : ℝ) : suSecondarySnr L gSU G Φ w σsSq 0 =
    ((L : ℝ) * ‖star gSU ⬝ᵥ (Φ *ᵥ (G *ᵥ w))‖ ^ 2) / σsSq := by
  simp only [suSecondarySnr_def, zero_mul, add_zero]

/-- Passive-RIS reflection amplitude bound (`η = 1`) in modulus form. -/
theorem risNormBound_one_iff {M : ℕ} (v : Fin M → ℂ) :
    risNormBound 1 v ↔ ∀ m : Fin M, ‖v m‖ ≤ 1 := Iff.rfl

/-- Passive-RIS polar existence (`η = 1`) equivalence. -/
theorem risNormBound_one_iff_exists_polar {M : ℕ} (v : Fin M → ℂ) : risNormBound 1 v ↔
    ∃ β θ : Fin M → ℝ, IsRisAmplitudePhase 1 β θ ∧ v = reflectionVector β θ :=
  risNormBound_iff_exists_polar 1 v

end Papers.arxiv_2304_02398
