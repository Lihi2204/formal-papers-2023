module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze Yu Zhang, Weibo Gao, "Quantum Fourier
   Transform for Image Processing", arXiv:2305.05953, https://arxiv.org/abs/2305.05953. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Quantum Fourier Transform, DFT Correspondence, and Amplitude Encoding

Formalization of Sections 2 and 3 of Ze Yu Zhang and Weibo Gao, *Quantum Fourier Transform for
Image Processing* (`arXiv:2305.05953`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2305_05953.qft`: the `N`-point quantum Fourier transform over `ZMod N`,
  directly recalling `Cslib.Quantum.qft` (§2.1.1, §2.1.3).
* `Papers.arxiv_2305_05953.iqft`: the inverse quantum Fourier transform `(qft N)⁻¹` (§2.1.2,
  §2.1.3).
* `Papers.arxiv_2305_05953.normalizeState`: $\ell^2$-normalization of a nonzero signal (§3.1).
* `Papers.arxiv_2305_05953.zeroPadFin`: zero-padding a length-`L` signal into a length-`N`
  register (§3.1).
* `Papers.arxiv_2305_05953.phaseShiftState`: per-basis-state relative phase modulation (§3.1).
* `Papers.arxiv_2305_05953.rowMajorEquiv` and `Papers.arxiv_2305_05953.encodeMatrixRowMajor`:
  row-major reshaping of a 2-D image matrix into a 1-D amplitude vector (§3.2).

## Main results

* `Papers.arxiv_2305_05953.qft_mul_iqft`, `Papers.arxiv_2305_05953.iqft_mul_qft`: `iqft` is
  the two-sided inverse of `qft` (§2.1.2).
* `Papers.arxiv_2305_05953.qft_ket_apply`, `Papers.arxiv_2305_05953.iqft_ket_apply`:
  basis-state action with `ω = exp(±2πi/N)` (§2.1.1, §2.1.2).
* `Papers.arxiv_2305_05953.qft_mulVec_eq_sqrt_smul_invDFT` and
  `Papers.arxiv_2305_05953.iqft_mulVec_eq_inv_sqrt_smul_dft`: exact scaling correspondence
  between QFT/IQFT and IDFT/DFT (§2.1.3, §4.3.1.2).
* `Papers.arxiv_2305_05953.iqft_eq_normalize_dft` and
  `Papers.arxiv_2305_05953.qft_eq_normalize_invDFT`: normalized DFT equals IQFT on unit states,
  and normalized IDFT equals QFT (§4.3.1.2).
* `Papers.arxiv_2305_05953.iqft_real_conj_symm` and
  `Papers.arxiv_2305_05953.qft_real_of_conj_symm`: Hermitian symmetry of the DFT/IQFT of real
  signals and reality of the QFT of Hermitian-symmetric spectra (§2.4).
* `Papers.arxiv_2305_05953.measureProb_phaseShiftState`: invariance of computational-basis
  measurement probabilities under relative phase shifts (§3.1).
* `Papers.arxiv_2305_05953.greyscale_qubit_count` and
  `Papers.arxiv_2305_05953.rgb_64_unused_states`: qubit-count and zero-padding identities for
  2-D grey-scale and 3-D RGB image encodings (§3.2, §4.5.2).
* `Papers.arxiv_2305_05953.exists_unitary_mulVec_ket` and
  `Papers.arxiv_2305_05953.exists_qubit_state_prep`: Viability of amplitude encoding — every
  unit vector is the image of `|0…0⟩` under some unitary matrix constructed by extending the
  vector to an orthonormal column basis (§3.3).
-/

public section

namespace Papers.arxiv_2305_05953

open Matrix Finset ZMod Cslib.Quantum
open scoped Real

/-! ### Section 2.1: Quantum Fourier Transform and Inverse QFT -/

/-- The `N`-point quantum Fourier transform over `ZMod N`, directly recalling
`Cslib.Quantum.qft` (§2.1.1, §2.1.3 of `arXiv:2305.05953`). -/
noncomputable abbrev qft (N : ℕ) [NeZero N] : Matrix.unitaryGroup (ZMod N) ℂ :=
  Cslib.Quantum.qft N

/-- The `N`-point inverse quantum Fourier transform `(qft N)⁻¹` over `ZMod N`
(§2.1.2, §2.1.3 of `arXiv:2305.05953`). -/
noncomputable def iqft (N : ℕ) [NeZero N] : Matrix.unitaryGroup (ZMod N) ℂ :=
  (qft N)⁻¹

/-- `qft N * iqft N = 1` (§2.1.2). -/
theorem qft_mul_iqft (N : ℕ) [NeZero N] : qft N * iqft N = 1 :=
  mul_inv_cancel (qft N)

/-- `iqft N * qft N = 1` (§2.1.2). -/
theorem iqft_mul_qft (N : ℕ) [NeZero N] : iqft N * qft N = 1 :=
  inv_mul_cancel (qft N)

/-- The matrix of `iqft N` is the conjugate transpose of `qft N`. -/
theorem coe_iqft (N : ℕ) [NeZero N] :
    (iqft N : Matrix (ZMod N) (ZMod N) ℂ) = star (qft N : Matrix (ZMod N) (ZMod N) ℂ) := by
  rfl

/-- Entries of `iqft N`: `(√N)⁻¹ * stdAddChar (-(j * k))`. -/
theorem iqft_apply (N : ℕ) [NeZero N] (j k : ZMod N) :
    (iqft N : Matrix (ZMod N) (ZMod N) ℂ) j k =
      ((Real.sqrt N)⁻¹ : ℝ) * ZMod.stdAddChar (-(j * k)) := by
  rw [coe_iqft, Matrix.star_apply, Cslib.Quantum.qft_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_comm k j]
  congr 1
  exact (AddChar.map_neg_eq_conj ZMod.stdAddChar (j * k)).symm

/-- Explicit exponential formula for the entries of `qft N` (§2.1.1, §2.1.3). -/
theorem qft_apply_eq_exp (N : ℕ) [NeZero N] (j k : ZMod N) :
    (qft N : Matrix (ZMod N) (ZMod N) ℂ) j k =
      Complex.exp (2 * π * Complex.I * j.val * k.val / N) / Real.sqrt N :=
  Cslib.Quantum.qft_apply_eq_exp j k

/-- Explicit exponential formula for the entries of `iqft N`:
`exp(-2πi · j k / N) / √N` (§2.1.2). -/
theorem iqft_apply_eq_exp (N : ℕ) [NeZero N] (j k : ZMod N) :
    (iqft N : Matrix (ZMod N) (ZMod N) ℂ) j k =
      Complex.exp (-(2 * π * Complex.I * j.val * k.val / N)) / Real.sqrt N := by
  rw [coe_iqft, Matrix.star_apply, qft_apply_eq_exp]
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

/-- Basis-state action of `qft N`: `QFT |x⟩ = (1 / √N) ∑_k exp(2πi x k / N) |k⟩` (§2.1.1). -/
theorem qft_ket_apply (N : ℕ) [NeZero N] (x k : ZMod N) :
    (unitaryEquiv (qft N) (ket x)).ofLp k =
      Complex.exp (2 * π * Complex.I * x.val * k.val / N) / Real.sqrt N := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    qft_apply_eq_exp]
  congr 2
  ring

/-- Basis-state action of `iqft N`: `IQFT |k⟩ = (1 / √N) ∑_x exp(-2πi k x / N) |x⟩` (§2.1.2). -/
theorem iqft_ket_apply (N : ℕ) [NeZero N] (k x : ZMod N) :
    (unitaryEquiv (iqft N) (ket k)).ofLp x =
      Complex.exp (-(2 * π * Complex.I * k.val * x.val / N)) / Real.sqrt N := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    iqft_apply_eq_exp]
  congr 2
  ring

/-- `qft N` acts on amplitude vectors as `√N` times the inverse discrete Fourier transform `𝓕⁻`
(§2.1.3, §4.3.1.2), directly recalling `Cslib.Quantum.qft_mulVec`. -/
theorem qft_mulVec_eq_sqrt_smul_invDFT (N : ℕ) [NeZero N] (v : ZMod N → ℂ) :
    (qft N : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ v = (Real.sqrt N : ℂ) • 𝓕⁻ v :=
  Cslib.Quantum.qft_mulVec v

/-- `iqft N` acts on amplitude vectors as `(√N)⁻¹` times Mathlib's discrete Fourier transform `𝓕`
(§2.1.3, §4.3.1.2). -/
theorem iqft_mulVec_eq_inv_sqrt_smul_dft (N : ℕ) [NeZero N] (v : ZMod N → ℂ) :
    (iqft N : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ v = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • 𝓕 v := by
  ext k
  rw [Pi.smul_apply, ZMod.dft_apply, mulVec, dotProduct, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [iqft_apply, mul_comm k j, smul_eq_mul, mul_assoc]

/-- Action of `unitaryEquiv (qft N)` on `EuclideanSpace` vectors via `𝓕⁻`. -/
theorem unitaryEquiv_qft_apply (N : ℕ) [NeZero N] (v : EuclideanSpace ℂ (ZMod N)) :
    (unitaryEquiv (qft N) v).ofLp = (Real.sqrt N : ℂ) • 𝓕⁻ v.ofLp :=
  qft_mulVec_eq_sqrt_smul_invDFT N v.ofLp

/-- Action of `unitaryEquiv (iqft N)` on `EuclideanSpace` vectors via `𝓕`. -/
theorem unitaryEquiv_iqft_apply (N : ℕ) [NeZero N] (v : EuclideanSpace ℂ (ZMod N)) :
    (unitaryEquiv (iqft N) v).ofLp = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • 𝓕 v.ofLp :=
  iqft_mulVec_eq_inv_sqrt_smul_dft N v.ofLp

/-- Parseval scaling of the unnormalized DFT: `‖𝓕 v‖₂ = √N * ‖v‖₂`. -/
theorem norm_dft_eq_sqrt_mul_norm (N : ℕ) [NeZero N] (v : EuclideanSpace ℂ (ZMod N)) :
    ‖WithLp.toLp 2 (𝓕 v.ofLp)‖ = Real.sqrt N * ‖v‖ := by
  have hnorm : ‖unitaryEquiv (iqft N) v‖ = ‖v‖ := (unitaryEquiv (iqft N)).norm_map v
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have heq : unitaryEquiv (iqft N) v =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (𝓕 v.ofLp) := by
    ext k
    exact congrFun (unitaryEquiv_iqft_apply N v) k
  rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)] at hnorm
  calc
    ‖WithLp.toLp 2 (𝓕 v.ofLp)‖
      = Real.sqrt N * ((Real.sqrt N)⁻¹ * ‖WithLp.toLp 2 (𝓕 v.ofLp)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    _ = Real.sqrt N * ‖v‖ := by rw [hnorm]

/-- Parseval scaling of the classical IDFT: `‖𝓕⁻ v‖₂ = (√N)⁻¹ * ‖v‖₂`. -/
theorem norm_invDFT_eq_inv_sqrt_mul_norm (N : ℕ) [NeZero N] (v : EuclideanSpace ℂ (ZMod N)) :
    ‖WithLp.toLp 2 (𝓕⁻ v.ofLp)‖ = (Real.sqrt N)⁻¹ * ‖v‖ := by
  have hnorm : ‖unitaryEquiv (qft N) v‖ = ‖v‖ := (unitaryEquiv (qft N)).norm_map v
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have heq : unitaryEquiv (qft N) v =
      (Real.sqrt N : ℂ) • WithLp.toLp 2 (𝓕⁻ v.ofLp) := by
    ext k
    exact congrFun (unitaryEquiv_qft_apply N v) k
  rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le] at hnorm
  calc
    ‖WithLp.toLp 2 (𝓕⁻ v.ofLp)‖
      = (Real.sqrt N)⁻¹ * (Real.sqrt N * ‖WithLp.toLp 2 (𝓕⁻ v.ofLp)‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    _ = (Real.sqrt N)⁻¹ * ‖v‖ := by rw [hnorm]

/-! ### Section 3.1: Normalization, Zero-Padding, and Phase Invariance -/

/-- $\ell^2$-normalization of a state vector `v ↦ ‖v‖⁻¹ • v` (§3.1). -/
noncomputable def normalizeState {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- Formula for `normalizeState` as scalar multiplication by `‖v‖⁻¹`. -/
theorem normalizeState_eq_smul {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    normalizeState v = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  rfl

/-- Normalized nonzero states have unit Euclidean norm (§3.1). -/
theorem norm_normalizeState {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    ‖normalizeState v‖ = 1 := by
  rw [normalizeState, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Multiplying the normalized state by `‖v‖` recovers the original vector (§3.1). -/
theorem recover_of_normalizeState {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    (‖v‖ : ℂ) • normalizeState v = v := by
  rw [normalizeState, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), Complex.ofReal_one, one_smul]

/-- For a unit state `v`, `IQFT v` equals the $\ell^2$-normalized classical DFT of `v`
(§4.3.1.2, line 251). -/
theorem iqft_eq_normalize_dft (N : ℕ) [NeZero N] {v : EuclideanSpace ℂ (ZMod N)} (hv : ‖v‖ = 1) :
    unitaryEquiv (iqft N) v = normalizeState (WithLp.toLp 2 (𝓕 v.ofLp)) := by
  ext k
  rw [unitaryEquiv_iqft_apply, normalizeState, norm_dft_eq_sqrt_mul_norm, hv, mul_one]
  rfl

/-- As a corollary, for a unit state `v`, `QFT v` equals the $\ell^2$-normalized classical IDFT of
`v` (§4.3.1.2, line 251). -/
theorem qft_eq_normalize_invDFT (N : ℕ) [NeZero N] {v : EuclideanSpace ℂ (ZMod N)}
    (hv : ‖v‖ = 1) :
    unitaryEquiv (qft N) v = normalizeState (WithLp.toLp 2 (𝓕⁻ v.ofLp)) := by
  ext k
  rw [unitaryEquiv_qft_apply, normalizeState, norm_invDFT_eq_inv_sqrt_mul_norm, hv, mul_one,
    inv_inv]
  rfl

/-- Zero-padding a signal of length `L` into a register of length `N` (§3.1). -/
noncomputable def zeroPadFin {L : ℕ} (N : ℕ) (x : EuclideanSpace ℂ (Fin L)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ if h : i.val < L then x.ofLp ⟨i.val, h⟩ else 0

/-- Extracting the first `L` coordinates of `zeroPadFin` recovers the original signal (§3.1). -/
theorem zeroPadFin_castLE {L N : ℕ} (hLN : L ≤ N) (x : EuclideanSpace ℂ (Fin L)) (i : Fin L) :
    (zeroPadFin N x).ofLp (Fin.castLE hLN i) = x.ofLp i := by
  simp [zeroPadFin, i.isLt]

/-- Coordinates at or beyond `L` in `zeroPadFin` are zero (§3.1). -/
theorem zeroPadFin_of_ge {L N : ℕ} (x : EuclideanSpace ℂ (Fin L)) {i : Fin N}
    (hi : L ≤ i.val) : (zeroPadFin N x).ofLp i = 0 := by
  simp [zeroPadFin, not_lt.mpr hi]

/-- Zero-padding preserves the Euclidean norm of the signal when `L ≤ N` (§3.1). -/
theorem norm_zeroPadFin {L N : ℕ} (hLN : L ≤ N) (x : EuclideanSpace ℂ (Fin L)) :
    ‖zeroPadFin N x‖ = ‖x‖ := by
  have hsq : ‖zeroPadFin N x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsub : (univ.image (Fin.castLE hLN) : Finset (Fin N)) ⊆ univ := subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hLN h)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [zeroPadFin_castLE hLN x i]
    · intro j _ hj
      have hge : L ≤ j.val := by
        by_contra hlt
        exact hj (Finset.mem_image.mpr ⟨⟨j.val, not_le.mp hlt⟩, mem_univ _, Fin.ext rfl⟩)
      rw [zeroPadFin_of_ge x hge, norm_zero, zero_pow two_ne_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Relative phase modulation: multiplies basis amplitude `j` by `exp(i · θ j)` (§3.1). -/
noncomputable def phaseShiftState {ι : Type*} (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j ↦ Complex.exp (θ j * Complex.I) * ψ.ofLp j

/-- Relative phase differences between computational basis states leave all computational-basis
measurement probabilities invariant (§3.1, line 86). -/
theorem measureProb_phaseShiftState {ι : Type*} (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι)
    (S : Finset ι) :
    measureProb (phaseShiftState θ ψ) S = measureProb ψ S := by
  refine sum_congr rfl fun j _ ↦ ?_
  change ‖Complex.exp (θ j * Complex.I) * ψ.ofLp j‖ ^ 2 = ‖ψ.ofLp j‖ ^ 2
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Relative phase modulation preserves Euclidean norm (§3.1). -/
theorem norm_phaseShiftState {ι : Type*} [Fintype ι] (θ : ι → ℝ) (ψ : EuclideanSpace ℂ ι) :
    ‖phaseShiftState θ ψ‖ = ‖ψ‖ := by
  have hsq : ‖phaseShiftState θ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← measureProb_univ, ← measureProb_univ]
    exact measureProb_phaseShiftState θ ψ univ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### Section 2.4: Conjugate Symmetry of Real Signals under DFT / IQFT -/

/-- Lift a real-valued vector to a complex-valued vector. -/
noncomputable def ofRealVec {ι : Type*} (x : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j ↦ (x j : ℂ)

/-- Entry formula for `ofRealVec`. -/
@[simp] theorem ofRealVec_apply {ι : Type*} (x : ι → ℝ) (j : ι) :
    (ofRealVec x).ofLp j = (x j : ℂ) := by
  rfl

/-- The DC component `k = 0` of the DFT of any vector is the sum of its entries (§2.4). -/
theorem dft_real_dc (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    𝓕 (ofRealVec x).ofLp 0 = ((∑ j : ZMod N, x j : ℝ) : ℂ) := by
  rw [ZMod.dft_apply_zero, Complex.ofReal_sum]
  rfl

/-- Conjugate (Hermitian) symmetry of the DFT of a real signal: `(𝓕 x)(-k) = conj ((𝓕 x)(k))`
(§2.4, line 76). -/
theorem dft_real_conj_symm (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (ofRealVec x).ofLp (-k) = star (𝓕 (ofRealVec x).ofLp k) := by
  simp only [ZMod.dft_apply, ofRealVec_apply, smul_eq_mul, star_sum, star_mul']
  refine sum_congr rfl fun j _ ↦ ?_
  have hchar : ZMod.stdAddChar (-(j * -k)) = star (ZMod.stdAddChar (-(j * k))) := by
    rw [mul_neg, neg_neg, Complex.star_def, ← AddChar.map_neg_eq_conj, neg_neg]
  rw [hchar, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Conjugate symmetry of the IQFT of a real signal (§2.4, §4.3). -/
theorem iqft_real_conj_symm (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    (unitaryEquiv (iqft N) (ofRealVec x)).ofLp (-k) =
      star ((unitaryEquiv (iqft N) (ofRealVec x)).ofLp k) := by
  rw [unitaryEquiv_iqft_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    dft_real_conj_symm, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Magnitude symmetry of the IQFT of a real signal: `‖(IQFT x)(-k)‖ = ‖(IQFT x)(k)‖` (§2.4). -/
theorem iqft_real_norm_symm (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    ‖(unitaryEquiv (iqft N) (ofRealVec x)).ofLp (-k)‖ =
      ‖(unitaryEquiv (iqft N) (ofRealVec x)).ofLp k‖ := by
  rw [iqft_real_conj_symm, norm_star]

/-- Conversely, if a frequency-domain vector `Y` is conjugate-symmetric (`Y(-k) = conj (Y k)`),
then its QFT is real-valued (every coordinate has zero imaginary part; §2.4, §4.3). -/
theorem qft_real_of_conj_symm (N : ℕ) [NeZero N] {Y : EuclideanSpace ℂ (ZMod N)}
    (hY : ∀ k : ZMod N, Y.ofLp (-k) = star (Y.ofLp k)) (j : ZMod N) :
    ((unitaryEquiv (qft N) Y).ofLp j).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star ((unitaryEquiv (qft N) Y).ofLp j) = (unitaryEquiv (qft N) Y).ofLp j
  rw [unitaryEquiv_qft_apply, Pi.smul_apply, ZMod.invDFT_apply, smul_eq_mul, smul_eq_mul,
    star_mul', star_mul', star_sum]
  simp only [Complex.star_def, Complex.conj_ofReal, map_inv₀, map_natCast]
  congr 2
  refine (sum_congr rfl fun k _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k ↦ ZMod.stdAddChar (k * j) • Y.ofLp k))
  simp only [Equiv.neg_apply, smul_eq_mul, hY k, neg_mul, AddChar.map_neg_eq_conj,
    Complex.star_def, map_mul]

/-! ### Section 3.2: Row-Major 2-D and 3-D Image Encoding -/

/-- Row-major flattening equivalence `Fin M × Fin K ≃ Fin (M * K)` (§3.2). -/
public def rowMajorEquiv (M K : ℕ) : Fin M × Fin K ≃ Fin (M * K) :=
  finProdFinEquiv

/-- Encode a 2-D image matrix into a 1-D amplitude vector in row-major order (§3.2). -/
noncomputable def encodeMatrixRowMajor {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) :
    EuclideanSpace ℂ (Fin (M * K)) :=
  WithLp.toLp 2 fun idx ↦ A ((rowMajorEquiv M K).symm idx).1 ((rowMajorEquiv M K).symm idx).2

/-- Entry formula for `encodeMatrixRowMajor` (§3.2). -/
theorem encodeMatrixRowMajor_apply {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ)
    (r : Fin M) (c : Fin K) :
    (encodeMatrixRowMajor A).ofLp (rowMajorEquiv M K (r, c)) = A r c := by
  simp [encodeMatrixRowMajor]

/-- The squared Euclidean norm of the row-major flattened image equals the squared Frobenius norm
of the matrix (§3.2). -/
theorem norm_sq_encodeMatrixRowMajor {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) :
    ‖encodeMatrixRowMajor A‖ ^ 2 = ∑ r : Fin M, ∑ c : Fin K, ‖A r c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [← (rowMajorEquiv M K).sum_comp]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [encodeMatrixRowMajor_apply]

/-- A `2^n × 2^n` grey-scale image requires `2 * n` qubits (`(2^n) * (2^n) = 2^(2*n)`) (§3.2). -/
theorem greyscale_qubit_count (n : ℕ) : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by
  rw [← pow_add, two_mul]

/-- A `64 × 64 × 3` RGB image has `12288` entries, leaving `2^14 - 12288 = 4096` unused basis
states on `14` qubits (§4.5.2, line 423). -/
theorem rgb_64_unused_states : 2 ^ 14 - 64 * 64 * 3 = 4096 := by
  norm_num

/-! ### Section 3.3: Viability of Arbitrary Normalized State Encoding -/

/-- **Viability of Amplitude Encoding (§3.3 of `arXiv:2305.05953`)**:
For any finite computational basis `ι`, distinguished initial basis state `i₀ : ι`, and any unit
vector `ψ : EuclideanSpace ℂ ι` (`‖ψ‖ = 1`), there exists a unitary matrix
`S : Matrix.unitaryGroup ι ℂ` mapping `|i₀⟩` to `ψ`.

The proof follows §3.3 directly: place `ψ` as column `i₀` of `S` and extend `{ψ}` to an
orthonormal basis of `EuclideanSpace ℂ ι`, whose vectors form the remaining orthonormal columns
of `S`, yielding `S† S = I` and `S S† = I`. -/
theorem exists_unitary_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    ∃ S : Matrix.unitaryGroup ι ℂ, unitaryEquiv S (ket i₀) = ψ := by
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  have horth : Orthonormal ℂ (({i₀} : Set ι).domRestrict (fun _ : ι ↦ ψ)) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : (⟨a, ha⟩ : ({i₀} : Set ι)) = ⟨b, hb⟩ :=
      Subtype.ext ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
    simp [hab, inner_self_eq_norm_sq_to_K, hψ]
  obtain ⟨b, hb⟩ :=
    horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let S : Matrix ι ι ℂ := Matrix.of fun i j ↦ (b j).ofLp i
  have hS_unitary : S ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    exact b.orthonormal
  refine ⟨⟨S, hS_unitary⟩, ?_⟩
  ext i
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, S,
    Matrix.of_apply]
  rw [hb i₀ (Set.mem_singleton i₀)]

/-- **Viability on `n` qubits (§3.3)**: any unit `n`-qubit state `ψ : Qubits n` is prepared from
`|00…0⟩` by a unitary operator `S : Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem exists_qubit_state_prep (n : ℕ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    ∃ S : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      unitaryEquiv S (ket (fun _ : Fin n ↦ false)) = ψ :=
  exists_unitary_mulVec_ket (fun _ : Fin n ↦ false) ψ hψ

end Papers.arxiv_2305_05953
