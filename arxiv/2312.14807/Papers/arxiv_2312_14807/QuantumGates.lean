module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.RiemannSphere
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2312_14807.Defs
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Qubits, Density Operators, Quantum Logic Gates, and No-Cloning

This module formalizes Section 2.1, the elementary-gate and no-cloning results of Section 2.2, and
the circuit-gate definitions of Figure 5 (`\label{fig:circ}`) in *The Geometry of Quantum
Computing* (`arXiv:2312.14807v1`) under standard Lean axioms (the multi-qubit gate universality
theorem of Section 2.2 is proved in `Papers.arxiv-2312.14807.UniversalGates`):

1. **Qubits, Bloch sphere, and projective/Riemann rays** (`QU-comp.tex` §2.1, eqs. `\label{qubit}`
   and `\label{phase-eq}`, Fig. `\label{bloch}`): computational-basis expansion and
   orthonormality of `ket0` and `ket1`, unit norm and poles of `blochState`, global-phase
   invariance in `ℙ ℂ QubitSpace`, surjectivity of `blochState` and `blochVector` onto $S^2$ and
   `ℙ ℂ QubitSpace`, and canonical bridges to `TauCeti.pauli`, `TauCeti.pauliRotation`
   (`U(2) → SO(3)`), `Complex.stereographicProj`, and `Complex.stereographicInv`.
2. **Multi-qubit registers and entanglement** (`QU-comp.tex` §2.1, eqs. `\label{basis}` and
   `\label{nbasis}`): linear isomorphism `nQubitTensorEquiv` between `NQubitTensor n` and
   `NQubitSpace n`, equivalence of tensor and coordinate entanglement, and entanglement of the
   two-qubit Bell state `bellState`.
3. **Density operators and density matrices** (`QU-comp.tex` §2.1, eq. `\label{rho-mixed}`):
   `QuantumInformation.IsDensityOperator` for pure (`InnerProductSpace.rankOne`) and finite
   ensemble operators, idempotent-iff-pure characterization, the basis bridge
   `isDensityOperator_iff_toMatrix_isDensityMatrix` to `Matrix.IsDensityMatrix`, and explicit
   $2 \times 2$ computational-basis matrices for pure and diagonal mixed 1-qubit states.
4. **Elementary quantum logic gates** (`QU-comp.tex` §2.2, §4, Figs. `\label{qgates}`,
   `\label{cnot}`, `\label{ccnot}`, `\label{fig:circ}`): unitarity of Pauli `pauliX`,
   `QuantumInformation.pauliYMat`, `pauliZ`, `hadamardMat`, `sGateMat`, `tGateMat`, `rxGateMat`,
   `czMat`, `cnotMat`, and `toffoliMat`, bridges via `QuantumInformation.singleQubitSpaceEquiv`,
   Pauli `Z`/`X` eigenbases, classical bit-copy and `NAND` via Toffoli,
   `fig5_caption_s_t_counterexample`, and `elementaryGateSubgroup`.
5. **No-cloning theorem** (`QU-comp.tex` §2.2, Theorem 2.2): nonexistence of a linear isometry or
   unitary operator on $\mathcal{H} \otimes \mathcal{H}$ cloning arbitrary unit states up to a
   state-dependent phase $e^{i\alpha(\phi, B)}$.

## Main declarations

* `Papers.«arxiv-2312.14807».norm_blochState`, `blochState_projectivization_eq`,
  `exists_smul_blochState_of_ne_zero`, `exists_blochState_projectivization`
* `Papers.«arxiv-2312.14807».toMatrix_pureDensityOp_eq_half_one_add_pauli`,
  `blochVector_toEuclideanLin_unitary`, `stereographicProj_blochVector`
* `Papers.«arxiv-2312.14807».nQubitTensorEquiv`, `bellState`, `isEntangled_bellState`
* `Papers.«arxiv-2312.14807».isDensityOperator_ensembleDensityOp`,
  `isDensityOperator_idempotent_iff_pure`, `isPositive_iff_toMatrix_posSemidef`,
  `isDensityOperator_iff_toMatrix_isDensityMatrix`, `toMatrix_pureDensityOp_qubit`,
  `toMatrix_mixedEnsemble_qubit`
* `Papers.«arxiv-2312.14807».pauliX_mem_unitaryGroup`, `pauliYMat_mem_unitaryGroup`,
  `pauliZ_mem_unitaryGroup`, `singleQubitSpaceEquiv_pauli_gates`, `hadamardMat_mem_unitaryGroup`,
  `sGateMat`, `tGateMat`, `rxGateMat`, `czMat`, `cnotMat_mem_unitaryGroup`,
  `toffoliMat_mem_unitaryGroup`, `toffoliMat_copy`, `toffoliMat_nand`,
  `fig5_caption_s_t_counterexample`
* `Papers.«arxiv-2312.14807».no_cloning_of_orthonormal_blank`, `no_cloning_of_orthonormal`,
  `no_cloning_blank`, `no_cloning`, `no_cloning_qubitSpace`, `elementaryGateSubgroup`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §2 (`\label{overview-sec}`),
  §2.1 (`\label{qbit-sec}`, eqs. `\label{qubit}`, `\label{phase-eq}`, `\label{basis}`,
  `\label{nbasis}`, `\label{rho-mixed}`), §2.2 (`\label{qlog-sec}`, Theorem 2.2), and §4
  (Figure 5 `\label{fig:circ}`). See `README.md#formalization-notes` for notes on the mixed
  ensemble display and Figure 5 caption conventions.
-/

public section

namespace Papers.arxiv_2312_14807

open scoped ComplexOrder TensorProduct BigOperators Matrix LinearAlgebra.Projectivization

/-! ### Section 2.1: Qubits, Bloch Sphere, and Projective Rays -/

private lemma norm_exp_I_mul (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_arg_mul_norm (z : ℂ) :
    Complex.exp (Complex.I * z.arg) * (‖z‖ : ℂ) = z := by
  rw [mul_comm Complex.I, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- Computational basis states `ket0` and `ket1` are orthogonal. -/
theorem inner_ket0_ket1 : inner ℂ ket0 ket1 = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp

/-- Computational basis states `ket1` and `ket0` are orthogonal. -/
theorem inner_ket1_ket0 : inner ℂ ket1 ket0 = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp

/-- Squared norm of a 1-qubit state in terms of its computational-basis amplitudes. -/
theorem qubit_norm_sq (ψ : QubitSpace) : ‖ψ‖ ^ 2 = ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Every Bloch-sphere state `blochState γ θ φ` has unit norm in `QubitSpace`. -/
@[simp]
theorem norm_blochState (γ θ φ : ℝ) : ‖blochState γ θ φ‖ = 1 := by
  have hsq : ‖blochState γ θ φ‖ ^ 2 = 1 := by
    rw [qubit_norm_sq, blochState_apply_zero, blochState_apply_one, norm_mul, norm_mul, norm_mul,
      norm_exp_I_mul, norm_exp_I_mul, one_mul, one_mul, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (blochState γ θ φ)]

/-- Every Bloch-sphere state `blochState γ θ φ` is nonzero. -/
theorem blochState_ne_zero (γ θ φ : ℝ) : blochState γ θ φ ≠ 0 := fun h ↦ by
  have h1 : ‖blochState γ θ φ‖ = 1 := norm_blochState γ θ φ
  rw [h, norm_zero] at h1; exact zero_ne_one h1

/-- At `γ = 0, θ = 0`, `blochState` equals the north-pole basis state `ket0`. -/
@[simp]
theorem blochState_northPole (φ : ℝ) : blochState 0 0 φ = ket0 := by ext i; fin_cases i <;> simp

/-- At `γ = 0, θ = π, φ = 0`, `blochState` equals the south-pole basis state `ket1`. -/
@[simp]
theorem blochState_southPole : blochState 0 Real.pi 0 = ket1 := by ext i; fin_cases i <;> simp

/-- Global phase invariance of `blochState`: `blochState γ θ φ` and `blochState 0 θ φ` define the
same ray in the complex projective line `ℙ ℂ QubitSpace`. -/
theorem blochState_projectivization_eq (γ θ φ : ℝ) :
    Projectivization.mk ℂ (blochState γ θ φ) (blochState_ne_zero γ θ φ) =
      Projectivization.mk ℂ (blochState 0 θ φ) (blochState_ne_zero 0 θ φ) := by
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨Complex.exp (Complex.I * γ), by ext i; fin_cases i <;> simp⟩

/-- Every unit vector in `QubitSpace` admits a Bloch-sphere parametrization `blochState γ θ φ`
with polar angle `θ ∈ [0, π]`. -/
theorem exists_blochState_of_norm_eq_one {ψ : QubitSpace} (hψ : ‖ψ‖ = 1) :
    ∃ (γ θ φ : ℝ), θ ∈ Set.Icc 0 Real.pi ∧ ψ = blochState γ θ φ := by
  have hsq : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by rw [← qubit_norm_sq, hψ, one_pow]
  have h1_le : ‖ψ 1‖ ≤ 1 := by nlinarith [sq_nonneg ‖ψ 0‖, norm_nonneg (ψ 1)]
  let θ : ℝ := 2 * Real.arcsin ‖ψ 1‖
  let γ : ℝ := (ψ 0).arg
  let φ : ℝ := (ψ 1).arg - (ψ 0).arg
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.arcsin_nonneg.mpr (norm_nonneg (ψ 1))],
      by linarith [Real.arcsin_le_pi_div_two ‖ψ 1‖]⟩
  refine ⟨γ, θ, φ, hθ_mem, ?_⟩
  have hθ2 : θ / 2 = Real.arcsin ‖ψ 1‖ := by ring
  have hsin : Real.sin (θ / 2) = ‖ψ 1‖ := by
    rw [hθ2, Real.sin_arcsin (by linarith [norm_nonneg (ψ 1)]) h1_le]
  have hcos : Real.cos (θ / 2) = ‖ψ 0‖ := by
    rw [hθ2, Real.cos_arcsin, show 1 - ‖ψ 1‖ ^ 2 = ‖ψ 0‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg (ψ 0))]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, blochState_apply_zero, hcos]
    exact (exp_I_mul_arg_mul_norm (ψ 0)).symm
  · simp only [Fin.mk_one, Fin.isValue, blochState_apply_one, hsin]
    rw [← mul_assoc, ← Complex.exp_add,
      show Complex.I * ↑γ + Complex.I * ↑φ = Complex.I * ↑(ψ 1).arg by
        simp only [γ, φ, Complex.ofReal_sub]; ring]
    exact (exp_I_mul_arg_mul_norm (ψ 1)).symm

/-- Every nonzero vector `ψ : QubitSpace` is a nonzero complex scalar multiple of a phase-reduced
Bloch state `blochState 0 θ φ` with `θ ∈ [0, π]`. -/
theorem exists_smul_blochState_of_ne_zero {ψ : QubitSpace} (hψ : ψ ≠ 0) :
    ∃ (c : ℂ) (θ φ : ℝ), c ≠ 0 ∧ θ ∈ Set.Icc 0 Real.pi ∧ ψ = c • blochState 0 θ φ := by
  have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  let u : QubitSpace := ((‖ψ‖ : ℂ)⁻¹) • ψ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ψ),
      inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨γ, θ, φ, hθ, hu_eq⟩ := exists_blochState_of_norm_eq_one hu_norm
  refine ⟨(‖ψ‖ : ℂ) * Complex.exp (Complex.I * γ), θ, φ,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hnorm_pos.ne') (Complex.exp_ne_zero _), hθ, ?_⟩
  calc ψ = (‖ψ‖ : ℂ) • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
    _ = (‖ψ‖ : ℂ) • blochState γ θ φ := by rw [hu_eq]
    _ = ((‖ψ‖ : ℂ) * Complex.exp (Complex.I * γ)) • blochState 0 θ φ := by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.smul_apply, blochState_apply_zero,
            blochState_apply_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
            smul_eq_mul] <;> ring

/-- Surjectivity of the phase-reduced Bloch parametrization `blochState 0 θ φ` (`θ ∈ [0, π]`) onto
the projective state space `ℙ ℂ QubitSpace`. -/
theorem exists_blochState_projectivization (p : ℙ ℂ QubitSpace) :
    ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ : ℝ,
      Projectivization.mk ℂ (blochState 0 θ φ) (blochState_ne_zero 0 θ φ) = p := by
  induction p using Projectivization.ind with
  | h ψ hψ =>
    obtain ⟨c, θ, φ, hc, hθ, hψ_eq⟩ := exists_smul_blochState_of_ne_zero hψ
    exact ⟨θ, hθ, φ, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨c⁻¹, by rw [hψ_eq, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩⟩

/-- Bloch vector $(x, y, z) \in \mathbb{R}^3$ associated to a 1-qubit state `ψ : QubitSpace`,
given by $(2\,\mathrm{Re}(\overline{\psi_0}\psi_1),\, 2\,\mathrm{Im}(\overline{\psi_0}\psi_1),\,
|\psi_0|^2 - |\psi_1|^2)$. -/
noncomputable def blochVector (ψ : QubitSpace) : Fin 3 → ℝ :=
  ![2 * (starRingEnd ℂ (ψ 0) * ψ 1).re,
    2 * (starRingEnd ℂ (ψ 0) * ψ 1).im,
    ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2]

lemma blochVector_def (ψ : QubitSpace) :
    blochVector ψ =
      ![2 * (starRingEnd ℂ (ψ 0) * ψ 1).re,
        2 * (starRingEnd ℂ (ψ 0) * ψ 1).im,
        ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2] := by rfl

@[simp]
lemma blochVector_zero (ψ : QubitSpace) :
    blochVector ψ 0 = 2 * (starRingEnd ℂ (ψ 0) * ψ 1).re := by rfl

@[simp]
lemma blochVector_one (ψ : QubitSpace) :
    blochVector ψ 1 = 2 * (starRingEnd ℂ (ψ 0) * ψ 1).im := by rfl

@[simp]
lemma blochVector_two (ψ : QubitSpace) :
    blochVector ψ 2 = ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2 := by rfl

/-- Global-phase invariance of the Bloch vector map `ψ ↦ blochVector ψ`. -/
theorem blochVector_smul_phase (γ : ℝ) (ψ : QubitSpace) :
    blochVector (Complex.exp (Complex.I * γ) • ψ) = blochVector ψ := by
  have hunit : starRingEnd ℂ (Complex.exp (Complex.I * γ)) * Complex.exp (Complex.I * γ) = 1 := by
    rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_exp_I_mul, one_pow, Complex.ofReal_one]
  have hprod :
      starRingEnd ℂ ((Complex.exp (Complex.I * γ) • ψ) 0) *
          (Complex.exp (Complex.I * γ) • ψ) 1 =
        starRingEnd ℂ (ψ 0) * ψ 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
    calc
      (starRingEnd ℂ (Complex.exp (Complex.I * γ)) * starRingEnd ℂ (ψ 0)) *
          (Complex.exp (Complex.I * γ) * ψ 1)
        = (starRingEnd ℂ (Complex.exp (Complex.I * γ)) * Complex.exp (Complex.I * γ)) *
            (starRingEnd ℂ (ψ 0) * ψ 1) := by ring
      _ = starRingEnd ℂ (ψ 0) * ψ 1 := by rw [hunit, one_mul]
  ext i; fin_cases i
  · change blochVector (Complex.exp (Complex.I * γ) • ψ) 0 = blochVector ψ 0
    simp only [blochVector_zero, hprod]
  · change blochVector (Complex.exp (Complex.I * γ) • ψ) 1 = blochVector ψ 1
    simp only [blochVector_one, hprod]
  · change blochVector (Complex.exp (Complex.I * γ) • ψ) 2 = blochVector ψ 2
    simp only [blochVector_two, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_exp_I_mul, one_mul]

/-- Explicit spherical coordinates $(\sin\theta\cos\varphi, \sin\theta\sin\varphi, \cos\theta)$
of `blochState γ θ φ` on the Bloch sphere $S^2 \subset \mathbb{R}^3$. -/
theorem blochVector_blochState (γ θ φ : ℝ) :
    blochVector (blochState γ θ φ) =
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  have hphase : blochState γ θ φ = Complex.exp (Complex.I * γ) • blochState 0 θ φ := by
    ext i; fin_cases i <;> simp
  rw [hphase, blochVector_smul_phase]
  have hprod :
      starRingEnd ℂ (blochState 0 θ φ 0) * blochState 0 θ φ 1 =
        ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * φ) := by
    simp only [blochState_apply_zero, blochState_apply_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, Complex.conj_ofReal]
    push_cast; ring
  have hcos_sin :
      2 * (Real.cos (θ / 2) * Real.sin (θ / 2)) = Real.sin θ := by
    calc
      2 * (Real.cos (θ / 2) * Real.sin (θ / 2)) =
          2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by ring
      _ = Real.sin (2 * (θ / 2)) := (Real.sin_two_mul (θ / 2)).symm
      _ = Real.sin θ := by ring_nf
  have hcos_sq :
      Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h2 : Real.cos (2 * (θ / 2)) = 2 * Real.cos (θ / 2) ^ 2 - 1 := Real.cos_two_mul (θ / 2)
    have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    linarith [h2, h1, hθ ▸ h2]
  have hexp_re : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hexp_im : (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  ext i; fin_cases i
  · change blochVector (blochState 0 θ φ) 0 = Real.sin θ * Real.cos φ
    rw [blochVector_zero, hprod, Complex.re_ofReal_mul, hexp_re, ← mul_assoc, hcos_sin]
  · change blochVector (blochState 0 θ φ) 1 = Real.sin θ * Real.sin φ
    rw [blochVector_one, hprod, Complex.im_ofReal_mul, hexp_im, ← mul_assoc, hcos_sin]
  · change blochVector (blochState 0 θ φ) 2 = Real.cos θ
    rw [blochVector_two, blochState_apply_zero, blochState_apply_one]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, norm_exp_I_mul, sq_abs, hcos_sq]

/-- North pole, south pole, and $+x / +y$ equatorial Bloch vectors of the Bloch sphere. -/
theorem blochVector_poles_and_equator :
    blochVector ket0 = ![0, 0, 1] ∧
      blochVector ket1 = ![0, 0, -1] ∧
      blochVector ketPlus = ![1, 0, 0] ∧
      blochVector (((Real.sqrt 2 : ℂ)⁻¹) • (ket0 + Complex.I • ket1)) = ![0, 1, 0] := by
  have hinv_eq : (Real.sqrt 2 : ℝ)⁻¹ = Real.sqrt 2 / 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; rw [sq]; exact h2.symm
  have hpi4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hketP : ketPlus = blochState 0 (Real.pi / 2) 0 := by
    ext i; fin_cases i <;>
      simp [ketPlus_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blochState_apply_zero,
        blochState_apply_one, hpi4, Real.cos_pi_div_four, Real.sin_pi_div_four, ← hinv_eq]
  have hketI :
      (((Real.sqrt 2 : ℂ)⁻¹) • (ket0 + Complex.I • ket1)) =
        blochState 0 (Real.pi / 2) (Real.pi / 2) := by
    ext i; fin_cases i
    · simp [blochState_apply_zero, hpi4, Real.cos_pi_div_four, ← hinv_eq]
    · simp [blochState_apply_one, hpi4, Real.sin_pi_div_four, ← hinv_eq,
        Complex.exp_pi_div_two_mul_I, mul_comm Complex.I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← blochState_northPole 0, blochVector_blochState]; ext i; fin_cases i <;> simp
  · rw [← blochState_southPole, blochVector_blochState]; ext i; fin_cases i <;> simp
  · rw [hketP, blochVector_blochState]; ext i; fin_cases i <;> simp
  · rw [hketI, blochVector_blochState]; ext i; fin_cases i <;> simp

/-- Every unit vector `ψ : QubitSpace` maps onto the unit sphere $S^2 \subset \mathbb{R}^3$. -/
theorem blochVector_mem_sphere {ψ : QubitSpace} (hψ : ‖ψ‖ = 1) :
    ∑ i : Fin 3, blochVector ψ i ^ 2 = 1 := by
  let z : ℂ := starRingEnd ℂ (ψ 0) * ψ 1
  have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖ψ 0‖ ^ 2 * ‖ψ 1‖ ^ 2 := by
    have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, ← sq, ← sq] at hns
    rw [hns]
    simp [z, mul_pow]
  have hsum : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by rw [← qubit_norm_sq, hψ, one_pow]
  rw [Fin.sum_univ_three]
  simp only [blochVector_zero, blochVector_one, blochVector_two]
  have hgoal : 4 * (z.re ^ 2 + z.im ^ 2) + (‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2) ^ 2 = 1 := by
    rw [hz_sq]; nlinarith [hsum]
  linear_combination hgoal

/-- Surjectivity of `blochVector ∘ blochState 0` onto the unit sphere $S^2 \subset \mathbb{R}^3$. -/
theorem exists_blochState_blochVector_eq {v : Fin 3 → ℝ} (hv : ∑ i : Fin 3, v i ^ 2 = 1) :
    ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ : ℝ, blochVector (blochState 0 θ φ) = v := by
  rw [Fin.sum_univ_three] at hv
  have hv2_sq : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv2_ge : -1 ≤ v 2 := by nlinarith
  have hv2_le : v 2 ≤ 1 := by nlinarith
  let θ : ℝ := Real.arccos (v 2)
  let w : ℂ := (v 0 : ℂ) + Complex.I * (v 1 : ℂ)
  let φ : ℝ := w.arg
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  refine ⟨θ, hθ, φ, ?_⟩
  rw [blochVector_blochState]
  have hcos : Real.cos θ = v 2 := Real.cos_arccos hv2_ge hv2_le
  have hw_sq : ‖w‖ ^ 2 = 1 - v 2 ^ 2 := by
    have hns : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, ← sq, ← sq] at hns
    have hre : w.re = v 0 := by simp [w]
    have him : w.im = v 1 := by simp [w]
    rw [hre, him] at hns
    linarith [hns, hv]
  have hsin : Real.sin θ = ‖w‖ := by
    rw [show θ = Real.arccos (v 2) from rfl, Real.sin_arccos, ← hw_sq,
      Real.sqrt_sq (norm_nonneg w)]
  have hx : Real.sin θ * Real.cos φ = v 0 := by
    rw [hsin]
    by_cases hw : w = 0
    · have hw0 : w.re = 0 := by rw [hw]; simp
      simp [w] at hw0
      simp [hw, hw0]
    · rw [show φ = w.arg from rfl, Complex.cos_arg hw, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
      simp [w]
  have hy : Real.sin θ * Real.sin φ = v 1 := by
    rw [hsin]
    by_cases hw : w = 0
    · have hw1 : w.im = 0 := by rw [hw]; simp
      simp [w] at hw1
      simp [hw, hw1]
    · rw [show φ = w.arg from rfl, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
      simp [w]
  ext i; fin_cases i
  · simpa using hx
  · simpa using hy
  · simpa using hcos

/-- Stereographic projection of the Bloch vector (`Complex.stereographicProj` and
`Complex.stereographicInv` from `PaperLib.Geometry.Complex.RiemannSphere`) recovers
$\overline{\psi_0 / \psi_1}$ away from the north pole $|0\rangle$. -/
theorem stereographicProj_blochVector {ψ : QubitSpace} (hψ : ‖ψ‖ = 1) (hψ1 : ψ 1 ≠ 0) :
    Complex.stereographicProj (blochVector ψ) = starRingEnd ℂ (ψ 0 / ψ 1) ∧
      Complex.stereographicInv (starRingEnd ℂ (ψ 0 / ψ 1)) = blochVector ψ := by
  have hsum : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by rw [← qubit_norm_sq, hψ, one_pow]
  have hdenR : ‖ψ 1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ1)
  have hproj : Complex.stereographicProj (blochVector ψ) = starRingEnd ℂ (ψ 0 / ψ 1) := by
    rw [Complex.stereographicProj_def, blochVector_zero, blochVector_one, blochVector_two]
    have hz : ((2 * (starRingEnd ℂ (ψ 0) * ψ 1).re : ℝ) : ℂ) +
        Complex.I * ((2 * (starRingEnd ℂ (ψ 0) * ψ 1).im : ℝ) : ℂ) =
        2 * (starRingEnd ℂ (ψ 0) * ψ 1) := by
      push_cast
      have h := Complex.re_add_im (starRingEnd ℂ (ψ 0) * ψ 1)
      linear_combination 2 * h
    have h1m : (1 : ℂ) - ((‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2 : ℝ) : ℂ) =
        2 * (ψ 1 * starRingEnd ℂ (ψ 1)) := by
      have hsub : 1 - (‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2) = 2 * ‖ψ 1‖ ^ 2 := by linarith
      have hsubC : (1 : ℂ) - ((‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2 : ℝ) : ℂ) =
          ((2 * ‖ψ 1‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hsub
      rw [hsubC, ← Complex.normSq_eq_norm_sq]; push_cast; rw [Complex.normSq_eq_conj_mul_self]; ring
    have hstar1 : starRingEnd ℂ (ψ 1) ≠ 0 := (map_ne_zero _).mpr hψ1
    rw [hz, h1m, map_div₀]
    field_simp [hψ1, hstar1]
  refine ⟨hproj, ?_⟩
  rw [← hproj]
  refine Complex.stereographicInv_stereographicProj ?_ ?_
  · have hs := blochVector_mem_sphere hψ
    rwa [Fin.sum_univ_three] at hs
  · rw [blochVector_two]; have hpos : 0 < ‖ψ 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr hψ1) 2; linarith

/-! ### Section 2.1: Multi-Qubit Tensor Equivalence and Bell-State Entanglement -/

private noncomputable def nQubitTensorBasis (n : ℕ) :
    Module.Basis (Fin n → Fin 2) ℂ (NQubitTensor n) :=
  Basis.piTensorProduct fun _ : Fin n ↦ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private lemma nQubitTensorToSpace_basis_apply (n : ℕ) (x : Fin n → Fin 2) :
    nQubitTensorToSpace n (nQubitTensorBasis n x) = nQubitBasis x := by
  ext y
  rw [nQubitTensorBasis, Basis.piTensorProduct_apply, nQubitTensorToSpace_tprod, nQubitBasis_apply]
  classical
  have hfactor : ∀ i : Fin n,
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis (x i) (y i) =
        if y i = x i then (1 : ℂ) else 0 := by
    intro i
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp_rw [hfactor]
  by_cases hxy : y = x
  · subst hxy
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Canonical linear equivalence $\bigotimes_{i : \mathrm{Fin}\,n} \mathbb{C}^2 \simeq_\mathbb{C}
\mathcal{H}_n$ identifying the $n$-fold tensor product `NQubitTensor n` with `NQubitSpace n`. -/
noncomputable def nQubitTensorEquiv (n : ℕ) : NQubitTensor n ≃ₗ[ℂ] NQubitSpace n :=
  LinearEquiv.ofLinearMap
    (nQubitTensorToSpace n)
    ((EuclideanSpace.basisFun (Fin n → Fin 2) ℂ).toBasis.constr ℂ (nQubitTensorBasis n))
    ((EuclideanSpace.basisFun (Fin n → Fin 2) ℂ).toBasis.ext fun x ↦ by
      simp [nQubitTensorToSpace_basis_apply, nQubitBasis_def, EuclideanSpace.basisFun_apply])
    ((nQubitTensorBasis n).ext fun x ↦ by
      have hbx : nQubitBasis x = (EuclideanSpace.basisFun (Fin n → Fin 2) ℂ).toBasis x := by
        rw [nQubitBasis_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      simp [nQubitTensorToSpace_basis_apply, hbx])

@[simp]
theorem nQubitTensorEquiv_toLinearMap (n : ℕ) :
    (nQubitTensorEquiv n).toLinearMap = nQubitTensorToSpace n := by rfl

@[simp]
theorem nQubitTensorEquiv_apply (n : ℕ) (ψ : NQubitTensor n) :
    nQubitTensorEquiv n ψ = nQubitTensorToSpace n ψ := by rfl

/-- Bijectivity of the canonical multilinear-lift map `nQubitTensorToSpace n`. -/
theorem bijective_nQubitTensorToSpace (n : ℕ) :
    Function.Bijective (nQubitTensorToSpace n) := by exact (nQubitTensorEquiv n).bijective

/-- A tensor state in `NQubitTensor n` is entangled if and only if its coordinate image in
`NQubitSpace n` is entangled. -/
theorem isEntangledTensor_iff_isEntangled {n : ℕ} (ψ : NQubitTensor n) :
    IsEntangledTensor ψ ↔ IsEntangled (nQubitTensorToSpace n ψ) := by
  rw [isEntangledTensor_iff, isEntangled_iff]; refine not_congr ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩; exact ⟨u, fun x ↦ nQubitTensorToSpace_tprod u x⟩
  · rintro ⟨u, hu⟩; refine ⟨u, (nQubitTensorEquiv n).injective ?_⟩; ext x
    rw [nQubitTensorEquiv_apply, nQubitTensorEquiv_apply, hu x, nQubitTensorToSpace_tprod]

/-- Pure product states are never entangled. -/
theorem not_isEntangled_tprod {n : ℕ} (u : Fin n → QubitSpace) :
    ¬ IsEntangled (nQubitTensorToSpace n (PiTensorProduct.tprod ℂ u)) := by
  rw [← isEntangledTensor_iff_isEntangled, isEntangledTensor_iff]; exact fun h ↦ h ⟨u, rfl⟩

/-- The maximally entangled 2-qubit Bell state
$\frac{1}{\sqrt{2}}(|00\rangle + |11\rangle) \in \mathcal{H}_2$. -/
noncomputable def bellState : NQubitSpace 2 :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (allZeroVec 2 + allOneVec 2)

theorem bellState_def :
    bellState = ((Real.sqrt 2 : ℂ)⁻¹) • (allZeroVec 2 + allOneVec 2) := by rfl

/-- The 2-qubit Bell state `bellState` has unit Euclidean norm. -/
@[simp]
theorem norm_bellState : ‖bellState‖ = 1 := by
  have hne : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1 := fun h ↦ by
    have := congr_fun h 0; simp at this
  have horth : inner ℂ (allZeroVec 2) (allOneVec 2) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, allZeroVec_def, allOneVec_def]
    simp [hne]
  have h0 : ‖allZeroVec 2‖ = 1 := by rw [allZeroVec_def, nQubitBasis_def, PiLp.norm_single]; simp
  have h1 : ‖allOneVec 2‖ = 1 := by rw [allOneVec_def, nQubitBasis_def, PiLp.norm_single]; simp
  have hsq : ‖allZeroVec 2 + allOneVec 2‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), horth, h0, h1]; norm_num
  have hnorm : ‖allZeroVec 2 + allOneVec 2‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [bellState_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), hnorm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- The 2-qubit Bell state `bellState` is entangled. -/
theorem isEntangled_bellState : IsEntangled bellState := by
  rw [isEntangled_iff]; rintro ⟨u, hu⟩
  have h00 := hu (fun _ ↦ 0); have h11 := hu (fun _ ↦ 1)
  have h01 := hu (fun i ↦ if i = 0 then 0 else 1)
  rw [Fin.prod_univ_two] at h00 h11 h01
  have hne01 : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1 := fun h ↦ by
    have := congr_fun h 0; simp at this
  have h01_0 : (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 2) else 1) ≠ fun _ ↦ 0 := fun h ↦ by
    have := congr_fun h 1; simp at this
  have h01_1 : (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 2) else 1) ≠ fun _ ↦ 1 := fun h ↦ by
    have := congr_fun h 0; simp at this
  simp only [bellState_def, allZeroVec_def, allOneVec_def, PiLp.smul_apply, PiLp.add_apply,
    nQubitBasis_apply, ↓reduceIte, one_ne_zero, hne01, hne01.symm, h01_0, h01_1, add_zero,
    zero_add, smul_eq_mul, mul_one, mul_zero] at h00 h11 h01
  have hprod : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 0 := by
    calc ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)
      _ = (u 0 0 * u 1 0) * (u 0 1 * u 1 1) := congr_arg₂ (· * ·) h00 h11
      _ = (u 0 0 * u 1 1) * (u 0 1 * u 1 0) := by ring
      _ = 0 * (u 0 1 * u 1 0) := by rw [← h01]
      _ = 0 := zero_mul _
  have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact mul_ne_zero hne hne hprod

/-! ### Section 2.1: Density Operators (Pure vs. Mixed States) -/

/-- The pure density operator `pureDensityOp ψ` of any unit state `ψ` is a quantum density
operator (positive semidefinite, self-adjoint, unit trace). -/
theorem isDensityOperator_pureDensityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ψ : H} (hψ : ‖ψ‖ = 1) :
    QuantumInformation.IsDensityOperator (pureDensityOp ψ) := by
  rw [pureDensityOp_def]; exact QuantumInformation.isDensityOperator_rankOne hψ

/-- For any finite probability distribution `p` and family of unit states `ψ`, the statistical
mixture `ensembleDensityOp p ψ` is a quantum density operator (positive semidefinite, self-adjoint,
and unit trace). -/
theorem isDensityOperator_ensembleDensityOp {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] {p : ι → ℝ} {ψ : ι → H}
    (hp_nonneg : ∀ s, 0 ≤ p s) (hp_sum : ∑ s, p s = 1) (hψ : ∀ s, ‖ψ s‖ = 1) :
    QuantumInformation.IsDensityOperator (ensembleDensityOp p ψ) := by
  rw [QuantumInformation.isDensityOperator_iff]
  refine ⟨?_, ?_⟩
  · rw [ensembleDensityOp_def]; refine LinearMap.isPositive_sum Finset.univ fun s _ ↦ ?_
    exact (QuantumInformation.isDensityOperator_rankOne (hψ s)).isPositive.smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr (hp_nonneg s))
  · rw [ensembleDensityOp_def, map_sum]
    have hterm : ∀ s : ι,
        LinearMap.trace ℂ H ((p s : ℂ) •
          (InnerProductSpace.rankOne ℂ (ψ s) (ψ s) : H →ₗ[ℂ] H)) = (p s : ℂ) := fun s ↦ by
      rw [map_smul, (QuantumInformation.isDensityOperator_rankOne (hψ s)).trace_eq_one,
        smul_eq_mul, mul_one]
    simp_rw [hterm, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]

/-- Every finite-dimensional density operator is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_of_isDensityOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) :
    _root_.IsSelfAdjoint ρ := hρ.isPositive.isSelfAdjoint

/-- A pure density operator is a special case of `ensembleDensityOp` concentrated on a single
index `s₀`. -/
theorem pureDensityOp_eq_ensembleDensityOp {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] [DecidableEq ι] (s₀ : ι) (ψ : ι → H) :
    pureDensityOp (ψ s₀) = ensembleDensityOp (Pi.single s₀ 1) ψ := by
  rw [ensembleDensityOp_def, Finset.sum_eq_single s₀]
  · simp [pureDensityOp_def]
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · intro h; exact False.elim (h (Finset.mem_univ s₀))

/-- A quantum density operator `ρ` is idempotent (`ρ ∘ₗ ρ = ρ`, i.e. an orthogonal projection)
if and only if it is the pure-state density operator `pureDensityOp ψ` of a unit vector `ψ`. -/
theorem isDensityOperator_idempotent_iff_pure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) :
    ρ ∘ₗ ρ = ρ ↔ ∃ ψ : H, ‖ψ‖ = 1 ∧ ρ = pureDensityOp ψ := by
  constructor
  · intro hidem
    let n := Module.finrank ℂ H
    have hn : Module.finrank ℂ H = n := rfl
    have hSym : ρ.IsSymmetric := hρ.isPositive.isSymmetric
    let b := hSym.eigenvectorBasis hn
    let ev := hSym.eigenvalues hn
    have hev_nonneg : ∀ i : Fin n, 0 ≤ ev i := hρ.isPositive.nonneg_eigenvalues hn
    have hev_idem : ∀ i : Fin n, ev i = 0 ∨ ev i = 1 := fun i ↦ by
      have hb_ne : b i ≠ 0 := fun h0 ↦ by
        have h1 : ‖b i‖ = 1 := b.norm_eq_one i; rw [h0, norm_zero] at h1; exact zero_ne_one h1
      have hρ2 : ρ (ρ (b i)) = ρ (b i) := LinearMap.congr_fun hidem (b i)
      rw [hSym.apply_eigenvectorBasis hn i, map_smul, hSym.apply_eigenvectorBasis hn i,
        smul_smul] at hρ2
      have hmulR : ev i * ev i = ev i := by
        exact_mod_cast smul_left_injective ℂ hb_ne hρ2
      rcases mul_eq_zero.mp (show ev i * (ev i - 1) = 0 by linear_combination hmulR) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hsum : ∑ i : Fin n, ev i = 1 := by
      have htr := hSym.re_trace_eq_sum_eigenvalues hn
      rw [hρ.trace_eq_one, RCLike.one_re] at htr; exact htr.symm
    obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin n, ev i₀ ≠ 0 := by
      by_contra hzero; push Not at hzero; simp [hzero] at hsum
    have hi₀_eq : ev i₀ = 1 := (hev_idem i₀).resolve_left hi₀_ne
    have herase : ∑ j ∈ Finset.univ.erase i₀, ev j = 0 := by
      linarith [Finset.add_sum_erase Finset.univ ev (Finset.mem_univ i₀)]
    have hother : ∀ j : Fin n, j ≠ i₀ → ev j = 0 := fun j hj ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hev_nonneg k).mp herase j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    refine ⟨b i₀, b.norm_eq_one i₀, b.toBasis.ext fun j ↦ ?_⟩
    rw [OrthonormalBasis.coe_toBasis, hSym.apply_eigenvectorBasis hn j, pureDensityOp_apply,
      b.inner_eq_ite i₀ j]
    by_cases hj : j = i₀
    · subst hj; simp [b, ev, hi₀_eq]
    · simp [ev, hother j hj, Ne.symm hj]
  · rintro ⟨ψ, hψ, rfl⟩; ext v
    have hinner : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
    rw [LinearMap.comp_apply, pureDensityOp_apply, pureDensityOp_apply, inner_smul_right,
      hinner, mul_one]

/-- Explicit $2 \times 2$ computational-basis matrix of the 1-qubit pure density operator
$\rho_\psi = |\psi\rangle\langle\psi|$ for $|\psi\rangle = \alpha|0\rangle + \beta|1\rangle$. -/
theorem toMatrix_pureDensityOp_qubit (α β : ℂ) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    LinearMap.toMatrix b b (pureDensityOp (α • ket0 + β • ket1)) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then ((‖α‖ ^ 2 : ℝ) : ℂ)
        else if i = 0 ∧ j = 1 then α * starRingEnd ℂ β
        else if i = 1 ∧ j = 0 then starRingEnd ℂ α * β
        else ((‖β‖ ^ 2 : ℝ) : ℂ) := by
  intro b; ext i j
  have hrepr : ∀ (w : QubitSpace) (k : Fin 2), b.repr w k = w k := fun w k ↦ by
    simp [b, EuclideanSpace.basisFun_repr]
  have hb0 : b 0 = ket0 := by simp [b, ket0_def, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = ket1 := by simp [b, ket1_def, EuclideanSpace.basisFun_apply]
  rw [LinearMap.toMatrix_apply, hrepr]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [hb0, pureDensityOp_apply]
    simp only [inner_add_left, inner_smul_left, inner_ket1_ket0, mul_zero, add_zero,
      inner_self_eq_norm_sq_to_K, norm_ket0, PiLp.smul_apply, PiLp.add_apply, ket0_apply_zero,
      ket1_apply_zero, Matrix.of_apply, and_self, ↓reduceIte, smul_eq_mul]
    norm_num; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  · rw [hb1, pureDensityOp_apply]
    simp only [inner_add_left, inner_smul_left, inner_ket0_ket1, mul_zero, zero_add,
      inner_self_eq_norm_sq_to_K, norm_ket1, PiLp.smul_apply, PiLp.add_apply, ket0_apply_zero,
      ket1_apply_zero, Matrix.of_apply, one_ne_zero, and_false, and_self, ↓reduceIte, smul_eq_mul]
    norm_num; ring
  · rw [hb0, pureDensityOp_apply]
    simp only [inner_add_left, inner_smul_left, inner_ket1_ket0, mul_zero, add_zero,
      inner_self_eq_norm_sq_to_K, norm_ket0, PiLp.smul_apply, PiLp.add_apply, ket0_apply_one,
      ket1_apply_one, Matrix.of_apply, one_ne_zero, false_and, and_self, ↓reduceIte, smul_eq_mul]
    norm_num
  · rw [hb1, pureDensityOp_apply]
    simp only [inner_add_left, inner_smul_left, inner_ket0_ket1, mul_zero, zero_add,
      inner_self_eq_norm_sq_to_K, norm_ket1, PiLp.smul_apply, PiLp.add_apply, ket0_apply_one,
      ket1_apply_one, Matrix.of_apply, one_ne_zero, false_and, ↓reduceIte, smul_eq_mul]
    norm_num; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

private lemma two_smul_toMatrix_pureDensityOp_sub_norm_sq (ψ : QubitSpace) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (2 : ℂ) • LinearMap.toMatrix b b (pureDensityOp ψ) -
        ((‖ψ‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      TauCeti.pauli (blochVector ψ) := by
  intro b
  have hψeq : ψ = ψ 0 • ket0 + ψ 1 • ket1 := qubit_eq_ket0_add_ket1 ψ
  have hm := congrArg (LinearMap.toMatrix b b ∘ pureDensityOp) hψeq
  dsimp only [Function.comp_def] at hm
  rw [toMatrix_pureDensityOp_qubit (ψ 0) (ψ 1)] at hm
  have hnorm : ‖ψ‖ ^ 2 = ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 := qubit_norm_sq ψ
  rw [hm]; ext i j; fin_cases i <;> fin_cases j
  · simp [TauCeti.pauli_apply, hnorm]; ring
  · apply Complex.ext
    · simp [TauCeti.pauli_apply]
    · simp [TauCeti.pauli_apply]; ring
  · apply Complex.ext <;> simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply, hnorm]; ring

/-- Bloch-vector matrix representation of a pure 1-qubit density operator:
$\rho_\psi = \frac{1}{2}(I + \vec{r}_\psi \cdot \vec{\sigma})$ via `TauCeti.pauli` and
`TauCeti.pauliCoord`. -/
theorem toMatrix_pureDensityOp_eq_half_one_add_pauli {ψ : QubitSpace} (hψ : ‖ψ‖ = 1) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    LinearMap.toMatrix b b (pureDensityOp ψ) =
      (1 / 2 : ℂ) • (1 + TauCeti.pauli (blochVector ψ)) ∧
      TauCeti.pauliCoord ((2 : ℂ) • LinearMap.toMatrix b b (pureDensityOp ψ) - 1) =
        blochVector ψ := by
  intro b
  have hpauli := two_smul_toMatrix_pureDensityOp_sub_norm_sq ψ
  dsimp only at hpauli
  dsimp only [b]
  rw [hψ, one_pow, Complex.ofReal_one, one_smul] at hpauli
  refine ⟨?_, ?_⟩
  · rw [← hpauli, add_sub_cancel, smul_smul]; norm_num
  · rw [hpauli, TauCeti.pauliCoord_pauli]

/-- Unitary single-qubit gates `Matrix.toEuclideanLin U` act on the Bloch vector via the
`SU(2) → SO(3)` rotation `TauCeti.pauliRotation U`. -/
theorem blochVector_toEuclideanLin_unitary (U : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : QubitSpace) :
    blochVector (Matrix.toEuclideanLin U.1 ψ) = TauCeti.pauliRotation U *ᵥ blochVector ψ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have hconj :
      LinearMap.toMatrix b b (pureDensityOp (Matrix.toEuclideanLin U.1 ψ)) =
        U.1 * LinearMap.toMatrix b b (pureDensityOp ψ) * star U.1 := by
    have h1 : Matrix.toEuclideanLin U.1 ψ =
        (Matrix.toEuclideanLin U.1 ψ) 0 • ket0 + (Matrix.toEuclideanLin U.1 ψ) 1 • ket1 :=
      qubit_eq_ket0_add_ket1 _
    have h2 : ψ = ψ 0 • ket0 + ψ 1 • ket1 := qubit_eq_ket0_add_ket1 ψ
    have hm1 := congrArg (LinearMap.toMatrix b b ∘ pureDensityOp) h1
    have hm2 := congrArg (LinearMap.toMatrix b b ∘ pureDensityOp) h2
    dsimp only [Function.comp_def] at hm1 hm2
    rw [toMatrix_pureDensityOp_qubit] at hm1 hm2
    rw [hm1, hm2]
    have hEntry : ∀ i : Fin 2,
        (Matrix.toEuclideanLin U.1 ψ) i = U.1 i 0 * ψ 0 + U.1 i 1 * ψ 1 := fun i ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hnsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := fun w ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero, and_self, and_false, false_and, hEntry, map_add, map_mul, hnsq] <;> ring
  have hnorm_sq : ‖Matrix.toEuclideanLin U.1 ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hc : inner ℂ (Matrix.toEuclideanLin U.1 ψ) (Matrix.toEuclideanLin U.1 ψ) =
        inner ℂ ψ ψ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.star_mulVec, dotProduct_comm (U.1 *ᵥ _),
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      change (star ψ.ofLp ᵥ* (star U.1 * U.1)) ⬝ᵥ ψ.ofLp = ψ.ofLp ⬝ᵥ star ψ.ofLp
      rw [Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.vecMul_one, dotProduct_comm]
    have hre := congrArg Complex.re hc
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre
    exact hre
  refine TauCeti.pauli_injective ?_
  rw [TauCeti.pauli_pauliRotation_mulVec, ← two_smul_toMatrix_pureDensityOp_sub_norm_sq,
    ← two_smul_toMatrix_pureDensityOp_sub_norm_sq, hconj, hnorm_sq]
  have hUU : U.1 * (((‖ψ‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star U.1 =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, Matrix.mem_unitaryGroup_iff.mp U.2]
  rw [mul_sub, sub_mul, hUU, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Explicit diagonal $2 \times 2$ computational-basis matrix of the 1-qubit mixed ensemble
$|\alpha|^2 |0\rangle\langle 0| + |\beta|^2 |1\rangle\langle 1|$. -/
theorem toMatrix_mixedEnsemble_qubit (α β : ℂ) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    let p : Fin 2 → ℝ := fun s ↦ if s = 0 then ‖α‖ ^ 2 else ‖β‖ ^ 2
    let ψ : Fin 2 → QubitSpace := fun s ↦ if s = 0 then ket0 else ket1
    LinearMap.toMatrix b b (ensembleDensityOp p ψ) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then ((‖α‖ ^ 2 : ℝ) : ℂ)
        else if i = 1 ∧ j = 1 then ((‖β‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
  intro b p ψ; ext i j
  have hb0 : b 0 = ket0 := by simp [b, ket0_def, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = ket1 := by simp [b, ket1_def, EuclideanSpace.basisFun_apply]
  fin_cases i <;> fin_cases j <;>
    simp [b, p, ψ, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, hb0, hb1,
      Fin.sum_univ_two, inner_self_eq_norm_sq_to_K, inner_ket0_ket1, inner_ket1_ket0]

/-- Unit-norm 1-qubit counterexample ($\alpha = \beta = 1/\sqrt{2}$, $|\alpha|^2 + |\beta|^2 = 1$)
showing that the pure-state outer-product matrix $\binom{\alpha}{\beta}
(\overline{\alpha}\;\overline{\beta})$ differs from the diagonal mixed-ensemble matrix
$\mathrm{diag}(|\alpha|^2, |\beta|^2)$ on off-diagonal entries. -/
theorem toMatrix_pureDensityOp_ne_mixedEnsemble_qubit :
    let α : ℂ := (Real.sqrt 2 : ℂ)⁻¹
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    let p : Fin 2 → ℝ := fun s ↦ if s = 0 then ‖α‖ ^ 2 else ‖α‖ ^ 2
    let ψ : Fin 2 → QubitSpace := fun s ↦ if s = 0 then ket0 else ket1
    ‖α‖ ^ 2 + ‖α‖ ^ 2 = 1 ∧
      LinearMap.toMatrix b b (pureDensityOp (α • ket0 + α • ket1)) ≠
        LinearMap.toMatrix b b (ensembleDensityOp p ψ) := by
  intro α b p ψ
  have hnorm : ‖α‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [α, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨by linarith, fun hEq ↦ ?_⟩
  have h01 := congr_fun (congr_fun hEq 0) 1
  rw [toMatrix_pureDensityOp_qubit, toMatrix_mixedEnsemble_qubit] at h01
  simp only [Matrix.of_apply, zero_ne_one, and_false, and_self, one_ne_zero, false_and,
    ↓reduceIte, α, map_inv₀, Complex.conj_ofReal] at h01
  have hne : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact mul_ne_zero hne hne h01

/-- Relative to any finite orthonormal basis `b`, a complex linear endomorphism `T` is positive if
and only if its matrix `LinearMap.toMatrix b.toBasis b.toBasis T` is positive semidefinite. -/
theorem isPositive_iff_toMatrix_posSemidef {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (T : H →ₗ[ℂ] H) :
    T.IsPositive ↔ (LinearMap.toMatrix b.toBasis b.toBasis T).PosSemidef := by
  let M := LinearMap.toMatrix b.toBasis b.toBasis T
  have hM_entry : ∀ i j : ι, M i j = inner ℂ (b i) (T (b j)) := fun i j ↦ by
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hquad : ∀ x : ι → ℂ,
      inner ℂ (∑ i : ι, x i • b i) (T (∑ j : ι, x j • b j)) = star x ⬝ᵥ (M *ᵥ x) := fun x ↦ by
    rw [map_sum, sum_inner]
    simp_rw [map_smul, inner_sum, inner_smul_left, inner_smul_right]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM_entry i j, RCLike.star_def]; ring
  constructor
  · intro hT
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      change star (M j i) = M i j
      rw [RCLike.star_def, hM_entry j i, hM_entry i j, inner_conj_symm,
        hT.isSymmetric (b i) (b j)]
    · rw [← hquad x]
      let v : H := ∑ i : ι, x i • b i
      obtain ⟨hre, hnonneg⟩ := (LinearMap.isPositive_iff_complex T).mp hT v
      rw [← hT.isSymmetric v v, ← hre]
      exact RCLike.ofReal_nonneg.mpr hnonneg
  · intro hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM
    rw [LinearMap.isPositive_iff_complex]
    intro v
    let x : ι → ℂ := fun i ↦ inner ℂ (b i) v
    have hv : ∑ i : ι, x i • b i = v := b.sum_repr' v
    have hnonneg : (0 : ℂ) ≤ inner ℂ v (T v) := by
      have h0 : (0 : ℂ) ≤ inner ℂ (∑ i : ι, x i • b i) (T (∑ j : ι, x j • b j)) := by
        rw [hquad x]
        exact hM.2 x
      simpa [hv] using h0
    obtain ⟨hre, him⟩ := Complex.le_def.mp hnonneg
    have him0 : (inner ℂ v (T v)).im = 0 := by simpa using him.symm
    have hself : starRingEnd ℂ (inner ℂ v (T v)) = inner ℂ v (T v) :=
      Complex.ext rfl (by rw [Complex.conj_im, him0, neg_zero])
    have htv : inner ℂ (T v) v = inner ℂ v (T v) := by rw [← inner_conj_symm, hself]
    have hinner_eq : inner ℂ (T v) v = (((inner ℂ v (T v)).re : ℝ) : ℂ) := by
      rw [htv]; exact Complex.ext rfl (by rw [Complex.ofReal_im, him0])
    rw [hinner_eq, RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨rfl, hre⟩

/-- Under any finite orthonormal basis `b`, `QuantumInformation.IsDensityOperator ρ` on `H` holds if
and only if `LinearMap.toMatrix b.toBasis b.toBasis ρ` satisfies `Matrix.IsDensityMatrix`
(`PaperLib.InformationTheory.QuantumEntropy.Gibbs`). -/
theorem isDensityOperator_iff_toMatrix_isDensityMatrix {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    QuantumInformation.IsDensityOperator ρ ↔
      (LinearMap.toMatrix b.toBasis b.toBasis ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, QuantumInformation.isDensityOperator_iff,
    ← LinearMap.trace_eq_matrix_trace ℂ b.toBasis ρ, ← isPositive_iff_toMatrix_posSemidef b ρ]

/-! ### Section 2.2: Elementary Quantum Logic Gates -/

private def permMat {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y ↦ if x = π y then 1 else 0

@[simp]
private lemma permMat_apply {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) (x y : ι) :
    permMat π x y = if x = π y then 1 else 0 := by rfl

private lemma permMat_one {ι : Type*} [DecidableEq ι] :
    permMat (1 : Equiv.Perm ι) = (1 : Matrix ι ι ℂ) := by
  ext x y; by_cases h : x = y <;> simp [h, Matrix.one_apply]

private lemma permMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (π₁ π₂ : Equiv.Perm ι) :
    permMat π₁ * permMat π₂ = permMat (π₁ * π₂) := by
  ext x y; rw [Matrix.mul_apply, permMat_apply, Finset.sum_eq_single (π₂ y)]
  · by_cases h : x = π₁ (π₂ y) <;> simp [h]
  · intro z _ hz; simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma star_permMat {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) :
    star (permMat π) = permMat π.symm := by
  ext x y; simp [Matrix.star_apply, permMat_apply, π.eq_symm_apply, eq_comm]

private lemma permMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) : permMat π ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_permMat, permMat_mul]
  change permMat (π * π⁻¹) = 1; rw [mul_inv_cancel, permMat_one]

private lemma fin2_add_self (a : Fin 2) : a + a = 0 := by fin_cases a <;> rfl

/-- Pauli `X` matrix is self-inverse (`pauliX * pauliX = 1`). -/
@[simp]
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Pauli `X` belongs to the 1-qubit unitary group `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star pauliX = pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  rw [hstar, pauliX_mul_self]

/-- Pauli `Y` (`QuantumInformation.pauliYMat`) belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem pauliYMat_mem_unitaryGroup :
    QuantumInformation.pauliYMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- Pauli `Z` belongs to the 1-qubit unitary group `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- Under `QuantumInformation.singleQubitSpaceEquiv`, the single-qubit Pauli operators
`QuantumInformation.pauli{X,Y,Z}Op 0` agree with `Matrix.toEuclideanLin` of `pauliX`,
`QuantumInformation.pauliYMat`, and `pauliZ`. -/
theorem singleQubitSpaceEquiv_pauli_gates :
    (QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ QuantumInformation.pauliXOp 0 ∘ₗ
        QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap =
        Matrix.toEuclideanLin pauliX) ∧
    (QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ QuantumInformation.pauliYOp 0 ∘ₗ
        QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap =
        Matrix.toEuclideanLin QuantumInformation.pauliYMat) ∧
    (QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ QuantumInformation.pauliZOp 0 ∘ₗ
        QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap =
        Matrix.toEuclideanLin pauliZ) :=
  ⟨pauliX_def ▸ QuantumInformation.singleQubitSpaceEquiv_pauliXOp,
    QuantumInformation.singleQubitSpaceEquiv_pauliYOp,
    pauliZ_def ▸ QuantumInformation.singleQubitSpaceEquiv_pauliZOp⟩

/-- Hadamard matrix `hadamardMat` is self-inverse (`hadamardMat * hadamardMat = 1`). -/
@[simp]
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · simp only [Fin.isValue, hadamardMat_apply, zero_ne_one, false_and, and_false, ↓reduceIte,
      mul_one, Matrix.one_apply_eq]; linear_combination 2 * hsq
  · simp
  · simp
  · simp only [Fin.isValue, hadamardMat_apply, zero_ne_one, false_and, and_false, and_self,
      ↓reduceIte, mul_one, mul_neg, neg_mul, neg_neg, Matrix.one_apply_eq]
    linear_combination 2 * hsq

/-- Hadamard matrix `hadamardMat` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star hadamardMat = hadamardMat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  rw [hstar, hadamardMat_mul_self]

/-- Two-qubit `cnotMat` belongs to `Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ`. -/
theorem cnotMat_mem_unitaryGroup : cnotMat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  let π : Equiv.Perm (Fin 2 × Fin 2) :=
    { toFun := fun q ↦ (q.1, q.1 + q.2)
      invFun := fun q ↦ (q.1, q.1 + q.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp [← add_assoc, fin2_add_self]
      right_inv := fun ⟨a, b⟩ ↦ by simp [← add_assoc, fin2_add_self] }
  have hceq : cnotMat = permMat π := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [π, permMat_apply, Prod.ext_iff]
  rw [hceq]
  exact permMat_mem_unitaryGroup π

/-- Three-qubit Toffoli (`CCNOT`) matrix `toffoliMat` belongs to
`Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ`. -/
theorem toffoliMat_mem_unitaryGroup :
    toffoliMat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2 × Fin 2) ℂ := by
  let π : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
    { toFun := fun q ↦ (q.1, q.2.1, q.2.2 + q.1 * q.2.1)
      invFun := fun q ↦ (q.1, q.2.1, q.2.2 + q.1 * q.2.1)
      left_inv := fun ⟨a, b, c⟩ ↦ by simp [add_assoc, fin2_add_self]
      right_inv := fun ⟨a, b, c⟩ ↦ by simp [add_assoc, fin2_add_self] }
  have hteq : toffoliMat = permMat π := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp [π, permMat_apply, Prod.ext_iff]
  rw [hteq]
  exact permMat_mem_unitaryGroup π

/-- Pauli `X` exchanges `ket0` and `ket1` (quantum NOT gate). -/
@[simp]
theorem pauliX_ket0 : Matrix.toEuclideanLin pauliX ket0 = ket1 := by
  ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Pauli `X` maps `ket1` to `ket0`. -/
@[simp]
theorem pauliX_ket1 : Matrix.toEuclideanLin pauliX ket1 = ket0 := by
  ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Computational basis state `ket0` is an eigenvector of `pauliZ` with eigenvalue `+1`. -/
@[simp]
theorem pauliZ_ket0 : Matrix.toEuclideanLin pauliZ ket0 = ket0 := by
  ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Computational basis state `ket1` is an eigenvector of `pauliZ` with eigenvalue `-1`. -/
@[simp]
theorem pauliZ_ket1 : Matrix.toEuclideanLin pauliZ ket1 = (-1 : ℂ) • ket1 := by
  ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Explicit computational-basis expansion $|+\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$.
-/
theorem ketPlus_eq : ketPlus = ((Real.sqrt 2 : ℂ)⁻¹) • (ket0 + ket1) := by
  ext i; rw [ketPlus_def]; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Explicit computational-basis expansion $|-\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle)$.
-/
theorem ketMinus_eq : ketMinus = ((Real.sqrt 2 : ℂ)⁻¹) • (ket0 - ket1) := by
  ext i; rw [ketMinus_def]; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Hadamard basis state `ketPlus` has unit norm. -/
@[simp]
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [qubit_norm_sq, ketPlus_eq]
    simp only [PiLp.smul_apply, PiLp.add_apply, ket0_apply_zero, ket1_apply_zero, add_zero,
      ket0_apply_one, ket1_apply_one, zero_add, smul_eq_mul, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketPlus]

/-- Hadamard basis state `ketMinus` has unit norm. -/
@[simp]
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [qubit_norm_sq, ketMinus_eq]
    simp only [PiLp.smul_apply, PiLp.sub_apply, ket0_apply_zero, ket1_apply_zero, sub_zero,
      ket0_apply_one, ket1_apply_one, zero_sub, smul_eq_mul, mul_one, mul_neg, norm_neg, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketMinus]

/-- Hadamard basis states `ketPlus` and `ketMinus` are orthogonal. -/
@[simp]
theorem inner_ketPlus_ketMinus : inner ℂ ketPlus ketMinus = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, ketPlus_eq,
    ketMinus_eq]; simp

/-- Hadamard basis state `ketPlus` is an eigenvector of `pauliX` with eigenvalue `+1`. -/
@[simp]
theorem pauliX_ketPlus : Matrix.toEuclideanLin pauliX ketPlus = ketPlus := by
  rw [ketPlus_eq, map_smul, map_add, pauliX_ket0, pauliX_ket1, add_comm]

/-- Hadamard basis state `ketMinus` is an eigenvector of `pauliX` with eigenvalue `-1`. -/
@[simp]
theorem pauliX_ketMinus : Matrix.toEuclideanLin pauliX ketMinus = (-1 : ℂ) • ketMinus := by
  rw [ketMinus_eq, map_smul, map_sub, pauliX_ket0, pauliX_ket1]; ext i; fin_cases i <;> simp

/-- Action of `cnotMat` on computational basis vectors `|x, y⟩ ↦ |x, x + y⟩`. -/
theorem cnotMat_mulVec_single (x y : Fin 2) :
    cnotMat *ᵥ Pi.single (x, y) 1 = Pi.single (x, x + y) 1 := by
  ext ⟨a, b⟩; rw [Matrix.mulVec_single_one]; simp [Matrix.col_apply, Pi.single_apply, Prod.ext_iff]

/-- Action of the 3-qubit Toffoli matrix `toffoliMat` on computational basis states
`|x, y, z⟩ ↦ |x, y, z + x * y⟩`. -/
theorem toffoliMat_mulVec_single (x y z : Fin 2) :
    toffoliMat *ᵥ Pi.single (x, y, z) 1 = Pi.single (x, y, z + x * y) 1 := by
  ext ⟨a, b, c⟩; rw [Matrix.mulVec_single_one]
  simp [Matrix.col_apply, Pi.single_apply, Prod.ext_iff]

/-- Setting the second qubit to `1` and the third (ancilla) qubit to `0`, the Toffoli gate copies
any computational basis bit `x : Fin 2` into the third wire: `|x, 1, 0⟩ ↦ |x, 1, x⟩`. -/
theorem toffoliMat_copy (x : Fin 2) :
    toffoliMat *ᵥ Pi.single (x, 1, 0) 1 = Pi.single (x, 1, x) 1 := by
  rw [toffoliMat_mulVec_single]; simp

/-- Setting the third (ancilla) qubit to `1`, the Toffoli gate realizes the classical `NAND`
operation `1 + x * y = (if x = 1 ∧ y = 1 then 0 else 1)` in the third wire. -/
theorem toffoliMat_nand (x y : Fin 2) :
    toffoliMat *ᵥ Pi.single (x, y, 1) 1 =
      Pi.single (x, y, if x = 1 ∧ y = 1 then 0 else 1) 1 := by
  rw [toffoliMat_mulVec_single]; congr 2; fin_cases x <;> fin_cases y <;> rfl

/-- Phase gate $S = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}$ from Figure 5
(`\label{fig:circ}`). -/
def sGateMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0

lemma sGateMat_def :
    sGateMat =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0 := by
  rfl

@[simp]
lemma sGateMat_apply (i j : Fin 2) :
    sGateMat i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0 := by
  rfl

/-- $\pi/8$ ($T$) gate $T = \begin{pmatrix} 1 & 0 \\ 0 & e^{i\pi/4} \end{pmatrix}$ from Figure 5
(`\label{fig:circ}`). -/
noncomputable def tGateMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then Complex.exp (Complex.I * ↑(Real.pi / 4))
    else 0

lemma tGateMat_def :
    tGateMat =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 1 ∧ j = 1 then Complex.exp (Complex.I * ↑(Real.pi / 4))
        else 0 := by
  rfl

@[simp]
lemma tGateMat_apply (i j : Fin 2) :
    tGateMat i j =
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then Complex.exp (Complex.I * ↑(Real.pi / 4))
      else 0 := by
  rfl

/-- Single-qubit $X$-rotation gate $R_x(\theta) = \cos(\theta/2)I - i\sin(\theta/2)X$ (`Rx(π/4)`
in Figure 5, `\label{fig:circ}`). -/
noncomputable def rxGateMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

lemma rxGateMat_def (θ : ℝ) :
    rxGateMat θ =
      Matrix.of fun i j ↦
        if i = j then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

@[simp]
lemma rxGateMat_apply (θ : ℝ) (i j : Fin 2) :
    rxGateMat θ i j =
      if i = j then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

/-- Two-qubit controlled-$Z$ gate $\mathrm{CZ} = \mathrm{diag}(1, 1, 1, -1)$ on `Fin 2 × Fin 2`
from Figure 5 (`\label{fig:circ}`). -/
def czMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p = q then (if p = (1, 1) then -1 else 1) else 0

lemma czMat_def :
    czMat = Matrix.of fun p q ↦ if p = q then (if p = (1, 1) then -1 else 1) else 0 := by rfl

@[simp]
lemma czMat_apply (p q : Fin 2 × Fin 2) :
    czMat p q = if p = q then (if p = (1, 1) then -1 else 1) else 0 := by rfl

/-- Phase gate `sGateMat` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem sGateMat_mem_unitaryGroup : sGateMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- Squaring `sGateMat` recovers the Pauli $Z$ gate: $S^2 = Z$. -/
@[simp]
theorem sGateMat_mul_self : sGateMat * sGateMat = pauliZ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Complex.I_mul_I]

/-- $T$-gate `tGateMat` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem tGateMat_mem_unitaryGroup : tGateMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hstar :
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
          starRingEnd ℂ (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) =
        1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat,
      ← Complex.exp_add]
    simp
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp [Matrix.star_apply]
  · simp [Matrix.star_apply]
  · simp [Matrix.star_apply]
  · simpa [Matrix.star_apply] using hstar

/-- Squaring `tGateMat` recovers the $S$ gate: $T^2 = S$. -/
@[simp]
theorem tGateMat_mul_self : tGateMat * tGateMat = sGateMat := by
  have hsq :
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
          Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) =
        Complex.I := by
    rw [← Complex.exp_add]
    have hexp :
        Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
          (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [hexp, Complex.exp_pi_div_two_mul_I]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · simpa using hsq

/-- Fourth power of `tGateMat` equals the Pauli $Z$ gate: $T^4 = Z$. -/
theorem tGateMat_pow_four : tGateMat ^ 4 = pauliZ := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two, tGateMat_mul_self, sGateMat_mul_self]

/-- Single-qubit $X$-rotation `rxGateMat θ` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem rxGateMat_mem_unitaryGroup (θ : ℝ) : rxGateMat θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hcs :
      (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) =
        1 := by
    exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2))
  have hI_sq : ∀ a b : ℂ, a * a + (-Complex.I * b) * (Complex.I * b) = a * a + b * b := fun a b ↦ by
    linear_combination -b * b * Complex.I_mul_I
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.star_apply, rxGateMat_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      not_false_eq_true, RCLike.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      neg_neg]
  · rw [hI_sq, hcs]
  · ring
  · ring
  · rw [add_comm, hI_sq, hcs]

/-- Group law for $X$-rotations: `rxGateMat θ₁ * rxGateMat θ₂ = rxGateMat (θ₁ + θ₂)`. -/
theorem rxGateMat_add (θ₁ θ₂ : ℝ) : rxGateMat θ₁ * rxGateMat θ₂ = rxGateMat (θ₁ + θ₂) := by
  have hcos :
      (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
        (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) -
          (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    exact_mod_cast (by rw [add_div]; exact Real.cos_add (θ₁ / 2) (θ₂ / 2))
  have hsin :
      (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
        (Real.sin (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
          (Real.cos (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    exact_mod_cast (by rw [add_div]; exact Real.sin_add (θ₁ / 2) (θ₂ / 2))
  have hI_mul : ∀ a b : ℂ, (-Complex.I * a) * (-Complex.I * b) = -(a * b) := fun a b ↦ by
    linear_combination a * b * Complex.I_mul_I
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rxGateMat_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, hcos, hsin]
  · rw [hI_mul]; ring
  · ring
  · ring
  · rw [hI_mul]; ring

/-- Controlled-$Z$ matrix `czMat` belongs to `Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ`. -/
theorem czMat_mem_unitaryGroup : czMat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Matrix.star_apply]

/-- Controlled-$Z$ matrix `czMat` is self-inverse (`czMat * czMat = 1`). -/
@[simp]
theorem czMat_mul_self : czMat * czMat = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- Action of `czMat` on computational basis vectors `|x, y⟩ ↦ (-1)^{xy} |x, y⟩`. -/
theorem czMat_mulVec_single (x y : Fin 2) :
    czMat *ᵥ Pi.single (x, y) 1 = (if x = 1 ∧ y = 1 then (-1 : ℂ) else 1) • Pi.single (x, y) 1 := by
  ext ⟨a, b⟩; rw [Matrix.mulVec_single_one]
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> simp [Matrix.col_apply]

/-- Counterexample refuting the Figure 5 (`\label{fig:circ}`, `QU-comp.tex` ll. 1080–1082)
caption formulas $S = e^{i\pi/2}Z$ and $T = e^{i\pi/4}Z$: both fail as matrices (`S^2 = -I ≠ Z`,
`T^4 = -I ≠ Z`) and even fail projectively up to any nonzero global phase on `ketPlus`. -/
theorem fig5_caption_s_t_counterexample :
    let sLit : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (Complex.I * ↑(Real.pi / 2)) • pauliZ
    let tLit : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (Complex.I * ↑(Real.pi / 4)) • pauliZ
    sLit ≠ sGateMat ∧
      tLit ≠ tGateMat ∧
      sLit * sLit = -1 ∧ sLit * sLit ≠ pauliZ ∧
      tLit ^ 4 = -1 ∧ tLit ^ 4 ≠ pauliZ ∧
      (¬ ∃ c : ℂ,
        Matrix.toEuclideanLin sGateMat ketPlus = c • Matrix.toEuclideanLin sLit ketPlus) ∧
      (¬ ∃ c : ℂ,
        Matrix.toEuclideanLin tGateMat ketPlus = c • Matrix.toEuclideanLin tLit ketPlus) := by
  intro sLit tLit
  have hpi2 : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hpi4_pow2 :
      Complex.exp (Complex.I * ↑(Real.pi / 4)) * Complex.exp (Complex.I * ↑(Real.pi / 4)) =
        Complex.I := by
    rw [← Complex.exp_add]
    have hexp :
        Complex.I * ↑(Real.pi / 4) + Complex.I * ↑(Real.pi / 4) =
          (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_div_two_mul_I]
  have hs_sq : sLit * sLit = -1 := by
    ext i j
    simp only [sLit, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hpi2,
      Complex.I_mul_I]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have ht_four : tLit ^ 4 = -1 := by
    have ht_sq : tLit * tLit = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      simp only [tLit, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hpi4_pow2]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two, ht_sq, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, Complex.I_mul_I, mul_one, neg_one_smul]
  have hZ_not_neg1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ pauliZ := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; norm_num at h00
  have hS_ne : sLit ≠ sGateMat := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [sLit, Matrix.smul_apply, pauliZ_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one,
      hpi2, sGateMat_apply] at h00
    exact absurd (congrArg Complex.im h00) one_ne_zero
  have hT_ne : tLit ≠ tGateMat := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [tLit, Matrix.smul_apply, pauliZ_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one,
      tGateMat_apply] at h00
    have h8 := congrArg (fun z : ℂ ↦ z ^ 2) h00
    rw [one_pow, pow_two, hpi4_pow2] at h8
    exact absurd (congrArg Complex.im h8) one_ne_zero
  have hS_proj :
      ¬ ∃ c : ℂ,
        Matrix.toEuclideanLin sGateMat ketPlus = c • Matrix.toEuclideanLin sLit ketPlus := by
    rintro ⟨c, hc⟩
    have h0 := congrArg (fun w : QubitSpace ↦ w 0) hc
    have h1 := congrArg (fun w : QubitSpace ↦ w 1) hc
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ketPlus_eq, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, sGateMat_apply, sLit, Matrix.smul_apply, pauliZ_apply,
      hpi2] at h0 h1
    have hinv_ne : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have h0' : (Real.sqrt 2 : ℂ)⁻¹ = c * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) := by simpa using h0
    have h1' : Complex.I * (Real.sqrt 2 : ℂ)⁻¹ = c * (-(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) := by
      simpa using h1
    have hsum : (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) = 0 := by
      calc (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I)
        _ = (Real.sqrt 2 : ℂ)⁻¹ + Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by ring
        _ = c * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) +
              c * (-(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) := by rw [← h0', ← h1']
        _ = 0 := by ring
    rcases mul_eq_zero.mp hsum with h | h
    · exact hinv_ne h
    · exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg Complex.re h)
  have hT_proj :
      ¬ ∃ c : ℂ,
        Matrix.toEuclideanLin tGateMat ketPlus = c • Matrix.toEuclideanLin tLit ketPlus := by
    rintro ⟨c, hc⟩
    have h0 := congrArg (fun w : QubitSpace ↦ w 0) hc
    have h1 := congrArg (fun w : QubitSpace ↦ w 1) hc
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ketPlus_eq, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, tGateMat_apply, tLit, Matrix.smul_apply,
      pauliZ_apply] at h0 h1
    have hinv_ne : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have h0' : (Real.sqrt 2 : ℂ)⁻¹ =
        c * (Complex.exp (Complex.I * ↑(Real.pi / 4)) * (Real.sqrt 2 : ℂ)⁻¹) := by
      simpa using h0
    have h1' : Complex.exp (Complex.I * ↑(Real.pi / 4)) * (Real.sqrt 2 : ℂ)⁻¹ =
        c * (-(Complex.exp (Complex.I * ↑(Real.pi / 4)) * (Real.sqrt 2 : ℂ)⁻¹)) := by
      simpa using h1
    have hsum : (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.exp (Complex.I * ↑(Real.pi / 4))) = 0 := by
      calc (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.exp (Complex.I * ↑(Real.pi / 4)))
        _ = (Real.sqrt 2 : ℂ)⁻¹ +
              Complex.exp (Complex.I * ↑(Real.pi / 4)) * (Real.sqrt 2 : ℂ)⁻¹ := by ring
        _ = c * (Complex.exp (Complex.I * ↑(Real.pi / 4)) * (Real.sqrt 2 : ℂ)⁻¹) +
              c * (-(Complex.exp (Complex.I * ↑(Real.pi / 4)) * (Real.sqrt 2 : ℂ)⁻¹)) := by
            rw [← h0', ← h1']
        _ = 0 := by ring
    have hexp_eq : Complex.exp (Complex.I * ↑(Real.pi / 4)) = -1 := by
      have hfac := (mul_eq_zero.mp hsum).resolve_left hinv_ne
      exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hfac)
    have him : (Complex.exp (Complex.I * ↑(Real.pi / 4))).im = 0 := by rw [hexp_eq]; simp
    rw [mul_comm, Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, mul_zero, add_zero, zero_add, mul_one] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne' him
  exact ⟨hS_ne, hT_ne, hs_sq, hs_sq ▸ hZ_not_neg1, ht_four, ht_four ▸ hZ_not_neg1, hS_proj,
    hT_proj⟩

/-- Subgroup of the $n$-qubit unitary group `Matrix.unitaryGroup (Fin n → Fin 2) ℂ` generated by
all single-qubit $U(2)$ gates and all two-qubit `CNOT` gates on distinct wires. -/
def elementaryGateSubgroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :=
  Subgroup.closure {U | U.1 ∈ elementaryGateMatrices n}

theorem elementaryGateSubgroup_def (n : ℕ) :
    elementaryGateSubgroup n = Subgroup.closure {U | U.1 ∈ elementaryGateMatrices n} := by rfl

/-! ### Section 2.2: No-Cloning Theorem (Theorem 2.2) -/

/-- Fixed-blank Hilbert-space no-cloning theorem: in any complex inner product space admitting two
orthonormal vectors `e₀` and `e₁`, for every fixed unit blank state `B : H`, no linear isometry
`U : (H ⊗[ℂ] H) →ₗᵢ[ℂ] (H ⊗[ℂ] H)` can clone all unit states onto `B` up to a state-dependent
phase `α : H → ℝ`. -/
theorem no_cloning_of_orthonormal_blank {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e₀ e₁ B : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : inner ℂ e₀ e₁ = 0)
    (hB : ‖B‖ = 1) (U : (H ⊗[ℂ] H) →ₗᵢ[ℂ] (H ⊗[ℂ] H)) (α : H → ℝ) :
    ¬ ∀ φ : H, ‖φ‖ = 1 →
        U (φ ⊗ₜ[ℂ] B) = Complex.exp (Complex.I * α φ) • (φ ⊗ₜ[ℂ] φ) := by
  intro hclone
  let ψ : H := ((Real.sqrt 2 : ℂ)⁻¹) • (e₀ + e₁)
  have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by rw [norm_add_sq (𝕜 := ℂ) e₀ e₁, he₀, he₁, horth]; norm_num
  have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      hsum_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have he₀ψ : inner ℂ e₀ ψ = ((Real.sqrt 2 : ℂ)⁻¹) := by
    simp [ψ, inner_add_right, inner_smul_right, horth, inner_self_eq_norm_sq_to_K, he₀]
  have hBB : inner ℂ B B = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hB]; simp
  have hiso : inner ℂ (U (e₀ ⊗ₜ[ℂ] B)) (U (ψ ⊗ₜ[ℂ] B)) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [U.inner_map_map, TensorProduct.inner_tmul, he₀ψ, hBB, mul_one]
  have hcl : inner ℂ (U (e₀ ⊗ₜ[ℂ] B)) (U (ψ ⊗ₜ[ℂ] B)) =
      starRingEnd ℂ (Complex.exp (Complex.I * α e₀)) *
        Complex.exp (Complex.I * α ψ) *
        (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by
    rw [hclone e₀ he₀, hclone ψ hψ_norm]
    simp only [TensorProduct.smul_tmul', TensorProduct.inner_tmul, inner_smul_left,
      inner_smul_right, he₀ψ]
    ring
  have hnorm_eq : (Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by
    have h := congr_arg norm (hiso.symm.trans hcl)
    simpa only [norm_mul, RCLike.norm_conj, norm_exp_I_mul, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)] using h
  have hinv_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hone : (1 : ℝ) = (Real.sqrt 2)⁻¹ :=
    mul_left_cancel₀ hinv_ne (by rw [mul_one]; exact hnorm_eq)
  have hsqrt_eq_one : Real.sqrt 2 = 1 := inv_eq_one.mp hone.symm
  have h2eq1 : (2 : ℝ) = 1 := by
    calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = 1 := by rw [hsqrt_eq_one, one_pow]
  norm_num at h2eq1

/-- General Hilbert-space no-cloning theorem: in any complex inner product space admitting two
orthonormal vectors `e₀` and `e₁`, no linear isometry `U : (H ⊗[ℂ] H) →ₗᵢ[ℂ] (H ⊗[ℂ] H)` can clone
all unit states against a unit blank state `B` up to an arbitrary state-dependent phase
`α : H → H → ℝ`. -/
theorem no_cloning_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e₀ e₁ : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : inner ℂ e₀ e₁ = 0)
    (U : (H ⊗[ℂ] H) →ₗᵢ[ℂ] (H ⊗[ℂ] H)) (α : H → H → ℝ) :
    ¬ ∀ φ B : H, ‖φ‖ = 1 → ‖B‖ = 1 →
        U (φ ⊗ₜ[ℂ] B) = Complex.exp (Complex.I * α φ B) • (φ ⊗ₜ[ℂ] φ) :=
  fun hclone ↦ no_cloning_of_orthonormal_blank he₀ he₁ horth he₀ U (fun φ ↦ α φ e₀)
    fun φ hφ ↦ hclone φ e₀ hφ he₀

/-- Fixed-blank no-cloning theorem on any finite-dimensional complex Hilbert space `H` of dimension
at least `2`: for every unit blank state `B : H`, there is no unitary operator `U` cloning all
unit states `φ` onto `B` up to a state-dependent phase `α : H → ℝ`. -/
theorem no_cloning_blank {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (hdim : 2 ≤ Module.finrank ℂ H) {B : H} (hB : ‖B‖ = 1) :
    ¬ ∃ (U : (H ⊗[ℂ] H) ≃ₗᵢ[ℂ] (H ⊗[ℂ] H)) (α : H → ℝ),
        ∀ φ : H, ‖φ‖ = 1 → U (φ ⊗ₜ[ℂ] B) = Complex.exp (Complex.I * α φ) • (φ ⊗ₜ[ℂ] φ) := by
  rintro ⟨U, α, hU⟩
  let b := stdOrthonormalBasis ℂ H
  let i₀ : Fin (Module.finrank ℂ H) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ H) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  exact no_cloning_of_orthonormal_blank (b.norm_eq_one i₀) (b.norm_eq_one i₁)
    (by simp [b.inner_eq_ite, hne]) hB U.toLinearIsometry α hU

/-- No-cloning theorem on any finite-dimensional complex Hilbert space `H` of dimension at least
`2`: there is no unitary operator `U : (H ⊗[ℂ] H) ≃ₗᵢ[ℂ] (H ⊗[ℂ] H)` and phase function
`α : H → H → ℝ` such that `U (φ ⊗ₜ B) = e^{i α(φ, B)} (φ ⊗ₜ φ)` for all unit vectors `φ, B : H`. -/
theorem no_cloning {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (hdim : 2 ≤ Module.finrank ℂ H) :
    ¬ ∃ (U : (H ⊗[ℂ] H) ≃ₗᵢ[ℂ] (H ⊗[ℂ] H)) (α : H → H → ℝ),
        ∀ φ B : H, ‖φ‖ = 1 → ‖B‖ = 1 →
          U (φ ⊗ₜ[ℂ] B) = Complex.exp (Complex.I * α φ B) • (φ ⊗ₜ[ℂ] φ) :=
  fun ⟨U, α, hU⟩ ↦
    no_cloning_blank hdim ((stdOrthonormalBasis ℂ H).norm_eq_one ⟨0, by omega⟩)
      ⟨U, fun φ ↦ α φ (stdOrthonormalBasis ℂ H ⟨0, by omega⟩),
        fun φ hφ ↦ hU φ _ hφ ((stdOrthonormalBasis ℂ H).norm_eq_one ⟨0, by omega⟩)⟩

/-- Specialization of the no-cloning theorem to the 1-qubit Hilbert space `QubitSpace`. -/
theorem no_cloning_qubitSpace :
    ¬ ∃ (U : (QubitSpace ⊗[ℂ] QubitSpace) ≃ₗᵢ[ℂ] (QubitSpace ⊗[ℂ] QubitSpace))
        (α : QubitSpace → QubitSpace → ℝ),
        ∀ φ B : QubitSpace, ‖φ‖ = 1 → ‖B‖ = 1 →
          U (φ ⊗ₜ[ℂ] B) = Complex.exp (Complex.I * α φ B) • (φ ⊗ₜ[ℂ] φ) := by
  exact no_cloning (by simp)

/-- Specialization of the no-cloning theorem to any `n`-qubit Hilbert space `NQubitSpace n`
with `1 ≤ n`. -/
theorem no_cloning_nQubitSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (U : (NQubitSpace n ⊗[ℂ] NQubitSpace n) ≃ₗᵢ[ℂ] (NQubitSpace n ⊗[ℂ] NQubitSpace n))
        (α : NQubitSpace n → NQubitSpace n → ℝ),
        ∀ φ B : NQubitSpace n, ‖φ‖ = 1 → ‖B‖ = 1 →
          U (φ ⊗ₜ[ℂ] B) = Complex.exp (Complex.I * α φ B) • (φ ⊗ₜ[ℂ] φ) := by
  refine no_cloning ?_
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn

end Papers.arxiv_2312_14807

end
