module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guannan Chen, Mohammadali Foroozandeh,
   Chris Budd, Pranav Singh, "Quantum simulation of highly-oscillatory many-body Hamiltonians
   for near-term devices", arXiv:2312.08310 (v1), https://arxiv.org/abs/2312.08310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_08310.CircuitComplexity
public import Papers.arxiv_2312_08310.TrotterCircuit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Effective LCU Hamiltonians, Control Pulses, and Spin-System Benchmarks

Effective Hamiltonian LCU representation, dense and sparse spectral-norm scaling bounds, chirped
and Gaussian control-pulse families, and the three-spin isotropic and non-isotropic benchmark
systems of `arXiv:2312.08310v1`, establishing joint intended-domain applicability of the main
Magnus, commutator-elimination, Euler-factorization, and global Yoshida error-bound theorems.

## Main declarations

- **Effective LCU form and spectral scaling**: `effectiveHam`, `pauliSite_mul_mem_unitaryGroup`,
  `effectiveHam_eq_lcu`, `norm_fullHam_le_dense`, `norm_fullHam_le_sparse`.
- **Chirped and Gaussian pulses**: `superGaussianEnvelope`, `chirpFreq`, `chirpPhase`,
  `hasDerivAt_chirpPhase`, `chirpAdiabaticity`, `chirpMaxAmp`, `chirpPulseX`, `chirpPulseY`,
  `contDiff_chirpPulseX`, `contDiff_chirpPulseY`, `chirpPulseX_sq_add_chirpPulseY_sq`,
  `gaussianNormFactor`, `gaussianNormFactor_pos`, `integral_gaussianEnvelope_eq_one`,
  `gaussianPulseX`, `gaussianPulseY`, `contDiff_gaussianPulseX`, `contDiff_gaussianPulseY`,
  `gaussianPulseX_sq_add_gaussianPulseY_sq`.
- **Three-spin isotropic NMR benchmark**: `ex1Offsets`, `ex1CouplingMatrix`, `ex1Tensor`,
  `ex1Tensor_isIsotropic`, `ex1Tensor_isStrictlyPairwise`, `ex1Tensor_hasNoMixedCouplings`,
  `ex1Tensor_isSymmetric`, `ex1Tensor_interactionHam_ne_zero`, `ex1Duration`,
  `ex1ChirpedPulseX`, `ex1ChirpedPulseY`, `ex1ChirpedControls`, `ex1ChirpedControls_nonconst`,
  `ex1_chirped_main_theorems_apply`, `ex1GaussianPulseX`, `ex1GaussianPulseY`,
  `ex1GaussianControls`, `ex1GaussianControls_nonconst`, `ex1_gaussian_main_theorems_apply`.
- **Three-spin non-isotropic benchmarks**: `ex2Phases`, `ex2Bandwidths`, `ex2Controls`,
  `ex2Controls_nonconst`, `ex2NoMixedTensor`, `ex2NoMixedTensor_isStrictlyPairwise`,
  `ex2NoMixedTensor_hasNoMixedCouplings`, `ex2NoMixedTensor_isSymmetric`,
  `ex2NoMixedTensor_not_isotropic`, `ex2_noMixed_main_theorems_apply`, `ex2MixedTensor`,
  `ex2MixedTensor_isStrictlyPairwise`, `ex2MixedTensor_isSymmetric`,
  `ex2MixedTensor_has_mixed`, `ex2_mixed_elimination_applies`.

## Source correspondence

- `3_approx_matrix_exp.tex` (`arXiv:2312.08310v1`):
  `\label{eq: LCU}`.
- `4_trotterized_circuit.tex` (`arXiv:2312.08310v1`):
  `\label{sec: overall complexity}`.
- `5_results.tex` (`arXiv:2312.08310v1`):
  `\label{eq: pxpy start}`–`\label{eq: pxpy end}`, `\label{table: mixed coupling}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08310

open scoped Matrix MatrixGroups Matrix.Norms.L2Operator

/-- File-local real normed algebra structure on $M$-qubit matrices under the $\ell^2$
operator norm. -/
noncomputable local instance instSpinExamplesL2OpAlgReal {M : ℕ} :
    NormedAlgebra ℝ (QubitMat M) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 1. Effective Hamiltonian LCU Form and Dense/Sparse Spectral Scaling -/

/-- Effective Hamiltonian
$\widetilde{\mathcal{H}} = \frac{i}{h}\Omega(\mathbf{a}, \mathcal{C}, h)$
associated with a common-structure exponent $\Omega(\mathbf{a}, \mathcal{C}, h)$. -/
noncomputable def effectiveHam {M : ℕ} (a : SpinVec M ℝ) (C : InteractionTensor M) (h : ℝ) :
    QubitMat M :=
  (Complex.I / (h : ℂ)) • commonStructure a C h

/-- Definitional formula for `effectiveHam`. -/
lemma effectiveHam_def {M : ℕ} (a : SpinVec M ℝ) (C : InteractionTensor M) (h : ℝ) :
    effectiveHam a C h = (Complex.I / (h : ℂ)) • commonStructure a C h := by rfl

/-- Every product of two sitewise Pauli operators belongs to the unitary group
$\mathrm{U}(2^M)$. -/
theorem pauliSite_mul_mem_unitaryGroup (M : ℕ) (α β : PauliAxis) (j k : Fin M) :
    pauliSite M α j * pauliSite M β k ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ :=
  Submonoid.mul_mem _ (pauliSite_mem_unitaryGroup M α j) (pauliSite_mem_unitaryGroup M β k)

/-- Linear combination of unitaries (LCU) expansion of the effective Hamiltonian
$\widetilde{\mathcal{H}} = \frac{i}{h} \Omega(\mathbf{a}, \mathcal{C}, h)$ for nonzero $h$. -/
theorem effectiveHam_eq_lcu {M : ℕ} (a : SpinVec M ℝ) (C : InteractionTensor M)
    {h : ℝ} (hh : h ≠ 0) :
    effectiveHam a C h =
      (∑ α : PauliAxis, ∑ k : Fin M, ((a α k / h : ℝ) : ℂ) • pauliSite M α k) +
        ((1 / 2 : ℝ) : ℂ) •
          ∑ α : PauliAxis, ∑ β : PauliAxis, ∑ j : Fin M, ∑ k : Fin M,
            (C α β j k : ℂ) • (pauliSite M α j * pauliSite M β k) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hcs : commonStructure a C h =
      (-Complex.I) • singleSpinTerm a + (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C := rfl
  have hsingle : singleSpinTerm a =
      ∑ α : PauliAxis, ∑ k : Fin M, (a α k : ℂ) • pauliSite M α k := rfl
  have hinter : interactionOp C =
      ∑ α : PauliAxis, ∑ β : PauliAxis, ∑ j : Fin M, ∑ k : Fin M,
        (C α β j k : ℂ) • (pauliSite M α j * pauliSite M β k) := rfl
  have hcoeff1 : (Complex.I / (h : ℂ)) * (-Complex.I) = (1 : ℂ) / (h : ℂ) := by
    field_simp [hhC]
    linear_combination -Complex.I_sq
  have hcoeff2 :
      (Complex.I / (h : ℂ)) * (-Complex.I * ((h / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    rw [show (Complex.I / (h : ℂ)) * (-Complex.I * ((h / 2 : ℝ) : ℂ)) =
        ((Complex.I / (h : ℂ)) * (-Complex.I)) * ((h / 2 : ℝ) : ℂ) by ring, hcoeff1]
    push_cast
    field_simp [hhC]
  rw [effectiveHam_def, hcs, smul_add, smul_smul, smul_smul, hcoeff1, hcoeff2, hsingle, hinter]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-- Quadratic $O(M^2)$ spectral-norm upper bound for a dense strictly pairwise many-body spin
Hamiltonian. -/
theorem norm_fullHam_le_dense {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (t : ℝ) :
    ‖fullHam e C t‖ ≤
      3 * (M : ℝ) * spinVecInftyNorm (e t) +
        (9 / 2 : ℝ) * (M : ℝ) * ((M : ℝ) - 1) * maxCouplingNorm C := by
  have hnnz : (nnzCoupling C : ℝ) ≤ 9 * (M : ℝ) * ((M : ℝ) - 1) := by
    have hnat : (nnzCoupling C : ℝ) ≤ ((9 * M * (M - 1) : ℕ) : ℝ) := by
      exact_mod_cast nnzCoupling_le hC
    have hcast : ((9 * M * (M - 1) : ℕ) : ℝ) = 9 * (M : ℝ) * ((M : ℝ) - 1) := by
      cases M with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        ring
    rwa [hcast] at hnat
  have hmax := maxCouplingNorm_nonneg C
  have hbase := norm_fullHam_le e C t
  nlinarith

/-- Linear $O(M)$ spectral-norm upper bound for a sparse spin Hamiltonian whose interaction tensor
has at most $9 d M$ nonzero entries. -/
theorem norm_fullHam_le_sparse {M d : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hsparse : nnzCoupling C ≤ 9 * d * M) (t : ℝ) :
    ‖fullHam e C t‖ ≤
      3 * (M : ℝ) * spinVecInftyNorm (e t) +
        (9 / 2 : ℝ) * (d : ℝ) * (M : ℝ) * maxCouplingNorm C := by
  have hnnz : (nnzCoupling C : ℝ) ≤ 9 * (d : ℝ) * (M : ℝ) := by exact_mod_cast hsparse
  have hmax := maxCouplingNorm_nonneg C
  have hbase := norm_fullHam_le e C t
  nlinarith

/-! ### 2. Chirped and Gaussian Control Pulses -/

/-- Super-Gaussian amplitude envelope
$A(t) = A_{\max} \exp\!\bigl(-4 (2 t / \tau_p - 1)^\eta\bigr)$. -/
noncomputable def superGaussianEnvelope (Amax τp : ℝ) (η : ℕ) (t : ℝ) : ℝ :=
  Amax * Real.exp (-4 * (2 * t / τp - 1) ^ η)

/-- Definitional formula for `superGaussianEnvelope`. -/
lemma superGaussianEnvelope_def (Amax τp : ℝ) (η : ℕ) (t : ℝ) :
    superGaussianEnvelope Amax τp η t = Amax * Real.exp (-4 * (2 * t / τp - 1) ^ η) := by rfl

/-- Linearly swept instantaneous chirp frequency $\omega(t) = \pi \Delta F (2 t / \tau_p - 1)$. -/
noncomputable def chirpFreq (ΔF τp t : ℝ) : ℝ :=
  Real.pi * ΔF * (2 * t / τp - 1)

/-- Definitional formula for `chirpFreq`. -/
lemma chirpFreq_def (ΔF τp t : ℝ) :
    chirpFreq ΔF τp t = Real.pi * ΔF * (2 * t / τp - 1) := by rfl

/-- Quadratic chirp phase $\phi(t) = \phi_0 + \pi \Delta F\, t (t / \tau_p - 1)$. -/
noncomputable def chirpPhase (φ₀ ΔF τp t : ℝ) : ℝ :=
  φ₀ + Real.pi * ΔF * t * (t / τp - 1)

/-- Definitional formula for `chirpPhase`. -/
lemma chirpPhase_def (φ₀ ΔF τp t : ℝ) :
    chirpPhase φ₀ ΔF τp t = φ₀ + Real.pi * ΔF * t * (t / τp - 1) := by rfl

/-- The time derivative of the quadratic chirp phase equals the linear sweep frequency
$\omega(t) = \pi \Delta F (2 t / \tau_p - 1)$. -/
theorem hasDerivAt_chirpPhase (φ₀ ΔF : ℝ) {τp : ℝ} (hτp : τp ≠ 0) (t : ℝ) :
    HasDerivAt (chirpPhase φ₀ ΔF τp) (chirpFreq ΔF τp t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * ΔF * s) (Real.pi * ΔF * 1) t :=
    (hasDerivAt_id t).const_mul (Real.pi * ΔF)
  have h2 : HasDerivAt (fun s : ℝ ↦ s / τp - 1) (1 / τp - 0) t :=
    ((hasDerivAt_id t).div_const τp).sub (hasDerivAt_const t (1 : ℝ))
  have hadd : HasDerivAt (fun s : ℝ ↦ φ₀ + Real.pi * ΔF * s * (s / τp - 1))
      (0 + ((Real.pi * ΔF * 1) * (t / τp - 1) + (Real.pi * ΔF * t) * (1 / τp - 0))) t :=
    (hasDerivAt_const t φ₀).add (h1.mul h2)
  rw [show chirpPhase φ₀ ΔF τp = fun s ↦ φ₀ + Real.pi * ΔF * s * (s / τp - 1)
    from funext (chirpPhase_def φ₀ ΔF τp)]
  convert hadd using 1
  rw [chirpFreq_def]
  field_simp [hτp]
  ring

/-- Adiabaticity factor $\mathcal{Q}_0(\theta) = \frac{2}{\pi} \ln\!\bigl(\frac{2}{\cos\theta + 1}
\bigr)$ associated with flip angle $\theta$. -/
noncomputable def chirpAdiabaticity (θ : ℝ) : ℝ :=
  (2 / Real.pi) * Real.log (2 / (Real.cos θ + 1))

/-- Definitional formula for `chirpAdiabaticity`. -/
lemma chirpAdiabaticity_def (θ : ℝ) :
    chirpAdiabaticity θ = (2 / Real.pi) * Real.log (2 / (Real.cos θ + 1)) := by rfl

/-- Peak amplitude $A_{\max} = \sqrt{2 \pi \Delta F \mathcal{Q}_0 / \tau_p}$ of a chirped
pulse. -/
noncomputable def chirpMaxAmp (ΔF τp Q₀ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * ΔF * Q₀ / τp)

/-- Definitional formula for `chirpMaxAmp`. -/
lemma chirpMaxAmp_def (ΔF τp Q₀ : ℝ) :
    chirpMaxAmp ΔF τp Q₀ = Real.sqrt (2 * Real.pi * ΔF * Q₀ / τp) := by rfl

/-- In-phase ($X$) component $p_x(t) = A(t) \cos \phi(t)$ of a chirped pulse. -/
noncomputable def chirpPulseX (Amax φ₀ ΔF τp : ℝ) (η : ℕ) (t : ℝ) : ℝ :=
  superGaussianEnvelope Amax τp η t * Real.cos (chirpPhase φ₀ ΔF τp t)

/-- Definitional formula for `chirpPulseX`. -/
lemma chirpPulseX_def (Amax φ₀ ΔF τp : ℝ) (η : ℕ) (t : ℝ) :
    chirpPulseX Amax φ₀ ΔF τp η t =
      superGaussianEnvelope Amax τp η t * Real.cos (chirpPhase φ₀ ΔF τp t) := by rfl

/-- Quadrature ($Y$) component $p_y(t) = A(t) \sin \phi(t)$ of a chirped pulse. -/
noncomputable def chirpPulseY (Amax φ₀ ΔF τp : ℝ) (η : ℕ) (t : ℝ) : ℝ :=
  superGaussianEnvelope Amax τp η t * Real.sin (chirpPhase φ₀ ΔF τp t)

/-- Definitional formula for `chirpPulseY`. -/
lemma chirpPulseY_def (Amax φ₀ ΔF τp : ℝ) (η : ℕ) (t : ℝ) :
    chirpPulseY Amax φ₀ ΔF τp η t =
      superGaussianEnvelope Amax τp η t * Real.sin (chirpPhase φ₀ ΔF τp t) := by rfl

private lemma contDiff_superGaussianEnvelope (Amax τp : ℝ) (η : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (superGaussianEnvelope Amax τp η) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 2 * t / τp - 1) :=
    ((contDiff_const.mul contDiff_id).div_const τp).sub contDiff_const
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (hlin.pow η)))

private lemma contDiff_chirpPhase (φ₀ ΔF τp : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (chirpPhase φ₀ ΔF τp) :=
  contDiff_const.add
    ((contDiff_const.mul contDiff_id).mul ((contDiff_id.div_const τp).sub contDiff_const))

/-- The in-phase chirped pulse component $p_x(t)$ is $C^\infty$ for all pulse parameters. -/
theorem contDiff_chirpPulseX (Amax φ₀ ΔF τp : ℝ) (η : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (chirpPulseX Amax φ₀ ΔF τp η) :=
  (contDiff_superGaussianEnvelope Amax τp η).mul
    (Real.contDiff_cos.comp (contDiff_chirpPhase φ₀ ΔF τp))

/-- The quadrature chirped pulse component $p_y(t)$ is $C^\infty$ for all pulse parameters. -/
theorem contDiff_chirpPulseY (Amax φ₀ ΔF τp : ℝ) (η : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (chirpPulseY Amax φ₀ ΔF τp η) :=
  (contDiff_superGaussianEnvelope Amax τp η).mul
    (Real.contDiff_sin.comp (contDiff_chirpPhase φ₀ ΔF τp))

/-- The squared pulse amplitude recovers the squared super-Gaussian envelope:
$p_x(t)^2 + p_y(t)^2 = A(t)^2$. -/
theorem chirpPulseX_sq_add_chirpPulseY_sq (Amax φ₀ ΔF τp : ℝ) (η : ℕ) (t : ℝ) :
    chirpPulseX Amax φ₀ ΔF τp η t ^ 2 + chirpPulseY Amax φ₀ ΔF τp η t ^ 2 =
      superGaussianEnvelope Amax τp η t ^ 2 := by
  rw [chirpPulseX_def, chirpPulseY_def]
  linear_combination
    superGaussianEnvelope Amax τp η t ^ 2 * Real.cos_sq_add_sin_sq (chirpPhase φ₀ ΔF τp t)

/-- Normalization integral $\int_0^{\tau_p} \exp\!\bigl(-4 (2 s / \tau_p - 1)^\eta\bigr)\,
\mathrm{d}s$ appearing in the selective Gaussian pulse. -/
noncomputable def gaussianNormFactor (τp : ℝ) (η : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..τp, Real.exp (-4 * (2 * s / τp - 1) ^ η)

/-- Definitional formula for `gaussianNormFactor`. -/
lemma gaussianNormFactor_def (τp : ℝ) (η : ℕ) :
    gaussianNormFactor τp η = ∫ s in (0 : ℝ)..τp, Real.exp (-4 * (2 * s / τp - 1) ^ η) := by rfl

/-- In-phase ($X$) component of the selective Gaussian control pulse. -/
noncomputable def gaussianPulseX (θ ω φ₀ τp : ℝ) (η : ℕ) (t : ℝ) : ℝ :=
  θ * (Real.exp (-4 * (2 * t / τp - 1) ^ η) / gaussianNormFactor τp η) *
    Real.cos (φ₀ + 2 * ω * t)

/-- Definitional formula for `gaussianPulseX`. -/
lemma gaussianPulseX_def (θ ω φ₀ τp : ℝ) (η : ℕ) (t : ℝ) :
    gaussianPulseX θ ω φ₀ τp η t =
      θ * (Real.exp (-4 * (2 * t / τp - 1) ^ η) / gaussianNormFactor τp η) *
        Real.cos (φ₀ + 2 * ω * t) := by rfl

/-- Quadrature ($Y$) component of the selective Gaussian control pulse. -/
noncomputable def gaussianPulseY (θ ω φ₀ τp : ℝ) (η : ℕ) (t : ℝ) : ℝ :=
  θ * (Real.exp (-4 * (2 * t / τp - 1) ^ η) / gaussianNormFactor τp η) *
    Real.sin (φ₀ + 2 * ω * t)

/-- Definitional formula for `gaussianPulseY`. -/
lemma gaussianPulseY_def (θ ω φ₀ τp : ℝ) (η : ℕ) (t : ℝ) :
    gaussianPulseY θ ω φ₀ τp η t =
      θ * (Real.exp (-4 * (2 * t / τp - 1) ^ η) / gaussianNormFactor τp η) *
        Real.sin (φ₀ + 2 * ω * t) := by rfl

private lemma contDiff_gaussianEnvelope (θ τp : ℝ) (η : ℕ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ θ * (Real.exp (-4 * (2 * t / τp - 1) ^ η) /
      gaussianNormFactor τp η)) := by
  have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ 2 * t / τp - 1) :=
    ((contDiff_const.mul contDiff_id).div_const τp).sub contDiff_const
  exact contDiff_const.mul
    ((Real.contDiff_exp.comp (contDiff_const.mul (hlin.pow η))).div_const _)

/-- The in-phase Gaussian pulse component is $C^2$ for all pulse parameters. -/
theorem contDiff_gaussianPulseX (θ ω φ₀ τp : ℝ) (η : ℕ) :
    ContDiff ℝ 2 (gaussianPulseX θ ω φ₀ τp η) :=
  (contDiff_gaussianEnvelope θ τp η).mul
    (Real.contDiff_cos.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

/-- The quadrature Gaussian pulse component is $C^2$ for all pulse parameters. -/
theorem contDiff_gaussianPulseY (θ ω φ₀ τp : ℝ) (η : ℕ) :
    ContDiff ℝ 2 (gaussianPulseY θ ω φ₀ τp η) :=
  (contDiff_gaussianEnvelope θ τp η).mul
    (Real.contDiff_sin.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

/-- For every positive pulse duration $\tau_p > 0$ and exponent $\eta \in \mathbb{N}$, the Gaussian
normalization integral is strictly positive (guarding division by `gaussianNormFactor τp η`). -/
theorem gaussianNormFactor_pos {τp : ℝ} (hτp : 0 < τp) (η : ℕ) :
    0 < gaussianNormFactor τp η := by
  rw [gaussianNormFactor_def]
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-4 * (2 * s / τp - 1) ^ η)) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((((continuous_const.mul continuous_id).div_const τp).sub
        continuous_const).pow η))
  exact intervalIntegral.integral_pos hτp hcont.continuousOn
    (fun s _ ↦ (Real.exp_pos _).le) ⟨0, Set.left_mem_Icc.mpr hτp.le, Real.exp_pos _⟩

/-- For every $\tau_p > 0$ and $\eta \in \mathbb{N}$, the normalized selective Gaussian envelope
integrates to $1$ over $[0, \tau_p]$. -/
theorem integral_gaussianEnvelope_eq_one {τp : ℝ} (hτp : 0 < τp) (η : ℕ) :
    ∫ t in (0 : ℝ)..τp,
      (Real.exp (-4 * (2 * t / τp - 1) ^ η) / gaussianNormFactor τp η) = 1 := by
  rw [intervalIntegral.integral_div, ← gaussianNormFactor_def,
    div_self (gaussianNormFactor_pos hτp η).ne']

/-- The squared Gaussian pulse amplitude recovers the squared normalized Gaussian envelope. -/
theorem gaussianPulseX_sq_add_gaussianPulseY_sq (θ ω φ₀ τp : ℝ) (η : ℕ) (t : ℝ) :
    gaussianPulseX θ ω φ₀ τp η t ^ 2 + gaussianPulseY θ ω φ₀ τp η t ^ 2 =
      (θ * (Real.exp (-4 * (2 * t / τp - 1) ^ η) / gaussianNormFactor τp η)) ^ 2 := by
  rw [gaussianPulseX_def, gaussianPulseY_def]
  linear_combination
    (θ * (Real.exp (-4 * (2 * t / τp - 1) ^ η) / gaussianNormFactor τp η)) ^ 2 *
      Real.cos_sq_add_sin_sq (φ₀ + 2 * ω * t)

/-! ### Helper Lemmas for Benchmark Tensors and Compact-Interval Derivative Bounds -/

private noncomputable def sym3CouplingBlock (j12 j13 j23 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.pi / 2) • Matrix.of fun (i j : Fin 3) ↦
    match i, j with
    | 0, 1 | 1, 0 => j12
    | 0, 2 | 2, 0 => j13
    | 1, 2 | 2, 1 => j23
    | _, _ => 0

private lemma sym3CouplingBlock_transpose (j12 j13 j23 : ℝ) :
    (sym3CouplingBlock j12 j13 j23)ᵀ = sym3CouplingBlock j12 j13 j23 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym3CouplingBlock]

private lemma sym3CouplingBlock_diag (j12 j13 j23 : ℝ) (i : Fin 3) :
    sym3CouplingBlock j12 j13 j23 i i = 0 := by
  fin_cases i <;> simp [sym3CouplingBlock]

private lemma pauliSite_mul_diag_false {M : ℕ} (α β : PauliAxis) {j k : Fin M} (hjk : j ≠ k) :
    (pauliSite M α j * pauliSite M β k) (fun _ ↦ false) (fun _ ↦ false) =
      if α = .Z ∧ β = .Z then 1 else 0 := by
  rw [← siteOp_pauliMat, ← siteOp_pauliMat, siteOp_eq_tensorOp, siteOp_eq_tensorOp,
    tensorOp_mul, tensorOp_apply]
  have hdiag0 : ∀ (γ : PauliAxis) (b : Fin 2), γ ≠ .Z → pauliMat γ b b = 0 := fun γ b hγ ↦ by
    cases γ with
    | X => fin_cases b <;> simp
    | Y => fin_cases b <;> simp
    | Z => exact absurd rfl hγ
  have hZsq : ∀ b : Fin 2, pauliMat .Z b b * pauliMat .Z b b = 1 := fun b ↦ by
    fin_cases b <;> simp
  split_ifs with hZZ
  · rcases hZZ with ⟨rfl, rfl⟩
    have hkmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hkmem]
    have hrest :
        (∏ i ∈ (Finset.univ.erase j).erase k,
          ((if i = j then pauliMat .Z else 1) * (if i = k then pauliMat .Z else 1))
            (finTwoEquiv.symm false) (finTwoEquiv.symm false)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hij, hik]
    simp only [↓reduceIte, hjk, hjk.symm, mul_one, one_mul, hrest, hZsq]
  · by_cases hα : α = .Z
    · have hβ : β ≠ .Z := fun h ↦ hZZ ⟨hα, h⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [hjk.symm, hdiag0 β _ hβ]
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hjk, hdiag0 α _ hα]

private lemma interactionHam_diag_false {M : ℕ} {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) :
    interactionHam C (fun _ ↦ false) (fun _ ↦ false) =
      ((1 / 2 : ℝ) : ℂ) * ∑ j : Fin M, ∑ k : Fin M, (C .Z .Z j k : ℂ) := by
  have hh : interactionHam C = ((1 / 2 : ℝ) : ℂ) • interactionOp C := rfl
  have ho : interactionOp C =
      ∑ α : PauliAxis, ∑ β : PauliAxis, ∑ j : Fin M, ∑ k : Fin M,
        (C α β j k : ℂ) • (pauliSite M α j * pauliSite M β k) := rfl
  rw [hh, ho, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single PauliAxis.Z]
  · rw [Finset.sum_eq_single PauliAxis.Z]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [hC .Z .Z j]
      · simp [pauliSite_mul_diag_false .Z .Z hjk]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [hC .Z β j]
      · simp [pauliSite_mul_diag_false .Z β hjk, hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro α _ hα
    refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [hC α β j]
    · simp [pauliSite_mul_diag_false α β hjk, hα]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_nonneg_bound_on_Icc {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hf.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun t ht ↦ (hB t ht).trans (le_max_left _ _)⟩

private lemma exists_c2_control_bounds {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, ContDiff ℝ 2 (fun t ↦ e t α k)) (C : InteractionTensor M) (a b : ℝ) :
    ∃ ρ γ γ₂ : ℝ, 0 ≤ ρ ∧ 0 ≤ γ ∧ 0 ≤ γ₂ ∧
      (∀ t ∈ Set.Icc a b, ‖fullHam e C t‖ ≤ ρ) ∧
      (∀ t ∈ Set.Icc a b, ∀ α k, |deriv (fun s ↦ e s α k) t| ≤ γ) ∧
      (∀ t ∈ Set.Icc a b, ∀ α k, |deriv (deriv (fun s ↦ e s α k)) t| ≤ γ₂) := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_nonneg_bound_on_Icc (contDiff_schrodingerGen he C).continuous a b
  have hcont1 : ∀ p : PauliAxis × Fin M, Continuous (deriv (fun s ↦ e s p.1 p.2)) := fun p ↦
    ((contDiff_succ_iff_deriv (n := 1)).mp (he p.1 p.2)).2.2.continuous
  have hcont2 : ∀ p : PauliAxis × Fin M, Continuous (deriv (deriv (fun s ↦ e s p.1 p.2))) :=
    fun p ↦
      have hc1 : ContDiff ℝ 1 (deriv (fun s ↦ e s p.1 p.2)) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp (he p.1 p.2)).2.2
      ((contDiff_succ_iff_deriv (n := 0)).mp hc1).2.2.continuous
  choose B1 hB1_nonneg hB1 using fun p ↦ exists_nonneg_bound_on_Icc (hcont1 p) a b
  choose B2 hB2_nonneg hB2 using fun p ↦ exists_nonneg_bound_on_Icc (hcont2 p) a b
  refine ⟨ρ, ∑ p : PauliAxis × Fin M, B1 p, ∑ p : PauliAxis × Fin M, B2 p, hρ0,
    Finset.sum_nonneg fun p _ ↦ hB1_nonneg p, Finset.sum_nonneg fun p _ ↦ hB2_nonneg p,
    fun t ht ↦ ?_, fun t ht α k ↦ ?_, fun t ht α k ↦ ?_⟩
  · have hA : schrodingerGen e C t = (-Complex.I) • fullHam e C t := rfl
    have hnorm : ‖fullHam e C t‖ = ‖schrodingerGen e C t‖ := by
      rw [hA, norm_smul, norm_neg, Complex.norm_I, one_mul]
    rw [hnorm]
    exact hρ t ht
  · exact (Real.norm_eq_abs _ ▸ hB1 (α, k) t ht).trans
      (Finset.single_le_sum (fun p _ ↦ hB1_nonneg p) (Finset.mem_univ (α, k)))
  · exact (Real.norm_eq_abs _ ▸ hB2 (α, k) t ht).trans
      (Finset.single_le_sum (fun p _ ↦ hB2_nonneg p) (Finset.mem_univ (α, k)))

/-! ### 3. Three-Spin Isotropic NMR Benchmark System -/

/-- Spin frequency offsets $\boldsymbol{\Omega} = (2000, 1500, 1600)\,\mathrm{Hz}$ for the
three-spin homonuclear NMR benchmark. -/
def ex1Offsets : Fin 3 → ℝ :=
  ![2000, 1500, 1600]

/-- Definitional formula for `ex1Offsets`. -/
lemma ex1Offsets_def : ex1Offsets = ![2000, 1500, 1600] := by rfl

/-- Common isotropic coupling matrix $\frac{\pi}{2} J$ with $J_{1,2} = 7\,\mathrm{Hz}$,
$J_{1,3} = 12\,\mathrm{Hz}$, and $J_{2,3} = 20\,\mathrm{Hz}$. -/
noncomputable def ex1CouplingMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  sym3CouplingBlock 7 12 20

/-- Definitional formula for `ex1CouplingMatrix`. -/
lemma ex1CouplingMatrix_def :
    ex1CouplingMatrix =
      (Real.pi / 2) • Matrix.of fun (i j : Fin 3) ↦
        match i, j with
        | 0, 1 | 1, 0 => (7 : ℝ)
        | 0, 2 | 2, 0 => 12
        | 1, 2 | 2, 1 => 20
        | _, _ => 0 := by rfl

/-- Three-spin isotropic interaction tensor built from `ex1CouplingMatrix`. -/
noncomputable def ex1Tensor : InteractionTensor 3 :=
  isotropicTensor ex1CouplingMatrix

/-- Definitional formula for `ex1Tensor`. -/
lemma ex1Tensor_def : ex1Tensor = isotropicTensor ex1CouplingMatrix := by rfl

/-- `ex1Tensor` satisfies the isotropic coupling condition with matrix `ex1CouplingMatrix`. -/
theorem ex1Tensor_isIsotropic : IsIsotropicCoupling ex1Tensor ex1CouplingMatrix :=
  ⟨sym3CouplingBlock_transpose 7 12 20, sym3CouplingBlock_diag 7 12 20,
    fun α β ↦ isotropicTensor_def ex1CouplingMatrix α β⟩

/-- `ex1Tensor` is strictly pairwise. -/
theorem ex1Tensor_isStrictlyPairwise : IsStrictlyPairwise ex1Tensor :=
  ex1Tensor_isIsotropic.isStrictlyPairwise

/-- `ex1Tensor` has no mixed couplings. -/
theorem ex1Tensor_hasNoMixedCouplings : HasNoMixedCouplings ex1Tensor :=
  ex1Tensor_isIsotropic.hasNoMixedCouplings

/-- Every coupling block of `ex1Tensor` is symmetric. -/
theorem ex1Tensor_isSymmetric : IsSymmetricCoupling ex1Tensor :=
  ex1Tensor_isIsotropic.isSymmetricCoupling

/-- The isotropic interaction Hamiltonian of `ex1Tensor` is nonzero. -/
theorem ex1Tensor_interactionHam_ne_zero : interactionHam ex1Tensor ≠ 0 := by
  intro h0
  have hdiag := congrFun (congrFun h0 (fun _ ↦ false)) (fun _ ↦ false)
  rw [interactionHam_diag_false ex1Tensor_isStrictlyPairwise, Matrix.zero_apply] at hdiag
  have hsum : (∑ j : Fin 3, ∑ k : Fin 3, (ex1Tensor .Z .Z j k : ℂ)) =
      ((39 * Real.pi : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_three, ex1Tensor_def, isotropicTensor_def, ↓reduceIte,
      ex1CouplingMatrix, sym3CouplingBlock, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    push_cast
    ring
  rw [hsum] at hdiag
  have hreal : (1 / 2 : ℝ) * (39 * Real.pi) = 0 := by exact_mod_cast hdiag
  linarith [Real.pi_pos]

/-- Pulse duration $\tau_p = 10\,\mathrm{ms} = 1 / 100\,\mathrm{s}$ for the three-spin
benchmarks. -/
noncomputable def ex1Duration : ℝ :=
  1 / 100

/-- Definitional formula for `ex1Duration`. -/
lemma ex1Duration_def : ex1Duration = 1 / 100 := by rfl

/-- In-phase chirped pulse $p_x(t)$ with $A_{\max} = 2\pi \times 1545$, $\phi_0 = 0$,
$\Delta F = 30\,\mathrm{kHz}$, $\tau_p = 10\,\mathrm{ms}$, and $\eta = 40$. -/
noncomputable def ex1ChirpedPulseX (t : ℝ) : ℝ :=
  chirpPulseX (2 * Real.pi * 1545) 0 30000 ex1Duration 40 t

/-- Definitional formula for `ex1ChirpedPulseX`. -/
lemma ex1ChirpedPulseX_def (t : ℝ) :
    ex1ChirpedPulseX t = chirpPulseX (2 * Real.pi * 1545) 0 30000 ex1Duration 40 t := by rfl

/-- Quadrature chirped pulse $p_y(t)$ with $A_{\max} = 2\pi \times 1545$, $\phi_0 = 0$,
$\Delta F = 30\,\mathrm{kHz}$, $\tau_p = 10\,\mathrm{ms}$, and $\eta = 40$. -/
noncomputable def ex1ChirpedPulseY (t : ℝ) : ℝ :=
  chirpPulseY (2 * Real.pi * 1545) 0 30000 ex1Duration 40 t

/-- Definitional formula for `ex1ChirpedPulseY`. -/
lemma ex1ChirpedPulseY_def (t : ℝ) :
    ex1ChirpedPulseY t = chirpPulseY (2 * Real.pi * 1545) 0 30000 ex1Duration 40 t := by rfl

/-- Identical chirped control vector $\mathbf{e}(t) = \bigl(\frac{1}{2} p_x(t)\mathbf{1},
\frac{1}{2} p_y(t)\mathbf{1}, \pi \boldsymbol{\Omega}\bigr)$ for the three-spin isotropic NMR
benchmark. -/
noncomputable def ex1ChirpedControls : ℝ → SpinVec 3 ℝ :=
  identicalControls (fun t ↦ ex1ChirpedPulseX t / 2) (fun t ↦ ex1ChirpedPulseY t / 2)
    (fun k ↦ Real.pi * ex1Offsets k)

/-- Definitional formula for `ex1ChirpedControls`. -/
lemma ex1ChirpedControls_def :
    ex1ChirpedControls =
      identicalControls (fun t ↦ ex1ChirpedPulseX t / 2) (fun t ↦ ex1ChirpedPulseY t / 2)
        (fun k ↦ Real.pi * ex1Offsets k) := by rfl

/-- The isotropic chirped control vector is genuinely time-dependent. -/
theorem ex1ChirpedControls_nonconst :
    ex1ChirpedControls 0 ≠ ex1ChirpedControls (ex1Duration / 2) := by
  intro heq
  have hX0 := congrFun (congrFun heq .X) 0
  have hval0 : ex1ChirpedControls 0 .X 0 = (2 * Real.pi * 1545 * Real.exp (-4)) / 2 := by
    change ex1ChirpedPulseX 0 / 2 = _
    rw [ex1ChirpedPulseX_def, chirpPulseX_def, superGaussianEnvelope_def, chirpPhase_def,
      ex1Duration_def]
    norm_num
  have hvalMid : ex1ChirpedControls (ex1Duration / 2) .X 0 = -(2 * Real.pi * 1545) / 2 := by
    change ex1ChirpedPulseX (ex1Duration / 2) / 2 = _
    rw [ex1ChirpedPulseX_def, chirpPulseX_def, superGaussianEnvelope_def, chirpPhase_def,
      ex1Duration_def]
    have hphase : 0 + Real.pi * 30000 * (1 / 100 / 2) * (1 / 100 / 2 / (1 / 100) - 1) =
        -((75 : ℕ) * Real.pi) := by push_cast; ring
    rw [hphase, Real.cos_neg, Real.cos_nat_mul_pi]
    norm_num
  rw [hval0, hvalMid] at hX0
  have hpos : 0 < (2 * Real.pi * 1545 * Real.exp (-4)) / 2 := by
    have := Real.pi_pos; have := Real.exp_pos (-4); positivity
  have hneg : -(2 * Real.pi * 1545) / 2 < 0 := by linarith [Real.pi_pos]
  linarith

/-- Joint intended-domain applicability of the isotropic Magnus reduction and isotropic global
fourth-order Yoshida error bound on the three-spin homonuclear chirped-pulse NMR system. -/
theorem ex1_chirped_main_theorems_apply :
    IsIsotropicCoupling ex1Tensor ex1CouplingMatrix ∧
    interactionHam ex1Tensor ≠ 0 ∧
    (∀ tₙ h : ℝ,
      theta2 ex1ChirpedControls ex1Tensor tₙ h =
        commonStructure
          (rVecIsotropic (fun t ↦ ex1ChirpedPulseX t / 2) (fun t ↦ ex1ChirpedPulseY t / 2)
            (fun k ↦ Real.pi * ex1Offsets k) tₙ h)
          ex1Tensor h) ∧
    ∃ ρ γ γ₂ : ℝ, 0 ≤ ρ ∧ 0 ≤ γ ∧ 0 ≤ γ₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration, ‖fullHam ex1ChirpedControls ex1Tensor t‖ ≤ ρ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
        |deriv (fun t ↦ ex1ChirpedPulseX t / 2) t| ≤ γ ∧
          |deriv (fun t ↦ ex1ChirpedPulseY t / 2) t| ≤ γ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
        |deriv (deriv (fun t ↦ ex1ChirpedPulseX t / 2)) t| ≤ γ₂ ∧
          |deriv (deriv (fun t ↦ ex1ChirpedPulseY t / 2)) t| ≤ γ₂) ∧
      ∀ N : ℕ, 0 < N →
        let h := ex1Duration / (N : ℝ)
        ‖TauCeti.linearPropagator (schrodingerGen ex1ChirpedControls ex1Tensor) ex1Duration 0 -
            TauCeti.leftOrderedProd N
              (fun n ↦ yoshidaOmegaStep
                (rVecIsotropic (fun t ↦ ex1ChirpedPulseX t / 2) (fun t ↦ ex1ChirpedPulseY t / 2)
                  (fun k ↦ Real.pi * ex1Offsets k) ((n : ℝ) * h) h)
                ex1Tensor h)‖ ≤
          10000100 * ex1Duration *
            (ρ ^ 5 + (3 : ℝ) * γ * ρ ^ 3 + (3 : ℝ) ^ 2 * γ ^ 2 * ρ + (3 : ℝ) * γ₂ * ρ ^ 2) *
            h ^ 4 := by
  have hpx_c2 : ContDiff ℝ 2 (fun t ↦ ex1ChirpedPulseX t / 2) :=
    ((contDiff_chirpPulseX (2 * Real.pi * 1545) 0 30000 ex1Duration 40).div_const 2).of_le
      (by simp)
  have hpy_c2 : ContDiff ℝ 2 (fun t ↦ ex1ChirpedPulseY t / 2) :=
    ((contDiff_chirpPulseY (2 * Real.pi * 1545) 0 30000 ex1Duration 40).div_const 2).of_le
      (by simp)
  have he_c2 : ∀ α k, ContDiff ℝ 2 (fun t ↦ ex1ChirpedControls t α k) := fun α k ↦ by
    cases α with
    | X => exact hpx_c2
    | Y => exact hpy_c2
    | Z => exact contDiff_const
  obtain ⟨ρ, γ, γ₂, hρ0, hγ0, hγ₂0, hnorm, hderiv1, hderiv2⟩ :=
    exists_c2_control_bounds he_c2 ex1Tensor 0 ex1Duration
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
      |deriv (fun t ↦ ex1ChirpedPulseX t / 2) t| ≤ γ ∧
        |deriv (fun t ↦ ex1ChirpedPulseY t / 2) t| ≤ γ :=
    fun t ht ↦ ⟨hderiv1 t ht .X 0, hderiv1 t ht .Y 0⟩
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
      |deriv (deriv (fun t ↦ ex1ChirpedPulseX t / 2)) t| ≤ γ₂ ∧
        |deriv (deriv (fun t ↦ ex1ChirpedPulseY t / 2)) t| ≤ γ₂ :=
    fun t ht ↦ ⟨hderiv2 t ht .X 0, hderiv2 t ht .Y 0⟩
  refine ⟨ex1Tensor_isIsotropic, ex1Tensor_interactionHam_ne_zero,
    fun tₙ h ↦ theta2_isotropic_eq hpx_c2.continuous hpy_c2.continuous
      (fun k ↦ Real.pi * ex1Offsets k) ex1Tensor_isIsotropic tₙ h,
    ρ, γ, γ₂, hρ0, hγ0, hγ₂0, hnorm, hd1, hd2, fun N hN ↦ ?_⟩
  have hT : 0 < ex1Duration := by rw [ex1Duration_def]; norm_num
  simpa only [ex1ChirpedControls_def, Nat.cast_ofNat] using
    global_error_bound_isotropic hpx_c2 hpy_c2 (fun k ↦ Real.pi * ex1Offsets k)
      ex1Tensor_isIsotropic hT hN hρ0 hγ0 hγ₂0 hnorm hd1 hd2

/-- In-phase selective Gaussian pulse $p_x(t)$ with $\theta = \pi$, $\omega = 2000\,\mathrm{Hz}$,
$\phi_0 = 0$, $\tau_p = 10\,\mathrm{ms}$, and $\eta = 2$. -/
noncomputable def ex1GaussianPulseX (t : ℝ) : ℝ :=
  gaussianPulseX Real.pi 2000 0 ex1Duration 2 t

/-- Definitional formula for `ex1GaussianPulseX`. -/
lemma ex1GaussianPulseX_def (t : ℝ) :
    ex1GaussianPulseX t = gaussianPulseX Real.pi 2000 0 ex1Duration 2 t := by rfl

/-- Quadrature selective Gaussian pulse $p_y(t)$ with $\theta = \pi$, $\omega = 2000\,\mathrm{Hz}$,
$\phi_0 = 0$, $\tau_p = 10\,\mathrm{ms}$, and $\eta = 2$. -/
noncomputable def ex1GaussianPulseY (t : ℝ) : ℝ :=
  gaussianPulseY Real.pi 2000 0 ex1Duration 2 t

/-- Definitional formula for `ex1GaussianPulseY`. -/
lemma ex1GaussianPulseY_def (t : ℝ) :
    ex1GaussianPulseY t = gaussianPulseY Real.pi 2000 0 ex1Duration 2 t := by rfl

/-- Identical selective Gaussian control vector $\mathbf{e}(t) = \bigl(\frac{1}{2} p_x(t)
\mathbf{1}, \frac{1}{2} p_y(t)\mathbf{1}, \pi \boldsymbol{\Omega}\bigr)$ for the three-spin
isotropic NMR benchmark. -/
noncomputable def ex1GaussianControls : ℝ → SpinVec 3 ℝ :=
  identicalControls (fun t ↦ ex1GaussianPulseX t / 2) (fun t ↦ ex1GaussianPulseY t / 2)
    (fun k ↦ Real.pi * ex1Offsets k)

/-- Definitional formula for `ex1GaussianControls`. -/
lemma ex1GaussianControls_def :
    ex1GaussianControls =
      identicalControls (fun t ↦ ex1GaussianPulseX t / 2) (fun t ↦ ex1GaussianPulseY t / 2)
        (fun k ↦ Real.pi * ex1Offsets k) := by rfl

/-- The isotropic selective Gaussian control vector is genuinely time-dependent. -/
theorem ex1GaussianControls_nonconst :
    ex1GaussianControls 0 ≠ ex1GaussianControls (Real.pi / 4000) := by
  intro heq
  have hX0 := congrFun (congrFun heq .X) 0
  have hT : 0 < ex1Duration := by rw [ex1Duration_def]; norm_num
  have hnf : 0 < gaussianNormFactor ex1Duration 2 := gaussianNormFactor_pos hT 2
  have hval0 : 0 < ex1GaussianControls 0 .X 0 := by
    change 0 < ex1GaussianPulseX 0 / 2
    rw [ex1GaussianPulseX_def, gaussianPulseX_def]
    have hcos : Real.cos (0 + 2 * 2000 * 0) = 1 := by norm_num
    rw [hcos, mul_one]
    have := Real.pi_pos; have := Real.exp_pos (-4 * (2 * 0 / ex1Duration - 1) ^ 2); positivity
  have hval1 : ex1GaussianControls (Real.pi / 4000) .X 0 < 0 := by
    change ex1GaussianPulseX (Real.pi / 4000) / 2 < 0
    rw [ex1GaussianPulseX_def, gaussianPulseX_def]
    have hcos : Real.cos (0 + 2 * 2000 * (Real.pi / 4000)) = -1 := by
      rw [show (0 : ℝ) + 2 * 2000 * (Real.pi / 4000) = Real.pi by ring, Real.cos_pi]
    rw [hcos, mul_neg_one, neg_div]
    have := Real.pi_pos
    have := Real.exp_pos (-4 * (2 * (Real.pi / 4000) / ex1Duration - 1) ^ 2)
    have hpos : 0 < Real.pi * (Real.exp (-4 * (2 * (Real.pi / 4000) / ex1Duration - 1) ^ 2) /
        gaussianNormFactor ex1Duration 2) / 2 := by positivity
    linarith
  linarith

/-- Joint intended-domain applicability of the Gaussian normalization guard, isotropic Magnus
reduction, and isotropic global fourth-order Yoshida error bound on the three-spin selective
Gaussian NMR benchmark. -/
theorem ex1_gaussian_main_theorems_apply :
    0 < gaussianNormFactor ex1Duration 2 ∧
    (∀ tₙ h : ℝ,
      theta2 ex1GaussianControls ex1Tensor tₙ h =
        commonStructure
          (rVecIsotropic (fun t ↦ ex1GaussianPulseX t / 2) (fun t ↦ ex1GaussianPulseY t / 2)
            (fun k ↦ Real.pi * ex1Offsets k) tₙ h)
          ex1Tensor h) ∧
    ∃ ρ γ γ₂ : ℝ, 0 ≤ ρ ∧ 0 ≤ γ ∧ 0 ≤ γ₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration, ‖fullHam ex1GaussianControls ex1Tensor t‖ ≤ ρ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
        |deriv (fun t ↦ ex1GaussianPulseX t / 2) t| ≤ γ ∧
          |deriv (fun t ↦ ex1GaussianPulseY t / 2) t| ≤ γ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
        |deriv (deriv (fun t ↦ ex1GaussianPulseX t / 2)) t| ≤ γ₂ ∧
          |deriv (deriv (fun t ↦ ex1GaussianPulseY t / 2)) t| ≤ γ₂) ∧
      ∀ N : ℕ, 0 < N →
        let h := ex1Duration / (N : ℝ)
        ‖TauCeti.linearPropagator (schrodingerGen ex1GaussianControls ex1Tensor) ex1Duration 0 -
            TauCeti.leftOrderedProd N
              (fun n ↦ yoshidaOmegaStep
                (rVecIsotropic (fun t ↦ ex1GaussianPulseX t / 2) (fun t ↦ ex1GaussianPulseY t / 2)
                  (fun k ↦ Real.pi * ex1Offsets k) ((n : ℝ) * h) h)
                ex1Tensor h)‖ ≤
          10000100 * ex1Duration *
            (ρ ^ 5 + (3 : ℝ) * γ * ρ ^ 3 + (3 : ℝ) ^ 2 * γ ^ 2 * ρ + (3 : ℝ) * γ₂ * ρ ^ 2) *
            h ^ 4 := by
  have hT : 0 < ex1Duration := by rw [ex1Duration_def]; norm_num
  have hpx_c2 : ContDiff ℝ 2 (fun t ↦ ex1GaussianPulseX t / 2) :=
    (contDiff_gaussianPulseX Real.pi 2000 0 ex1Duration 2).div_const 2
  have hpy_c2 : ContDiff ℝ 2 (fun t ↦ ex1GaussianPulseY t / 2) :=
    (contDiff_gaussianPulseY Real.pi 2000 0 ex1Duration 2).div_const 2
  have he_c2 : ∀ α k, ContDiff ℝ 2 (fun t ↦ ex1GaussianControls t α k) := fun α k ↦ by
    cases α with
    | X => exact hpx_c2
    | Y => exact hpy_c2
    | Z => exact contDiff_const
  obtain ⟨ρ, γ, γ₂, hρ0, hγ0, hγ₂0, hnorm, hderiv1, hderiv2⟩ :=
    exists_c2_control_bounds he_c2 ex1Tensor 0 ex1Duration
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
      |deriv (fun t ↦ ex1GaussianPulseX t / 2) t| ≤ γ ∧
        |deriv (fun t ↦ ex1GaussianPulseY t / 2) t| ≤ γ :=
    fun t ht ↦ ⟨hderiv1 t ht .X 0, hderiv1 t ht .Y 0⟩
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) ex1Duration,
      |deriv (deriv (fun t ↦ ex1GaussianPulseX t / 2)) t| ≤ γ₂ ∧
        |deriv (deriv (fun t ↦ ex1GaussianPulseY t / 2)) t| ≤ γ₂ :=
    fun t ht ↦ ⟨hderiv2 t ht .X 0, hderiv2 t ht .Y 0⟩
  refine ⟨gaussianNormFactor_pos hT 2,
    fun tₙ h ↦ theta2_isotropic_eq hpx_c2.continuous hpy_c2.continuous
      (fun k ↦ Real.pi * ex1Offsets k) ex1Tensor_isIsotropic tₙ h,
    ρ, γ, γ₂, hρ0, hγ0, hγ₂0, hnorm, hd1, hd2, fun N hN ↦ ?_⟩
  simpa only [ex1GaussianControls_def, Nat.cast_ofNat] using
    global_error_bound_isotropic hpx_c2 hpy_c2 (fun k ↦ Real.pi * ex1Offsets k)
      ex1Tensor_isIsotropic hT hN hρ0 hγ0 hγ₂0 hnorm hd1 hd2

/-! ### 4. Three-Spin Non-Isotropic General Benchmark Systems -/

/-- Per-spin overall phases $(\pi, \pi / 6, -\pi / 6)$ for the general three-spin benchmarks. -/
noncomputable def ex2Phases : Fin 3 → ℝ :=
  ![Real.pi, Real.pi / 6, -Real.pi / 6]

/-- Definitional formula for `ex2Phases`. -/
lemma ex2Phases_def : ex2Phases = ![Real.pi, Real.pi / 6, -Real.pi / 6] := by rfl

/-- Per-spin sweep bandwidths $(30\,\mathrm{kHz}, 15\,\mathrm{kHz}, 45\,\mathrm{kHz})$ for the
general three-spin benchmarks. -/
def ex2Bandwidths : Fin 3 → ℝ :=
  ![30000, 15000, 45000]

/-- Definitional formula for `ex2Bandwidths`. -/
lemma ex2Bandwidths_def : ex2Bandwidths = ![30000, 15000, 45000] := by rfl

/-- Individual per-spin chirped control profile for the general non-isotropic three-spin
benchmarks. -/
noncomputable def ex2Controls (t : ℝ) : SpinVec 3 ℝ
  | .X => fun k ↦
      chirpPulseX (2 * Real.pi * 1545) (ex2Phases k) (ex2Bandwidths k) ex1Duration 40 t / 2
  | .Y => fun k ↦
      chirpPulseY (2 * Real.pi * 1545) (ex2Phases k) (ex2Bandwidths k) ex1Duration 40 t / 2
  | .Z => fun k ↦ Real.pi * ex1Offsets k

/-- Definitional evaluation of `ex2Controls` on the $X$ axis. -/
lemma ex2Controls_X (t : ℝ) (k : Fin 3) :
    ex2Controls t .X k =
      chirpPulseX (2 * Real.pi * 1545) (ex2Phases k) (ex2Bandwidths k) ex1Duration 40 t / 2 := by
  rfl

/-- Definitional evaluation of `ex2Controls` on the $Y$ axis. -/
lemma ex2Controls_Y (t : ℝ) (k : Fin 3) :
    ex2Controls t .Y k =
      chirpPulseY (2 * Real.pi * 1545) (ex2Phases k) (ex2Bandwidths k) ex1Duration 40 t / 2 := by
  rfl

/-- Definitional evaluation of `ex2Controls` on the $Z$ axis. -/
lemma ex2Controls_Z (t : ℝ) (k : Fin 3) :
    ex2Controls t .Z k = Real.pi * ex1Offsets k := by rfl

private lemma ex2Controls_contDiff : ∀ α k, ContDiff ℝ 2 (fun t ↦ ex2Controls t α k) :=
  fun α k ↦ by
    cases α with
    | X =>
      exact ((contDiff_chirpPulseX (2 * Real.pi * 1545) (ex2Phases k) (ex2Bandwidths k)
        ex1Duration 40).div_const 2).of_le (by simp)
    | Y =>
      exact ((contDiff_chirpPulseY (2 * Real.pi * 1545) (ex2Phases k) (ex2Bandwidths k)
        ex1Duration 40).div_const 2).of_le (by simp)
    | Z => exact contDiff_const

/-- The general per-spin chirped control vector is genuinely time-dependent. -/
theorem ex2Controls_nonconst : ex2Controls 0 ≠ ex2Controls (ex1Duration / 2) := by
  intro heq
  have hX0 := congrFun (congrFun heq .X) 0
  have hval0 : ex2Controls 0 .X 0 = -(2 * Real.pi * 1545 * Real.exp (-4)) / 2 := by
    rw [ex2Controls_X, chirpPulseX_def, superGaussianEnvelope_def, chirpPhase_def,
      ex2Phases_def, ex2Bandwidths_def, ex1Duration_def]
    simp only [Matrix.cons_val_zero]
    have hphase : Real.pi + Real.pi * 30000 * 0 * (0 / (1 / 100) - 1) = Real.pi := by ring
    rw [hphase, Real.cos_pi]
    norm_num
  have hvalMid : ex2Controls (ex1Duration / 2) .X 0 = (2 * Real.pi * 1545) / 2 := by
    rw [ex2Controls_X, chirpPulseX_def, superGaussianEnvelope_def, chirpPhase_def,
      ex2Phases_def, ex2Bandwidths_def, ex1Duration_def]
    simp only [Matrix.cons_val_zero]
    have hphase : Real.pi + Real.pi * 30000 * (1 / 100 / 2) * (1 / 100 / 2 / (1 / 100) - 1) =
        -((74 : ℕ) * Real.pi) := by push_cast; ring
    rw [hphase, Real.cos_neg, Real.cos_nat_mul_pi]
    norm_num
  rw [hval0, hvalMid] at hX0
  have hneg : -(2 * Real.pi * 1545 * Real.exp (-4)) / 2 < 0 := by
    have := Real.pi_pos; have := Real.exp_pos (-4)
    linarith [mul_pos (mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi * 1545) ‹_›)
      (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpos : 0 < (2 * Real.pi * 1545) / 2 := by linarith [Real.pi_pos]
  linarith

/-- Non-isotropic three-spin interaction tensor without mixed couplings
($XX$: $(10, 2, 4)$, $YY$: $(5, 8, 9)$, $ZZ$: $(12, 4, 11)$, scaled by $\pi / 2$). -/
noncomputable def ex2NoMixedTensor : InteractionTensor 3
  | .X, .X => sym3CouplingBlock 10 2 4
  | .Y, .Y => sym3CouplingBlock 5 8 9
  | .Z, .Z => sym3CouplingBlock 12 4 11
  | _, _ => 0

/-- `ex2NoMixedTensor` is strictly pairwise. -/
theorem ex2NoMixedTensor_isStrictlyPairwise : IsStrictlyPairwise ex2NoMixedTensor := by
  intro α β j
  cases α <;> cases β <;> simp [ex2NoMixedTensor, sym3CouplingBlock_diag]

/-- `ex2NoMixedTensor` has no mixed couplings. -/
theorem ex2NoMixedTensor_hasNoMixedCouplings : HasNoMixedCouplings ex2NoMixedTensor := by
  intro α β hne
  cases α <;> cases β <;> first | exact absurd rfl hne | rfl

/-- Every coupling block of `ex2NoMixedTensor` is symmetric. -/
theorem ex2NoMixedTensor_isSymmetric : IsSymmetricCoupling ex2NoMixedTensor := by
  intro α β
  cases α <;> cases β <;> simp [ex2NoMixedTensor, sym3CouplingBlock_transpose]

/-- `ex2NoMixedTensor` is genuinely non-isotropic. -/
theorem ex2NoMixedTensor_not_isotropic : ¬ ∃ C₀, IsIsotropicCoupling ex2NoMixedTensor C₀ := by
  rintro ⟨C₀, -, -, hblock⟩
  have hX := hblock .X .X
  have hY := hblock .Y .Y
  simp only [↓reduceIte] at hX hY
  have hXY : ex2NoMixedTensor .X .X 0 1 = ex2NoMixedTensor .Y .Y 0 1 := by rw [hX, hY]
  simp only [ex2NoMixedTensor, sym3CouplingBlock, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul] at hXY
  linarith [Real.pi_pos]

/-- The interaction Hamiltonian of `ex2NoMixedTensor` is nonzero. -/
theorem ex2NoMixedTensor_interactionHam_ne_zero : interactionHam ex2NoMixedTensor ≠ 0 := by
  intro h0
  have hdiag := congrFun (congrFun h0 (fun _ ↦ false)) (fun _ ↦ false)
  rw [interactionHam_diag_false ex2NoMixedTensor_isStrictlyPairwise, Matrix.zero_apply] at hdiag
  have hsum : (∑ j : Fin 3, ∑ k : Fin 3, (ex2NoMixedTensor .Z .Z j k : ℂ)) =
      ((27 * Real.pi : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_three, ex2NoMixedTensor, sym3CouplingBlock, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    push_cast
    ring
  rw [hsum] at hdiag
  have hreal : (1 / 2 : ℝ) * (27 * Real.pi) = 0 := by exact_mod_cast hdiag
  linarith [Real.pi_pos]

/-- Joint intended-domain applicability of the general fourth-order Magnus formula, commutator
elimination bound, merged Euler circuit realization, and universal fourth-order global Yoshida
propagator error bound on the non-isotropic, interacting, time-dependent three-spin system without
mixed couplings. -/
theorem ex2_noMixed_main_theorems_apply :
    (¬ ∃ C₀, IsIsotropicCoupling ex2NoMixedTensor C₀) ∧
    interactionHam ex2NoMixedTensor ≠ 0 ∧
    (∀ tₙ h : ℝ,
      theta2 ex2Controls ex2NoMixedTensor tₙ h =
        commonStructure (rVec ex2Controls tₙ h) ex2NoMixedTensor h +
          (singleSpinTerm (uVec ex2Controls tₙ h) * interactionOp ex2NoMixedTensor -
            interactionOp ex2NoMixedTensor * singleSpinTerm (uVec ex2Controls tₙ h))) ∧
    (∀ tₙ h : ℝ, ∃ lam : SpinVec 3 ℝ,
      modifiedYoshidaStep ex2Controls ex2NoMixedTensor tₙ h =
        modifiedYoshidaCircuit ex2Controls ex2NoMixedTensor tₙ h lam) ∧
    ∃ ρ γ γ₂ : ℝ, 0 ≤ ρ ∧ 0 ≤ γ ∧ 0 ≤ γ₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration, ‖fullHam ex2Controls ex2NoMixedTensor t‖ ≤ ρ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration, ∀ α k, |deriv (fun s ↦ ex2Controls s α k) t| ≤ γ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration, ∀ α k,
        |deriv (deriv (fun s ↦ ex2Controls s α k)) t| ≤ γ₂) ∧
      (∀ tₙ h : ℝ, 0 < h → 0 ≤ tₙ → tₙ + h ≤ ex1Duration →
        ‖NormedSpace.exp (-eliminatorOp ex2Controls tₙ h) *
            NormedSpace.exp (eliminatedOp ex2Controls ex2NoMixedTensor tₙ h) *
            NormedSpace.exp (eliminatorOp ex2Controls tₙ h) -
            NormedSpace.exp (theta2 ex2Controls ex2NoMixedTensor tₙ h)‖ ≤
          ((3 : ℝ) ^ 2 * γ ^ 2 * ρ + 2 * (3 : ℝ) * γ * ρ ^ 3) * h ^ 5) ∧
      ∀ N : ℕ, 0 < N →
        let h := ex1Duration / (N : ℝ)
        ‖TauCeti.linearPropagator (schrodingerGen ex2Controls ex2NoMixedTensor) ex1Duration 0 -
            TauCeti.leftOrderedProd N
              (fun n ↦ modifiedYoshidaStep ex2Controls ex2NoMixedTensor ((n : ℝ) * h) h)‖ ≤
          75000100 * ex1Duration *
            (ρ ^ 5 + (3 : ℝ) * γ * ρ ^ 3 + (3 : ℝ) ^ 2 * γ ^ 2 * ρ + (3 : ℝ) * γ₂ * ρ ^ 2) *
            h ^ 4 := by
  have he_diff : ∀ α k, Differentiable ℝ (fun t ↦ ex2Controls t α k) :=
    fun α k ↦ (ex2Controls_contDiff α k).differentiable (by decide)
  have he_cont : ∀ α k, Continuous (fun t ↦ ex2Controls t α k) :=
    fun α k ↦ (he_diff α k).continuous
  obtain ⟨ρ, γ, γ₂, hρ0, hγ0, hγ₂0, hnorm, hderiv1, hderiv2⟩ :=
    exists_c2_control_bounds ex2Controls_contDiff ex2NoMixedTensor 0 ex1Duration
  refine ⟨ex2NoMixedTensor_not_isotropic, ex2NoMixedTensor_interactionHam_ne_zero,
    fun tₙ h ↦ theta2_eq he_cont ex2NoMixedTensor tₙ h,
    fun tₙ h ↦ exists_euler_modifiedYoshidaCircuit ex2Controls ex2NoMixedTensor tₙ h,
    ρ, γ, γ₂, hρ0, hγ0, hγ₂0, hnorm, hderiv1, hderiv2, ?_, ?_⟩
  · intro tₙ h hh ht₀ ht₁
    have hsub : Set.Icc tₙ (tₙ + h) ⊆ Set.Icc (0 : ℝ) ex1Duration :=
      fun t ht ↦ ⟨le_trans ht₀ ht.1, le_trans ht.2 ht₁⟩
    simpa only [Nat.cast_ofNat] using
      commutator_elimination_error_bound he_diff ex2NoMixedTensor_isStrictlyPairwise hh hρ0 hγ0
        (fun t ht ↦ hnorm t (hsub ht)) (fun t ht α k ↦ hderiv1 t (hsub ht) α k)
  · intro N hN
    have hT : 0 < ex1Duration := by rw [ex1Duration_def]; norm_num
    simpa only [Nat.cast_ofNat] using
      global_error_bound_universal ex2Controls_contDiff ex2NoMixedTensor_isStrictlyPairwise
        ex2NoMixedTensor_hasNoMixedCouplings hT hN hρ0 hγ0 hγ₂0 hnorm hderiv1 hderiv2

/-- General three-spin interaction tensor with all nine symmetric zero-diagonal $(\alpha, \beta)$
coupling blocks scaled by $\pi / 2$. -/
noncomputable def ex2MixedTensor : InteractionTensor 3
  | .X, .X => sym3CouplingBlock 10 2 4
  | .Y, .Y => sym3CouplingBlock 5 8 9
  | .Z, .Z => sym3CouplingBlock 12 4 11
  | .X, .Y => sym3CouplingBlock 13 19 2
  | .X, .Z => sym3CouplingBlock 18 10 11
  | .Y, .Z => sym3CouplingBlock 4 14 10
  | .Y, .X => sym3CouplingBlock 15 9 6
  | .Z, .X => sym3CouplingBlock 15 13 4
  | .Z, .Y => sym3CouplingBlock 6 9 5

/-- `ex2MixedTensor` is strictly pairwise. -/
theorem ex2MixedTensor_isStrictlyPairwise : IsStrictlyPairwise ex2MixedTensor := by
  intro α β j
  cases α <;> cases β <;> exact sym3CouplingBlock_diag _ _ _ j

/-- Every coupling block of `ex2MixedTensor` is symmetric. -/
theorem ex2MixedTensor_isSymmetric : IsSymmetricCoupling ex2MixedTensor := by
  intro α β
  cases α <;> cases β <;> exact sym3CouplingBlock_transpose _ _ _

/-- `ex2MixedTensor` has genuinely nonzero mixed couplings. -/
theorem ex2MixedTensor_has_mixed : ¬ HasNoMixedCouplings ex2MixedTensor := by
  intro hNM
  have hXY := congrFun (congrFun (hNM .X .Y (by decide)) 0) 1
  simp only [ex2MixedTensor, sym3CouplingBlock, Matrix.smul_apply, Matrix.of_apply,
    Matrix.zero_apply, smul_eq_mul] at hXY
  linarith [Real.pi_pos]

/-- The general fourth-order Magnus formula and the commutator-elimination error bound both apply
to `(ex2Controls, ex2MixedTensor)` despite the presence of mixed couplings. -/
theorem ex2_mixed_elimination_applies :
    ¬ HasNoMixedCouplings ex2MixedTensor ∧
    (∀ tₙ h : ℝ,
      theta2 ex2Controls ex2MixedTensor tₙ h =
        commonStructure (rVec ex2Controls tₙ h) ex2MixedTensor h +
          (singleSpinTerm (uVec ex2Controls tₙ h) * interactionOp ex2MixedTensor -
            interactionOp ex2MixedTensor * singleSpinTerm (uVec ex2Controls tₙ h))) ∧
    ∃ ρ γ : ℝ, 0 ≤ ρ ∧ 0 ≤ γ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration, ‖fullHam ex2Controls ex2MixedTensor t‖ ≤ ρ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ex1Duration, ∀ α k, |deriv (fun s ↦ ex2Controls s α k) t| ≤ γ) ∧
      ∀ tₙ h : ℝ, 0 < h → 0 ≤ tₙ → tₙ + h ≤ ex1Duration →
        ‖NormedSpace.exp (-eliminatorOp ex2Controls tₙ h) *
            NormedSpace.exp (eliminatedOp ex2Controls ex2MixedTensor tₙ h) *
            NormedSpace.exp (eliminatorOp ex2Controls tₙ h) -
            NormedSpace.exp (theta2 ex2Controls ex2MixedTensor tₙ h)‖ ≤
          ((3 : ℝ) ^ 2 * γ ^ 2 * ρ + 2 * (3 : ℝ) * γ * ρ ^ 3) * h ^ 5 := by
  have he_diff : ∀ α k, Differentiable ℝ (fun t ↦ ex2Controls t α k) :=
    fun α k ↦ (ex2Controls_contDiff α k).differentiable (by decide)
  have he_cont : ∀ α k, Continuous (fun t ↦ ex2Controls t α k) :=
    fun α k ↦ (he_diff α k).continuous
  obtain ⟨ρ, γ, _, hρ0, hγ0, _, hnorm, hderiv1, _⟩ :=
    exists_c2_control_bounds ex2Controls_contDiff ex2MixedTensor 0 ex1Duration
  refine ⟨ex2MixedTensor_has_mixed, fun tₙ h ↦ theta2_eq he_cont ex2MixedTensor tₙ h,
    ρ, γ, hρ0, hγ0, hnorm, hderiv1, fun tₙ h hh ht₀ ht₁ ↦ ?_⟩
  have hsub : Set.Icc tₙ (tₙ + h) ⊆ Set.Icc (0 : ℝ) ex1Duration :=
    fun t ht ↦ ⟨le_trans ht₀ ht.1, le_trans ht.2 ht₁⟩
  simpa only [Nat.cast_ofNat] using
    commutator_elimination_error_bound he_diff ex2MixedTensor_isStrictlyPairwise hh hρ0 hγ0
      (fun t ht ↦ hnorm t (hsub ht)) (fun t ht α k ↦ hderiv1 t (hsub ht) α k)

end Papers.arxiv_2312_08310
