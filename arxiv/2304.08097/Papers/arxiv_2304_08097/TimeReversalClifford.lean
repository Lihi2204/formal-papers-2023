module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2304_08097.BiorthogonalSystem
public import Papers.arxiv_2304_08097.CliffordBasic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.LinearCombination

/-!
# Fermionic Time Reversal, Clifford Involutions, and Spinor Ideals in $Cl_3(\mathbb{R})$

This module formalizes Section 6.1 (Definition 5, Theorem 5, Theorem 6) and Section 6.2
(Clifford involutions, spinors as a minimal left ideal of $Cl_3(\mathbb{R})$, basis flip $\flat$,
division-ring inner products $\mathcal{C}_1, \mathcal{C}_2$, and invariance groups) of Arindam
Chakraborty, *Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba
Hamiltonian : Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`), under standard Lean axioms.

## Main declarations

- `timeRevMat`, `T0`, `timeRevSpinor`, `timeRevWave`, `timeRevOpConj`: fermionic time reversal
  $\mathcal{T} = e_{13}\mathcal{T}_0$ ($\mathcal{T}^2 = -1$) and conjugation
  $\mathcal{T}^{-1} M \mathcal{T}$ on $M_2(\mathbb{C})$.
- `schrodinger_timeRev_general`, `schrodinger_timeRev_matrix`, `timeRevSpinor_inner`,
  `timeRevSpinor_norm`, `timeRevSpinor_orthogonal`: time-reversed Schrödinger equation,
  anti-unitarity, norm preservation, and orthogonality `⟨Tψ | ψ⟩ = 0`.
- `IsInvolution`, `cl3Conjugate`, `matHat`, `matTilde`, `matBar`, `cl3ToMatrix_involute`,
  `cl3ToMatrix_reverse`, `cl3ToMatrix_cl3Conjugate`: involutions of $Cl_3(\mathbb{R})$ and their
  exact matrix forms under `cl3ToMatrix`.
- `cl3g0`, `cl3g1`, `cl3g2`, `cl3g3`, `spinorIdeal`, `cl3SpinorIdeal`, `spinorIdealEquiv`,
  `matFlat`: primitive idempotent $g_0$, minimal left ideal $\mathcal{S} = M_2(\mathbb{C})g_0$,
  isomorphism $\mathcal{S} \simeqₗ[\mathbb{C}] \mathbb{C}^2$, and basis flip $\flat$.
- `divRingR`, `divRingREquivComplex`, `cl3FormC1`, `cl3FormC2`, `G_eq_unitaryGroup`,
  `counterexample_timeRev_e2Gamma`, `counterexample_Gprime_empty`,
  `repaired_Gprime_eq_unitaryGroup`: division ring $\mathcal{R} = g_0 Cl_3 g_0 \cong \mathbb{C}$,
  inner-product forms $\mathcal{C}_1, \mathcal{C}_2$, invariance group $U(2)$, and counterexamples
  to the sign in Section 6.2.1 and the $\mathfrak{G}'$ formula in Section 6.2.2.
-/

public section

open Matrix Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2304_08097

/-! ### Section 6.1: Fermionic time-reversal operator $\mathcal{T}$ -/

/-- The time-reversal spin matrix `e₁₃ = e₁ e₃ = [[0, -1], [1, 0]]`. -/
noncomputable def timeRevMat : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 0 * pauliMat 2

lemma timeRevMat_def : timeRevMat = pauliMat 0 * pauliMat 2 := by rw [timeRevMat]

lemma timeRevMat_eq : timeRevMat = !![(0 : ℂ), -1; 1, 0] := by
  rw [timeRevMat_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The bivector matrix `e₃₁ = e₃ e₁ = [[0, 1], [-1, 0]] = -e₁₃`. -/
noncomputable def e31Mat : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 2 * pauliMat 0

lemma e31Mat_def : e31Mat = pauliMat 2 * pauliMat 0 := by rw [e31Mat]

lemma e31Mat_eq : e31Mat = !![(0 : ℂ), 1; -1, 0] := by
  rw [e31Mat_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma e31Mat_eq_neg_timeRevMat : e31Mat = -timeRevMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e31Mat_eq, timeRevMat_eq]

@[simp]
lemma timeRevMat_mul_self : timeRevMat * timeRevMat = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [timeRevMat_eq, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma e31Mat_mul_timeRevMat : e31Mat * timeRevMat = 1 := by
  rw [e31Mat_eq_neg_timeRevMat, Matrix.neg_mul, timeRevMat_mul_self, neg_neg]

/-- Componentwise complex conjugation `T₀ : (ψ₁, ψ₂) ↦ (ψ₁*, ψ₂*)` as a `ℂ`-antilinear map. -/
noncomputable def T0 : EuclideanSpace ℂ (Fin 2) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 (fun i ↦ conj (v i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp] lemma T0_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) : T0 v i = conj (v i) := by
  rw [T0]; rfl
@[simp] lemma T0_T0 (v : EuclideanSpace ℂ (Fin 2)) : T0 (T0 v) = v := by ext i; simp

/-- Fermionic time-reversal operator `T = e₁₃ T₀ : (ψ₁, ψ₂) ↦ (-ψ₂*, ψ₁*)` on `ℂ²`. -/
noncomputable def timeRevSpinor : EuclideanSpace ℂ (Fin 2) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := applyMat timeRevMat (T0 v)
  map_add' _ _ := by
    ext i; fin_cases i
    · simp [applyMat_apply, timeRevMat_eq, mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [applyMat_apply, timeRevMat_eq, mulVec, dotProduct, Fin.sum_univ_two]
  map_smul' _ _ := by
    ext i; fin_cases i <;>
      simp [applyMat_apply, timeRevMat_eq, mulVec, dotProduct, Fin.sum_univ_two]

lemma timeRevSpinor_def (v : EuclideanSpace ℂ (Fin 2)) :
    timeRevSpinor v = applyMat timeRevMat (T0 v) := by rw [timeRevSpinor]; rfl

@[simp]
lemma timeRevSpinor_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    timeRevSpinor v 0 = -conj (v 1) := by
  rw [timeRevSpinor_def]
  simp [applyMat_apply, timeRevMat_eq, mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma timeRevSpinor_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    timeRevSpinor v 1 = conj (v 0) := by
  rw [timeRevSpinor_def]
  simp [applyMat_apply, timeRevMat_eq, mulVec, dotProduct, Fin.sum_univ_two]

/-- Fermionic anti-involution identity `T²|ψ⟩ = -|ψ⟩`. -/
@[simp]
theorem timeRevSpinor_sq (v : EuclideanSpace ℂ (Fin 2)) :
    timeRevSpinor (timeRevSpinor v) = -v := by
  ext i; fin_cases i <;> simp

/-- Action of `T` on a plane-wave spinor `e^{i θ} a`, reversing the phase to `e^{-i θ} T a`. -/
theorem timeRevSpinor_planeWave (θ : ℝ) (a : EuclideanSpace ℂ (Fin 2)) :
    timeRevSpinor (Complex.exp (I * (θ : ℂ)) • a) =
      Complex.exp (-I * (θ : ℂ)) • timeRevSpinor a := by
  rw [map_smulₛₗ, ← Complex.exp_conj]; simp

/-- Pointwise fermionic time reversal lifted to spinor-valued wavefunctions `α → ℂ²`. -/
noncomputable def timeRevWave {α : Type*} (ψ : α → EuclideanSpace ℂ (Fin 2)) (x : α) :
    EuclideanSpace ℂ (Fin 2) := timeRevSpinor (ψ x)

@[simp]
lemma timeRevWave_apply {α : Type*} (ψ : α → EuclideanSpace ℂ (Fin 2)) (x : α) :
    timeRevWave ψ x = timeRevSpinor (ψ x) := by rw [timeRevWave]

@[simp]
theorem timeRevWave_sq {α : Type*} (ψ : α → EuclideanSpace ℂ (Fin 2)) :
    timeRevWave (timeRevWave ψ) = -ψ := by ext x i; simp

/-- Continuous `ℝ`-linear map underlying `timeRevSpinor`, used for real time derivatives. -/
noncomputable def timeRevSpinorCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := timeRevSpinor
      map_add' := timeRevSpinor.map_add
      map_smul' := fun r v ↦ by
        change timeRevSpinor ((r : ℂ) • v) = (r : ℂ) • timeRevSpinor v
        rw [map_smulₛₗ, Complex.conj_ofReal] }

@[simp]
lemma timeRevSpinorCLM_apply (v : EuclideanSpace ℂ (Fin 2)) :
    timeRevSpinorCLM v = timeRevSpinor v := by rw [timeRevSpinorCLM]; rfl

/-- Time-reversal conjugation `T⁻¹ M T = -e₁₃ M* e₁₃` on `2 × 2` complex matrices. -/
noncomputable def timeRevOpConj (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-timeRevMat) * M.map conj * timeRevMat

lemma timeRevOpConj_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    timeRevOpConj M = (-timeRevMat) * M.map conj * timeRevMat := by rw [timeRevOpConj]

lemma timeRevOpConj_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    timeRevOpConj M = !![conj (M 1 1), -conj (M 1 0); -conj (M 0 1), conj (M 0 0)] := by
  rw [timeRevOpConj_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [timeRevMat_eq, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Exact operator-conjugation action `(T⁻¹ M T) v = -T (M (T v))`. -/
theorem applyMat_timeRevOpConj (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    applyMat (timeRevOpConj M) v = -timeRevSpinor (applyMat M (timeRevSpinor v)) := by
  ext i; fin_cases i
  · simp [timeRevOpConj_eq, applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [timeRevOpConj_eq, applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- Intertwining identity `T (M v) = (T⁻¹ M T) (T v)`. -/
theorem timeRevSpinor_applyMat (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    timeRevSpinor (applyMat M v) = applyMat (timeRevOpConj M) (timeRevSpinor v) := by
  ext i; fin_cases i
  · simp [timeRevOpConj_eq, applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [timeRevOpConj_eq, applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two]; ring

@[simp] lemma timeRevOpConj_timeRevOpConj (M : Matrix (Fin 2) (Fin 2) ℂ) :
    timeRevOpConj (timeRevOpConj M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [timeRevOpConj_eq]

@[simp] lemma timeRevOpConj_one : timeRevOpConj 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [timeRevOpConj_eq]

@[simp] lemma timeRevOpConj_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    timeRevOpConj (A + B) = timeRevOpConj A + timeRevOpConj B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [timeRevOpConj_eq] <;> ring

@[simp] lemma timeRevOpConj_smul (z : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    timeRevOpConj (z • M) = conj z • timeRevOpConj M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [timeRevOpConj_eq]

@[simp] lemma timeRevOpConj_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    timeRevOpConj (A * B) = timeRevOpConj A * timeRevOpConj B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [timeRevOpConj_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Scalar conjugation `T⁻¹ (i · 1) T = -i · 1`. -/
theorem timeRevOpConj_I_smul_one :
    timeRevOpConj (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      -(I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [timeRevOpConj_smul, timeRevOpConj_one]; simp

/-- Time-reversal conjugation of the `γ`-deformed generators: `T⁻¹ e_m^γ T = -e_m^{-γ}`. -/
theorem timeRevOpConj_eGamma (γ : ℝ) (m : Fin 3) :
    timeRevOpConj (eGamma γ m) = -eGamma (-γ) m := by
  have hω : conj ((omega γ : ℂ)⁻¹) = (omega (-γ) : ℂ)⁻¹ := by
    rw [omega_neg, ← Complex.ofReal_inv, Complex.conj_ofReal]
  fin_cases m
  · ext a b; fin_cases a <;> fin_cases b <;> simp [timeRevOpConj_eq, eGamma_zero_eq, hω]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [timeRevOpConj_eq, eGamma_one_eq]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [timeRevOpConj_eq, eGamma_two_eq, hω]

theorem timeRevOpConj_pauliMat (m : Fin 3) : timeRevOpConj (pauliMat m) = -pauliMat m := by
  simpa using timeRevOpConj_eGamma 0 m

theorem timeRevOpConj_e12Gamma (γ : ℝ) : timeRevOpConj (e12Gamma γ) = I • eGamma (-γ) 2 := by
  rw [e12Gamma_eq_I_smul, timeRevOpConj_smul, timeRevOpConj_eGamma]; simp

theorem timeRevOpConj_e23Gamma (γ : ℝ) : timeRevOpConj (e23Gamma γ) = I • eGamma (-γ) 0 := by
  rw [e23Gamma_eq_I_smul, timeRevOpConj_smul, timeRevOpConj_eGamma]; simp

theorem timeRevOpConj_e31Gamma {γ : ℝ} (hγ : |γ| < 1) :
    timeRevOpConj (e31Gamma γ) = I • eGamma (-γ) 1 := by
  rw [e31Gamma_eq_I_smul hγ, timeRevOpConj_smul, timeRevOpConj_eGamma]; simp

theorem timeRevOpConj_e123Gamma {γ : ℝ} (hγ : |γ| < 1) :
    timeRevOpConj (e123Gamma γ) = -(I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [e123Gamma_eq_I_smul_one hγ, timeRevOpConj_I_smul_one]

/-- Momentum conjugation `T⁻¹ (-i ∂_x) T = -(-i ∂_x)` for differentiable spinor fields. -/
theorem timeRev_momentum_conj {ψ : ℝ → EuclideanSpace ℂ (Fin 2)} {x : ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    -timeRevSpinor (-I • deriv (fun s ↦ timeRevSpinor (ψ s)) x) = -(-I • deriv ψ x) := by
  have hd : HasDerivAt (fun s ↦ timeRevSpinor (ψ s)) (timeRevSpinor (deriv ψ x)) x :=
    timeRevSpinorCLM.hasFDerivAt.comp_hasDerivAt x hψ.hasDerivAt
  rw [hd.deriv, map_smulₛₗ, map_neg, conj_I, neg_neg, timeRevSpinor_sq]
  simp [smul_neg]

/-! ### Theorem 5: Time-reversed Schrödinger equation -/

/-- Derivative of the time-reversed spinor trajectory `s ↦ T (ψ (-s))`. -/
lemma hasDerivAt_timeRev_neg {ψ : ℝ → EuclideanSpace ℂ (Fin 2)} {ψ' : EuclideanSpace ℂ (Fin 2)}
    {t : ℝ} (hψ : HasDerivAt ψ ψ' (-t)) :
    HasDerivAt (fun s ↦ timeRevSpinor (ψ (-s))) (-timeRevSpinor ψ') t := by
  have hneg : HasDerivAt (fun s : ℝ ↦ ψ (-s)) (-ψ') t := by
    simpa [Function.comp_def] using hψ.scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def, map_neg] using timeRevSpinorCLM.hasFDerivAt.comp_hasDerivAt t hneg

/-- General time-reversed Schrödinger equation on a complex normed space `E`: for continuous
`ℂ`-antilinear `T` with `T² = -1` and `H, Hdag : E →ₗ[ℂ] E` satisfying `-T (H (T x)) = Hdag x`,
if `ψ` solves `H (ψ (-t)) = i ∂_t ψ(-t)`, then `φ s = T (ψ (-s))` solves
`Hdag (φ t) = i ∂_t φ(t)`. -/
theorem schrodinger_timeRev_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →SL[starRingEnd ℂ] E) (hTsq : ∀ x, T (T x) = -x)
    (H Hdag : E →ₗ[ℂ] E) (hpseudo : ∀ x, -T (H (T x)) = Hdag x)
    {ψ : ℝ → E} {t : ℝ} (hdiff : DifferentiableAt ℝ ψ (-t))
    (hschr : H (ψ (-t)) = I • deriv ψ (-t)) :
    Hdag (T (ψ (-t))) = I • deriv (fun s ↦ T (ψ (-s))) t := by
  let TR : E →L[ℝ] E :=
    { toFun := T, map_add' := T.map_add, cont := T.continuous
      map_smul' := fun r x ↦ by
        change T ((r : ℂ) • x) = (r : ℂ) • T x; rw [T.map_smulₛₗ, Complex.conj_ofReal] }
  have hneg : HasDerivAt (fun s : ℝ ↦ ψ (-s)) (-deriv ψ (-t)) t := by
    simpa [Function.comp_def] using hdiff.hasDerivAt.scomp t (hasDerivAt_neg t)
  have hφ : HasDerivAt (fun s : ℝ ↦ T (ψ (-s))) (-T (deriv ψ (-t))) t := by
    simpa [TR, Function.comp_def, map_neg] using TR.hasFDerivAt.comp_hasDerivAt t hneg
  rw [hφ.deriv]
  have hinter : T (H (ψ (-t))) = Hdag (T (ψ (-t))) := by
    have h := hpseudo (T (ψ (-t))); rwa [hTsq, map_neg, map_neg, neg_neg] at h
  calc Hdag (T (ψ (-t))) = T (H (ψ (-t))) := hinter.symm
    _ = T (I • deriv ψ (-t)) := by rw [hschr]
    _ = (-I) • T (deriv ψ (-t)) := by rw [T.map_smulₛₗ, conj_I]
    _ = I • (-T (deriv ψ (-t))) := by simp [neg_smul, smul_neg]

/-- Matrix specialization of Theorem 5: if `H ∈ M₂(ℂ)` satisfies `T⁻¹ H T = H†` and `ψ` solves
`H ψ(-t) = i ∂_t ψ(-t)`, then `φ(t) = T (ψ(-t))` solves `H† φ(t) = i ∂_t φ(t)`. -/
theorem schrodinger_timeRev_matrix (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hpseudo : timeRevOpConj H = Hᴴ) {ψ : ℝ → EuclideanSpace ℂ (Fin 2)} {t : ℝ}
    (hdiff : DifferentiableAt ℝ ψ (-t))
    (hschr : applyMat H (ψ (-t)) = I • deriv ψ (-t)) :
    applyMat Hᴴ (timeRevSpinor (ψ (-t))) = I • deriv (fun s ↦ timeRevSpinor (ψ (-s))) t := by
  rw [(hasDerivAt_timeRev_neg hdiff.hasDerivAt).deriv]
  calc applyMat Hᴴ (timeRevSpinor (ψ (-t)))
      = applyMat (timeRevOpConj H) (timeRevSpinor (ψ (-t))) := by rw [hpseudo]
    _ = timeRevSpinor (applyMat H (ψ (-t))) := (timeRevSpinor_applyMat H (ψ (-t))).symm
    _ = timeRevSpinor (I • deriv ψ (-t)) := by rw [hschr]
    _ = (-I) • timeRevSpinor (deriv ψ (-t)) := by rw [map_smulₛₗ, conj_I]
    _ = I • (-timeRevSpinor (deriv ψ (-t))) := by simp [neg_smul, smul_neg]

/-! ### Theorem 6: Anti-unitarity, norm preservation, and orthogonality -/

/-- Any anti-unitary map `T` on a complex inner product space is norm-preserving. -/
theorem antiunitary_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E → E) (hanti : ∀ u v, inner ℂ (T u) (T v) = inner ℂ v u) (u : E) :
    ‖T u‖ = ‖u‖ := by
  have hsq : ‖T u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h1 := congrArg Complex.re (hanti u u)
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h1
  nlinarith [norm_nonneg (T u), norm_nonneg u]

/-- Any anti-unitary operator `T` with `T² = -1` satisfies `⟨T u | u⟩ = 0`. -/
theorem antiunitary_orthogonal_of_sq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E → E) (hanti : ∀ u v, inner ℂ (T u) (T v) = inner ℂ v u)
    (hsq : ∀ u, T (T u) = -u) (u : E) : inner ℂ (T u) u = 0 := by
  have h := hanti u (T u)
  rw [hsq u, inner_neg_right] at h
  have h2 : (2 : ℂ) * inner ℂ (T u) u = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Anti-unitarity of fermionic time reversal: `⟨Tψ | Tφ⟩ = ⟨φ | ψ⟩`. -/
theorem timeRevSpinor_inner (u v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (timeRevSpinor u) (timeRevSpinor v) = inner ℂ v u := by
  simp only [inner_euclidean2, timeRevSpinor_apply_zero, timeRevSpinor_apply_one,
    map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem timeRevSpinor_inner_self (u : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (timeRevSpinor u) (timeRevSpinor u) = inner ℂ u u := timeRevSpinor_inner u u

/-- Norm preservation `‖Tψ‖ = ‖ψ‖`. -/
theorem timeRevSpinor_norm (u : EuclideanSpace ℂ (Fin 2)) : ‖timeRevSpinor u‖ = ‖u‖ :=
  antiunitary_norm_eq timeRevSpinor timeRevSpinor_inner u

/-- Orthogonality of a spinor and its time-reversed partner: `⟨Tψ | ψ⟩ = 0`. -/
theorem timeRevSpinor_orthogonal (u : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (timeRevSpinor u) u = 0 :=
  antiunitary_orthogonal_of_sq_neg timeRevSpinor timeRevSpinor_inner timeRevSpinor_sq u

/-! ### Section 6.2.1: Clifford involutions on $Cl_3(\mathbb{R})$ and $M_2(\mathbb{C})$ -/

/-- Definition 6: a unary operation `f : α → α` is an involution if `f (f x) = x` for all `x`. -/
def IsInvolution {α : Type*} (f : α → α) : Prop := Function.Involutive f

lemma isInvolution_def {α : Type*} (f : α → α) : IsInvolution f = Function.Involutive f := by
  rw [IsInvolution]

@[simp] lemma isInvolution_iff {α : Type*} {f : α → α} : IsInvolution f ↔ ∀ x, f (f x) = x := by
  rw [IsInvolution, Function.Involutive]

private lemma pauli_stdBasis3 (i : Fin 3) : TauCeti.pauli (stdBasis3 i) = pauliMat i := by
  fin_cases i
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [TauCeti.pauli_apply, stdBasis3_apply, pauliMat_zero]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [TauCeti.pauli_apply, stdBasis3_apply, pauliMat_one]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [TauCeti.pauli_apply, stdBasis3_apply, pauliMat_two]

private lemma cl3Vec_eq_ι (i : Fin 3) : cl3Vec i = CliffordAlgebra.ι Q3 (stdBasis3 i) := by
  have h : cl3ToMatrixHom (cl3Vec i) = cl3ToMatrixHom (CliffordAlgebra.ι Q3 (stdBasis3 i)) := by
    rw [cl3ToMatrixHom_cl3Vec, cl3ToMatrixHom_ι, pauli_stdBasis3]
  have h2 := congrArg matrixToCl3 h
  rwa [matrixToCl3_cl3ToMatrixHom, matrixToCl3_cl3ToMatrixHom] at h2

private lemma cl3_ι_decomp (v : Fin 3 → ℝ) :
    CliffordAlgebra.ι Q3 v = v 0 • cl3Vec 0 + v 1 • cl3Vec 1 + v 2 • cl3Vec 2 := by
  have hv : v = v 0 • stdBasis3 0 + v 1 • stdBasis3 1 + v 2 • stdBasis3 2 := by
    ext i; fin_cases i <;> simp [stdBasis3_apply]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, ← cl3Vec_eq_ι]

/-- Clifford conjugation on `Cl₃(ℝ)`: grade inversion composed with reversion. -/
noncomputable def cl3Conjugate : Cl3 →ₗ[ℝ] Cl3 :=
  CliffordAlgebra.involute.toLinearMap.comp CliffordAlgebra.reverse

@[simp] lemma cl3Conjugate_apply (x : Cl3) :
    cl3Conjugate x = CliffordAlgebra.involute (CliffordAlgebra.reverse x) := by
  rw [cl3Conjugate]; rfl

theorem cl3Conjugate_involutive : IsInvolution cl3Conjugate := by
  rw [isInvolution_iff]; intro x
  rw [cl3Conjugate_apply, cl3Conjugate_apply, CliffordAlgebra.reverse_involute,
    CliffordAlgebra.involute_involute, CliffordAlgebra.reverse_reverse]

lemma cl3Conjugate_one : cl3Conjugate 1 = 1 := by
  rw [cl3Conjugate_apply, CliffordAlgebra.reverse.map_one, map_one]

lemma cl3Conjugate_cl3Vec (i : Fin 3) : cl3Conjugate (cl3Vec i) = -cl3Vec i := by
  rw [cl3Conjugate_apply, cl3Vec_eq_ι, CliffordAlgebra.reverse_ι, CliffordAlgebra.involute_ι]

/-- Clifford conjugation is an anti-automorphism of `Cl₃(ℝ)`. -/
theorem cl3Conjugate_mul (a b : Cl3) : cl3Conjugate (a * b) = cl3Conjugate b * cl3Conjugate a := by
  rw [cl3Conjugate_apply, CliffordAlgebra.reverse.map_mul, map_mul, ← cl3Conjugate_apply,
    ← cl3Conjugate_apply]

/-- Grade-by-grade action of grade inversion `involute` (`+1, -1, +1, -1`). -/
theorem involute_grade_action {i j : Fin 3} :
    CliffordAlgebra.involute (1 : Cl3) = 1 ∧
    CliffordAlgebra.involute (cl3Vec i) = -cl3Vec i ∧
    CliffordAlgebra.involute (cl3Vec i * cl3Vec j) = cl3Vec i * cl3Vec j ∧
    CliffordAlgebra.involute (cl3Vec 0 * cl3Vec 1 * cl3Vec 2) =
      -(cl3Vec 0 * cl3Vec 1 * cl3Vec 2) := by
  have hvec : ∀ k : Fin 3, CliffordAlgebra.involute (cl3Vec k) = -cl3Vec k := fun k ↦ by
    rw [cl3Vec_eq_ι, CliffordAlgebra.involute_ι]
  refine ⟨map_one _, hvec i, by rw [map_mul, hvec, hvec, neg_mul_neg], ?_⟩
  rw [map_mul, map_mul, hvec 0, hvec 1, hvec 2]; simp

/-- Grade-by-grade action of reversion `reverse` (`+1, +1, -1, -1`). -/
theorem reverse_grade_action {i j : Fin 3} (hij : i ≠ j) :
    CliffordAlgebra.reverse (1 : Cl3) = 1 ∧
    CliffordAlgebra.reverse (cl3Vec i) = cl3Vec i ∧
    CliffordAlgebra.reverse (cl3Vec i * cl3Vec j) = -(cl3Vec i * cl3Vec j) ∧
    CliffordAlgebra.reverse (cl3Vec 0 * cl3Vec 1 * cl3Vec 2) =
      -(cl3Vec 0 * cl3Vec 1 * cl3Vec 2) := by
  have hvec : ∀ k : Fin 3, CliffordAlgebra.reverse (cl3Vec k) = cl3Vec k := fun k ↦ by
    rw [cl3Vec_eq_ι, CliffordAlgebra.reverse_ι]
  refine ⟨CliffordAlgebra.reverse.map_one, hvec i, ?_, ?_⟩
  · rw [CliffordAlgebra.reverse.map_mul, hvec, hvec]; exact cl3Vec_anticomm hij.symm
  · rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul, hvec 0, hvec 1, hvec 2]
    have h01 : cl3Vec 1 * cl3Vec 0 = -(cl3Vec 0 * cl3Vec 1) := cl3Vec_anticomm (by decide)
    have h02 : cl3Vec 2 * cl3Vec 0 = -(cl3Vec 0 * cl3Vec 2) := cl3Vec_anticomm (by decide)
    have h12 : cl3Vec 2 * cl3Vec 1 = -(cl3Vec 1 * cl3Vec 2) := cl3Vec_anticomm (by decide)
    calc cl3Vec 2 * (cl3Vec 1 * cl3Vec 0)
        = -(cl3Vec 2 * cl3Vec 0 * cl3Vec 1) := by rw [h01]; simp [mul_assoc]
      _ = cl3Vec 0 * (cl3Vec 2 * cl3Vec 1) := by rw [h02]; simp [mul_assoc]
      _ = -(cl3Vec 0 * cl3Vec 1 * cl3Vec 2) := by rw [h12]; simp [mul_assoc]

/-- Grade-by-grade action of Clifford conjugation (`+1, -1, -1, +1`). -/
theorem cl3Conjugate_grade_action {i j : Fin 3} (hij : i ≠ j) :
    cl3Conjugate (1 : Cl3) = 1 ∧
    cl3Conjugate (cl3Vec i) = -cl3Vec i ∧
    cl3Conjugate (cl3Vec i * cl3Vec j) = -(cl3Vec i * cl3Vec j) ∧
    cl3Conjugate (cl3Vec 0 * cl3Vec 1 * cl3Vec 2) = cl3Vec 0 * cl3Vec 1 * cl3Vec 2 := by
  have hi := involute_grade_action (i := i) (j := j)
  have hr := reverse_grade_action hij
  exact ⟨cl3Conjugate_one, cl3Conjugate_cl3Vec i,
    by rw [cl3Conjugate_apply, hr.2.2.1, map_neg, hi.2.2.1],
    by rw [cl3Conjugate_apply, hr.2.2.2, map_neg, hi.2.2.2, neg_neg]⟩

/-- Matrix realization `matHat U` of grade inversion `U ↦ Û` on `M₂(ℂ)`. -/
def matHat (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj (U 1 1), -conj (U 1 0); -conj (U 0 1), conj (U 0 0)]

lemma matHat_def (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matHat U = !![conj (U 1 1), -conj (U 1 0); -conj (U 0 1), conj (U 0 0)] := by rw [matHat]

lemma matHat_eq_timeRevOpConj (U : Matrix (Fin 2) (Fin 2) ℂ) : matHat U = timeRevOpConj U := by
  rw [matHat_def, timeRevOpConj_eq]

/-- Matrix realization `matTilde U = Uᴴ` of reversion `U ↦ Ũ` on `M₂(ℂ)`. -/
def matTilde (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ

lemma matTilde_def (U : Matrix (Fin 2) (Fin 2) ℂ) : matTilde U = Uᴴ := by rw [matTilde]

/-- Matrix realization `matBar U` of Clifford conjugation `U ↦ Ū` on `M₂(ℂ)`. -/
def matBar (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![U 1 1, -U 0 1; -U 1 0, U 0 0]

lemma matBar_def (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matBar U = !![U 1 1, -U 0 1; -U 1 0, U 0 0] := by rw [matBar]

lemma matHat_involutive : IsInvolution matHat := by
  rw [isInvolution_iff]; intro U; simp [matHat_eq_timeRevOpConj]

lemma matTilde_involutive : IsInvolution matTilde := by
  rw [isInvolution_iff]; intro U; simp [matTilde_def]

lemma matBar_involutive : IsInvolution matBar := by
  rw [isInvolution_iff]; intro U
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBar_def]

@[simp] lemma matHat_one : matHat 1 = 1 := by rw [matHat_eq_timeRevOpConj, timeRevOpConj_one]
@[simp] lemma matHat_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matHat (A + B) = matHat A + matHat B := by simp [matHat_eq_timeRevOpConj]
@[simp] lemma matHat_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matHat (A * B) = matHat A * matHat B := by simp [matHat_eq_timeRevOpConj]
@[simp] lemma matHat_smul (z : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matHat (z • U) = conj z • matHat U := by simp [matHat_eq_timeRevOpConj]

@[simp] lemma matTilde_one : matTilde 1 = 1 := by simp [matTilde_def]
@[simp] lemma matTilde_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matTilde (A + B) = matTilde A + matTilde B := by simp [matTilde_def]
@[simp] lemma matTilde_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matTilde (A * B) = matTilde B * matTilde A := by simp [matTilde_def, Matrix.conjTranspose_mul]
@[simp] lemma matTilde_smul (z : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matTilde (z • U) = conj z • matTilde U := by simp [matTilde_def]

@[simp] lemma matBar_one : matBar 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBar_def]
@[simp] lemma matBar_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matBar (A + B) = matBar A + matBar B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBar_def] <;> ring
@[simp] lemma matBar_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matBar (A * B) = matBar B * matBar A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matBar_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
@[simp] lemma matBar_smul (z : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matBar (z • U) = z • matBar U := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBar_def]

lemma matBar_eq_matHat_matTilde (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matBar U = matHat (matTilde U) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBar_def, matHat_def, matTilde_def]

/-- Exact correspondence between grade inversion in `Cl₃(ℝ)` and `matHat` under `cl3ToMatrix`. -/
theorem cl3ToMatrix_involute (x : Cl3) :
    cl3ToMatrix (CliffordAlgebra.involute x) = matHat (cl3ToMatrix x) := by
  refine CliffordAlgebra.induction ?_ ?_ ?_ ?_ x
  · intro r
    rw [AlgHom.commutes, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    change ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = matHat ((r : ℂ) • 1)
    rw [matHat_smul, matHat_one, Complex.conj_ofReal]
  · intro v
    rw [cl3_ι_decomp v]
    have hvec : ∀ k : Fin 3, CliffordAlgebra.involute (cl3Vec k) = -cl3Vec k := fun k ↦ by
      rw [cl3Vec_eq_ι, CliffordAlgebra.involute_ι]
    have hrsmul : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), r • M = (r : ℂ) • M := fun r M ↦ by
      ext a b; simp [Complex.real_smul]
    simp only [map_add, map_smul, hvec, map_neg, cl3ToMatrix_cl3Vec, hrsmul,
      matHat_eq_timeRevOpConj, timeRevOpConj_add, timeRevOpConj_smul, Complex.conj_ofReal,
      timeRevOpConj_pauliMat]
  · intro a b ha hb; rw [map_mul, map_mul, ha, hb, map_mul, matHat_mul]
  · intro a b ha hb; rw [map_add, map_add, ha, hb, map_add, matHat_add]

/-- Exact correspondence between reversion in `Cl₃(ℝ)` and `matTilde` under `cl3ToMatrix`. -/
theorem cl3ToMatrix_reverse (x : Cl3) :
    cl3ToMatrix (CliffordAlgebra.reverse x) = matTilde (cl3ToMatrix x) := by
  refine CliffordAlgebra.induction ?_ ?_ ?_ ?_ x
  · intro r
    rw [CliffordAlgebra.reverse.commutes, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    change ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = matTilde ((r : ℂ) • 1)
    rw [matTilde_smul, matTilde_one, Complex.conj_ofReal]
  · intro v
    rw [cl3_ι_decomp v]
    have hvec : ∀ k : Fin 3, CliffordAlgebra.reverse (cl3Vec k) = cl3Vec k := fun k ↦ by
      rw [cl3Vec_eq_ι, CliffordAlgebra.reverse_ι]
    have hrsmul : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), r • M = (r : ℂ) • M := fun r M ↦ by
      ext a b; simp [Complex.real_smul]
    simp only [map_add, map_smul, hvec, cl3ToMatrix_cl3Vec, hrsmul, matTilde_def,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_def, Complex.conj_ofReal,
      (isHermitian_pauliMat _).eq]
  · intro a b ha hb
    rw [CliffordAlgebra.reverse.map_mul, map_mul, ha, hb, map_mul, matTilde_mul]
  · intro a b ha hb; rw [map_add, map_add, ha, hb, map_add, matTilde_add]

/-- Exact correspondence between Clifford conjugation in `Cl₃(ℝ)` and `matBar`. -/
theorem cl3ToMatrix_cl3Conjugate (x : Cl3) :
    cl3ToMatrix (cl3Conjugate x) = matBar (cl3ToMatrix x) := by
  rw [cl3Conjugate_apply, cl3ToMatrix_involute, cl3ToMatrix_reverse, ← matBar_eq_matHat_matTilde]

/-! ### Time-reversed generators and Section 6.2.1 sign discrepancy -/

/-- Under reversion `matTilde`, `e_m^γ` maps to `e_m^{-γ}`. -/
lemma matTilde_eGamma (γ : ℝ) (m : Fin 3) : matTilde (eGamma γ m) = eGamma (-γ) m := by
  rw [matTilde_def, eGamma_conjTranspose]

/-- Counterexample to the sign written for `\breve{e}_2^\gamma` in Section 6.2.1 (line 660):
`T⁻¹ e₂^γ T = -matTilde (e₂^γ) = -e₂^{-γ}`, which never equals `+matTilde (e₂^γ)`. -/
theorem counterexample_timeRev_e2Gamma (γ : ℝ) :
    timeRevOpConj (eGamma γ 1) = -matTilde (eGamma γ 1) ∧
    timeRevOpConj (eGamma γ 1) ≠ matTilde (eGamma γ 1) := by
  have heq : timeRevOpConj (eGamma γ 1) = -matTilde (eGamma γ 1) := by
    rw [timeRevOpConj_eGamma, matTilde_eGamma]
  refine ⟨heq, fun h ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) (heq.symm.trans h)
  simp [matTilde_def, eGamma_one_eq] at h01
  norm_num at h01

/-- For `0 < |γ| < 1`, `T⁻¹ e₁^γ T ≠ -(e₁^γ)ᵀ`, confirming `\tilde{\sigma}_m^\gamma` in
Section 6.2.1 denotes reversion `matTilde = (·)ᴴ` rather than matrix transpose. -/
theorem counterexample_timeRev_e1Gamma_transpose {γ : ℝ} (hγ : |γ| < 1) (hne : γ ≠ 0) :
    timeRevOpConj (eGamma γ 0) ≠ -(eGamma γ 0)ᵀ := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
  rw [timeRevOpConj_eGamma] at h00
  have hre : ((omega γ : ℂ)⁻¹).re = (omega γ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have him : ((omega γ : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv, Complex.ofReal_im]
  simp only [Matrix.neg_apply, Matrix.transpose_apply, eGamma_zero_eq, omega_neg,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, neg_im, mul_im, hre, him,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    mul_zero, zero_mul, add_zero, zero_add, Complex.ofReal_neg, neg_mul, one_mul] at h00
  have hzero : (omega γ)⁻¹ * γ = 0 := by linarith
  exact hne ((mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (omega_ne_zero hγ)))

/-! ### Spinor ideal generators `g₀, g₁, g₂, g₃` and minimal left ideal $\mathcal{S}$ -/

/-- `g₀(γ) = (1/2) I + (ω/4) (e₃^γ - T⁻¹ e₃^γ T)` (Section 6.2.1). -/
noncomputable def cl3g0Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((omega γ / 4 : ℝ) : ℂ) • (eGamma γ 2 - timeRevOpConj (eGamma γ 2))

/-- `g₁(γ) = (1/2) e₂^γ + (ω/4) (e₂₃^γ + T⁻¹ e₂₃^γ T)` (Section 6.2.1). -/
noncomputable def cl3g1Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • eGamma γ 1 +
    ((omega γ / 4 : ℝ) : ℂ) • (e23Gamma γ + timeRevOpConj (e23Gamma γ))

/-- `g₂(γ) = (1/2) e₃₁^γ - (ω/4) (e₁^γ - T⁻¹ e₁^γ T)` (Section 6.2.1). -/
noncomputable def cl3g2Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • e31Gamma γ -
    ((omega γ / 4 : ℝ) : ℂ) • (eGamma γ 0 - timeRevOpConj (eGamma γ 0))

/-- `g₃(γ) = (1/2) e₁₂₃^γ + (ω/4) (e₁₂^γ + T⁻¹ e₁₂^γ T)` (Section 6.2.1). -/
noncomputable def cl3g3Gamma (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • e123Gamma γ +
    ((omega γ / 4 : ℝ) : ℂ) • (e12Gamma γ + timeRevOpConj (e12Gamma γ))

/-- Primitive idempotent `g₀ = [[1, 0], [0, 0]]` generating the minimal left ideal `S`. -/
noncomputable def cl3g0 : Matrix (Fin 2) (Fin 2) ℂ := cl3g0Gamma 0
/-- Spinor-ideal basis element `g₁ = [[0, 0], [i, 0]]`. -/
noncomputable def cl3g1 : Matrix (Fin 2) (Fin 2) ℂ := cl3g1Gamma 0
/-- Spinor-ideal basis element `g₂ = [[0, 0], [-1, 0]]`. -/
noncomputable def cl3g2 : Matrix (Fin 2) (Fin 2) ℂ := cl3g2Gamma 0
/-- Spinor-ideal basis element `g₃ = [[i, 0], [0, 0]]`. -/
noncomputable def cl3g3 : Matrix (Fin 2) (Fin 2) ℂ := cl3g3Gamma 0

lemma cl3g0_def : cl3g0 = cl3g0Gamma 0 := by rw [cl3g0]

theorem cl3g0Gamma_eq {γ : ℝ} (hγ : |γ| < 1) : cl3g0Gamma γ = !![(1 : ℂ), 0; 0, 0] := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  rw [cl3g0Gamma, timeRevOpConj_eGamma]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eGamma_two_eq, omega_neg] <;> field_simp [hω] <;> ring

theorem cl3g1Gamma_eq {γ : ℝ} (hγ : |γ| < 1) : cl3g1Gamma γ = !![(0 : ℂ), 0; I, 0] := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  rw [cl3g1Gamma, timeRevOpConj_e23Gamma, e23Gamma_eq_I_smul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eGamma_zero_eq, eGamma_one_eq, omega_neg] <;> field_simp [hω] <;> ring

theorem cl3g2Gamma_eq {γ : ℝ} (hγ : |γ| < 1) : cl3g2Gamma γ = !![(0 : ℂ), 0; -1, 0] := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  rw [cl3g2Gamma, e31Gamma_explicit hγ, timeRevOpConj_eGamma]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eGamma_zero_eq, omega_neg] <;> field_simp [hω] <;> ring

theorem cl3g3Gamma_eq {γ : ℝ} (hγ : |γ| < 1) : cl3g3Gamma γ = !![I, 0; 0, 0] := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  rw [cl3g3Gamma, e123Gamma_eq_I_smul_one hγ, timeRevOpConj_e12Gamma, e12Gamma_eq_I_smul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eGamma_two_eq, omega_neg] <;> field_simp [hω] <;> ring

lemma cl3g0_eq : cl3g0 = !![(1 : ℂ), 0; 0, 0] := cl3g0Gamma_eq (by norm_num)
lemma cl3g1_eq : cl3g1 = !![(0 : ℂ), 0; I, 0] := cl3g1Gamma_eq (by norm_num)
lemma cl3g2_eq : cl3g2 = !![(0 : ℂ), 0; -1, 0] := cl3g2Gamma_eq (by norm_num)
lemma cl3g3_eq : cl3g3 = !![I, 0; 0, 0] := cl3g3Gamma_eq (by norm_num)

/-- `g₀` is an idempotent: `g₀² = g₀`. -/
@[simp]
theorem cl3g0_mul_self : cl3g0 * cl3g0 = cl3g0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cl3g0_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Real combination `Ψ = ζ₀ g₀ + ζ₁ g₁ + ζ₂ g₂ + ζ₃ g₃ = [[ζ₀ + i ζ₃, 0], [-ζ₂ + i ζ₁, 0]]`. -/
theorem spinorRealComb_eq (ζ₀ ζ₁ ζ₂ ζ₃ : ℝ) :
    (ζ₀ : ℂ) • cl3g0 + (ζ₁ : ℂ) • cl3g1 + (ζ₂ : ℂ) • cl3g2 + (ζ₃ : ℂ) • cl3g3 =
      !![(ζ₀ : ℂ) + I * (ζ₃ : ℂ), 0; -(ζ₂ : ℂ) + I * (ζ₁ : ℂ), 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cl3g0_eq, cl3g1_eq, cl3g2_eq, cl3g3_eq] <;> ring

/-- Polar parameterization of `Ψ = ∑ ζ_j g_j` (Section 6.2.1). -/
theorem spinorRealComb_polar (ra rb ϕa ϕb : ℝ) :
    ((ra * Real.cos ϕa : ℝ) : ℂ) • cl3g0 + ((rb * Real.sin ϕb : ℝ) : ℂ) • cl3g1 +
      ((-(rb * Real.cos ϕb) : ℝ) : ℂ) • cl3g2 + ((ra * Real.sin ϕa : ℝ) : ℂ) • cl3g3 =
      !![(ra : ℂ) * Complex.exp (I * (ϕa : ℂ)), 0;
         (rb : ℂ) * Complex.exp (I * (ϕb : ℂ)), 0] := by
  rw [spinorRealComb_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mul_comm I, Complex.exp_mul_I] <;> ring

/-- The minimal left ideal `S = M₂(ℂ) g₀` of `M₂(ℂ)`. -/
noncomputable def spinorIdeal : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | ∃ A : Matrix (Fin 2) (Fin 2) ℂ, M = A * cl3g0}
  add_mem' := by rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A + B, (Matrix.add_mul A B cl3g0).symm⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro c _ ⟨A, rfl⟩; exact ⟨c • A, by simp⟩

lemma mem_spinorIdeal_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ spinorIdeal ↔ M 0 1 = 0 ∧ M 1 1 = 0 := by
  constructor
  · rintro ⟨A, rfl⟩; simp [cl3g0_eq, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨h01, h11⟩; refine ⟨M, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cl3g0_eq, Matrix.mul_apply, Fin.sum_univ_two, h01, h11]

lemma mem_spinorIdeal_iff_mul_cl3g0 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ spinorIdeal ↔ M * cl3g0 = M :=
  ⟨by rintro ⟨A, rfl⟩; rw [Matrix.mul_assoc, cl3g0_mul_self], fun h ↦ ⟨M, h.symm⟩⟩

lemma cl3g0_mem_spinorIdeal : cl3g0 ∈ spinorIdeal := ⟨1, by simp⟩

/-- Closure of `spinorIdeal` under left multiplication by any matrix `U ∈ M₂(ℂ)`. -/
theorem mul_mem_spinorIdeal (U : Matrix (Fin 2) (Fin 2) ℂ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ spinorIdeal) : U * M ∈ spinorIdeal := by
  rcases hM with ⟨A, rfl⟩; exact ⟨U * A, (Matrix.mul_assoc U A cl3g0).symm⟩

/-- Every nonzero element of `spinorIdeal` generates `spinorIdeal` under left multiplication by
`M₂(ℂ)`, proving that `spinorIdeal` is a minimal left ideal of `M₂(ℂ)`. -/
theorem spinorIdeal_minimal {I : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (hI_left : ∀ U M, M ∈ I → U * M ∈ I) (hI_sub : I ⊆ (spinorIdeal : Set _))
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ I) (hMne : M ≠ 0) :
    I = (spinorIdeal : Set _) := by
  refine Set.Subset.antisymm hI_sub fun N hN ↦ ?_
  have hM' := (mem_spinorIdeal_iff M).mp (hI_sub hM)
  have hN' := (mem_spinorIdeal_iff N).mp hN
  by_cases h0 : M 0 0 ≠ 0
  · let U : Matrix (Fin 2) (Fin 2) ℂ := !![N 0 0 / M 0 0, 0; N 1 0 / M 0 0, 0]
    have hUM : U * M = N := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, hM'.1, hM'.2, hN'.1, hN'.2, h0]
    exact hUM ▸ hI_left U M hM
  · push Not at h0
    have h1 : M 1 0 ≠ 0 := fun h1 ↦ hMne <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, hM'.1, hM'.2]
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![0, N 0 0 / M 1 0; 0, N 1 0 / M 1 0]
    have hUM : U * M = N := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, hM'.1, hM'.2, hN'.1, hN'.2, h1]
    exact hUM ▸ hI_left U M hM

/-- The minimal left ideal of `Cl₃(ℝ)` obtained by pulling back `spinorIdeal` via `cl3ToMatrix`. -/
noncomputable def cl3SpinorIdeal : Submodule ℝ Cl3 :=
  (spinorIdeal.restrictScalars ℝ).comap cl3ToMatrix.toLinearMap

lemma mem_cl3SpinorIdeal_iff (x : Cl3) : x ∈ cl3SpinorIdeal ↔ cl3ToMatrix x ∈ spinorIdeal := Iff.rfl

theorem mul_mem_cl3SpinorIdeal (u : Cl3) {x : Cl3} (hx : x ∈ cl3SpinorIdeal) :
    u * x ∈ cl3SpinorIdeal := by
  rw [mem_cl3SpinorIdeal_iff, map_mul]; exact mul_mem_spinorIdeal (cl3ToMatrix u) hx

/-- Minimality of `cl3SpinorIdeal` as a left ideal of `Cl₃(ℝ)`. -/
theorem cl3SpinorIdeal_minimal {I : Set Cl3} (hI_left : ∀ u x, x ∈ I → u * x ∈ I)
    (hI_sub : I ⊆ (cl3SpinorIdeal : Set Cl3)) {x : Cl3} (hx : x ∈ I) (hxne : x ≠ 0) :
    I = (cl3SpinorIdeal : Set Cl3) := by
  have hImg : cl3ToMatrix '' I = (spinorIdeal : Set _) := by
    refine spinorIdeal_minimal ?_ (by rintro _ ⟨y, hy, rfl⟩; exact hI_sub hy) ⟨x, hx, rfl⟩ ?_
    · rintro U _ ⟨y, hy, rfl⟩; exact ⟨cl3ToMatrix.symm U * y, hI_left _ y hy, by simp⟩
    · intro h0; exact hxne (cl3ToMatrix.injective (by simpa using h0))
  ext y; refine ⟨fun hy ↦ hI_sub hy, fun hy ↦ ?_⟩
  rcases (hImg.symm ▸ hy : cl3ToMatrix y ∈ cl3ToMatrix '' I) with ⟨z, hz, hzy⟩
  rwa [← cl3ToMatrix.injective hzy]

/-- `ℂ`-linear isomorphism `spinorIdeal ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2)` extracting column `0`. -/
noncomputable def spinorIdealEquiv : spinorIdeal ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun M := WithLp.toLp 2 ![M.1 0 0, M.1 1 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := ⟨!![v 0, 0; v 1, 0], (mem_spinorIdeal_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := (mem_spinorIdeal_iff M.1).mp M.2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2]
  right_inv v := by ext i; fin_cases i <;> simp

@[simp] lemma spinorIdealEquiv_apply_zero (M : spinorIdeal) : spinorIdealEquiv M 0 = M.1 0 0 := by
  rw [spinorIdealEquiv]; rfl
@[simp] lemma spinorIdealEquiv_apply_one (M : spinorIdeal) : spinorIdealEquiv M 1 = M.1 1 0 := by
  rw [spinorIdealEquiv]; rfl
lemma spinorIdealEquiv_symm_val (v : EuclideanSpace ℂ (Fin 2)) :
    (spinorIdealEquiv.symm v).1 = !![v 0, 0; v 1, 0] := by rw [spinorIdealEquiv]; rfl

/-- Left multiplication on `spinorIdeal` intertwines with matrix-vector action `applyMat`. -/
theorem spinorIdealEquiv_mul (U : Matrix (Fin 2) (Fin 2) ℂ) (M : spinorIdeal) :
    spinorIdealEquiv ⟨U * M.1, mul_mem_spinorIdeal U M.2⟩ = applyMat U (spinorIdealEquiv M) := by
  ext i; fin_cases i <;>
    simp [applyMat_apply, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The basis-flip operation $\flat$ on $M_2(\mathbb{C})$ and $\mathcal{S}$ -/

/-- The basis-flip unary operation `U ↦ U^♭ = e₁₃ U*` on `M₂(ℂ)`. -/
noncomputable def matFlat (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  timeRevMat * U.map conj

lemma matFlat_def (U : Matrix (Fin 2) (Fin 2) ℂ) : matFlat U = timeRevMat * U.map conj := by
  rw [matFlat]

lemma matFlat_eq (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matFlat U = !![-conj (U 1 0), -conj (U 1 1); conj (U 0 0), conj (U 0 1)] := by
  rw [matFlat_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [timeRevMat_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Anti-involution property `(U^♭)^♭ = -U`. -/
@[simp] theorem matFlat_matFlat (U : Matrix (Fin 2) (Fin 2) ℂ) : matFlat (matFlat U) = -U := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq]

@[simp] lemma matFlat_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matFlat (A + B) = matFlat A + matFlat B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq] <;> ring

@[simp] lemma matFlat_smul (z : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    matFlat (z • U) = conj z • matFlat U := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq]

/-- The eight basis-flip identities of Section 6.2.1 on the standard `Cl₃(ℝ)` basis. -/
theorem matFlat_basis_flips :
    matFlat 1 = timeRevMat ∧
    matFlat timeRevMat = -1 ∧
    matFlat (pauliMat 0) = -pauliMat 2 ∧
    matFlat (pauliMat 2) = pauliMat 0 ∧
    matFlat (pauliMat 1) = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    matFlat (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = -pauliMat 1 ∧
    matFlat (pauliMat 0 * pauliMat 1) = -(pauliMat 1 * pauliMat 2) ∧
    matFlat (pauliMat 1 * pauliMat 2) = pauliMat 0 * pauliMat 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq, timeRevMat_eq]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq, timeRevMat_eq]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq, pauliMat_zero, pauliMat_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq, pauliMat_zero, pauliMat_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq, pauliMat_one]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matFlat_eq, pauliMat_one]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matFlat_eq, pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply,
        Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matFlat_eq, pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply,
        Fin.sum_univ_two]

/-- `matFlat` preserves the minimal left ideal `spinorIdeal`. -/
theorem matFlat_mem_spinorIdeal {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ spinorIdeal) :
    matFlat M ∈ spinorIdeal := by
  rw [mem_spinorIdeal_iff] at hM ⊢; simp [matFlat_eq, hM.1, hM.2]

/-- Under `spinorIdealEquiv`, `matFlat` coincides with fermionic time reversal `timeRevSpinor`. -/
theorem spinorIdealEquiv_matFlat (M : spinorIdeal) :
    spinorIdealEquiv ⟨matFlat M.1, matFlat_mem_spinorIdeal M.2⟩ =
      timeRevSpinor (spinorIdealEquiv M) := by
  ext i; fin_cases i <;> simp [matFlat_eq]

/-! ### Section 6.2.2: Division ring `R = g₀ Cl₃ g₀` and forms `C₁, C₂` -/

/-- The division ring `R = g₀ M₂(ℂ) g₀ = {[[c, 0], [0, 0]] : c ∈ ℂ}`. -/
noncomputable def divRingR : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | ∃ A : Matrix (Fin 2) (Fin 2) ℂ, M = cl3g0 * A * cl3g0}
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A + B, by simp [Matrix.mul_add, Matrix.add_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro c _ ⟨A, rfl⟩; exact ⟨c • A, by simp⟩

lemma mem_divRingR_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ divRingR ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := by
  constructor
  · rintro ⟨A, rfl⟩
    simp [cl3g0_eq, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rintro ⟨h01, h10, h11⟩; refine ⟨M, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cl3g0_eq, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01, h10, h11]

lemma mem_divRingR_iff_exists_complex (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ divRingR ↔ ∃ c : ℂ, M = c • cl3g0 := by
  rw [mem_divRingR_iff]
  refine ⟨fun ⟨h01, h10, h11⟩ ↦ ⟨M 0 0, ?_⟩, by rintro ⟨c, rfl⟩; simp [cl3g0_eq]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [cl3g0_eq, h01, h10, h11]

lemma cl3g0_mem_divRingR : cl3g0 ∈ divRingR := ⟨1, by simp⟩

theorem mul_mem_divRingR {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ divRingR) (hB : B ∈ divRingR) :
    A * B ∈ divRingR := by
  rcases (mem_divRingR_iff_exists_complex A).mp hA with ⟨a, rfl⟩
  rcases (mem_divRingR_iff_exists_complex B).mp hB with ⟨b, rfl⟩
  rw [mem_divRingR_iff_exists_complex]
  exact ⟨a * b, by rw [Matrix.smul_mul, Matrix.mul_smul, cl3g0_mul_self, smul_smul]⟩

/-- `ℂ`-linear isomorphism `divRingR ≃ₗ[ℂ] ℂ` identifying `[[c, 0], [0, 0]]` with `c`. -/
noncomputable def divRingREquivComplex : divRingR ≃ₗ[ℂ] ℂ where
  toFun M := M.1 0 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun c := ⟨c • cl3g0, (mem_divRingR_iff_exists_complex _).mpr ⟨c, rfl⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := (mem_divRingR_iff M.1).mp M.2
    ext i j; fin_cases i <;> fin_cases j <;> simp [cl3g0_eq, hM.1, hM.2.1, hM.2.2]
  right_inv _ := by simp [cl3g0_eq]

@[simp] lemma divRingREquivComplex_apply (M : divRingR) : divRingREquivComplex M = M.1 0 0 := by
  rw [divRingREquivComplex]; rfl
lemma divRingREquivComplex_cl3g0 :
    divRingREquivComplex ⟨cl3g0, cl3g0_mem_divRingR⟩ = 1 := by
  simp [cl3g0_eq]

theorem divRingREquivComplex_mul (A B : divRingR) :
    divRingREquivComplex ⟨A.1 * B.1, mul_mem_divRingR A.2 B.2⟩ =
      divRingREquivComplex A * divRingREquivComplex B := by
  rcases (mem_divRingR_iff_exists_complex A.1).mp A.2 with ⟨a, ha⟩
  rcases (mem_divRingR_iff_exists_complex B.1).mp B.2 with ⟨b, hb⟩
  simp [ha, hb, cl3g0_eq]

/-- Every nonzero element of `divRingR` admits a multiplicative inverse with unit `cl3g0`. -/
theorem divRingR_exists_inv {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ divRingR) (hne : A ≠ 0) :
    ∃ B ∈ divRingR, A * B = cl3g0 ∧ B * A = cl3g0 := by
  rcases (mem_divRingR_iff_exists_complex A).mp hA with ⟨a, rfl⟩
  have ha : a ≠ 0 := fun h0 ↦ hne (by simp [h0])
  refine ⟨a⁻¹ • cl3g0, (mem_divRingR_iff_exists_complex _).mpr ⟨a⁻¹, rfl⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, cl3g0_mul_self, smul_smul, mul_inv_cancel₀ ha, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, cl3g0_mul_self, smul_smul, inv_mul_cancel₀ ha, one_smul]

lemma divRingR_trace {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ divRingR) : A.trace = A 0 0 := by
  have h := (mem_divRingR_iff A).mp hA
  simp [Matrix.trace, Fin.sum_univ_two, h.2.2]

/-- The first Clifford inner-product form `C₁(A, B) = A~ B = Aᴴ B` (Proposition 2, I). -/
def cl3FormC1 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := matTilde A * B

lemma cl3FormC1_def (A B : Matrix (Fin 2) (Fin 2) ℂ) : cl3FormC1 A B = matTilde A * B := by
  rw [cl3FormC1]

/-- Proposition 2 (I): `C₁` maps `spinorIdeal × spinorIdeal` into `divRingR`. -/
theorem cl3FormC1_mem_divRingR {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ spinorIdeal) (hB : B ∈ spinorIdeal) : cl3FormC1 A B ∈ divRingR := by
  rw [mem_spinorIdeal_iff] at hA hB; rw [mem_divRingR_iff]
  simp [cl3FormC1_def, matTilde_def, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

/-- Explicit value `C₁(A, B) = ⟨a | b⟩ • g₀` on `spinorIdeal`. -/
theorem cl3FormC1_eq_inner_smul (A B : spinorIdeal) :
    cl3FormC1 A.1 B.1 = inner ℂ (spinorIdealEquiv A) (spinorIdealEquiv B) • cl3g0 := by
  have hA := (mem_spinorIdeal_iff A.1).mp A.2
  have hB := (mem_spinorIdeal_iff B.1).mp B.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cl3FormC1_def, matTilde_def, cl3g0_eq, inner_euclidean2, Matrix.mul_apply,
      Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

/-- Proposition 2 (I): `tr(C₁(A, B)) = ⟨a | b⟩`. -/
theorem cl3FormC1_trace (A B : spinorIdeal) :
    (cl3FormC1 A.1 B.1).trace = inner ℂ (spinorIdealEquiv A) (spinorIdealEquiv B) := by
  rw [divRingR_trace (cl3FormC1_mem_divRingR A.2 B.2), cl3FormC1_eq_inner_smul]; simp [cl3g0_eq]

/-- Proposition 2 (II): `C₁(B^♭, A^♭) = C₁(A, B)` identically on `spinorIdeal`. -/
theorem cl3FormC1_matFlat (A B : spinorIdeal) :
    cl3FormC1 (matFlat B.1) (matFlat A.1) = cl3FormC1 A.1 B.1 := by
  change cl3FormC1 (⟨matFlat B.1, matFlat_mem_spinorIdeal B.2⟩ : spinorIdeal).1
    (⟨matFlat A.1, matFlat_mem_spinorIdeal A.2⟩ : spinorIdeal).1 = _
  rw [cl3FormC1_eq_inner_smul, cl3FormC1_eq_inner_smul,
    spinorIdealEquiv_matFlat, spinorIdealEquiv_matFlat, timeRevSpinor_inner]

/-- Equivalence of `tr(C₁(B^♭, A^♭)) = tr(C₁(A, B))` with anti-unitarity `⟨Tφ | Tψ⟩ = ⟨ψ | φ⟩`. -/
theorem cl3FormC1_antiunitary_iff (A B : spinorIdeal) :
    (cl3FormC1 (matFlat B.1) (matFlat A.1)).trace = (cl3FormC1 A.1 B.1).trace ↔
      inner ℂ (timeRevSpinor (spinorIdealEquiv B)) (timeRevSpinor (spinorIdealEquiv A)) =
        inner ℂ (spinorIdealEquiv A) (spinorIdealEquiv B) := by
  have h1 := cl3FormC1_trace ⟨matFlat B.1, matFlat_mem_spinorIdeal B.2⟩
    ⟨matFlat A.1, matFlat_mem_spinorIdeal A.2⟩
  rw [spinorIdealEquiv_matFlat, spinorIdealEquiv_matFlat] at h1
  rw [h1, cl3FormC1_trace]

/-- The second Clifford inner-product form `C₂(A, B) = e₃₁ Ā B^♭` (Proposition 2, III). -/
noncomputable def cl3FormC2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  e31Mat * matBar A * matFlat B

lemma cl3FormC2_def (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    cl3FormC2 A B = e31Mat * matBar A * matFlat B := by rw [cl3FormC2]

/-- Proposition 2 (III): `C₂` maps `spinorIdeal × spinorIdeal` into `divRingR`. -/
theorem cl3FormC2_mem_divRingR {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ spinorIdeal) (hB : B ∈ spinorIdeal) : cl3FormC2 A B ∈ divRingR := by
  rw [mem_spinorIdeal_iff] at hA hB; rw [mem_divRingR_iff]
  simp [cl3FormC2_def, e31Mat_eq, matBar_def, matFlat_eq, Matrix.mul_apply, Fin.sum_univ_two,
    hA.1, hA.2, hB.1, hB.2]

/-- Explicit value `C₂(A, B) = ⟨b | a⟩ • g₀` on `spinorIdeal`. -/
theorem cl3FormC2_eq_inner_smul (A B : spinorIdeal) :
    cl3FormC2 A.1 B.1 = inner ℂ (spinorIdealEquiv B) (spinorIdealEquiv A) • cl3g0 := by
  have hA := (mem_spinorIdeal_iff A.1).mp A.2
  have hB := (mem_spinorIdeal_iff B.1).mp B.2
  ext i j; fin_cases i <;> fin_cases j
  · simp [cl3FormC2_def, e31Mat_eq, matBar_def, matFlat_eq, cl3g0_eq, inner_euclidean2,
      Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]; ring
  · simp [cl3FormC2_def, e31Mat_eq, matBar_def, matFlat_eq, cl3g0_eq, inner_euclidean2,
      Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]
  · simp [cl3FormC2_def, e31Mat_eq, matBar_def, matFlat_eq, cl3g0_eq, inner_euclidean2,
      Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]
  · simp [cl3FormC2_def, e31Mat_eq, matBar_def, matFlat_eq, cl3g0_eq, inner_euclidean2,
      Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

/-- Proposition 2 (III): `tr(C₂(A, B)) = ⟨b | a⟩ = ⟨a | b⟩*`. -/
theorem cl3FormC2_trace (A B : spinorIdeal) :
    (cl3FormC2 A.1 B.1).trace = inner ℂ (spinorIdealEquiv B) (spinorIdealEquiv A) := by
  rw [divRingR_trace (cl3FormC2_mem_divRingR A.2 B.2), cl3FormC2_eq_inner_smul]; simp [cl3g0_eq]

/-- Vanishing of `tr(C₂(A, B))` is equivalent to orthogonality `⟨a | b⟩ = 0`. -/
theorem cl3FormC2_trace_eq_zero_iff (A B : spinorIdeal) :
    (cl3FormC2 A.1 B.1).trace = 0 ↔ inner ℂ (spinorIdealEquiv A) (spinorIdealEquiv B) = 0 := by
  rw [cl3FormC2_trace, ← inner_conj_symm]; exact star_eq_zero

/-- Bi-orthogonal pairs satisfy `tr(C₁(Φ_j, Χ_k)) = δ_{jk}` and `tr(C₂(Φ_j, Χ_k)) = δ_{jk}`. -/
theorem cl3Form_biorthogonal {φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hbi : IsBiorthogonalPair φ χ) (j k : Fin 2) :
    (cl3FormC1 (spinorIdealEquiv.symm (φ j)).1 (spinorIdealEquiv.symm (χ k)).1).trace =
      (if j = k then 1 else 0) ∧
    (cl3FormC2 (spinorIdealEquiv.symm (φ j)).1 (spinorIdealEquiv.symm (χ k)).1).trace =
      (if j = k then 1 else 0) := by
  rw [cl3FormC1_trace, cl3FormC2_trace, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hjk := (isBiorthogonalPair_iff.mp hbi) j k
  refine ⟨hjk, ?_⟩
  rw [← inner_conj_symm, hjk]; split_ifs <;> simp

/-! ### Remark 12 (Section 6.2.2): Invariance groups $\mathfrak{G}$ and $\mathfrak{G}'$ -/

/-- The invariance group `G = {u | matTilde u * u = 1}` equals `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem G_eq_unitaryGroup :
    {u : Matrix (Fin 2) (Fin 2) ℂ | matTilde u * u = 1} =
      (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext u; rw [Set.mem_ofPred_eq, SetLike.mem_coe, Matrix.mem_unitaryGroup_iff']; rfl

/-- Every `u ∈ U(2)` leaves `C₁` invariant under left multiplication. -/
theorem cl3FormC1_left_mul_of_mem_unitaryGroup {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    cl3FormC1 (u * A) (u * B) = cl3FormC1 A B := by
  have hu' : matTilde u * u = 1 := (Matrix.mem_unitaryGroup_iff').mp hu
  rw [cl3FormC1_def, cl3FormC1_def, matTilde_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (matTilde u) u B, hu', Matrix.one_mul]

/-- Exact invariance characterization for `C₁`: `C₁(u A, u B) = C₁(A, B)` on `S` iff `u ∈ U(2)`. -/
theorem cl3FormC1_invariant_iff_mem_unitaryGroup (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ A ∈ spinorIdeal, ∀ B ∈ spinorIdeal, cl3FormC1 (u * A) (u * B) = cl3FormC1 A B) ↔
      u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine ⟨fun hinv ↦ ?_, fun hu A _ B _ ↦ cl3FormC1_left_mul_of_mem_unitaryGroup hu A B⟩
  rw [Matrix.mem_unitaryGroup_iff']; change uᴴ * u = 1
  let e : Fin 2 → spinorIdeal := fun k ↦ spinorIdealEquiv.symm (WithLp.toLp 2 (Pi.single k 1))
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (hinv (e i).1 (e i).2 (e j).1 (e j).2)
  fin_cases i <;> fin_cases j <;>
    simpa [e, spinorIdealEquiv_symm_val, cl3FormC1_def, matTilde_def, Matrix.mul_apply,
      Fin.sum_univ_two] using hij

/-- Exact matrix identity `matBar u * matFlat u = e₁₃ (uᴴ u)ᵀ` for any `u ∈ M₂(ℂ)`. -/
theorem matBar_mul_matFlat_eq (u : Matrix (Fin 2) (Fin 2) ℂ) :
    matBar u * matFlat u = timeRevMat * (uᴴ * u)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matBar_def, matFlat_eq, timeRevMat_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The trace of `matBar u * matFlat u` is purely imaginary (real part `0`). -/
theorem matBar_mul_matFlat_trace_re (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (matBar u * matFlat u).trace.re = 0 := by
  have h11 : (matBar u * matFlat u) 1 1 = -conj ((matBar u * matFlat u) 0 0) := by
    simp [matBar_def, matFlat_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h11]; simp

/-- Counterexample to Section 6.2.2: `{u ∈ M₂(ℂ) | matBar u * matFlat u = 1}` is empty. -/
theorem counterexample_Gprime_empty :
    {u : Matrix (Fin 2) (Fin 2) ℂ | matBar u * matFlat u = 1} = ∅ := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
  have htr := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.trace.re) h
  rw [matBar_mul_matFlat_trace_re] at htr
  simp [Matrix.trace] at htr

/-- Repaired characterization of `G'`: `matBar u * matFlat u = e₁₃` iff `u ∈ U(2)`. -/
theorem repaired_Gprime_eq_unitaryGroup :
    {u : Matrix (Fin 2) (Fin 2) ℂ | matBar u * matFlat u = timeRevMat} =
      (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext u
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, Matrix.mem_unitaryGroup_iff', matBar_mul_matFlat_eq]
  constructor
  · intro h
    have h1 := congrArg (fun M ↦ e31Mat * M) h
    simp only [← Matrix.mul_assoc, e31Mat_mul_timeRevMat, Matrix.one_mul] at h1
    simpa [Matrix.star_eq_conjTranspose] using congrArg Matrix.transpose h1
  · intro h; change uᴴ * u = 1 at h; rw [h, Matrix.transpose_one, Matrix.mul_one]

/-- Equivalent repaired form of `G'`: `matBar u * (T⁻¹ u T) = 1` iff `u ∈ U(2)`. -/
theorem repaired_Gprime_timeRevOpConj_eq_unitaryGroup :
    {u : Matrix (Fin 2) (Fin 2) ℂ | matBar u * timeRevOpConj u = 1} =
      (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [← repaired_Gprime_eq_unitaryGroup]; ext u; simp only [Set.mem_ofPred_eq]
  have hrel : matBar u * timeRevOpConj u = -(matBar u * matFlat u) * timeRevMat := by
    rw [timeRevOpConj_def, matFlat_def]; simp [Matrix.mul_assoc]
  constructor
  · intro h
    have h1 := congrArg (fun M ↦ M * timeRevMat) (hrel.symm.trans h)
    simpa [Matrix.mul_assoc] using h1
  · intro h; rw [hrel, h, Matrix.neg_mul, timeRevMat_mul_self, neg_neg]

/-- Every `u ∈ U(2)` leaves `C₂` invariant under left multiplication. -/
theorem cl3FormC2_left_mul_of_mem_unitaryGroup {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    cl3FormC2 (u * A) (u * B) = cl3FormC2 A B := by
  have hu' : matBar u * matFlat u = timeRevMat := by
    have hmem : u ∈ (Matrix.unitaryGroup (Fin 2) ℂ : Set _) := hu
    rwa [← repaired_Gprime_eq_unitaryGroup] at hmem
  have hflat : matFlat (u * B) = matFlat u * B.map conj := by
    rw [matFlat_def, matFlat_def, Matrix.map_mul, Matrix.mul_assoc]
  rw [cl3FormC2_def, cl3FormC2_def, matBar_mul, hflat]
  calc e31Mat * (matBar A * matBar u) * (matFlat u * B.map conj)
      = e31Mat * matBar A * ((matBar u * matFlat u) * B.map conj) := by simp only [Matrix.mul_assoc]
    _ = e31Mat * matBar A * (timeRevMat * B.map conj) := by rw [hu']
    _ = e31Mat * matBar A * matFlat B := by rw [← matFlat_def]

/-- Exact invariance characterization for `C₂`: `C₂(u A, u B) = C₂(A, B)` on `S` iff `u ∈ U(2)`. -/
theorem cl3FormC2_invariant_iff_mem_unitaryGroup (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ A ∈ spinorIdeal, ∀ B ∈ spinorIdeal, cl3FormC2 (u * A) (u * B) = cl3FormC2 A B) ↔
      u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine ⟨fun hinv ↦ ?_, fun hu A _ B _ ↦ cl3FormC2_left_mul_of_mem_unitaryGroup hu A B⟩
  rw [Matrix.mem_unitaryGroup_iff']; change uᴴ * u = 1
  let e : Fin 2 → spinorIdeal := fun k ↦ spinorIdealEquiv.symm (WithLp.toLp 2 (Pi.single k 1))
  ext i j
  have hji := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (hinv (e j).1 (e j).2 (e i).1 (e i).2)
  fin_cases i <;> fin_cases j <;>
    (simp [e, spinorIdealEquiv_symm_val, cl3FormC2_def, e31Mat_eq, matBar_def, matFlat_eq,
      Matrix.mul_apply, Fin.sum_univ_two] at hji ⊢; linear_combination hji)

end Papers.arxiv_2304_08097
