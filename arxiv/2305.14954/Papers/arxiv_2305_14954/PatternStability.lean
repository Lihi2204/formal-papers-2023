module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
"Weakly nonlinear analysis of a two-species non-local advection-diffusion system",
arXiv:2305.14954 (2023-05-24), https://arxiv.org/abs/2305.14954.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2305_14954.Defs
public import Papers.arxiv_2305_14954.WeaklyNonlinearOps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Small-Amplitude Pattern Existence and Stability (`Proposition \ref{pr:stability}`)

Formalizes Subsection 3.1 (`Small amplitude solutions`, Proposition `\ref{pr:stability}`) and the
sign-regime stability table (`Table \ref{tab:table}`) from `arXiv:2305.14954`:

1. **Stationary small-amplitude solutions and uncoupled Stuart–Landau stability**:
   `exists_small_amplitude_stationary_sol` constructs `A = √(σ / Λ) e^{i φ}`, `B = 0` solving both
   `IsStuartLandauSol` (`\eqref{eq:A2}`) and `IsCoupledAmplitudeSol` (`\eqref{eq:AB2}`), and
   `stuartLandau_small_amplitude_linear_stability` proves unconditional linear stability of
   supercritical small-amplitude patterns (`σ > 0`, `Λ > 0`, `a₀² = σ / Λ`) for `ū₁ ≠ ū₂`
   (`main.tex` line 827).
2. **Perturbation linearization and `3 × 3` matrix**: `coupledAmplitude_perturbation_expansion`
   (`\eqref{eq:ABpert}`) and `linearization_coupled_amplitude_modes`
   (`\eqref{eq:ab_lin}`–`\eqref{eq:VWU}`).
3. **Characteristic polynomial, eigenvalues, and eigenvectors**: `patternStabilityMatrix_charpoly`,
   `patternDiscriminant_eq`, `patternDiscriminant_nonneg`, `patternStabilityMatrix_zero_eigvec`,
   `patternGrowthRatePlus_root`, `patternGrowthRateMinus_root`,
   `mem_spectrum_patternStabilityMatrix_iff`, `mem_spectrum_patternStabilityMatrix_iff_of_nonneg`,
   `patternStabilityMatrix_plus_eigvec`, and `patternStabilityMatrix_minus_eigvec`.
4. **Stability and instability criteria (`Proposition \ref{pr:stability}`) & non-degenerate
   witnesses**: `small_amplitude_unstable_of_stabilityGamma_neg` (`Γ < 0 → 0 < λ̄⁺(Q)`),
   `small_amplitude_stable_of_stabilityGamma_pos` (`0 < Γ → λ̄⁺(Q) < 0 ∧ λ̄⁻(Q) < 0`),
   `ndSystem_small_amplitude_stability`, `exists_nonstationary_coupledAmplitudeSol`,
   `exists_nonstationary_stuartLandauSol`, and `exists_small_amplitude_stability_witness`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (Subsection 3.1, Proposition `\ref{pr:stability}`,
  Table `\ref{tab:table}`, lines 822–904).
-/

@[expose] public section

noncomputable section

open Complex Matrix

namespace Papers.arxiv_2305_14954

/-! ### 1. Stationary Small-Amplitude Solutions and Perturbation Linearization -/

/-- Existence of stationary small-amplitude solutions `A = √(σ / Λ) e^{iφ}`, `B = 0` solving
both `IsStuartLandauSol` (`\eqref{eq:A2}`) and `IsCoupledAmplitudeSol` (`\eqref{eq:AB2}`). -/
theorem exists_small_amplitude_stationary_sol {σ Λ : ℝ} (hσ : 0 < σ) (hΛ : 0 < Λ)
    (nu mu eta φ : ℝ) :
    let a₀ : ℝ := Real.sqrt (σ / Λ)
    let A : ℝ → ℝ → ℂ := fun _ _ ↦ (a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    0 < a₀ ∧ a₀ ^ 2 = σ / Λ ∧ IsStuartLandauSol σ Λ A B ∧
      IsCoupledAmplitudeSol σ Λ nu mu eta A B := by
  intro a₀ A B
  have ha₀pos : 0 < a₀ := Real.sqrt_pos.mpr (div_pos hσ hΛ)
  have ha₀sq : a₀ ^ 2 = σ / Λ := Real.sq_sqrt (div_pos hσ hΛ).le
  have hnormSq : ∀ X T, Complex.normSq (A X T) = σ / Λ := fun X T ↦ by
    simp only [A, Complex.normSq_mul, Complex.normSq_ofReal]
    have hexp : Complex.normSq (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
      rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [hexp, mul_one, ← sq, ha₀sq]
  have hrhs0 : ∀ X T, (σ : ℂ) * A X T - (Λ : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T =
      0 := fun X T ↦ by
    rw [hnormSq X T]
    have hΛne : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
    calc (σ : ℂ) * A X T - (Λ : ℂ) * ((σ / Λ : ℝ) : ℂ) * A X T
        = ((σ : ℂ) - (Λ : ℂ) * ((σ : ℂ) / (Λ : ℂ))) * A X T := by push_cast; ring
      _ = 0 := by rw [mul_div_cancel₀ _ hΛne, sub_self, zero_mul]
  refine ⟨ha₀pos, ha₀sq, isStuartLandauSol_iff.mpr ⟨fun X T ↦ ?_, fun _ _ ↦ rfl⟩,
    isCoupledAmplitudeSol_iff.mpr ⟨fun X T ↦ ?_, fun X T ↦ ?_⟩⟩
  · rw [hrhs0 X T]; exact hasDerivAt_const T (A X T)
  · rw [hrhs0 X T, show B X T = 0 from rfl, Complex.ofReal_zero, mul_zero, add_zero]
    exact hasDerivAt_const T (A X T)
  · have hBxx : iteratedDeriv 2 (fun x ↦ B x T) X = 0 := by simp [B]
    have hAxx : iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X = 0 := by
      simp [hnormSq, iteratedDeriv_const]
    rw [hBxx, hAxx, mul_zero, mul_zero, sub_zero]
    exact hasDerivAt_const T (0 : ℝ)

/-- Exact algebraic decomposition of the coupled amplitude RHS under the perturbation ansatz
`A = (a₀ + a) e^{iφ}`, `B = b` (`\eqref{eq:ABpert}`) when `Λ a₀² = σ`. -/
theorem coupledAmplitude_perturbation_expansion {σ Λ nu a₀ φ : ℝ} (hΛ : Λ * a₀ ^ 2 = σ)
    (a : ℂ) (b : ℝ) :
    let A : ℂ := (a₀ + a) * Complex.exp (Complex.I * (φ : ℂ))
    ((σ : ℂ) * A - (Λ : ℂ) * ((Complex.normSq A : ℝ) : ℂ) * A + (nu : ℂ) * A * (b : ℂ)) *
        Complex.exp (-Complex.I * (φ : ℂ)) =
      (-(σ : ℂ) * (a + star a) + (nu : ℂ) * (a₀ : ℂ) * (b : ℂ)) +
        (-(Λ : ℂ) * (a₀ : ℂ) * (2 * ((Complex.normSq a : ℝ) : ℂ) + a ^ 2) -
          (Λ : ℂ) * ((Complex.normSq a : ℝ) : ℂ) * a + (nu : ℂ) * a * (b : ℂ)) := by
  intro A
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h2 : ((Complex.normSq a : ℝ) : ℂ) = a * star a := by
    rw [Complex.star_def, Complex.mul_conj]
  have hnsq : ((Complex.normSq A : ℝ) : ℂ) =
      (a₀ : ℂ) ^ 2 + (a₀ : ℂ) * (a + star a) + ((Complex.normSq a : ℝ) : ℂ) := by
    have h1 : ((Complex.normSq A : ℝ) : ℂ) = A * star A := by
      rw [Complex.star_def, Complex.mul_conj]
    have hst : star A = ((a₀ : ℂ) + star a) * Complex.exp (-Complex.I * (φ : ℂ)) := by
      simp only [A, star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
        star_cexp_I_mul]
    rw [h1, h2, hst]
    calc ((a₀ : ℂ) + a) * Complex.exp (Complex.I * (φ : ℂ)) *
          (((a₀ : ℂ) + star a) * Complex.exp (-Complex.I * (φ : ℂ)))
        = ((a₀ : ℂ) + a) * ((a₀ : ℂ) + star a) *
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = _ := by rw [hexp, mul_one]; ring
  have hΛC : (Λ : ℂ) * (a₀ : ℂ) ^ 2 = (σ : ℂ) := by exact_mod_cast hΛ
  calc ((σ : ℂ) * A - (Λ : ℂ) * ((Complex.normSq A : ℝ) : ℂ) * A + (nu : ℂ) * A * (b : ℂ)) *
        Complex.exp (-Complex.I * (φ : ℂ))
      = ((σ : ℂ) * ((a₀ : ℂ) + a) -
          (Λ : ℂ) * ((a₀ : ℂ) ^ 2 + (a₀ : ℂ) * (a + star a) + ((Complex.normSq a : ℝ) : ℂ)) *
            ((a₀ : ℂ) + a) + (nu : ℂ) * ((a₀ : ℂ) + a) * (b : ℂ)) *
          (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by
        rw [hnsq]; simp only [A]; ring
    _ = _ := by rw [h2, hexp, mul_one]; linear_combination -((a₀ : ℂ) + 2 * a + star a) * hΛC

/-- Equivalence between the linearized coupled amplitude system `\eqref{eq:ab_lin}` on the
perturbation ansatz `\eqref{eq:pert}` and the `3 × 3` eigenvalue problem `\eqref{eq:VWU}`. -/
theorem linearization_coupled_amplitude_modes {σ nu a₀ eta mu Q lam : ℝ} (hQ : Q ≠ 0)
    (V W U : ℂ) :
    let a : ℝ → ℝ → ℂ := fun X T ↦
      (Real.exp (lam * T) : ℂ) *
        (V * Complex.exp (Complex.I * (Q : ℂ) * (X : ℂ)) +
          star W * Complex.exp (-Complex.I * (Q : ℂ) * (X : ℂ)))
    let b : ℝ → ℝ → ℂ := fun X T ↦
      (Real.exp (lam * T) : ℂ) *
        (U * Complex.exp (Complex.I * (Q : ℂ) * (X : ℂ)) +
          star U * Complex.exp (-Complex.I * (Q : ℂ) * (X : ℂ)))
    ((∀ X T, deriv (fun t ↦ a X t) T =
        -(σ : ℂ) * (a X T + star (a X T)) + (nu * a₀ : ℂ) * b X T) ∧
      (∀ X T, deriv (fun t ↦ b X t) T =
        (mu : ℂ) * iteratedDeriv 2 (fun x ↦ b x T) X -
          (eta * a₀ : ℂ) * (iteratedDeriv 2 (fun x ↦ a x T) X +
            iteratedDeriv 2 (fun x ↦ star (a x T)) X))) ↔
    (((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (patternStabilityMatrix σ nu a₀ eta mu Q).map Complex.ofReal) *ᵥ ![V, W, U] = 0) := by
  intro a b
  let eQ : ℝ → ℂ := fun X ↦ Complex.exp (Complex.I * (Q : ℂ) * (X : ℂ))
  let emQ : ℝ → ℂ := fun X ↦ Complex.exp (-Complex.I * (Q : ℂ) * (X : ℂ))
  have hda_t : ∀ X T, deriv (fun t ↦ a X t) T = (lam : ℂ) * a X T := fun X T ↦ by
    have h1 : HasDerivAt (fun t ↦ ((Real.exp (lam * t) : ℝ) : ℂ))
        ((lam : ℂ) * ((Real.exp (lam * T) : ℝ) : ℂ)) T := by
      have heq : (fun t : ℝ ↦ ((Real.exp (lam * t) : ℝ) : ℂ)) =
          fun t : ℝ ↦ Complex.exp ((lam : ℂ) * (t : ℂ)) := by
        ext t; simp [Complex.ofReal_exp]
      rw [heq]
      have hlin : HasDerivAt (fun t : ℝ ↦ (lam : ℂ) * (t : ℂ)) (lam : ℂ) T := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := T)).const_mul (lam : ℂ)
      simpa [mul_comm, Complex.ofReal_exp] using hlin.cexp
    have h2 := (h1.mul_const (V * eQ X + star W * emQ X)).deriv
    rw [show (fun t ↦ a X t) = fun t ↦ (Real.exp (lam * t) : ℂ) * (V * eQ X + star W * emQ X)
        from rfl, h2]
    simp only [a, eQ, emQ]; ring
  have hdb_t : ∀ X T, deriv (fun t ↦ b X t) T = (lam : ℂ) * b X T := fun X T ↦ by
    have h1 : HasDerivAt (fun t ↦ ((Real.exp (lam * t) : ℝ) : ℂ))
        ((lam : ℂ) * ((Real.exp (lam * T) : ℝ) : ℂ)) T := by
      have heq : (fun t : ℝ ↦ ((Real.exp (lam * t) : ℝ) : ℂ)) =
          fun t : ℝ ↦ Complex.exp ((lam : ℂ) * (t : ℂ)) := by
        ext t; simp [Complex.ofReal_exp]
      rw [heq]
      have hlin : HasDerivAt (fun t : ℝ ↦ (lam : ℂ) * (t : ℂ)) (lam : ℂ) T := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := T)).const_mul (lam : ℂ)
      simpa [mul_comm, Complex.ofReal_exp] using hlin.cexp
    have h2 := (h1.mul_const (U * eQ X + star U * emQ X)).deriv
    rw [show (fun t ↦ b X t) = fun t ↦ (Real.exp (lam * t) : ℂ) * (U * eQ X + star U * emQ X)
        from rfl, h2]
    simp only [b, eQ, emQ]; ring
  have hd2_pair : ∀ (Z₁ Z₂ : ℂ) (X : ℝ),
      iteratedDeriv 2 (fun x : ℝ ↦ Z₁ * eQ x + Z₂ * emQ x) X =
        -((Q : ℂ) ^ 2) * (Z₁ * eQ X + Z₂ * emQ X) := fun Z₁ Z₂ X ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      show deriv (fun x : ℝ ↦ Z₁ * eQ x + Z₂ * emQ x) = fun x : ℝ ↦
        (Complex.I * (Q : ℂ) * Z₁) * eQ x + (-Complex.I * (Q : ℂ) * Z₂) * emQ x from
        funext fun x ↦ by simp only [eQ, emQ]; rw [deriv_conj_pair]; ring]
    simp only [eQ, emQ]; rw [deriv_conj_pair]
    linear_combination ((Q : ℂ) ^ 2 * (Z₁ * Complex.exp (Complex.I * (Q : ℂ) * (X : ℂ)) +
      Z₂ * Complex.exp (-Complex.I * (Q : ℂ) * (X : ℂ)))) * Complex.I_mul_I
  have hst_a : ∀ X T, star (a X T) = (Real.exp (lam * T) : ℂ) *
      (W * eQ X + star V * emQ X) := fun X T ↦ by
    have he1 : star (eQ X) = emQ X := by
      dsimp only [eQ, emQ]
      rw [show Complex.I * (Q : ℂ) * (X : ℂ) = Complex.I * ((Q * X : ℝ) : ℂ) by push_cast; ring,
        star_cexp_I_mul]
      push_cast; ring_nf
    have he2 : star (emQ X) = eQ X := by
      dsimp only [eQ, emQ]
      rw [show -Complex.I * (Q : ℂ) * (X : ℂ) = -Complex.I * ((Q * X : ℝ) : ℂ) by push_cast; ring,
        star_cexp_neg_I_mul]
      push_cast; ring_nf
    simp only [a, star_mul', star_add, star_star]
    rw [he1, he2]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have hd2_b : ∀ X T, iteratedDeriv 2 (fun x ↦ b x T) X = -((Q : ℂ) ^ 2) * b X T := fun X T ↦ by
    have hfun : (fun x ↦ b x T) = fun x ↦
        ((Real.exp (lam * T) : ℂ) * U) * eQ x + ((Real.exp (lam * T) : ℂ) * star U) * emQ x :=
      funext fun x ↦ by simp only [b, eQ, emQ]; ring
    rw [hfun, hd2_pair]; simp only [b, eQ, emQ]; ring
  have hd2_a : ∀ X T, iteratedDeriv 2 (fun x ↦ a x T) X +
      iteratedDeriv 2 (fun x ↦ star (a x T)) X =
      -((Q : ℂ) ^ 2) * (Real.exp (lam * T) : ℂ) *
        ((V + W) * eQ X + (star V + star W) * emQ X) := fun X T ↦ by
    have ha1 : (fun x ↦ a x T) = fun x ↦
        ((Real.exp (lam * T) : ℂ) * V) * eQ x + ((Real.exp (lam * T) : ℂ) * star W) * emQ x :=
      funext fun x ↦ by simp only [a, eQ, emQ]; ring
    have ha2 : (fun x ↦ star (a x T)) = fun x ↦
        ((Real.exp (lam * T) : ℂ) * W) * eQ x + ((Real.exp (lam * T) : ℂ) * star V) * emQ x :=
      funext fun x ↦ by rw [hst_a]; ring
    rw [ha1, ha2, hd2_pair, hd2_pair]; ring
  have hlin_ind : ∀ (c₁ c₂ : ℂ), (∀ X : ℝ, c₁ * eQ X + c₂ * emQ X = 0) ↔ c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ X ↦ by rw [h1, h2, zero_mul, zero_mul, add_zero]⟩
    have h0 := h 0
    have hp := h (Real.pi / (2 * Q))
    simp only [eQ, emQ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    have hQ1 : Complex.I * (Q : ℂ) * ((Real.pi / (2 * Q) : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hQ]
    have hQ2 : -Complex.I * (Q : ℂ) * ((Real.pi / (2 * Q) : ℝ) : ℂ) =
        (-((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by
      push_cast; field_simp [hQ]
    dsimp only [eQ, emQ] at hp
    rw [hQ1, hQ2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg] at hp
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul] at hp
    have hsum : c₁ - c₂ = 0 := by
      apply (mul_eq_zero.mp _).resolve_right Complex.I_ne_zero
      linear_combination hp
    exact ⟨by linear_combination (h0 + hsum) / 2, by linear_combination (h0 - hsum) / 2⟩
  have hrow : (((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (patternStabilityMatrix σ nu a₀ eta mu Q).map Complex.ofReal) *ᵥ ![V, W, U] = 0) ↔
      ((lam : ℂ) * V + (σ : ℂ) * (V + W) - (nu * a₀ : ℂ) * U = 0 ∧
       (lam : ℂ) * W + (σ : ℂ) * (V + W) - (nu * a₀ : ℂ) * U = 0 ∧
       (lam : ℂ) * U + (mu * Q ^ 2 : ℂ) * U - (eta * a₀ * Q ^ 2 : ℂ) * (V + W) = 0) := by
    constructor
    · intro h
      have r0 := congr_fun h 0
      have r1 := congr_fun h 1
      have r2 := congr_fun h 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.map_apply, patternStabilityMatrix_00, patternStabilityMatrix_01,
        patternStabilityMatrix_02, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at r0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.map_apply, patternStabilityMatrix_10, patternStabilityMatrix_11,
        patternStabilityMatrix_12, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at r1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.map_apply, patternStabilityMatrix_20, patternStabilityMatrix_21,
        patternStabilityMatrix_22, Fin.isValue, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at r2
      push_cast at r0 r1 r2 ⊢
      exact ⟨by linear_combination r0, by linear_combination r1, by linear_combination r2⟩
    · rintro ⟨r0, r1, r2⟩
      have hr0 : (((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (patternStabilityMatrix σ nu a₀ eta mu Q).map Complex.ofReal) *ᵥ ![V, W, U]) 0 = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, patternStabilityMatrix_00,
          patternStabilityMatrix_01, patternStabilityMatrix_02, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        push_cast; linear_combination r0
      have hr1 : (((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (patternStabilityMatrix σ nu a₀ eta mu Q).map Complex.ofReal) *ᵥ ![V, W, U]) 1 = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, patternStabilityMatrix_10,
          patternStabilityMatrix_11, patternStabilityMatrix_12, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        push_cast; linear_combination r1
      have hr2 : (((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (patternStabilityMatrix σ nu a₀ eta mu Q).map Complex.ofReal) *ᵥ ![V, W, U]) 2 = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, patternStabilityMatrix_20,
          patternStabilityMatrix_21, patternStabilityMatrix_22, Fin.isValue, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        push_cast; linear_combination r2
      ext i; fin_cases i
      · exact hr0
      · exact hr1
      · exact hr2
  rw [hrow]
  constructor
  · rintro ⟨hA, hB⟩
    have hA0 := hA
    have hA' : ∀ X, ((lam : ℂ) * V + (σ : ℂ) * (V + W) - (nu * a₀ : ℂ) * U) * eQ X +
        ((lam : ℂ) * star W + (σ : ℂ) * (star V + star W) - (nu * a₀ : ℂ) * star U) *
          emQ X = 0 := by
      intro X
      have h := hA0 X 0
      rw [hda_t, hst_a] at h
      simp only [a, b, eQ, emQ, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h
      linear_combination h
    have hB' : ∀ X,
        ((lam : ℂ) * U + (mu * Q ^ 2 : ℂ) * U - (eta * a₀ * Q ^ 2 : ℂ) * (V + W)) * eQ X +
        ((lam : ℂ) * star U + (mu * Q ^ 2 : ℂ) * star U -
          (eta * a₀ * Q ^ 2 : ℂ) * (star V + star W)) * emQ X = 0 := by
      intro X
      have h := hB X 0
      rw [hdb_t, hd2_b, hd2_a] at h
      simp only [b, eQ, emQ, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h
      linear_combination h
    obtain ⟨hV, hWs⟩ := (hlin_ind _ _).mp hA'
    obtain ⟨hU, _⟩ := (hlin_ind _ _).mp hB'
    have hW : (lam : ℂ) * W + (σ : ℂ) * (V + W) - (nu * a₀ : ℂ) * U = 0 := by
      have h := congrArg star hWs
      simp only [star_zero, star_sub, star_add, star_mul', star_star] at h
      simpa only [Complex.star_def, Complex.conj_ofReal] using h
    exact ⟨hV, hW, hU⟩
  · rintro ⟨hV, hW, hU⟩
    have hWs : (lam : ℂ) * star W + (σ : ℂ) * (star V + star W) - (nu * a₀ : ℂ) * star U = 0 := by
      have h := congrArg star hW
      simp only [star_zero, star_sub, star_add, star_mul'] at h
      simpa only [Complex.star_def, Complex.conj_ofReal] using h
    have hUs : (lam : ℂ) * star U + (mu * Q ^ 2 : ℂ) * star U -
        (eta * a₀ * Q ^ 2 : ℂ) * (star V + star W) = 0 := by
      have h := congrArg star hU
      simp only [star_zero, star_sub, star_add, star_mul', star_pow] at h
      simpa only [Complex.star_def, Complex.conj_ofReal] using h
    refine ⟨fun X T ↦ ?_, fun X T ↦ ?_⟩
    · rw [hda_t, hst_a]
      simp only [a, b, eQ, emQ]
      linear_combination (Real.exp (lam * T) : ℂ) * (eQ X * hV + emQ X * hWs)
    · rw [hdb_t, hd2_b, hd2_a]
      simp only [b, eQ, emQ]
      linear_combination (Real.exp (lam * T) : ℂ) * (eQ X * hU + emQ X * hUs)

/-! ### 2. Characteristic Polynomial, Spectrum, and Eigenvectors -/

/-- Exact characteristic polynomial of `patternStabilityMatrix` (Equation `\eqref{eq:VWU}`). -/
theorem patternStabilityMatrix_charpoly (σ nu a₀ eta mu Q : ℝ) :
    (patternStabilityMatrix σ nu a₀ eta mu Q).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (mu * Q ^ 2 + 2 * σ) * Polynomial.X +
        Polynomial.C (2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    patternStabilityMatrix_00, patternStabilityMatrix_01, patternStabilityMatrix_02,
    patternStabilityMatrix_10, patternStabilityMatrix_11, patternStabilityMatrix_12,
    patternStabilityMatrix_20, patternStabilityMatrix_21, patternStabilityMatrix_22,
    map_add, map_sub, map_mul, map_neg, map_pow, Polynomial.C_ofNat]
  ring

/-- Algebraic sum-of-squares identity for the quadratic discriminant of `patternStabilityMatrix`:
for `0 ≤ η ν`, the discriminant is automatically nonnegative so both eigenvalues `λ̄^±(Q)`
are real. -/
theorem patternDiscriminant_eq (σ nu a₀ eta mu Q : ℝ) :
    mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2 =
      (mu * Q ^ 2 - 2 * σ) ^ 2 + 8 * Q ^ 2 * a₀ ^ 2 * eta * nu := by ring

/-- Nonnegativity of the quadratic discriminant of `patternStabilityMatrix` whenever `0 ≤ η ν`. -/
theorem patternDiscriminant_nonneg (σ a₀ mu Q : ℝ) {eta nu : ℝ} (hην : 0 ≤ eta * nu) :
    0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2 := by
  rw [patternDiscriminant_eq]
  have h1 : 0 ≤ (mu * Q ^ 2 - 2 * σ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 8 * Q ^ 2 * a₀ ^ 2 * eta * nu := by
    calc (0 : ℝ) ≤ 8 * Q ^ 2 * a₀ ^ 2 * (eta * nu) := by positivity
      _ = 8 * Q ^ 2 * a₀ ^ 2 * eta * nu := by ring
  linarith

/-- Explicit `0`-eigenvector `![1, -1, 0]` of `patternStabilityMatrix`. -/
theorem patternStabilityMatrix_zero_eigvec (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![1, -1, 0] = 0 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, patternStabilityMatrix_00,
      patternStabilityMatrix_01, patternStabilityMatrix_02, patternStabilityMatrix_10,
      patternStabilityMatrix_11, patternStabilityMatrix_12, patternStabilityMatrix_20,
      patternStabilityMatrix_21, patternStabilityMatrix_22]

private theorem quadratic_root_of_patternStabilityMatrix {σ nu a₀ eta mu Q : ℝ}
    (hdisc : 0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let r := (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ + s * Real.sqrt
      (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2))
    r ^ 2 + (mu * Q ^ 2 + 2 * σ) * r + 2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) = 0 := by
  intro r
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq := Real.sq_sqrt hdisc
  calc r ^ 2 + (mu * Q ^ 2 + 2 * σ) * r + 2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu)
      = (1 / 4 : ℝ) * (s ^ 2 * (Real.sqrt
          (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2)) ^ 2 -
          (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2)) := by
        simp only [r]; ring
    _ = 0 := by rw [hs2, one_mul, hsq, sub_self, mul_zero]

/-- `patternGrowthRatePlus` is a root of `(patternStabilityMatrix ...).charpoly`. -/
theorem patternGrowthRatePlus_root {σ nu a₀ eta mu Q : ℝ}
    (hdisc : 0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2) :
    (patternStabilityMatrix σ nu a₀ eta mu Q).charpoly.eval
      (patternGrowthRatePlus σ nu a₀ eta mu Q) = 0 := by
  rw [patternStabilityMatrix_charpoly, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C]
  have hq := quadratic_root_of_patternStabilityMatrix hdisc 1 (Or.inl rfl)
  rw [patternGrowthRatePlus_def]
  simp only [one_mul] at hq
  rw [hq, mul_zero]

/-- `patternGrowthRateMinus` is a root of `(patternStabilityMatrix ...).charpoly`. -/
theorem patternGrowthRateMinus_root {σ nu a₀ eta mu Q : ℝ}
    (hdisc : 0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2) :
    (patternStabilityMatrix σ nu a₀ eta mu Q).charpoly.eval
      (patternGrowthRateMinus σ nu a₀ eta mu Q) = 0 := by
  rw [patternStabilityMatrix_charpoly, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C]
  have hq := quadratic_root_of_patternStabilityMatrix hdisc (-1) (Or.inr rfl)
  have hq' : patternGrowthRateMinus σ nu a₀ eta mu Q ^ 2 +
      (mu * Q ^ 2 + 2 * σ) * patternGrowthRateMinus σ nu a₀ eta mu Q +
      2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) = 0 := by
    rw [patternGrowthRateMinus_def]
    simpa [sub_eq_add_neg, neg_one_mul] using hq
  rw [hq', mul_zero]

/-- Full characterization of the real spectrum of `patternStabilityMatrix`. -/
theorem mem_spectrum_patternStabilityMatrix_iff (σ nu a₀ eta mu Q r : ℝ) :
    r ∈ spectrum ℝ (patternStabilityMatrix σ nu a₀ eta mu Q) ↔
      r = 0 ∨ r ^ 2 + (mu * Q ^ 2 + 2 * σ) * r + 2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, patternStabilityMatrix_charpoly,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero]

/-- When the discriminant is nonnegative (in particular whenever `0 ≤ η ν`), the real spectrum of
`patternStabilityMatrix` consists precisely of `{0, λ̄⁺(Q), λ̄⁻(Q)}`. -/
theorem mem_spectrum_patternStabilityMatrix_iff_of_nonneg {σ nu a₀ eta mu Q : ℝ}
    (hdisc : 0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2)
    (r : ℝ) :
    r ∈ spectrum ℝ (patternStabilityMatrix σ nu a₀ eta mu Q) ↔
      r = 0 ∨ r = patternGrowthRatePlus σ nu a₀ eta mu Q ∨
        r = patternGrowthRateMinus σ nu a₀ eta mu Q := by
  rw [mem_spectrum_patternStabilityMatrix_iff]
  have hsq := Real.sq_sqrt hdisc
  have hfac : r ^ 2 + (mu * Q ^ 2 + 2 * σ) * r + 2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) =
      (r - patternGrowthRatePlus σ nu a₀ eta mu Q) *
        (r - patternGrowthRateMinus σ nu a₀ eta mu Q) := by
    rw [patternGrowthRatePlus_def, patternGrowthRateMinus_def]
    calc r ^ 2 + (mu * Q ^ 2 + 2 * σ) * r + 2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu)
        = (r + (mu * Q ^ 2 + 2 * σ) / 2) ^ 2 -
            (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2) / 4 := by
          ring
      _ = (r + (mu * Q ^ 2 + 2 * σ) / 2) ^ 2 -
            (Real.sqrt (mu ^ 2 * Q ^ 4 +
              Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2)) ^ 2 / 4 := by
          rw [hsq]
      _ = _ := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Explicit eigenvector for `patternGrowthRatePlus` of `patternStabilityMatrix`. -/
theorem patternStabilityMatrix_plus_eigvec {σ nu a₀ eta mu Q : ℝ}
    (hdisc : 0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2) :
    let lam := patternGrowthRatePlus σ nu a₀ eta mu Q
    patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ] =
      lam • ![nu * a₀, nu * a₀, lam + 2 * σ] := by
  intro lam
  have hq := quadratic_root_of_patternStabilityMatrix hdisc 1 (Or.inl rfl)
  have hlam : lam ^ 2 + (mu * Q ^ 2 + 2 * σ) * lam +
      2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) = 0 := by
    simpa [lam, patternGrowthRatePlus_def] using hq
  have hr0 : (patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ]) 0 =
      (lam • ![nu * a₀, nu * a₀, lam + 2 * σ]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, patternStabilityMatrix_00,
      patternStabilityMatrix_01, patternStabilityMatrix_02]; ring
  have hr1 : (patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ]) 1 =
      (lam • ![nu * a₀, nu * a₀, lam + 2 * σ]) 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, patternStabilityMatrix_10,
      patternStabilityMatrix_11, patternStabilityMatrix_12]; ring
  have hr2 : (patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ]) 2 =
      (lam • ![nu * a₀, nu * a₀, lam + 2 * σ]) 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, patternStabilityMatrix_20,
      patternStabilityMatrix_21, patternStabilityMatrix_22, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination -hlam
  ext i; fin_cases i
  · exact hr0
  · exact hr1
  · exact hr2

/-- Explicit eigenvector for `patternGrowthRateMinus` of `patternStabilityMatrix`. -/
theorem patternStabilityMatrix_minus_eigvec {σ nu a₀ eta mu Q : ℝ}
    (hdisc : 0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2) :
    let lam := patternGrowthRateMinus σ nu a₀ eta mu Q
    patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ] =
      lam • ![nu * a₀, nu * a₀, lam + 2 * σ] := by
  intro lam
  have hq := quadratic_root_of_patternStabilityMatrix hdisc (-1) (Or.inr rfl)
  have hlam : lam ^ 2 + (mu * Q ^ 2 + 2 * σ) * lam +
      2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) = 0 := by
    simpa [lam, patternGrowthRateMinus_def, sub_eq_add_neg, neg_one_mul] using hq
  have hr0 : (patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ]) 0 =
      (lam • ![nu * a₀, nu * a₀, lam + 2 * σ]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, patternStabilityMatrix_00,
      patternStabilityMatrix_01, patternStabilityMatrix_02]; ring
  have hr1 : (patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ]) 1 =
      (lam • ![nu * a₀, nu * a₀, lam + 2 * σ]) 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, patternStabilityMatrix_10,
      patternStabilityMatrix_11, patternStabilityMatrix_12]; ring
  have hr2 : (patternStabilityMatrix σ nu a₀ eta mu Q *ᵥ ![nu * a₀, nu * a₀, lam + 2 * σ]) 2 =
      (lam • ![nu * a₀, nu * a₀, lam + 2 * σ]) 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, patternStabilityMatrix_20,
      patternStabilityMatrix_21, patternStabilityMatrix_22, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination -hlam
  ext i; fin_cases i
  · exact hr0
  · exact hr1
  · exact hr2

/-! ### 3. Instability and Stability Criteria (`Proposition \ref{pr:stability}`) -/

/-- **Proposition `\ref{pr:stability}` (Instability for `Γ < 0`)**: when `0 < σ`, `0 < Λ`,
`a₀² = σ / Λ`, `0 < η ν`, `Q ≠ 0`, and `Γ = Λ μ / (η ν) - 1 < 0`, the larger growth rate
`patternGrowthRatePlus` is strictly positive. -/
theorem small_amplitude_unstable_of_stabilityGamma_neg {σ Λ nu a₀ eta mu Q : ℝ}
    (hσ : 0 < σ) (hΛ : 0 < Λ) (ha₀ : a₀ ^ 2 = σ / Λ) (hην : 0 < eta * nu)
    (hQ : Q ≠ 0) (hΓ : stabilityGamma Λ mu eta nu < 0) :
    0 < patternGrowthRatePlus σ nu a₀ eta mu Q := by
  have hΓ_def : mu * σ - a₀ ^ 2 * eta * nu =
      (σ * (eta * nu) / Λ) * stabilityGamma Λ mu eta nu := by
    rw [stabilityGamma_def, ha₀]
    obtain ⟨hη, hν⟩ := mul_ne_zero_iff.mp hην.ne'
    field_simp [hΛ.ne', hη, hν]
  have hconst_neg : 2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) < 0 := by
    rw [hΓ_def, ← mul_assoc]
    have h1 : 0 < 2 * Q ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hQ)
    have h2 : 0 < σ * (eta * nu) / Λ := div_pos (mul_pos hσ hην) hΛ
    exact mul_neg_of_pos_of_neg (mul_pos h1 h2) hΓ
  let D : ℝ := mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2
  have hD : (mu * Q ^ 2 + 2 * σ) ^ 2 < D := by
    have heq : D - (mu * Q ^ 2 + 2 * σ) ^ 2 =
        -(4 * (2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu))) := by
      simp only [D]; ring
    linarith
  have hsqrt : mu * Q ^ 2 + 2 * σ < Real.sqrt D := Real.lt_sqrt_of_sq_lt hD
  rw [patternGrowthRatePlus_def]
  change 0 < (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ + Real.sqrt D)
  linarith

/-- **Table `\ref{tab:table}` / Proposition `\ref{pr:stability}` (Stability for `Γ > 0`)**:
when `0 < σ`, `0 < Λ`, `a₀² = σ / Λ`, `0 < η ν`, `Q ≠ 0`, and `0 < Γ = Λ μ / (η ν) - 1`,
both nonzero perturbation growth rates `patternGrowthRatePlus` and `patternGrowthRateMinus` are
strictly negative. -/
theorem small_amplitude_stable_of_stabilityGamma_pos {σ Λ nu a₀ eta mu Q : ℝ}
    (hσ : 0 < σ) (hΛ : 0 < Λ) (ha₀ : a₀ ^ 2 = σ / Λ) (hην : 0 < eta * nu)
    (hQ : Q ≠ 0) (hΓ : 0 < stabilityGamma Λ mu eta nu) :
    patternGrowthRatePlus σ nu a₀ eta mu Q < 0 ∧
      patternGrowthRateMinus σ nu a₀ eta mu Q < 0 := by
  have hΓ_def : mu * σ - a₀ ^ 2 * eta * nu =
      (σ * (eta * nu) / Λ) * stabilityGamma Λ mu eta nu := by
    rw [stabilityGamma_def, ha₀]
    obtain ⟨hη, hν⟩ := mul_ne_zero_iff.mp hην.ne'
    field_simp [hΛ.ne', hη, hν]
  have hconst_pos : 0 < 2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu) := by
    rw [hΓ_def, ← mul_assoc]
    have h1 : 0 < 2 * Q ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hQ)
    have h2 : 0 < σ * (eta * nu) / Λ := div_pos (mul_pos hσ hην) hΛ
    exact mul_pos (mul_pos h1 h2) hΓ
  have hΛμ_gt : eta * nu < Λ * mu := by
    have hdiv : 1 < Λ * mu / (eta * nu) := by
      rw [stabilityGamma_def] at hΓ; linarith
    simpa only [one_mul] using (lt_div_iff₀ hην).mp hdiv
  have hmu_pos : 0 < mu := by
    nlinarith
  have htrace_pos : 0 < mu * Q ^ 2 + 2 * σ := by
    have hq2 : 0 ≤ mu * Q ^ 2 := mul_nonneg hmu_pos.le (sq_pos_of_ne_zero hQ).le
    linarith
  let D : ℝ := mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2
  have hD_lt : D < (mu * Q ^ 2 + 2 * σ) ^ 2 := by
    have heq : D - (mu * Q ^ 2 + 2 * σ) ^ 2 =
        -(4 * (2 * Q ^ 2 * (mu * σ - a₀ ^ 2 * eta * nu))) := by
      simp only [D]; ring
    linarith
  have hsqrt_lt : Real.sqrt D < mu * Q ^ 2 + 2 * σ := (Real.sqrt_lt' htrace_pos).mpr hD_lt
  have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  rw [patternGrowthRatePlus_def, patternGrowthRateMinus_def]
  change (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ + Real.sqrt D) < 0 ∧
    (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ - Real.sqrt D) < 0
  exact ⟨by linarith, by linarith⟩

/-- End-to-end PDE small-amplitude stability/instability summary for equal equilibrium densities
`ū₁ = ū₂ > 0`: ties the amplitude parameters `amplitudeNu`, `zeroModeMu`, `amplitudeEta`,
`stuartLandauLambda`, and `stabilityGamma` to the spectrum of `patternStabilityMatrix`. -/
theorem ndSystem_small_amplitude_stability {γc u₁bar qc σ a₀ Q : ℝ} {K : ℝ → ℝ}
    (hu₁ : 0 < u₁bar) (hqc : qc ≠ 0) (hσ : 0 < σ)
    (hΛ : 0 < stuartLandauLambda γc u₁bar u₁bar K qc)
    (ha₀ : a₀ ^ 2 = σ / stuartLandauLambda γc u₁bar u₁bar K qc) (hQ : Q ≠ 0) :
    let Λ := stuartLandauLambda γc u₁bar u₁bar K qc
    let nu := amplitudeNu u₁bar qc
    let mu := zeroModeMu γc u₁bar K
    let eta := amplitudeEta u₁bar
    let Γ := stabilityGamma Λ mu eta nu
    let M := patternStabilityMatrix σ nu a₀ eta mu Q
    (Γ < 0 → 0 < patternGrowthRatePlus σ nu a₀ eta mu Q ∧ ∃ r ∈ spectrum ℝ M, 0 < r) ∧
    (0 < Γ → patternGrowthRatePlus σ nu a₀ eta mu Q < 0 ∧
      patternGrowthRateMinus σ nu a₀ eta mu Q < 0 ∧
      ∀ r ∈ spectrum ℝ M, r = 0 ∨ r < 0) := by
  intro Λ nu mu eta Γ M
  have hην : 0 < eta * nu := by
    dsimp only [eta, nu]
    rw [amplitudeEta_def, amplitudeNu_def]
    have h1 : 0 < (1 / u₁bar) * (qc ^ 2 / u₁bar) := by positivity
    exact h1
  have hdisc : 0 ≤ mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2 :=
    patternDiscriminant_nonneg σ a₀ mu Q hην.le
  refine ⟨fun hΓ ↦ ?_, fun hΓ ↦ ?_⟩
  · have hpos := small_amplitude_unstable_of_stabilityGamma_neg hσ hΛ ha₀ hην hQ hΓ
    refine ⟨hpos, patternGrowthRatePlus σ nu a₀ eta mu Q, ?_, hpos⟩
    exact (mem_spectrum_patternStabilityMatrix_iff_of_nonneg hdisc _).mpr (Or.inr (Or.inl rfl))
  · obtain ⟨hp, hm⟩ := small_amplitude_stable_of_stabilityGamma_pos hσ hΛ ha₀ hην hQ hΓ
    refine ⟨hp, hm, fun r hr ↦ ?_⟩
    rcases (mem_spectrum_patternStabilityMatrix_iff_of_nonneg hdisc r).mp hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hp
    · exact Or.inr hm

/-! ### 4. Uncoupled Stuart–Landau Stability (`main.tex` line 827) and Non-Degenerate Witnesses -/

/-- Linear stability of stationary small-amplitude patterns `A = a₀ e^{iφ}`, `B = 0` for the
uncoupled Stuart–Landau equation `\eqref{eq:A2}` (`ū₁ ≠ ū₂`, `σ > 0`, `Λ > 0`, `a₀² = σ / Λ`,
`main.tex` line 827):
1. Linearizing around `a₀ e^{iφ}` (`b = 0` in `coupledAmplitude_perturbation_expansion`) yields
   `a_T = -σ (a + a^*) = -2 σ Re(a)`.
2. Every solution `a : ℝ → ℂ` of `a_T = -σ (a + a^*)` is given explicitly by
   `a(T) = a(0).re * exp(-2 σ T) + I * a(0).im`, so the amplitude perturbation `Re(a)` decays
   exponentially to `0` at rate `-2 σ < 0` as `T → ∞` while the phase shift `Im(a)` is neutral.
3. The corresponding `2 × 2` real Jacobian matrix `![![-2 * σ, 0], ![0, 0]]` on `(Re a, Im a)` has
   real spectrum `{-2 * σ, 0}` with `-2 * σ < 0` and eigenvectors `![1, 0]` and `![0, 1]`. -/
theorem stuartLandau_small_amplitude_linear_stability {σ Λ a₀ : ℝ}
    (hσ : 0 < σ) (hΛ : 0 < Λ) (ha₀ : a₀ ^ 2 = σ / Λ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-2 * σ, 0; 0, 0]
    (Λ * a₀ ^ 2 = σ ∧
      ∀ (φ : ℝ) (a : ℂ),
        let A : ℂ := ((a₀ : ℂ) + a) * Complex.exp (Complex.I * (φ : ℂ))
        ((σ : ℂ) * A - (Λ : ℂ) * ((Complex.normSq A : ℝ) : ℂ) * A) *
            Complex.exp (-Complex.I * (φ : ℂ)) =
          (-(σ : ℂ) * (a + star a)) +
            (-(Λ : ℂ) * (a₀ : ℂ) * (2 * ((Complex.normSq a : ℝ) : ℂ) + a ^ 2) -
              (Λ : ℂ) * ((Complex.normSq a : ℝ) : ℂ) * a) ∧
        -(σ : ℂ) * (a + star a) = ((-2 * σ * a.re : ℝ) : ℂ)) ∧
    ((∀ a : ℝ → ℂ,
        (∀ T, HasDerivAt a (-(σ : ℂ) * (a T + star (a T))) T) ↔
          (∀ T, a T = (((a 0).re * Real.exp (-2 * σ * T) : ℝ) : ℂ) +
            ((a 0).im : ℂ) * Complex.I)) ∧
      ∀ aInit : ℂ,
        Filter.Tendsto (fun T ↦ aInit.re * Real.exp (-2 * σ * T))
          Filter.atTop (nhds 0)) ∧
    (-2 * σ < 0 ∧
      (∀ r : ℝ, r ∈ spectrum ℝ J ↔ r = -2 * σ ∨ r = 0) ∧
      J *ᵥ ![1, 0] = (-2 * σ) • ![1, 0] ∧
      J *ᵥ ![0, 1] = 0) := by
  intro J
  have hΛa₀ : Λ * a₀ ^ 2 = σ := by rw [ha₀]; field_simp [hΛ.ne']
  have hre_eq : ∀ z : ℂ, -(σ : ℂ) * (z + star z) = ((-2 * σ * z.re : ℝ) : ℂ) := fun z ↦ by
    apply Complex.ext
    · simp; ring
    · simp
  refine ⟨⟨hΛa₀, fun φ a ↦ ⟨?_, hre_eq a⟩⟩, ⟨fun a ↦ ?_, fun aInit ↦ ?_⟩,
    ⟨by linarith, fun r ↦ ?_, ?_, ?_⟩⟩
  · have h := coupledAmplitude_perturbation_expansion (nu := 0) (φ := φ) hΛa₀ a 0
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h
  · let solFn : ℂ → ℝ → ℂ := fun z₀ T ↦
      ((z₀.re * Real.exp (-2 * σ * T) : ℝ) : ℂ) + (z₀.im : ℂ) * Complex.I
    have hsol_deriv : ∀ z₀ T,
        HasDerivAt (solFn z₀) (-(σ : ℂ) * (solFn z₀ T + star (solFn z₀ T))) T := by
      intro z₀ T
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * σ * t) (-2 * σ) T := by
        simpa using (hasDerivAt_id T).const_mul (-2 * σ)
      have h2 : HasDerivAt (fun t : ℝ ↦ z₀.re * Real.exp (-2 * σ * t))
          (z₀.re * (Real.exp (-2 * σ * T) * (-2 * σ))) T :=
        ((Real.hasDerivAt_exp _).comp T h1).const_mul z₀.re
      have h3 : HasDerivAt (fun t : ℝ ↦ ((z₀.re * Real.exp (-2 * σ * t) : ℝ) : ℂ))
          (((z₀.re * (Real.exp (-2 * σ * T) * (-2 * σ)) : ℝ) : ℂ)) T :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T h2
      have h4 := h3.add_const ((z₀.im : ℂ) * Complex.I)
      convert h4 using 1
      rw [hre_eq (solFn z₀ T)]
      congr 1
      simp only [solFn, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im]
      ring
    constructor
    · intro ha T
      have hre_d : ∀ t, HasDerivAt (fun s ↦ (a s).re) (-2 * σ * (a t).re) t := fun t ↦ by
        change HasDerivAt (Complex.reCLM ∘ a) (-2 * σ * (a t).re) t
        rw [show (-2 * σ * (a t).re) = Complex.reCLM (((-2 * σ * (a t).re : ℝ) : ℂ)) from rfl,
          ← hre_eq (a t)]
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ha t)
      have him_d : ∀ t, HasDerivAt (fun s ↦ (a s).im) 0 t := fun t ↦ by
        change HasDerivAt (Complex.imCLM ∘ a) 0 t
        rw [show (0 : ℝ) = Complex.imCLM (((-2 * σ * (a t).re : ℝ) : ℂ)) from
          (Complex.ofReal_im (-2 * σ * (a t).re)).symm, ← hre_eq (a t)]
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ha t)
      have him_eq : (a T).im = (a 0).im :=
        is_const_of_deriv_eq_zero (fun t ↦ (him_d t).differentiableAt)
          (fun t ↦ (him_d t).deriv) T 0
      let g : ℝ → ℝ := fun t ↦ (a t).re * Real.exp (2 * σ * t)
      have hg_d : ∀ t, HasDerivAt g 0 t := fun t ↦ by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * σ * s))
            (Real.exp (2 * σ * t) * (2 * σ)) t :=
          (Real.hasDerivAt_exp _).comp t (by simpa using (hasDerivAt_id t).const_mul (2 * σ))
        convert (hre_d t).mul hexp using 1
        ring
      have hg_eq : g T = g 0 :=
        is_const_of_deriv_eq_zero (fun t ↦ (hg_d t).differentiableAt)
          (fun t ↦ (hg_d t).deriv) T 0
      simp only [g, mul_zero, Real.exp_zero, mul_one] at hg_eq
      have hre_eq_T : (a T).re = (a 0).re * Real.exp (-2 * σ * T) := by
        calc (a T).re
            = ((a T).re * Real.exp (2 * σ * T)) * Real.exp (-2 * σ * T) := by
              rw [mul_assoc, ← Real.exp_add, show 2 * σ * T + -2 * σ * T = 0 by ring,
                Real.exp_zero, mul_one]
          _ = (a 0).re * Real.exp (-2 * σ * T) := by rw [hg_eq]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, hre_eq_T]
        ring
      · simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, him_eq]
        ring
    · intro hsol
      rw [show a = solFn (a 0) from funext hsol]
      exact hsol_deriv (a 0)
  · have ht : Filter.Tendsto (fun T : ℝ ↦ (-2 * σ) * T) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul aInit.re
  · have hcp : J.charpoly = (Polynomial.X - Polynomial.C (-2 * σ)) * Polynomial.X := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [J]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcp,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero]
  · ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct]

/-- Non-stationary, spatially non-constant solution `(A, B)` of `IsCoupledAmplitudeSol`
(`\eqref{eq:AB2}`): `A(X, T) = 0`, `B(X, T) = exp(-μ T) cos(X)`. -/
theorem exists_nonstationary_coupledAmplitudeSol (σ Λ nu mu eta : ℝ) :
    let A : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let B : ℝ → ℝ → ℝ := fun X T ↦ Real.exp (-mu * T) * Real.cos X
    IsCoupledAmplitudeSol σ Λ nu mu eta A B ∧
      (mu ≠ 0 → B 0 0 ≠ B 0 1) ∧ B 0 0 ≠ B Real.pi 0 := by
  intro A B
  refine ⟨isCoupledAmplitudeSol_iff.mpr ⟨fun X T ↦ ?_, fun X T ↦ ?_⟩, fun hmu ↦ ?_, ?_⟩
  · simpa [A] using hasDerivAt_const T (0 : ℂ)
  · have hBxx : iteratedDeriv 2 (fun x ↦ B x T) X = -(Real.exp (-mu * T) * Real.cos X) := by
      have hd1 : deriv (fun x ↦ Real.exp (-mu * T) * Real.cos x) =
          fun x ↦ -(Real.exp (-mu * T) * Real.sin x) := funext fun x ↦ by
        rw [((Real.hasDerivAt_cos x).const_mul (Real.exp (-mu * T))).deriv]
        ring
      have hd2 : deriv (fun x ↦ -(Real.exp (-mu * T) * Real.sin x)) X =
          -(Real.exp (-mu * T) * Real.cos X) := by
        have h : HasDerivAt (fun x ↦ -(Real.exp (-mu * T) * Real.sin x))
            (-(Real.exp (-mu * T) * Real.cos X)) X :=
          ((Real.hasDerivAt_sin X).const_mul (Real.exp (-mu * T))).neg
        exact h.deriv
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2]
    have hAxx : iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X = 0 := by
      simp [A]
    have hlin : HasDerivAt (fun t : ℝ ↦ -mu * t) (-mu) T := by
      simpa using (hasDerivAt_id T).const_mul (-mu)
    have ht : HasDerivAt (fun t : ℝ ↦ Real.exp (-mu * t) * Real.cos X)
        ((Real.exp (-mu * T) * (-mu)) * Real.cos X) T :=
      ((Real.hasDerivAt_exp _).comp T hlin).mul_const (Real.cos X)
    convert ht using 1
    rw [hBxx, hAxx]
    ring
  · simp only [B, mul_zero, Real.exp_zero, Real.cos_zero, mul_one]
    rcases lt_trichotomy 0 mu with hpos | rfl | hneg
    · exact (Real.exp_lt_one_iff.mpr (by linarith)).ne'
    · exact absurd rfl hmu
    · exact (Real.one_lt_exp_iff.mpr (by linarith)).ne
  · simp [B]
    norm_num

/-- Non-stationary solution `(A, B)` of the uncoupled Stuart–Landau equation `IsStuartLandauSol`
(`\eqref{eq:A2}`): `A(X, T) = (√(1 + exp(-2 T)))⁻¹`, `B(X, T) = 0`. -/
theorem exists_nonstationary_stuartLandauSol :
    let A : ℝ → ℝ → ℂ := fun _ T ↦ (((Real.sqrt (1 + Real.exp (-2 * T)))⁻¹ : ℝ) : ℂ)
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsStuartLandauSol 1 1 A B ∧ A 0 0 ≠ A 0 1 := by
  intro A B
  refine ⟨isStuartLandauSol_iff.mpr ⟨fun X T ↦ ?_, fun _ _ ↦ rfl⟩, ?_⟩
  · let f : ℝ → ℝ := fun t ↦ 1 + Real.exp (-2 * t)
    have hf_pos : ∀ t, 0 < f t := fun t ↦ by positivity
    have hf_d : HasDerivAt f (-2 * Real.exp (-2 * T)) T := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) T := by
        simpa using (hasDerivAt_id T).const_mul (-2)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-2 * t))
          (Real.exp (-2 * T) * (-2)) T :=
        ((Real.hasDerivAt_exp _).comp T h1).const_add 1
      convert h2 using 1
      ring
    have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt (f t))
        (1 / (2 * Real.sqrt (f T)) * (-2 * Real.exp (-2 * T))) T :=
      (Real.hasDerivAt_sqrt (hf_pos T).ne').comp T hf_d
    have hinv_d : HasDerivAt (fun t ↦ (Real.sqrt (f t))⁻¹)
        (-(1 / (2 * Real.sqrt (f T)) * (-2 * Real.exp (-2 * T))) / (Real.sqrt (f T)) ^ 2) T :=
      hsqrt_d.inv (Real.sqrt_pos.mpr (hf_pos T)).ne'
    have hC_d : HasDerivAt (fun t : ℝ ↦ (((Real.sqrt (f t))⁻¹ : ℝ) : ℂ))
        (((-(1 / (2 * Real.sqrt (f T)) * (-2 * Real.exp (-2 * T))) /
          (Real.sqrt (f T)) ^ 2 : ℝ) : ℂ)) T :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T hinv_d
    set s : ℝ := Real.sqrt (f T)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (hf_pos T)
    have hs2 : s ^ 2 = 1 + Real.exp (-2 * T) := Real.sq_sqrt (hf_pos T).le
    have hexp_eq : Real.exp (-2 * T) = s ^ 2 - 1 := by linarith
    have hreal : -(1 / (2 * s) * (-2 * Real.exp (-2 * T))) / s ^ 2 = s⁻¹ - (s⁻¹) ^ 3 := by
      rw [hexp_eq]
      field_simp [hs_pos.ne']
    have hnorm : Complex.normSq (A X T) = (s⁻¹) ^ 2 := by
      simp only [A, f, s, Complex.normSq_ofReal]
      ring
    have hrhs : (((-(1 / (2 * s) * (-2 * Real.exp (-2 * T))) / s ^ 2 : ℝ) : ℂ)) =
        ((1 : ℝ) : ℂ) * A X T - ((1 : ℝ) : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T := by
      rw [hreal, hnorm]
      simp only [A, f, s]
      push_cast
      ring
    change HasDerivAt (fun t : ℝ ↦ (((Real.sqrt (f t))⁻¹ : ℝ) : ℂ)) _ T
    rwa [← hrhs]
  · simp only [A, mul_zero, Real.exp_zero, mul_one]
    intro h
    have hR : (Real.sqrt (1 + 1))⁻¹ = (Real.sqrt (1 + Real.exp (-2)))⁻¹ :=
      Complex.ofReal_injective h
    have hsq : Real.sqrt (1 + 1) = Real.sqrt (1 + Real.exp (-2)) := inv_injective hR
    have h1 : (1 : ℝ) + 1 = 1 + Real.exp (-2) :=
      (Real.sqrt_inj (by positivity) (by positivity)).mp hsq
    have hlt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

private theorem patternStability_ndTopHat_fourierCos {q : ℝ} (hq : q ≠ 0) :
    kernelFourierCos ndTopHatKernel q = Real.sin q / q := by
  rw [kernelFourierCos_def]
  have hcongr : Set.EqOn (fun x ↦ ndTopHatKernel x * Real.cos (q * x))
      (fun x ↦ (2 : ℝ)⁻¹ * Real.cos (q * x)) (Set.uIcc (-1 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hx
    dsimp only
    rw [ndTopHatKernel_of_abs_le (abs_le.mpr hx)]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (q * t) / (2 * q)) ((2 : ℝ)⁻¹ * Real.cos (q * x)) x := by
    intro x _
    have hqx : HasDerivAt (fun t ↦ q * t) q x := by simpa using (hasDerivAt_id x).const_mul q
    have hsin : HasDerivAt (fun t ↦ Real.sin (q * t)) (Real.cos (q * x) * q) x :=
      (Real.hasDerivAt_sin (q * x)).comp x hqx
    convert hsin.div_const (2 * q) using 1
    field_simp
  have hint : IntervalIntegrable (fun x ↦ (2 : ℝ)⁻¹ * Real.cos (q * x))
      MeasureTheory.volume (-1) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_neg, Real.sin_neg]
  field_simp
  ring

/-- Non-degenerate joint-hypothesis witness for `ndSystem_small_amplitude_stability`,
`small_amplitude_unstable_of_stabilityGamma_neg`, `small_amplitude_stable_of_stabilityGamma_pos`,
and `exists_small_amplitude_stationary_sol` on the nondimensional top-hat kernel `ndTopHatKernel`:
realizes both the unstable (`Γ < 0`, `L = 4`, `γ < 0`) and stable (`Γ > 0`, `L = 6`, `γ > 0`)
supercritical regimes with `0 < σ`, `0 < Λ`, `a₀² = σ / Λ`, `0 < ū₁`, `q_c ≠ 0`, `Q ≠ 0`,
and a nonzero stationary pattern `A = √(σ / Λ) e^{iφ} ≠ 0`, `B = 0`. -/
theorem exists_small_amplitude_stability_witness :
    IsSymmetricCompactKernel 1 ndTopHatKernel ∧
    (∃ γc u₁bar qc σ a₀ Q : ℝ,
      0 < u₁bar ∧ qc ≠ 0 ∧ 0 < σ ∧
      γc ^ 2 * u₁bar * u₁bar * kernelFourierCos ndTopHatKernel qc ^ 2 = 1 ∧
      0 < stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel qc ∧
      a₀ ^ 2 = σ / stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel qc ∧
      Q ≠ 0 ∧
      stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel qc)
        (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar qc) < 0 ∧
      0 < patternGrowthRatePlus σ (amplitudeNu u₁bar qc) a₀ (amplitudeEta u₁bar)
        (zeroModeMu γc u₁bar ndTopHatKernel) Q ∧
      ∃ r ∈ spectrum ℝ (patternStabilityMatrix σ (amplitudeNu u₁bar qc) a₀
        (amplitudeEta u₁bar) (zeroModeMu γc u₁bar ndTopHatKernel) Q), 0 < r) ∧
    (∃ γc u₁bar qc σ a₀ Q : ℝ,
      0 < u₁bar ∧ qc ≠ 0 ∧ 0 < σ ∧
      γc ^ 2 * u₁bar * u₁bar * kernelFourierCos ndTopHatKernel qc ^ 2 = 1 ∧
      0 < stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel qc ∧
      a₀ ^ 2 = σ / stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel qc ∧
      Q ≠ 0 ∧
      0 < stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel qc)
        (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar qc) ∧
      patternGrowthRatePlus σ (amplitudeNu u₁bar qc) a₀ (amplitudeEta u₁bar)
        (zeroModeMu γc u₁bar ndTopHatKernel) Q < 0 ∧
      patternGrowthRateMinus σ (amplitudeNu u₁bar qc) a₀ (amplitudeEta u₁bar)
        (zeroModeMu γc u₁bar ndTopHatKernel) Q < 0 ∧
      ∀ r ∈ spectrum ℝ (patternStabilityMatrix σ (amplitudeNu u₁bar qc) a₀
        (amplitudeEta u₁bar) (zeroModeMu γc u₁bar ndTopHatKernel) Q), r = 0 ∨ r < 0) ∧
    (∃ (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ),
      IsStuartLandauSol 1 1 A B ∧ IsCoupledAmplitudeSol 1 1 1 2 1 A B ∧ A 0 0 ≠ 0) := by
  refine ⟨ndTopHatKernel_isSymmetricCompactKernel, ?_, ?_, ?_⟩
  · let qc : ℝ := Real.pi / 2
    let γc : ℝ := -(Real.pi / 2)
    let Λ : ℝ := stuartLandauLambda γc 1 1 ndTopHatKernel qc
    let a₀ : ℝ := Real.sqrt (1 / Λ)
    have hqc : qc ≠ 0 := by dsimp only [qc]; positivity
    have h2qc : 2 * qc ≠ 0 := mul_ne_zero two_ne_zero hqc
    have hK1 : kernelFourierCos ndTopHatKernel qc = 2 / Real.pi := by
      rw [patternStability_ndTopHat_fourierCos hqc]
      simp only [qc, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]
    have hK2 : kernelFourierCos ndTopHatKernel (2 * qc) = 0 := by
      rw [patternStability_ndTopHat_fourierCos h2qc,
        show 2 * qc = Real.pi by dsimp only [qc]; ring, Real.sin_pi, zero_div]
    have hK0 : kernelFourierCos ndTopHatKernel 0 = 1 :=
      kernelFourierCos_zero ndTopHatKernel_isSymmetricCompactKernel
    have hcrit : γc ^ 2 * 1 * 1 * kernelFourierCos ndTopHatKernel qc ^ 2 = 1 := by
      rw [hK1]
      dsimp only [γc]
      field_simp [Real.pi_ne_zero]
    have hΛeq : Λ = Real.pi ^ 2 / 8 := by
      simp only [Λ, stuartLandauLambda_def, harmonicCoeffPsi₁_def, harmonicCoeffPsi₂_def,
        modeVectorRho₂_def, adjointVectorA₂_def, hK1, hK2]
      dsimp only [qc, γc]
      field_simp [Real.pi_ne_zero]
      ring
    have hΛpos : 0 < Λ := by rw [hΛeq]; positivity
    have ha₀ : a₀ ^ 2 = 1 / Λ := Real.sq_sqrt (div_pos zero_lt_one hΛpos).le
    have hΓeq : stabilityGamma Λ (zeroModeMu γc 1 ndTopHatKernel) (amplitudeEta 1)
        (amplitudeNu 1 qc) = -(1 / 2) - Real.pi / 4 := by
      rw [stabilityGamma_def, zeroModeMu_def, amplitudeEta_def, amplitudeNu_def, hK0, hΛeq]
      dsimp only [qc, γc]
      field_simp [Real.pi_ne_zero]
      ring
    have hΓneg : stabilityGamma Λ (zeroModeMu γc 1 ndTopHatKernel) (amplitudeEta 1)
        (amplitudeNu 1 qc) < 0 := by
      rw [hΓeq]
      linarith [Real.pi_pos]
    have hstab := (ndSystem_small_amplitude_stability (γc := γc) (u₁bar := 1) (qc := qc)
      (σ := 1) (a₀ := a₀) (Q := 1) (K := ndTopHatKernel)
      zero_lt_one hqc zero_lt_one hΛpos ha₀ one_ne_zero).1 hΓneg
    exact ⟨γc, 1, qc, 1, a₀, 1, zero_lt_one, hqc, zero_lt_one, hcrit, hΛpos, ha₀,
      one_ne_zero, hΓneg, hstab.1, hstab.2⟩
  · let qc : ℝ := Real.pi / 3
    let γc : ℝ := 2 * Real.pi / (3 * Real.sqrt 3)
    let Λ : ℝ := stuartLandauLambda γc 1 1 ndTopHatKernel qc
    let a₀ : ℝ := Real.sqrt (1 / Λ)
    have hqc : qc ≠ 0 := by dsimp only [qc]; positivity
    have h2qc : 2 * qc ≠ 0 := mul_ne_zero two_ne_zero hqc
    have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hK1 : kernelFourierCos ndTopHatKernel qc = 3 * Real.sqrt 3 / (2 * Real.pi) := by
      rw [patternStability_ndTopHat_fourierCos hqc]
      simp only [qc, Real.sin_pi_div_three]
      field_simp [Real.pi_ne_zero]
    have hK2 : kernelFourierCos ndTopHatKernel (2 * qc) = 3 * Real.sqrt 3 / (4 * Real.pi) := by
      rw [patternStability_ndTopHat_fourierCos h2qc,
        show 2 * qc = Real.pi - Real.pi / 3 by dsimp only [qc]; ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
      field_simp [Real.pi_ne_zero]
      ring
    have hK0 : kernelFourierCos ndTopHatKernel 0 = 1 :=
      kernelFourierCos_zero ndTopHatKernel_isSymmetricCompactKernel
    have hcrit : γc ^ 2 * 1 * 1 * kernelFourierCos ndTopHatKernel qc ^ 2 = 1 := by
      rw [hK1]
      dsimp only [γc]
      calc (2 * Real.pi / (3 * Real.sqrt 3)) ^ 2 * 1 * 1 *
            (3 * Real.sqrt 3 / (2 * Real.pi)) ^ 2
          = ((2 * Real.pi / (3 * Real.sqrt 3)) * (3 * Real.sqrt 3 / (2 * Real.pi))) ^ 2 := by
            ring
        _ = 1 ^ 2 := by field_simp [Real.pi_ne_zero, hsqrt3]
        _ = 1 := one_pow 2
    have hΛeq : Λ = 2 * Real.pi ^ 2 / 27 := by
      simp only [Λ, stuartLandauLambda_def, harmonicCoeffPsi₁_def, harmonicCoeffPsi₂_def,
        modeVectorRho₂_def, adjointVectorA₂_def, hK1, hK2]
      dsimp only [qc, γc]
      have hden : 1 - (2 * Real.pi / (3 * Real.sqrt 3)) ^ 2 * 1 * 1 *
          (3 * Real.sqrt 3 / (4 * Real.pi)) ^ 2 = 3 / 4 := by
        calc 1 - (2 * Real.pi / (3 * Real.sqrt 3)) ^ 2 * 1 * 1 *
              (3 * Real.sqrt 3 / (4 * Real.pi)) ^ 2
            = 1 - ((2 * Real.pi / (3 * Real.sqrt 3)) *
                (3 * Real.sqrt 3 / (4 * Real.pi))) ^ 2 := by ring
          _ = 1 - (1 / 2) ^ 2 := by field_simp [Real.pi_ne_zero, hsqrt3]; norm_num
          _ = 3 / 4 := by norm_num
      rw [hden]
      field_simp [Real.pi_ne_zero, hsqrt3]
      ring
    have hΛpos : 0 < Λ := by rw [hΛeq]; positivity
    have ha₀ : a₀ ^ 2 = 1 / Λ := Real.sq_sqrt (div_pos zero_lt_one hΛpos).le
    have hΓeq : stabilityGamma Λ (zeroModeMu γc 1 ndTopHatKernel) (amplitudeEta 1)
        (amplitudeNu 1 qc) = 4 * Real.pi / (9 * Real.sqrt 3) - 1 / 3 := by
      rw [stabilityGamma_def, zeroModeMu_def, amplitudeEta_def, amplitudeNu_def, hK0, hΛeq]
      dsimp only [qc, γc]
      field_simp [Real.pi_ne_zero, hsqrt3]
      ring
    have hΓpos : 0 < stabilityGamma Λ (zeroModeMu γc 1 ndTopHatKernel) (amplitudeEta 1)
        (amplitudeNu 1 qc) := by
      rw [hΓeq]
      have hsqrt3_lt : Real.sqrt 3 < 2 :=
        (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
      have h9_pos : 0 < 9 * Real.sqrt 3 := by positivity
      have hnum : 12 < 4 * Real.pi := by linarith [Real.pi_gt_three]
      have hden : 9 * Real.sqrt 3 < 18 := by linarith
      have hfrac : 2 / 3 < 4 * Real.pi / (9 * Real.sqrt 3) := by
        rw [lt_div_iff₀ h9_pos]
        linarith
      linarith
    have hstab := (ndSystem_small_amplitude_stability (γc := γc) (u₁bar := 1) (qc := qc)
      (σ := 1) (a₀ := a₀) (Q := 1) (K := ndTopHatKernel)
      zero_lt_one hqc zero_lt_one hΛpos ha₀ one_ne_zero).2 hΓpos
    exact ⟨γc, 1, qc, 1, a₀, 1, zero_lt_one, hqc, zero_lt_one, hcrit, hΛpos, ha₀,
      one_ne_zero, hΓpos, hstab.1, hstab.2.1, hstab.2.2⟩
  · obtain ⟨ha₀_pos, _, hsl, hcoup⟩ :=
      exists_small_amplitude_stationary_sol (σ := 1) (Λ := 1) zero_lt_one zero_lt_one 1 2 1 0
    refine ⟨_, _, hsl, hcoup, ?_⟩
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ne_eq,
      Complex.ofReal_eq_zero]
    exact ha₀_pos.ne'

end Papers.arxiv_2305_14954
