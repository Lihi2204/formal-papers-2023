module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Ghosh, Pijush K. Ghosh, "Quantum
   Integrability and Chaos in periodic Toda Lattice with Balanced Loss-Gain", arXiv:2310.20217
   (v1), https://arxiv.org/abs/2310.20217. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2310_20217.HarmonicLimit
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Decoupled Quantum Oscillator Spectrum and Ladder Operators

Formalization of the canonical rescaling of the block-diagonalized phase-space coordinates into
two decoupled quantum harmonic oscillators, the annihilation and creation ladder operators, the
Hermite–Gaussian ground and excited eigenstates, their $L^2(\mathbb{R}^2)$ normalization and
orthonormality, the exact energy spectrum $E_{n,m} = (n + \frac{1}{2})\Omega_+ +
(m + \frac{1}{2})\Omega_-$, and the infinite degeneracy at the critical phase $\Omega_- = 0$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_20217

open MeasureTheory
open scoped Matrix

/-! ### 1. Rescaled Canonical Phase-Space Coordinates -/

/-- Canonical rescaling $(x, p_x, y, p_y) = (v_1 / \sqrt{\Omega_+}, v_2 / \sqrt{\Omega_+},
v_3 / \sqrt{\Omega_-}, v_4 / \sqrt{\Omega_-})$ of the block-diagonalized phase-space coordinates
for $\Omega_+ > 0$ and $\Omega_- > 0$. -/
def canonicalRescale (Ωp Ωm : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0 / Real.sqrt Ωp, v 1 / Real.sqrt Ωp, v 2 / Real.sqrt Ωm, v 3 / Real.sqrt Ωm]

/-- Definitional unfolding of `canonicalRescale`. -/
theorem canonicalRescale_def (Ωp Ωm : ℝ) (v : Fin 4 → ℝ) :
    canonicalRescale Ωp Ωm v =
      ![v 0 / Real.sqrt Ωp, v 1 / Real.sqrt Ωp, v 2 / Real.sqrt Ωm, v 3 / Real.sqrt Ωm] := by
  rw [canonicalRescale]

/-- Diagonal matrix $D = \mathrm{diag}(1/\sqrt{\Omega_+}, 1/\sqrt{\Omega_+}, 1/\sqrt{\Omega_-},
1/\sqrt{\Omega_-})$ implementing `canonicalRescale`. -/
def canonicalRescaleMatrix (Ωp Ωm : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / Real.sqrt Ωp, 1 / Real.sqrt Ωp, 1 / Real.sqrt Ωm, 1 / Real.sqrt Ωm]

/-- Definitional unfolding of `canonicalRescaleMatrix`. -/
theorem canonicalRescaleMatrix_def (Ωp Ωm : ℝ) :
    canonicalRescaleMatrix Ωp Ωm =
      Matrix.diagonal
        ![1 / Real.sqrt Ωp, 1 / Real.sqrt Ωp, 1 / Real.sqrt Ωm, 1 / Real.sqrt Ωm] := by
  rw [canonicalRescaleMatrix]

/-- Matrix-vector action of `canonicalRescaleMatrix` reproduces `canonicalRescale`. -/
theorem canonicalRescaleMatrix_mulVec (Ωp Ωm : ℝ) (v : Fin 4 → ℝ) :
    (canonicalRescaleMatrix Ωp Ωm).mulVec v = canonicalRescale Ωp Ωm v := by
  ext i
  fin_cases i <;>
    simp [canonicalRescaleMatrix, canonicalRescale, Matrix.mulVec_diagonal, div_eq_inv_mul,
      mul_comm]

/-- Standard $4 \times 4$ canonical symplectic commutation matrix with blocks
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ corresponding to $[x, p_x] = i$, $[y, p_y] = i$,
$[x, y] = 0 = [p_x, p_y]$. -/
def stdSymplecticMatrix4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -1
    | 2, 3 => 1
    | 3, 2 => -1
    | _, _ => 0

/-- Definitional unfolding of `stdSymplecticMatrix4`. -/
theorem stdSymplecticMatrix4_def :
    stdSymplecticMatrix4 =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1
        | 1, 0 => -1
        | 2, 3 => 1
        | 3, 2 => -1
        | _, _ => 0 := by
  rw [stdSymplecticMatrix4]
  rfl

/-- Congruence transformation $D M_B D = J_4$ reducing the block-diagonal commutation matrix
$M_B = \mathrm{diag}(\Omega_+ J_2, \Omega_- J_2)$ to the standard canonical symplectic matrix
for $\Omega_+ > 0$ and $\Omega_- > 0$. -/
theorem canonicalRescaleMatrix_conj (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) :
    canonicalRescaleMatrix Ωp Ωm * blockDiagCommMatrix Ωp Ωm * canonicalRescaleMatrix Ωp Ωm =
      stdSymplecticMatrix4 := by
  have hp_ne : Real.sqrt Ωp ≠ 0 := Real.sqrt_ne_zero'.mpr hΩp
  have hm_ne : Real.sqrt Ωm ≠ 0 := Real.sqrt_ne_zero'.mpr hΩm
  have hp_sq : Real.sqrt Ωp * Real.sqrt Ωp = Ωp := Real.mul_self_sqrt hΩp.le
  have hm_sq : Real.sqrt Ωm * Real.sqrt Ωm = Ωm := Real.mul_self_sqrt hΩm.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, canonicalRescaleMatrix, blockDiagCommMatrix_apply,
      stdSymplecticMatrix4] <;>
    field_simp [hp_ne, hm_ne] <;>
    nlinarith [hp_sq, hm_sq]

/-- Full symplectic reduction $(O D)^T M (O D) = J_4$ in the unbroken $\mathcal{PT}$-symmetric
phase ($\omega^2 > \frac{4}{9}\gamma^2$, $\gamma \ne 0$). -/
theorem harmonicLimit_full_symplectic_conj (ω γ : ℝ) (h : (4 / 9) * γ ^ 2 < ω ^ 2) (hγ : γ ≠ 0) :
    let ω₁ := Real.sqrt (omega1Sq ω)
    let ω₂ := Real.sqrt (omega2Sq ω γ)
    let Ωp := eigenFreqPlus ω γ
    let Ωm := eigenFreqMinus ω γ
    let O := blockDiagOrthogonal ω₁ ω₂ γ Ωp Ωm
      (normFactor ω₁ ω₂ γ Ωp) (normFactor ω₁ ω₂ γ Ωm)
    let D := canonicalRescaleMatrix Ωp Ωm
    D * (Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O) * D = stdSymplecticMatrix4 := by
  dsimp only
  obtain ⟨hΩm, hΩp⟩ := unbroken_phase_eigenFreq_pos ω γ h
  rw [(harmonicLimit_blockDiag_exists ω γ h hγ).2]
  exact canonicalRescaleMatrix_conj _ _ hΩp hΩm

/-- Decoupled quadratic Hamiltonian identity
$\frac{1}{2}(v_1^2 + v_2^2 + v_3^2 + v_4^2) = \frac{\Omega_+}{2}(x^2 + p_x^2) +
\frac{\Omega_-}{2}(y^2 + p_y^2)$ under the canonical rescaling. -/
theorem canonicalRescale_quadratic_energy (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (v : Fin 4 → ℝ) :
    (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) =
      (Ωp / 2) * ((v 0 / Real.sqrt Ωp) ^ 2 + (v 1 / Real.sqrt Ωp) ^ 2) +
        (Ωm / 2) * ((v 2 / Real.sqrt Ωm) ^ 2 + (v 3 / Real.sqrt Ωm) ^ 2) := by
  have hp_ne : Ωp ≠ 0 := ne_of_gt hΩp
  have hm_ne : Ωm ≠ 0 := ne_of_gt hΩm
  have hp_sq : Real.sqrt Ωp ^ 2 = Ωp := Real.sq_sqrt hΩp.le
  have hm_sq : Real.sqrt Ωm ^ 2 = Ωm := Real.sq_sqrt hΩm.le
  rw [div_pow, div_pow, div_pow, div_pow, hp_sq, hm_sq]
  field_simp [hp_ne, hm_ne]
  ring

/-! ### 2. Decoupled 2D Quantum Oscillator & Ladder Operators -/

/-- Partial derivative $\partial_x \Psi(x, y)$ with respect to the first coordinate. -/
def oscPartialX (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun u ↦ Ψ (u, p.2)) p.1

@[simp]
theorem oscPartialX_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    oscPartialX Ψ p = deriv (fun u ↦ Ψ (u, p.2)) p.1 := by
  dsimp [oscPartialX]

/-- Partial derivative $\partial_y \Psi(x, y)$ with respect to the second coordinate. -/
def oscPartialY (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun v ↦ Ψ (p.1, v)) p.2

@[simp]
theorem oscPartialY_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    oscPartialY Ψ p = deriv (fun v ↦ Ψ (p.1, v)) p.2 := by
  dsimp [oscPartialY]

/-- Position operator $(X \Psi)(x, y) = x\,\Psi(x, y)$. -/
def oscPosX (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Ψ p

@[simp]
theorem oscPosX_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    oscPosX Ψ p = (p.1 : ℂ) * Ψ p := by
  dsimp [oscPosX]

/-- Position operator $(Y \Psi)(x, y) = y\,\Psi(x, y)$. -/
def oscPosY (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ) * Ψ p

@[simp]
theorem oscPosY_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    oscPosY Ψ p = (p.2 : ℂ) * Ψ p := by
  dsimp [oscPosY]

/-- Canonical momentum operator $(P_x \Psi)(x, y) = -i\,\partial_x \Psi(x, y)$. -/
def oscMomX (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * oscPartialX Ψ p

@[simp]
theorem oscMomX_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    oscMomX Ψ p = -Complex.I * oscPartialX Ψ p := by
  dsimp [oscMomX]

/-- Canonical momentum operator $(P_y \Psi)(x, y) = -i\,\partial_y \Psi(x, y)$. -/
def oscMomY (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * oscPartialY Ψ p

@[simp]
theorem oscMomY_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    oscMomY Ψ p = -Complex.I * oscPartialY Ψ p := by
  dsimp [oscMomY]

/-- Annihilation operator $a = \frac{1}{\sqrt{2}}(p_x - i x) =
\frac{1}{\sqrt{2}}(-i\partial_x - i x)$ for the $\Omega_+$ oscillator mode. -/
def annihilateX (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * oscPartialX Ψ p - Complex.I * (p.1 : ℂ) * Ψ p)

@[simp]
theorem annihilateX_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    annihilateX Ψ p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialX Ψ p - Complex.I * (p.1 : ℂ) * Ψ p) := by
  dsimp [annihilateX]

/-- Creation operator $a^\dagger = \frac{1}{\sqrt{2}}(p_x + i x) =
\frac{1}{\sqrt{2}}(-i\partial_x + i x)$ for the $\Omega_+$ oscillator mode. -/
def createX (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * oscPartialX Ψ p + Complex.I * (p.1 : ℂ) * Ψ p)

@[simp]
theorem createX_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    createX Ψ p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialX Ψ p + Complex.I * (p.1 : ℂ) * Ψ p) := by
  dsimp [createX]

/-- Annihilation operator $b = \frac{1}{\sqrt{2}}(p_y - i y) =
\frac{1}{\sqrt{2}}(-i\partial_y - i y)$ for the $\Omega_-$ oscillator mode. -/
def annihilateY (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * oscPartialY Ψ p - Complex.I * (p.2 : ℂ) * Ψ p)

@[simp]
theorem annihilateY_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    annihilateY Ψ p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialY Ψ p - Complex.I * (p.2 : ℂ) * Ψ p) := by
  dsimp [annihilateY]

/-- Creation operator $b^\dagger = \frac{1}{\sqrt{2}}(p_y + i y) =
\frac{1}{\sqrt{2}}(-i\partial_y + i y)$ for the $\Omega_-$ oscillator mode. -/
def createY (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * oscPartialY Ψ p + Complex.I * (p.2 : ℂ) * Ψ p)

@[simp]
theorem createY_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    createY Ψ p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialY Ψ p + Complex.I * (p.2 : ℂ) * Ψ p) := by
  dsimp [createY]

private lemma hasFDerivAt_inl_pair (p : ℝ × ℝ) :
    HasFDerivAt (fun u : ℝ ↦ (u, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
  (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)

private lemma hasFDerivAt_inr_pair (p : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ ↦ (p.1, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
  (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)

private lemma oscPartialX_eq_fderiv {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    oscPartialX f p = fderiv ℝ f p (1, 0) := by
  have hcomp : HasFDerivAt (fun u : ℝ ↦ f (u, p.2))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) p.1 :=
    hf.hasFDerivAt.comp p.1 (hasFDerivAt_inl_pair p)
  simpa [oscPartialX_apply, ContinuousLinearMap.inl_apply] using hcomp.hasDerivAt.deriv

private lemma oscPartialY_eq_fderiv {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    oscPartialY f p = fderiv ℝ f p (0, 1) := by
  have hcomp : HasFDerivAt (fun v : ℝ ↦ f (p.1, v))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) p.2 :=
    hf.hasFDerivAt.comp p.2 (hasFDerivAt_inr_pair p)
  simpa [oscPartialY_apply, ContinuousLinearMap.inr_apply] using hcomp.hasDerivAt.deriv

private lemma contDiff_oscPartialX {n : ℕ} {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (oscPartialX f) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0)) :=
    (hf.fderiv_right le_rfl).clm_apply contDiff_const
  have hfun : oscPartialX f = fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0) :=
    funext fun p ↦ oscPartialX_eq_fderiv (hf.differentiable (by norm_num) p)
  rwa [hfun]

private lemma contDiff_oscPartialY {n : ℕ} {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (oscPartialY f) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) :=
    (hf.fderiv_right le_rfl).clm_apply contDiff_const
  have hfun : oscPartialY f = fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1) :=
    funext fun p ↦ oscPartialY_eq_fderiv (hf.differentiable (by norm_num) p)
  rwa [hfun]

private lemma oscPartialX_oscPartialY_eq {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    oscPartialX (oscPartialY f) p = oscPartialY (oscPartialX f) p := by
  have hdiff : ∀ q, DifferentiableAt ℝ f q := fun q ↦ hf.differentiable (by norm_num) q
  have hpy : oscPartialY f = fun q ↦ fderiv ℝ f q (0, 1) :=
    funext fun q ↦ oscPartialY_eq_fderiv (hdiff q)
  have hpx : oscPartialX f = fun q ↦ fderiv ℝ f q (1, 0) :=
    funext fun q ↦ oscPartialX_eq_fderiv (hdiff q)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (by norm_num)).differentiable one_ne_zero p
  have hx :=
    (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) p)).comp p.1 (hasFDerivAt_inl_pair p)
  have hy :=
    (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) p)).comp p.2 (hasFDerivAt_inr_pair p)
  have hsymm : IsSymmSndFDerivAt ℝ f p := (hf.contDiffAt).isSymmSndFDerivAt (by norm_num)
  have hdx : deriv (fun u : ℝ ↦ (fun q ↦ fderiv ℝ f q (0, 1)) (u, p.2)) p.1 = _ :=
    hx.hasDerivAt.deriv
  have hdy : deriv (fun v : ℝ ↦ (fun q ↦ fderiv ℝ f q (1, 0)) (p.1, v)) p.2 = _ :=
    hy.hasDerivAt.deriv
  rw [oscPartialX_apply, hpy, hdx, oscPartialY_apply, hpx, hdy]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, add_apply, zero_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  exact hsymm.eq (1, 0) (0, 1)

private lemma differentiableAt_oscX {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1 :=
  (hf.differentiable one_ne_zero p).comp p.1 (hasFDerivAt_inl_pair p).differentiableAt

private lemma differentiableAt_oscY {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2 :=
  (hf.differentiable one_ne_zero p).comp p.2 (hasFDerivAt_inr_pair p).differentiableAt

private lemma oscPartialX_mul_fst {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    oscPartialX (fun q ↦ (q.1 : ℂ) * f q) p = f p + (p.1 : ℂ) * oscPartialX f p := by
  have hx : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 p.1 := by
    simpa using (hasDerivAt_id p.1).ofReal_comp
  have hf' : HasDerivAt (fun u : ℝ ↦ f (u, p.2)) (oscPartialX f p) p.1 :=
    (differentiableAt_oscX hf p).hasDerivAt
  rw [oscPartialX_apply]
  change deriv ((fun u : ℝ ↦ (u : ℂ)) * fun u ↦ f (u, p.2)) p.1 = _
  rw [(hx.mul hf').deriv]
  ring

private lemma oscPartialY_mul_snd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    oscPartialY (fun q ↦ (q.2 : ℂ) * f q) p = f p + (p.2 : ℂ) * oscPartialY f p := by
  have hy : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 p.2 := by
    simpa using (hasDerivAt_id p.2).ofReal_comp
  have hf' : HasDerivAt (fun v : ℝ ↦ f (p.1, v)) (oscPartialY f p) p.2 :=
    (differentiableAt_oscY hf p).hasDerivAt
  rw [oscPartialY_apply]
  change deriv ((fun v : ℝ ↦ (v : ℂ)) * fun v ↦ f (p.1, v)) p.2 = _
  rw [(hy.mul hf').deriv]
  ring

private lemma oscPartialX_sub {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (p : ℝ × ℝ) :
    oscPartialX (fun q ↦ f q - g q) p = oscPartialX f p - oscPartialX g p := by
  have hf' := (differentiableAt_oscX hf p).hasDerivAt
  have hg' := (differentiableAt_oscX hg p).hasDerivAt
  rw [oscPartialX_apply]
  change deriv ((fun u ↦ f (u, p.2)) - fun u ↦ g (u, p.2)) p.1 = _
  rw [(hf'.sub hg').deriv]
  rfl

private lemma oscPartialX_add {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (p : ℝ × ℝ) :
    oscPartialX (fun q ↦ f q + g q) p = oscPartialX f p + oscPartialX g p := by
  have hf' := (differentiableAt_oscX hf p).hasDerivAt
  have hg' := (differentiableAt_oscX hg p).hasDerivAt
  rw [oscPartialX_apply]
  change deriv ((fun u ↦ f (u, p.2)) + fun u ↦ g (u, p.2)) p.1 = _
  rw [(hf'.add hg').deriv]
  rfl

private lemma oscPartialX_const_mul (c : ℂ) {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    oscPartialX (fun q ↦ c * f q) p = c * oscPartialX f p := by
  have hf' := (differentiableAt_oscX hf p).hasDerivAt
  simp [oscPartialX_apply, (hf'.const_mul c).deriv]

private lemma oscPartialY_sub {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (p : ℝ × ℝ) :
    oscPartialY (fun q ↦ f q - g q) p = oscPartialY f p - oscPartialY g p := by
  have hf' := (differentiableAt_oscY hf p).hasDerivAt
  have hg' := (differentiableAt_oscY hg p).hasDerivAt
  rw [oscPartialY_apply]
  change deriv ((fun v ↦ f (p.1, v)) - fun v ↦ g (p.1, v)) p.2 = _
  rw [(hf'.sub hg').deriv]
  rfl

private lemma oscPartialY_add {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (p : ℝ × ℝ) :
    oscPartialY (fun q ↦ f q + g q) p = oscPartialY f p + oscPartialY g p := by
  have hf' := (differentiableAt_oscY hf p).hasDerivAt
  have hg' := (differentiableAt_oscY hg p).hasDerivAt
  rw [oscPartialY_apply]
  change deriv ((fun v ↦ f (p.1, v)) + fun v ↦ g (p.1, v)) p.2 = _
  rw [(hf'.add hg').deriv]
  rfl

private lemma oscPartialY_const_mul (c : ℂ) {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    oscPartialY (fun q ↦ c * f q) p = c * oscPartialY f p := by
  have hf' := (differentiableAt_oscY hf p).hasDerivAt
  simp [oscPartialY_apply, (hf'.const_mul c).deriv]

/-- Canonical commutation relation $[x, p_x]\Psi = i\Psi$ on $C^1(\mathbb{R}^2, \mathbb{C})$. -/
theorem oscPosX_oscMomX_comm {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (p : ℝ × ℝ) :
    oscPosX (oscMomX Ψ) p - oscMomX (oscPosX Ψ) p = Complex.I * Ψ p := by
  have hx : oscPosX Ψ = fun q ↦ (q.1 : ℂ) * Ψ q := funext (oscPosX_apply Ψ)
  rw [oscPosX_apply, oscMomX_apply, oscMomX_apply, hx, oscPartialX_mul_fst hΨ p]
  ring

/-- Canonical commutation relation $[y, p_y]\Psi = i\Psi$ on $C^1(\mathbb{R}^2, \mathbb{C})$. -/
theorem oscPosY_oscMomY_comm {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (p : ℝ × ℝ) :
    oscPosY (oscMomY Ψ) p - oscMomY (oscPosY Ψ) p = Complex.I * Ψ p := by
  have hy : oscPosY Ψ = fun q ↦ (q.2 : ℂ) * Ψ q := funext (oscPosY_apply Ψ)
  rw [oscPosY_apply, oscMomY_apply, oscMomY_apply, hy, oscPartialY_mul_snd hΨ p]
  ring

/-- Canonical commutation relation $[x, y]\Psi = 0$. -/
theorem oscPosX_oscPosY_comm (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    oscPosX (oscPosY Ψ) p - oscPosY (oscPosX Ψ) p = 0 := by
  simp only [oscPosX_apply, oscPosY_apply]
  ring

/-- Canonical commutation relation $[p_x, p_y]\Psi = 0$ on $C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem oscMomX_oscMomY_comm {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    oscMomX (oscMomY Ψ) p - oscMomY (oscMomX Ψ) p = 0 := by
  have hpx : ContDiff ℝ 1 (oscPartialX Ψ) := contDiff_oscPartialX hΨ
  have hpy : ContDiff ℝ 1 (oscPartialY Ψ) := contDiff_oscPartialY hΨ
  have hmx : oscMomX Ψ = fun q ↦ -Complex.I * oscPartialX Ψ q := funext (oscMomX_apply Ψ)
  have hmy : oscMomY Ψ = fun q ↦ -Complex.I * oscPartialY Ψ q := funext (oscMomY_apply Ψ)
  rw [oscMomX_apply, oscMomY_apply, hmy, hmx,
    oscPartialX_const_mul (-Complex.I) hpy p, oscPartialY_const_mul (-Complex.I) hpx p,
    oscPartialX_oscPartialY_eq hΨ p]
  ring

private lemma ladder_algebra_eps (s d2 d1 f : ℂ) (x : ℝ) :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (-Complex.I * d2 + s * Complex.I * (f + (x : ℂ) * d1))) -
          s * Complex.I * (x : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (-Complex.I * d1 + s * Complex.I * ((x : ℂ) * f)))) =
      (1 / 2 : ℂ) * (-d2 + s ^ 2 * ((x ^ 2 : ℝ) : ℂ) * f + s * f) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  push_cast
  field_simp [hs2_ne]
  rw [hs2, Complex.I_sq]
  ring

private lemma createX_annihilateX_eq {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    createX (annihilateX Ψ) p =
      (1 / 2 : ℂ) * (-oscPartialX (oscPartialX Ψ) p + ((p.1 ^ 2 : ℝ) : ℂ) * Ψ p - Ψ p) := by
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hpx : ContDiff ℝ 1 (oscPartialX Ψ) := contDiff_oscPartialX hΨ
  have hxΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul hΨ1
  have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ -Complex.I * oscPartialX Ψ q) :=
    contDiff_const.mul hpx
  have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Complex.I * ((q.1 : ℂ) * Ψ q)) :=
    contDiff_const.mul hxΨ
  have hann_eq : annihilateX Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialX Ψ q - Complex.I * ((q.1 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  rw [createX_apply, hann_eq,
    oscPartialX_const_mul _ (h1.sub h2) p,
    oscPartialX_sub h1 h2 p,
    oscPartialX_const_mul (-Complex.I) hpx p,
    oscPartialX_const_mul Complex.I hxΨ p,
    oscPartialX_mul_fst hΨ1 p]
  have h := ladder_algebra_eps (-1) (oscPartialX (oscPartialX Ψ) p) (oscPartialX Ψ p) (Ψ p) p.1
  linear_combination h

private lemma annihilateX_createX_eq {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    annihilateX (createX Ψ) p =
      (1 / 2 : ℂ) * (-oscPartialX (oscPartialX Ψ) p + ((p.1 ^ 2 : ℝ) : ℂ) * Ψ p + Ψ p) := by
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hpx : ContDiff ℝ 1 (oscPartialX Ψ) := contDiff_oscPartialX hΨ
  have hxΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul hΨ1
  have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ -Complex.I * oscPartialX Ψ q) :=
    contDiff_const.mul hpx
  have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Complex.I * ((q.1 : ℂ) * Ψ q)) :=
    contDiff_const.mul hxΨ
  have hcre_eq : createX Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialX Ψ q + Complex.I * ((q.1 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  rw [annihilateX_apply, hcre_eq,
    oscPartialX_const_mul _ (h1.add h2) p,
    oscPartialX_add h1 h2 p,
    oscPartialX_const_mul (-Complex.I) hpx p,
    oscPartialX_const_mul Complex.I hxΨ p,
    oscPartialX_mul_fst hΨ1 p]
  have h := ladder_algebra_eps 1 (oscPartialX (oscPartialX Ψ) p) (oscPartialX Ψ p) (Ψ p) p.1
  linear_combination h

private lemma createY_annihilateY_eq {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    createY (annihilateY Ψ) p =
      (1 / 2 : ℂ) * (-oscPartialY (oscPartialY Ψ) p + ((p.2 ^ 2 : ℝ) : ℂ) * Ψ p - Ψ p) := by
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hpy : ContDiff ℝ 1 (oscPartialY Ψ) := contDiff_oscPartialY hΨ
  have hyΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hΨ1
  have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ -Complex.I * oscPartialY Ψ q) :=
    contDiff_const.mul hpy
  have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Complex.I * ((q.2 : ℂ) * Ψ q)) :=
    contDiff_const.mul hyΨ
  have hann_eq : annihilateY Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialY Ψ q - Complex.I * ((q.2 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  rw [createY_apply, hann_eq,
    oscPartialY_const_mul _ (h1.sub h2) p,
    oscPartialY_sub h1 h2 p,
    oscPartialY_const_mul (-Complex.I) hpy p,
    oscPartialY_const_mul Complex.I hyΨ p,
    oscPartialY_mul_snd hΨ1 p]
  have h := ladder_algebra_eps (-1) (oscPartialY (oscPartialY Ψ) p) (oscPartialY Ψ p) (Ψ p) p.2
  linear_combination h

private lemma annihilateY_createY_eq {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    annihilateY (createY Ψ) p =
      (1 / 2 : ℂ) * (-oscPartialY (oscPartialY Ψ) p + ((p.2 ^ 2 : ℝ) : ℂ) * Ψ p + Ψ p) := by
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hpy : ContDiff ℝ 1 (oscPartialY Ψ) := contDiff_oscPartialY hΨ
  have hyΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hΨ1
  have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ -Complex.I * oscPartialY Ψ q) :=
    contDiff_const.mul hpy
  have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Complex.I * ((q.2 : ℂ) * Ψ q)) :=
    contDiff_const.mul hyΨ
  have hcre_eq : createY Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialY Ψ q + Complex.I * ((q.2 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  rw [annihilateY_apply, hcre_eq,
    oscPartialY_const_mul _ (h1.add h2) p,
    oscPartialY_add h1 h2 p,
    oscPartialY_const_mul (-Complex.I) hpy p,
    oscPartialY_const_mul Complex.I hyΨ p,
    oscPartialY_mul_snd hΨ1 p]
  have h := ladder_algebra_eps 1 (oscPartialY (oscPartialY Ψ) p) (oscPartialY Ψ p) (Ψ p) p.2
  linear_combination h

/-- Bosonic ladder commutation relation $[a, a^\dagger]\Psi = \Psi$ on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem annihilateX_createX_comm {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    annihilateX (createX Ψ) p - createX (annihilateX Ψ) p = Ψ p := by
  rw [annihilateX_createX_eq hΨ p, createX_annihilateX_eq hΨ p]
  ring

/-- Bosonic ladder commutation relation $[b, b^\dagger]\Psi = \Psi$ on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem annihilateY_createY_comm {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    annihilateY (createY Ψ) p - createY (annihilateY Ψ) p = Ψ p := by
  rw [annihilateY_createY_eq hΨ p, createY_annihilateY_eq hΨ p]
  ring

/-- Commutativity $[a, b]\Psi = 0$ of independent annihilation operators on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem annihilateX_annihilateY_comm {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    annihilateX (annihilateY Ψ) p - annihilateY (annihilateX Ψ) p = 0 := by
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hpx : ContDiff ℝ 1 (oscPartialX Ψ) := contDiff_oscPartialX hΨ
  have hpy : ContDiff ℝ 1 (oscPartialY Ψ) := contDiff_oscPartialY hΨ
  have hyΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hΨ1
  have hxΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul hΨ1
  have hy_const : oscPartialX (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * Ψ q) p = (p.2 : ℂ) * oscPartialX Ψ p :=
    oscPartialX_const_mul (p.2 : ℂ) hΨ1 p
  have hx_const : oscPartialY (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Ψ q) p = (p.1 : ℂ) * oscPartialY Ψ p :=
    oscPartialY_const_mul (p.1 : ℂ) hΨ1 p
  have hb_eq : annihilateY Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialY Ψ q - Complex.I * ((q.2 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  have ha_eq : annihilateX Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialX Ψ q - Complex.I * ((q.1 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  have h1 : annihilateX (annihilateY Ψ) p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (-Complex.I * oscPartialX (oscPartialY Ψ) p -
            Complex.I * ((p.2 : ℂ) * oscPartialX Ψ p))) -
          Complex.I * (p.1 : ℂ) * annihilateY Ψ p) := by
    rw [annihilateX_apply, hb_eq,
      oscPartialX_const_mul _ ((contDiff_const.mul hpy).sub (contDiff_const.mul hyΨ)) p,
      oscPartialX_sub (contDiff_const.mul hpy) (contDiff_const.mul hyΨ) p,
      oscPartialX_const_mul (-Complex.I) hpy p,
      oscPartialX_const_mul Complex.I hyΨ p,
      hy_const, ← hb_eq]
  have h2 : annihilateY (annihilateX Ψ) p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (-Complex.I * oscPartialY (oscPartialX Ψ) p -
            Complex.I * ((p.1 : ℂ) * oscPartialY Ψ p))) -
          Complex.I * (p.2 : ℂ) * annihilateX Ψ p) := by
    rw [annihilateY_apply, ha_eq,
      oscPartialY_const_mul _ ((contDiff_const.mul hpx).sub (contDiff_const.mul hxΨ)) p,
      oscPartialY_sub (contDiff_const.mul hpx) (contDiff_const.mul hxΨ) p,
      oscPartialY_const_mul (-Complex.I) hpx p,
      oscPartialY_const_mul Complex.I hxΨ p,
      hx_const, ← ha_eq]
  rw [h1, h2, annihilateY_apply, annihilateX_apply, oscPartialX_oscPartialY_eq hΨ p]
  ring

/-- Commutativity $[a, b^\dagger]\Psi = 0$ of independent ladder operators on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem annihilateX_createY_comm {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (p : ℝ × ℝ) :
    annihilateX (createY Ψ) p - createY (annihilateX Ψ) p = 0 := by
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hpx : ContDiff ℝ 1 (oscPartialX Ψ) := contDiff_oscPartialX hΨ
  have hpy : ContDiff ℝ 1 (oscPartialY Ψ) := contDiff_oscPartialY hΨ
  have hyΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hΨ1
  have hxΨ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Ψ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul hΨ1
  have hy_const : oscPartialX (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * Ψ q) p = (p.2 : ℂ) * oscPartialX Ψ p :=
    oscPartialX_const_mul (p.2 : ℂ) hΨ1 p
  have hx_const : oscPartialY (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Ψ q) p = (p.1 : ℂ) * oscPartialY Ψ p :=
    oscPartialY_const_mul (p.1 : ℂ) hΨ1 p
  have hbd_eq : createY Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialY Ψ q + Complex.I * ((q.2 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  have ha_eq : annihilateX Ψ = fun q ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * oscPartialX Ψ q - Complex.I * ((q.1 : ℂ) * Ψ q)) := by
    ext q; simp [mul_assoc]
  have h1 : annihilateX (createY Ψ) p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (-Complex.I * oscPartialX (oscPartialY Ψ) p +
            Complex.I * ((p.2 : ℂ) * oscPartialX Ψ p))) -
          Complex.I * (p.1 : ℂ) * createY Ψ p) := by
    rw [annihilateX_apply, hbd_eq,
      oscPartialX_const_mul _ ((contDiff_const.mul hpy).add (contDiff_const.mul hyΨ)) p,
      oscPartialX_add (contDiff_const.mul hpy) (contDiff_const.mul hyΨ) p,
      oscPartialX_const_mul (-Complex.I) hpy p,
      oscPartialX_const_mul Complex.I hyΨ p,
      hy_const, ← hbd_eq]
  have h2 : createY (annihilateX Ψ) p =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (-Complex.I * oscPartialY (oscPartialX Ψ) p -
            Complex.I * ((p.1 : ℂ) * oscPartialY Ψ p))) +
          Complex.I * (p.2 : ℂ) * annihilateX Ψ p) := by
    rw [createY_apply, ha_eq,
      oscPartialY_const_mul _ ((contDiff_const.mul hpx).sub (contDiff_const.mul hxΨ)) p,
      oscPartialY_sub (contDiff_const.mul hpx) (contDiff_const.mul hxΨ) p,
      oscPartialY_const_mul (-Complex.I) hpx p,
      oscPartialY_const_mul Complex.I hxΨ p,
      hx_const, ← ha_eq]
  rw [h1, h2, createY_apply, annihilateX_apply, oscPartialX_oscPartialY_eq hΨ p]
  ring

/-- Decoupled two-dimensional anisotropic quantum harmonic oscillator Hamiltonian
$\tilde{H} = \frac{\Omega_+}{2}(p_x^2 + x^2) + \frac{\Omega_-}{2}(p_y^2 + y^2)$. -/
def decoupledOscillatorHam (Ωp Ωm : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((Ωp / 2 : ℝ) : ℂ) * (-oscPartialX (oscPartialX Ψ) p + ((p.1 ^ 2 : ℝ) : ℂ) * Ψ p) +
    ((Ωm / 2 : ℝ) : ℂ) * (-oscPartialY (oscPartialY Ψ) p + ((p.2 ^ 2 : ℝ) : ℂ) * Ψ p)

@[simp]
theorem decoupledOscillatorHam_apply (Ωp Ωm : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    decoupledOscillatorHam Ωp Ωm Ψ p =
      ((Ωp / 2 : ℝ) : ℂ) * (-oscPartialX (oscPartialX Ψ) p + ((p.1 ^ 2 : ℝ) : ℂ) * Ψ p) +
        ((Ωm / 2 : ℝ) : ℂ) * (-oscPartialY (oscPartialY Ψ) p + ((p.2 ^ 2 : ℝ) : ℂ) * Ψ p) := by
  dsimp [decoupledOscillatorHam]

/-- Ladder operator factorization
$\tilde{H}\Psi = \Omega_+(a^\dagger a + \frac{1}{2})\Psi + \Omega_-(b^\dagger b + \frac{1}{2})\Psi$
on $C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem decoupledOscillatorHam_eq_ladder (Ωp Ωm : ℝ) {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 2 Ψ)
    (p : ℝ × ℝ) :
    decoupledOscillatorHam Ωp Ωm Ψ p =
      (Ωp : ℂ) * (createX (annihilateX Ψ) p + (1 / 2 : ℂ) * Ψ p) +
        (Ωm : ℂ) * (createY (annihilateY Ψ) p + (1 / 2 : ℂ) * Ψ p) := by
  rw [decoupledOscillatorHam_apply, createX_annihilateX_eq hΨ p, createY_annihilateY_eq hΨ p]
  push_cast
  ring

/-! ### 3. Ground State, Excited Hermite–Gaussian Eigenstates & Exact Spectrum -/

/-- $L^2(\mathbb{R}^2)$-normalized two-dimensional oscillator ground state
$\Psi_{0,0}(x, y) = \psi_0(x)\psi_0(y) = \frac{1}{\sqrt{\pi}} e^{-\frac{1}{2}(x^2 + y^2)}$. -/
def normalizedGroundState (p : ℝ × ℝ) : ℂ :=
  ((TauCeti.hermiteFunction 0 p.1 * TauCeti.hermiteFunction 0 p.2 : ℝ) : ℂ)

@[simp]
theorem normalizedGroundState_apply (p : ℝ × ℝ) :
    normalizedGroundState p =
      ((TauCeti.hermiteFunction 0 p.1 * TauCeti.hermiteFunction 0 p.2 : ℝ) : ℂ) := by
  dsimp [normalizedGroundState]

/-- Gaussian form $\Psi_{0,0}(x, y) = \frac{1}{\sqrt{\pi}} e^{-\frac{1}{2}(x^2 + y^2)}$ of
`normalizedGroundState`. -/
theorem normalizedGroundState_eq_exp (p : ℝ × ℝ) :
    normalizedGroundState p =
      ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (-(((p.1 ^ 2 + p.2 ^ 2) / 2 : ℝ) : ℂ)) := by
  rw [normalizedGroundState_apply, TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_zero]
  have hsq : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) = Real.sqrt Real.pi :=
    Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)
  have hexp : Real.exp (-(p.1 ^ 2 / 2)) * Real.exp (-(p.2 ^ 2 / 2)) =
      Real.exp (-((p.1 ^ 2 + p.2 ^ 2) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hreal :
      (Real.exp (-(p.1 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) *
          (Real.exp (-(p.2 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) =
        (1 / Real.sqrt Real.pi) * Real.exp (-((p.1 ^ 2 + p.2 ^ 2) / 2)) := by
    calc
      (Real.exp (-(p.1 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) *
          (Real.exp (-(p.2 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi))
        = (Real.exp (-(p.1 ^ 2 / 2)) * Real.exp (-(p.2 ^ 2 / 2))) /
            (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi)) := by ring
      _ = Real.exp (-((p.1 ^ 2 + p.2 ^ 2) / 2)) / Real.sqrt Real.pi := by rw [hexp, hsq]
      _ = (1 / Real.sqrt Real.pi) * Real.exp (-((p.1 ^ 2 + p.2 ^ 2) / 2)) := by ring
  rw [hreal, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Ground-state wavefunction expression printed in `toda.tex:611` Eq. (28) with prefactor
$2/\sqrt{\pi}$ in place of the $L^2(\mathbb{R}^2)$-normalized prefactor $1/\sqrt{\pi}$. -/
def paperGroundState (p : ℝ × ℝ) : ℂ :=
  ((2 / Real.sqrt Real.pi : ℝ) : ℂ) *
    Complex.exp (-(((p.1 ^ 2 + p.2 ^ 2) / 2 : ℝ) : ℂ))

@[simp]
theorem paperGroundState_apply (p : ℝ × ℝ) :
    paperGroundState p =
      ((2 / Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (-(((p.1 ^ 2 + p.2 ^ 2) / 2 : ℝ) : ℂ)) := by
  dsimp [paperGroundState]

/-- Exact scaling relation $\Psi_0^{\mathrm{paper}}(x, y) = 2\,\Psi_{0,0}(x, y)$. -/
theorem paperGroundState_eq_two_mul_normalized (p : ℝ × ℝ) :
    paperGroundState p = 2 * normalizedGroundState p := by
  rw [paperGroundState_apply, normalizedGroundState_eq_exp]
  push_cast
  ring

private def hermiteProd2D (n m : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)

private lemma contDiff_hermiteProd2D (n m : ℕ) : ContDiff ℝ ⊤ (hermiteProd2D n m) := by
  have hx : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ TauCeti.hermiteFunction n p.1) :=
    (TauCeti.contDiff_hermiteFunction n).comp contDiff_fst
  have hy : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ TauCeti.hermiteFunction m p.2) :=
    (TauCeti.contDiff_hermiteFunction m).comp contDiff_snd
  exact Complex.ofRealCLM.contDiff.comp (hx.mul hy)

private lemma oscPartialX_hermiteProd2D (n m : ℕ) (p : ℝ × ℝ) :
    oscPartialX (hermiteProd2D n m) p =
      ((deriv (TauCeti.hermiteFunction n) p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) := by
  have h1 : HasDerivAt (TauCeti.hermiteFunction n) (deriv (TauCeti.hermiteFunction n) p.1) p.1 :=
    ((TauCeti.contDiff_hermiteFunction n).differentiable (by simp) p.1).hasDerivAt
  have h2 : HasDerivAt
      (fun u : ℝ ↦ ((TauCeti.hermiteFunction n u * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ))
      ((deriv (TauCeti.hermiteFunction n) p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) p.1 :=
    (h1.mul_const (TauCeti.hermiteFunction m p.2)).ofReal_comp
  simpa [oscPartialX_apply, hermiteProd2D] using h2.deriv

private lemma oscPartialY_hermiteProd2D (n m : ℕ) (p : ℝ × ℝ) :
    oscPartialY (hermiteProd2D n m) p =
      ((TauCeti.hermiteFunction n p.1 * deriv (TauCeti.hermiteFunction m) p.2 : ℝ) : ℂ) := by
  have h1 : HasDerivAt (TauCeti.hermiteFunction m) (deriv (TauCeti.hermiteFunction m) p.2) p.2 :=
    ((TauCeti.contDiff_hermiteFunction m).differentiable (by simp) p.2).hasDerivAt
  have h2 : HasDerivAt
      (fun v : ℝ ↦ ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m v : ℝ) : ℂ))
      ((TauCeti.hermiteFunction n p.1 * deriv (TauCeti.hermiteFunction m) p.2 : ℝ) : ℂ) p.2 :=
    (h1.const_mul (TauCeti.hermiteFunction n p.1)).ofReal_comp
  simpa [oscPartialY_apply, hermiteProd2D] using h2.deriv

private lemma annihilateX_hermiteProd2D (n m : ℕ) (p : ℝ × ℝ) :
    annihilateX (hermiteProd2D n m) p =
      -Complex.I * (Real.sqrt n : ℂ) * hermiteProd2D (n - 1) m p := by
  rw [annihilateX_apply, oscPartialX_hermiteProd2D]
  simp only [hermiteProd2D]
  have hlad := TauCeti.mul_add_deriv_hermiteFunction n p.1
  have hs2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (n : ℝ)
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h1 : (-Complex.I *
      ((deriv (TauCeti.hermiteFunction n) p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) -
        Complex.I * (p.1 : ℂ) *
          ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)) =
      -Complex.I * (((p.1 * TauCeti.hermiteFunction n p.1 +
        deriv (TauCeti.hermiteFunction n) p.1) * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, hlad, hs2]
  push_cast
  field_simp [hs2_ne]

private lemma annihilateY_hermiteProd2D (n m : ℕ) (p : ℝ × ℝ) :
    annihilateY (hermiteProd2D n m) p =
      -Complex.I * (Real.sqrt m : ℂ) * hermiteProd2D n (m - 1) p := by
  rw [annihilateY_apply, oscPartialY_hermiteProd2D]
  simp only [hermiteProd2D]
  have hlad := TauCeti.mul_add_deriv_hermiteFunction m p.2
  have hs2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (m : ℝ)
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h1 : (-Complex.I *
      ((TauCeti.hermiteFunction n p.1 * deriv (TauCeti.hermiteFunction m) p.2 : ℝ) : ℂ) -
        Complex.I * (p.2 : ℂ) *
          ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)) =
      -Complex.I * ((TauCeti.hermiteFunction n p.1 *
        (p.2 * TauCeti.hermiteFunction m p.2 +
          deriv (TauCeti.hermiteFunction m) p.2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, hlad, hs2]
  push_cast
  field_simp [hs2_ne]

private lemma createX_hermiteProd2D (n m : ℕ) (p : ℝ × ℝ) :
    createX (hermiteProd2D n m) p =
      Complex.I * (Real.sqrt ((n : ℝ) + 1) : ℂ) * hermiteProd2D (n + 1) m p := by
  rw [createX_apply, oscPartialX_hermiteProd2D]
  simp only [hermiteProd2D]
  have hlad := TauCeti.mul_sub_deriv_hermiteFunction n p.1
  have hs2 : Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) + 1)
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h1 : (-Complex.I *
      ((deriv (TauCeti.hermiteFunction n) p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) +
        Complex.I * (p.1 : ℂ) *
          ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)) =
      Complex.I * (((p.1 * TauCeti.hermiteFunction n p.1 -
        deriv (TauCeti.hermiteFunction n) p.1) * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, hlad, hs2]
  push_cast
  field_simp [hs2_ne]

private lemma createY_hermiteProd2D (n m : ℕ) (p : ℝ × ℝ) :
    createY (hermiteProd2D n m) p =
      Complex.I * (Real.sqrt ((m : ℝ) + 1) : ℂ) * hermiteProd2D n (m + 1) p := by
  rw [createY_apply, oscPartialY_hermiteProd2D]
  simp only [hermiteProd2D]
  have hlad := TauCeti.mul_sub_deriv_hermiteFunction m p.2
  have hs2 : Real.sqrt (2 * ((m : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) + 1)
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h1 : (-Complex.I *
      ((TauCeti.hermiteFunction n p.1 * deriv (TauCeti.hermiteFunction m) p.2 : ℝ) : ℂ) +
        Complex.I * (p.2 : ℂ) *
          ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)) =
      Complex.I * ((TauCeti.hermiteFunction n p.1 *
        (p.2 * TauCeti.hermiteFunction m p.2 -
          deriv (TauCeti.hermiteFunction m) p.2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, hlad, hs2]
  push_cast
  field_simp [hs2_ne]

private lemma createX_const_mul (c : ℂ) {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (p : ℝ × ℝ) :
    createX (fun q ↦ c * Ψ q) p = c * createX Ψ p := by
  rw [createX_apply, oscPartialX_const_mul c hΨ p, createX_apply]
  ring

private lemma createY_const_mul (c : ℂ) {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (p : ℝ × ℝ) :
    createY (fun q ↦ c * Ψ q) p = c * createY Ψ p := by
  rw [createY_apply, oscPartialY_const_mul c hΨ p, createY_apply]
  ring

/-- Ground-state annihilation $a\Psi_{0,0} = 0$. -/
theorem annihilateX_normalizedGroundState (p : ℝ × ℝ) :
    annihilateX normalizedGroundState p = 0 := by
  have h0 : normalizedGroundState = hermiteProd2D 0 0 := rfl
  rw [h0, annihilateX_hermiteProd2D]
  simp

/-- Ground-state annihilation $b\Psi_{0,0} = 0$. -/
theorem annihilateY_normalizedGroundState (p : ℝ × ℝ) :
    annihilateY normalizedGroundState p = 0 := by
  have h0 : normalizedGroundState = hermiteProd2D 0 0 := rfl
  rw [h0, annihilateY_hermiteProd2D]
  simp

/-- Ground-state annihilation $a\Psi_0^{\mathrm{paper}} = 0$. -/
theorem annihilateX_paperGroundState (p : ℝ × ℝ) :
    annihilateX paperGroundState p = 0 := by
  have hgs : ContDiff ℝ 1 normalizedGroundState :=
    (contDiff_hermiteProd2D 0 0).of_le le_top
  have hfun : paperGroundState = fun q ↦ (2 : ℂ) * normalizedGroundState q :=
    funext paperGroundState_eq_two_mul_normalized
  rw [hfun, annihilateX_apply, oscPartialX_const_mul 2 hgs p]
  have h0 := annihilateX_normalizedGroundState p
  simp only [annihilateX_apply] at h0
  linear_combination 2 * h0

/-- Ground-state annihilation $b\Psi_0^{\mathrm{paper}} = 0$. -/
theorem annihilateY_paperGroundState (p : ℝ × ℝ) :
    annihilateY paperGroundState p = 0 := by
  have hgs : ContDiff ℝ 1 normalizedGroundState :=
    (contDiff_hermiteProd2D 0 0).of_le le_top
  have hfun : paperGroundState = fun q ↦ (2 : ℂ) * normalizedGroundState q :=
    funext paperGroundState_eq_two_mul_normalized
  rw [hfun, annihilateY_apply, oscPartialY_const_mul 2 hgs p]
  have h0 := annihilateY_normalizedGroundState p
  simp only [annihilateY_apply] at h0
  linear_combination 2 * h0

/-- $L^2(\mathbb{R}^2)$-normalization $\iint_{\mathbb{R}^2} |\Psi_{0,0}(x,y)|^2\,dx\,dy = 1$. -/
theorem integral_normSq_normalizedGroundState :
    ∫ p : ℝ × ℝ, ‖normalizedGroundState p‖ ^ 2 = 1 := by
  have hfun : (fun p : ℝ × ℝ ↦ ‖normalizedGroundState p‖ ^ 2) =
      fun p : ℝ × ℝ ↦
        (TauCeti.hermiteFunction 0 p.1 * TauCeti.hermiteFunction 0 p.1) *
          (TauCeti.hermiteFunction 0 p.2 * TauCeti.hermiteFunction 0 p.2) := by
    ext p
    rw [normalizedGroundState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hfun, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (fun x : ℝ ↦ TauCeti.hermiteFunction 0 x * TauCeti.hermiteFunction 0 x)
      (fun y : ℝ ↦ TauCeti.hermiteFunction 0 y * TauCeti.hermiteFunction 0 y),
    TauCeti.integral_hermiteFunction_zero_mul_self, mul_one]

/-- $L^2(\mathbb{R}^2)$-norm square $\iint_{\mathbb{R}^2} |\Psi_0^{\mathrm{paper}}(x,y)|^2\,dx\,dy
= 4$ of the ground state expression printed in `toda.tex:611` Eq. (28). -/
theorem integral_normSq_paperGroundState :
    ∫ p : ℝ × ℝ, ‖paperGroundState p‖ ^ 2 = 4 := by
  have hfun : (fun p : ℝ × ℝ ↦ ‖paperGroundState p‖ ^ 2) =
      fun p : ℝ × ℝ ↦ 4 * ‖normalizedGroundState p‖ ^ 2 := by
    ext p
    rw [paperGroundState_eq_two_mul_normalized, norm_mul]
    norm_num
    ring
  rw [hfun, MeasureTheory.integral_const_mul, integral_normSq_normalizedGroundState, mul_one]

/-- Normalized excited Hermite–Gaussian eigenstate
$\Psi_{n,m}(x, y) = i^{n+m}\psi_n(x)\psi_m(y)$ for $n, m \in \mathbb{N}$. -/
def oscillatorEigenstate (n m : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.I ^ (n + m) * ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)

@[simp]
theorem oscillatorEigenstate_apply (n m : ℕ) (p : ℝ × ℝ) :
    oscillatorEigenstate n m p =
      Complex.I ^ (n + m) *
        ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) := by
  dsimp [oscillatorEigenstate]

private lemma createY_iterate_groundState (m : ℕ) :
    (createY^[m] normalizedGroundState) =
      fun p ↦ (Complex.I ^ m * (Real.sqrt (Nat.factorial m) : ℂ)) * hermiteProd2D 0 m p := by
  induction m with
  | zero =>
    ext p
    simp [normalizedGroundState, hermiteProd2D]
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    ext p
    have hm : ContDiff ℝ 1 (hermiteProd2D 0 m) := (contDiff_hermiteProd2D 0 m).of_le le_top
    rw [createY_const_mul _ hm p, createY_hermiteProd2D]
    have hfac : Real.sqrt (Nat.factorial (m + 1)) =
        Real.sqrt (Nat.factorial m) * Real.sqrt ((m : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
      push_cast
      ring
    rw [hfac, pow_succ]
    push_cast
    ring

private lemma createX_iterate_createY_iterate_groundState (n m : ℕ) :
    (createX^[n] (createY^[m] normalizedGroundState)) =
      fun p ↦
        (Complex.I ^ (n + m) *
          ((Real.sqrt (Nat.factorial n) * Real.sqrt (Nat.factorial m) : ℝ) : ℂ)) *
            hermiteProd2D n m p := by
  induction n with
  | zero =>
    simpa [zero_add] using createY_iterate_groundState m
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    ext p
    have hn : ContDiff ℝ 1 (hermiteProd2D n m) := (contDiff_hermiteProd2D n m).of_le le_top
    rw [createX_const_mul _ hn p, createX_hermiteProd2D]
    have hfac : Real.sqrt (Nat.factorial (n + 1)) =
        Real.sqrt (Nat.factorial n) * Real.sqrt ((n : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
      push_cast
      ring
    have hpow : Complex.I ^ (n + 1 + m) = Complex.I ^ (n + m) * Complex.I := by
      rw [show n + 1 + m = (n + m) + 1 by omega, pow_succ]
    rw [hfac, hpow]
    push_cast
    ring

/-- Ladder generation formula
$\Psi_{n,m}(x, y) = \frac{(a^\dagger)^n}{\sqrt{n!}}\frac{(b^\dagger)^m}{\sqrt{m!}}\Psi_{0,0}(x, y)$
relating the repeated creation operators to `oscillatorEigenstate`. -/
theorem ladder_create_groundState_eq_eigenstate (n m : ℕ) (p : ℝ × ℝ) :
    ((Real.sqrt (Nat.factorial n) * Real.sqrt (Nat.factorial m) : ℝ) : ℂ)⁻¹ *
        (createX^[n] (createY^[m] normalizedGroundState)) p =
      oscillatorEigenstate n m p := by
  rw [createX_iterate_createY_iterate_groundState, oscillatorEigenstate_apply]
  simp only [hermiteProd2D]
  have hn_pos : 0 < Real.sqrt (Nat.factorial n) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hm_pos : 0 < Real.sqrt (Nat.factorial m) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have hne : ((Real.sqrt (Nat.factorial n) * Real.sqrt (Nat.factorial m) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hn_pos hm_pos).ne'
  field_simp [hne]

/-- Decoupled anisotropic harmonic oscillator energy spectrum
$E_{n,m} = (n + \frac{1}{2})\Omega_+ + (m + \frac{1}{2})\Omega_-$. -/
def oscillatorEnergy (Ωp Ωm : ℝ) (n m : ℕ) : ℝ :=
  (n + 1 / 2) * Ωp + (m + 1 / 2) * Ωm

@[simp]
theorem oscillatorEnergy_apply (Ωp Ωm : ℝ) (n m : ℕ) :
    oscillatorEnergy Ωp Ωm n m = (n + 1 / 2) * Ωp + (m + 1 / 2) * Ωm := by
  dsimp [oscillatorEnergy]

/-- Exact eigenvalue equation $\tilde{H}\Psi_{n,m} = E_{n,m}\Psi_{n,m}$ for all
$n, m \in \mathbb{N}$ and $\Omega_+, \Omega_- \in \mathbb{R}$. -/
theorem decoupledOscillatorHam_eigenstate (Ωp Ωm : ℝ) (n m : ℕ) (p : ℝ × ℝ) :
    decoupledOscillatorHam Ωp Ωm (oscillatorEigenstate n m) p =
      (oscillatorEnergy Ωp Ωm n m : ℂ) * oscillatorEigenstate n m p := by
  have heig : oscillatorEigenstate n m = fun q ↦ Complex.I ^ (n + m) * hermiteProd2D n m q := rfl
  have h1 : ContDiff ℝ 1 (hermiteProd2D n m) := (contDiff_hermiteProd2D n m).of_le le_top
  have hpx : oscPartialX (hermiteProd2D n m) = fun q ↦
      ((deriv (TauCeti.hermiteFunction n) q.1 * TauCeti.hermiteFunction m q.2 : ℝ) : ℂ) :=
    funext (oscPartialX_hermiteProd2D n m)
  have hpy : oscPartialY (hermiteProd2D n m) = fun q ↦
      ((TauCeti.hermiteFunction n q.1 * deriv (TauCeti.hermiteFunction m) q.2 : ℝ) : ℂ) :=
    funext (oscPartialY_hermiteProd2D n m)
  have hpx_cont : ContDiff ℝ 1 (oscPartialX (hermiteProd2D n m)) :=
    contDiff_oscPartialX ((contDiff_hermiteProd2D n m).of_le le_top)
  have hpy_cont : ContDiff ℝ 1 (oscPartialY (hermiteProd2D n m)) :=
    contDiff_oscPartialY ((contDiff_hermiteProd2D n m).of_le le_top)
  have hpx_const : oscPartialX (fun q ↦ Complex.I ^ (n + m) * hermiteProd2D n m q) =
      fun q ↦ Complex.I ^ (n + m) * oscPartialX (hermiteProd2D n m) q :=
    funext fun q ↦ oscPartialX_const_mul _ h1 q
  have hpy_const : oscPartialY (fun q ↦ Complex.I ^ (n + m) * hermiteProd2D n m q) =
      fun q ↦ Complex.I ^ (n + m) * oscPartialY (hermiteProd2D n m) q :=
    funext fun q ↦ oscPartialY_const_mul _ h1 q
  have hpxx : oscPartialX (oscPartialX (hermiteProd2D n m)) p =
      ((deriv (deriv (TauCeti.hermiteFunction n)) p.1 *
        TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) := by
    rw [hpx]
    have hd : HasDerivAt (deriv (TauCeti.hermiteFunction n))
        (deriv (deriv (TauCeti.hermiteFunction n)) p.1) p.1 := by
      rw [TauCeti.deriv_deriv_hermiteFunction]
      exact TauCeti.hasDerivAt_deriv_hermiteFunction n p.1
    have hd2 : HasDerivAt
        (fun u : ℝ ↦
          ((deriv (TauCeti.hermiteFunction n) u * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ))
        ((deriv (deriv (TauCeti.hermiteFunction n)) p.1 *
          TauCeti.hermiteFunction m p.2 : ℝ) : ℂ) p.1 :=
      (hd.mul_const (TauCeti.hermiteFunction m p.2)).ofReal_comp
    simpa [oscPartialX_apply] using hd2.deriv
  have hpyy : oscPartialY (oscPartialY (hermiteProd2D n m)) p =
      ((TauCeti.hermiteFunction n p.1 *
        deriv (deriv (TauCeti.hermiteFunction m)) p.2 : ℝ) : ℂ) := by
    rw [hpy]
    have hd : HasDerivAt (deriv (TauCeti.hermiteFunction m))
        (deriv (deriv (TauCeti.hermiteFunction m)) p.2) p.2 := by
      rw [TauCeti.deriv_deriv_hermiteFunction]
      exact TauCeti.hasDerivAt_deriv_hermiteFunction m p.2
    have hd2 : HasDerivAt
        (fun v : ℝ ↦
          ((TauCeti.hermiteFunction n p.1 * deriv (TauCeti.hermiteFunction m) v : ℝ) : ℂ))
        ((TauCeti.hermiteFunction n p.1 *
          deriv (deriv (TauCeti.hermiteFunction m)) p.2 : ℝ) : ℂ) p.2 :=
      (hd.const_mul (TauCeti.hermiteFunction n p.1)).ofReal_comp
    simpa [oscPartialY_apply] using hd2.deriv
  have h1d_x :
      -(deriv (deriv (TauCeti.hermiteFunction n)) p.1 * TauCeti.hermiteFunction m p.2) +
        p.1 ^ 2 * (TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2) =
      (2 * (n : ℝ) + 1) * (TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2) := by
    linear_combination TauCeti.hermiteFunction m p.2 * TauCeti.hermiteFunction_oscillator n p.1
  have h1d_y :
      -(TauCeti.hermiteFunction n p.1 * deriv (deriv (TauCeti.hermiteFunction m)) p.2) +
        p.2 ^ 2 * (TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2) =
      (2 * (m : ℝ) + 1) * (TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2) := by
    linear_combination TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction_oscillator m p.2
  rw [decoupledOscillatorHam_apply, heig,
    hpx_const, oscPartialX_const_mul _ hpx_cont p,
    hpy_const, oscPartialY_const_mul _ hpy_cont p,
    hpxx, hpyy]
  simp only [hermiteProd2D, oscillatorEnergy_apply]
  have hterm_x :
      -(Complex.I ^ (n + m) *
          ((deriv (deriv (TauCeti.hermiteFunction n)) p.1 *
            TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)) +
        ((p.1 ^ 2 : ℝ) : ℂ) *
          (Complex.I ^ (n + m) *
            ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)) =
      Complex.I ^ (n + m) *
        (((2 * (n : ℝ) + 1) *
          (TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2) : ℝ) : ℂ) := by
    rw [← congr_arg Complex.ofReal h1d_x]
    push_cast
    ring
  have hterm_y :
      -(Complex.I ^ (n + m) *
          ((TauCeti.hermiteFunction n p.1 *
            deriv (deriv (TauCeti.hermiteFunction m)) p.2 : ℝ) : ℂ)) +
        ((p.2 ^ 2 : ℝ) : ℂ) *
          (Complex.I ^ (n + m) *
            ((TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2 : ℝ) : ℂ)) =
      Complex.I ^ (n + m) *
        (((2 * (m : ℝ) + 1) *
          (TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction m p.2) : ℝ) : ℂ) := by
    rw [← congr_arg Complex.ofReal h1d_y]
    push_cast
    ring
  rw [hterm_x, hterm_y]
  push_cast
  ring

/-- Ground-state eigenvalue equation
$\tilde{H}\Psi_{0,0} = \frac{\Omega_+ + \Omega_-}{2}\Psi_{0,0}$. -/
theorem decoupledOscillatorHam_normalizedGroundState (Ωp Ωm : ℝ) (p : ℝ × ℝ) :
    decoupledOscillatorHam Ωp Ωm normalizedGroundState p =
      (((Ωp + Ωm) / 2 : ℝ) : ℂ) * normalizedGroundState p := by
  have h0 : normalizedGroundState = oscillatorEigenstate 0 0 := by
    ext q; simp
  rw [h0, decoupledOscillatorHam_eigenstate]
  simp only [oscillatorEnergy_apply, CharP.cast_eq_zero, zero_add]
  push_cast
  ring

/-- $L^2(\mathbb{R}^2)$-normalization $\iint_{\mathbb{R}^2} |\Psi_{n,m}(x,y)|^2\,dx\,dy = 1$
for all $n, m \in \mathbb{N}$. -/
theorem integral_normSq_oscillatorEigenstate (n m : ℕ) :
    ∫ p : ℝ × ℝ, ‖oscillatorEigenstate n m p‖ ^ 2 = 1 := by
  have hfun : (fun p : ℝ × ℝ ↦ ‖oscillatorEigenstate n m p‖ ^ 2) =
      fun p : ℝ × ℝ ↦
        (TauCeti.hermiteFunction n p.1 * TauCeti.hermiteFunction n p.1) *
          (TauCeti.hermiteFunction m p.2 * TauCeti.hermiteFunction m p.2) := by
    ext p
    rw [oscillatorEigenstate_apply, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hfun, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (fun x : ℝ ↦ TauCeti.hermiteFunction n x * TauCeti.hermiteFunction n x)
      (fun y : ℝ ↦ TauCeti.hermiteFunction m y * TauCeti.hermiteFunction m y),
    TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction]
  simp

/-- $L^2(\mathbb{R}^2)$-orthonormality $\iint_{\mathbb{R}^2}
\overline{\Psi_{n_1, m_1}(x,y)}\,\Psi_{n_2, m_2}(x,y)\,dx\,dy = \delta_{n_1, n_2}\delta_{m_1, m_2}$
of the excited eigenstates. -/
theorem integral_conj_mul_oscillatorEigenstate (n₁ m₁ n₂ m₂ : ℕ) :
    ∫ p : ℝ × ℝ, starRingEnd ℂ (oscillatorEigenstate n₁ m₁ p) * oscillatorEigenstate n₂ m₂ p =
      if n₁ = n₂ ∧ m₁ = m₂ then 1 else 0 := by
  have hfun :
      (fun p : ℝ × ℝ ↦
        starRingEnd ℂ (oscillatorEigenstate n₁ m₁ p) * oscillatorEigenstate n₂ m₂ p) =
      fun p : ℝ × ℝ ↦
        ((-Complex.I) ^ (n₁ + m₁) * Complex.I ^ (n₂ + m₂)) *
          ((TauCeti.hermiteFunction n₁ p.1 * TauCeti.hermiteFunction n₂ p.1 *
            (TauCeti.hermiteFunction m₁ p.2 * TauCeti.hermiteFunction m₂ p.2) : ℝ) : ℂ) := by
    ext p
    simp only [oscillatorEigenstate_apply, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hcast :
      (∫ p : ℝ × ℝ,
        ((TauCeti.hermiteFunction n₁ p.1 * TauCeti.hermiteFunction n₂ p.1 *
          (TauCeti.hermiteFunction m₁ p.2 * TauCeti.hermiteFunction m₂ p.2) : ℝ) : ℂ)) =
      ((∫ p : ℝ × ℝ,
        (TauCeti.hermiteFunction n₁ p.1 * TauCeti.hermiteFunction n₂ p.1) *
          (TauCeti.hermiteFunction m₁ p.2 * TauCeti.hermiteFunction m₂ p.2) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hfun, MeasureTheory.integral_const_mul, hcast, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (fun x : ℝ ↦ TauCeti.hermiteFunction n₁ x * TauCeti.hermiteFunction n₂ x)
      (fun y : ℝ ↦ TauCeti.hermiteFunction m₁ y * TauCeti.hermiteFunction m₂ y),
    TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction]
  by_cases hn : n₁ = n₂ <;> by_cases hm : m₁ = m₂
  · subst hn; subst hm
    simp only [↓reduceIte, and_self, mul_one, Complex.ofReal_one]
    rw [← mul_pow]
    have hI : -Complex.I * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI, one_pow]
  · simp [hn, hm]
  · simp [hn, hm]
  · simp [hn, hm]

/-- Infinite degeneracy of the energy spectrum at the critical phase boundary $\Omega_- = 0$:
$E_{n,m} = (n + \frac{1}{2})\Omega_+$ is independent of $m \in \mathbb{N}$. -/
theorem oscillatorEnergy_critical_degenerate (Ωp : ℝ) (n m : ℕ) :
    oscillatorEnergy Ωp 0 n m = (n + 1 / 2) * Ωp := by
  simp [oscillatorEnergy_apply]

/-- Infinite degeneracy of the energy spectrum at the critical phase boundary $\Omega_- = 0$:
all excited states $(n, m_1)$ and $(n, m_2)$ share the same energy $(n + \frac{1}{2})\Omega_+$. -/
theorem oscillatorEnergy_critical_degenerate_eq (Ωp : ℝ) (n m₁ m₂ : ℕ) :
    oscillatorEnergy Ωp 0 n m₁ = oscillatorEnergy Ωp 0 n m₂ := by
  simp [oscillatorEnergy_apply]

/-- Specialization of infinite spectral degeneracy to the critical curve
$\omega^2 = \frac{4}{9}\gamma^2$ where $\Omega_-(\omega, \gamma) = 0$. -/
theorem oscillatorEnergy_critical_phase (ω γ : ℝ) (h : ω ^ 2 = (4 / 9) * γ ^ 2) (n m : ℕ) :
    oscillatorEnergy (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) n m =
      (n + 1 / 2) * eigenFreqPlus ω γ := by
  rw [(critical_phase_eigenFreq_zero ω γ h).1, oscillatorEnergy_critical_degenerate]

/-! ### 4. Phase-Space Operator Vector, Orthogonal Energy Reduction & Complex Spectrum -/

/-- Four-component phase-space operator vector
$U = (\omega_1 X, \Pi_X, \omega_2 Y, \Pi_Y)$ (`toda.tex:529`). -/
@[expose] def phaseSpaceVecOp (ω₁ ω₂ γ : ℝ) (i : Fin 4) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  match i with
  | 0 => (ω₁ : ℂ) * (p.1 : ℂ) * φ p
  | 1 => rotMagMomX γ φ p
  | 2 => (ω₂ : ℂ) * (p.2 : ℂ) * φ p
  | 3 => rotMagMomY γ φ p

@[simp]
theorem phaseSpaceVecOp_apply (ω₁ ω₂ γ : ℝ) (i : Fin 4) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    phaseSpaceVecOp ω₁ ω₂ γ i φ p =
      match i with
      | 0 => (ω₁ : ℂ) * (p.1 : ℂ) * φ p
      | 1 => rotMagMomX γ φ p
      | 2 => (ω₂ : ℂ) * (p.2 : ℂ) * φ p
      | 3 => rotMagMomY γ φ p := rfl

private lemma phaseSpaceVecOp_zero (ω₁ ω₂ γ : ℝ) (φ : ℝ × ℝ → ℂ) :
    phaseSpaceVecOp ω₁ ω₂ γ 0 φ = fun p ↦ (ω₁ : ℂ) * (p.1 : ℂ) * φ p := rfl

private lemma phaseSpaceVecOp_one (ω₁ ω₂ γ : ℝ) (φ : ℝ × ℝ → ℂ) :
    phaseSpaceVecOp ω₁ ω₂ γ 1 φ = rotMagMomX γ φ := rfl

private lemma phaseSpaceVecOp_two (ω₁ ω₂ γ : ℝ) (φ : ℝ × ℝ → ℂ) :
    phaseSpaceVecOp ω₁ ω₂ γ 2 φ = fun p ↦ (ω₂ : ℂ) * (p.2 : ℂ) * φ p := rfl

private lemma phaseSpaceVecOp_three (ω₁ ω₂ γ : ℝ) (φ : ℝ × ℝ → ℂ) :
    phaseSpaceVecOp ω₁ ω₂ γ 3 φ = rotMagMomY γ φ := rfl

private lemma rotPartialX_eq_oscPartialX (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rotPartialX φ p = oscPartialX φ p := by
  rw [rotPartialX_def, oscPartialX_apply]

private lemma rotPartialY_eq_oscPartialY (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rotPartialY φ p = oscPartialY φ p := by
  rw [rotPartialY_def, oscPartialY_apply]

/-- Quadratic phase-space decomposition $\tilde{H} = \frac{1}{2} U U^T$ (`toda.tex:530`). -/
theorem harmonicLimitHam_eq_half_sum_sq (ω γ : ℝ) (h2 : 0 ≤ omega2Sq ω γ)
    (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    harmonicLimitHam ω γ φ p =
      (1 / 2 : ℂ) *
        ∑ i : Fin 4,
          phaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ i
            (phaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ i φ) p := by
  have h1 : 0 ≤ omega1Sq ω := by rw [omega1Sq_def]; positivity
  have hs1 : ((Real.sqrt (omega1Sq ω) : ℝ) : ℂ) ^ 2 = (omega1Sq ω : ℂ) := by
    exact_mod_cast Real.sq_sqrt h1
  have hs2 : ((Real.sqrt (omega2Sq ω γ) : ℝ) : ℂ) ^ 2 = (omega2Sq ω γ : ℂ) := by
    exact_mod_cast Real.sq_sqrt h2
  rw [harmonicLimitHam_def, Fin.sum_univ_four]
  simp only [phaseSpaceVecOp_zero, phaseSpaceVecOp_one, phaseSpaceVecOp_two,
    phaseSpaceVecOp_three, Fin.isValue]
  push_cast
  linear_combination
    -((1 / 2 : ℂ) * (p.1 : ℂ) ^ 2 * φ p) * hs1 -
      ((1 / 2 : ℂ) * (p.2 : ℂ) ^ 2 * φ p) * hs2

private lemma rotMagMomX_rotMagMomY_comm (γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    rotMagMomX γ (rotMagMomY γ φ) p - rotMagMomY γ (rotMagMomX γ φ) p =
      Complex.I * ((γ / (2 * Real.sqrt 3) : ℝ) : ℂ) * φ p := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hpx : ContDiff ℝ 1 (oscPartialX φ) := contDiff_oscPartialX hφ
  have hpy : ContDiff ℝ 1 (oscPartialY φ) := contDiff_oscPartialY hφ
  have hxφ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * φ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul hφ1
  have hyφ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * φ q) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hφ1
  set c : ℂ := ((γ / (4 * Real.sqrt 3) : ℝ) : ℂ)
  have hmy : rotMagMomY γ φ = fun q ↦ -Complex.I * oscPartialY φ q - c * ((q.1 : ℂ) * φ q) := by
    ext q; rw [rotMagMomY_def, rotPartialY_eq_oscPartialY]; dsimp [c]; push_cast; ring
  have hmx : rotMagMomX γ φ = fun q ↦ -Complex.I * oscPartialX φ q + c * ((q.2 : ℂ) * φ q) := by
    ext q; rw [rotMagMomX_def, rotPartialX_eq_oscPartialX]; dsimp [c]; push_cast; ring
  have h1 : rotMagMomX γ (rotMagMomY γ φ) p =
      -Complex.I * (-Complex.I * oscPartialX (oscPartialY φ) p -
        c * (φ p + (p.1 : ℂ) * oscPartialX φ p)) +
      c * (p.2 : ℂ) * (-Complex.I * oscPartialY φ p - c * ((p.1 : ℂ) * φ p)) := by
    rw [rotMagMomX_def, rotPartialX_eq_oscPartialX, hmy,
      oscPartialX_sub (contDiff_const.mul hpy) (contDiff_const.mul hxφ) p,
      oscPartialX_const_mul (-Complex.I) hpy p,
      oscPartialX_const_mul c hxφ p,
      oscPartialX_mul_fst hφ1 p]
    dsimp [c]; push_cast; ring
  have h2 : rotMagMomY γ (rotMagMomX γ φ) p =
      -Complex.I * (-Complex.I * oscPartialY (oscPartialX φ) p +
        c * (φ p + (p.2 : ℂ) * oscPartialY φ p)) -
      c * (p.1 : ℂ) * (-Complex.I * oscPartialX φ p + c * ((p.2 : ℂ) * φ p)) := by
    rw [rotMagMomY_def, rotPartialY_eq_oscPartialY, hmx,
      oscPartialY_add (contDiff_const.mul hpx) (contDiff_const.mul hyφ) p,
      oscPartialY_const_mul (-Complex.I) hpx p,
      oscPartialY_const_mul c hyφ p,
      oscPartialY_mul_snd hφ1 p]
    dsimp [c]; push_cast; ring
  rw [h1, h2, oscPartialX_oscPartialY_eq hφ p]
  have hc2 : ((γ / (2 * Real.sqrt 3) : ℝ) : ℂ) = 2 * c := by dsimp [c]; push_cast; ring
  rw [hc2]; ring

/-- Canonical phase-space commutation relations $[U_i, U_j]\varphi = i M_{ij}\varphi$ on
$C^2(\mathbb{R}^2, \mathbb{C})$ (`toda.tex:531`). -/
theorem phaseSpaceVecOp_comm_eq_matrix (ω₁ ω₂ γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin 4) (p : ℝ × ℝ) :
    phaseSpaceVecOp ω₁ ω₂ γ i (phaseSpaceVecOp ω₁ ω₂ γ j φ) p -
        phaseSpaceVecOp ω₁ ω₂ γ j (phaseSpaceVecOp ω₁ ω₂ γ i φ) p =
      Complex.I * ((phaseSpaceCommMatrix ω₁ ω₂ γ i j : ℝ) : ℂ) * φ p := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have h01 : (ω₁ : ℂ) * (p.1 : ℂ) * rotMagMomX γ φ p -
      rotMagMomX γ (fun q ↦ (ω₁ : ℂ) * (q.1 : ℂ) * φ q) p =
      Complex.I * (ω₁ : ℂ) * φ p := by
    have hfun : (fun q : ℝ × ℝ ↦ (ω₁ : ℂ) * (q.1 : ℂ) * φ q) =
        fun q ↦ (ω₁ : ℂ) * ((q.1 : ℂ) * φ q) := funext fun q ↦ by ring
    have hxφ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * φ q) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul hφ1
    simp only [hfun, rotMagMomX_def, rotPartialX_eq_oscPartialX,
      oscPartialX_const_mul (ω₁ : ℂ) hxφ p, oscPartialX_mul_fst hφ1 p]
    ring
  have h03 : (ω₁ : ℂ) * (p.1 : ℂ) * rotMagMomY γ φ p -
      rotMagMomY γ (fun q ↦ (ω₁ : ℂ) * (q.1 : ℂ) * φ q) p = 0 := by
    have hd : oscPartialY (fun q ↦ (ω₁ : ℂ) * (q.1 : ℂ) * φ q) p =
        ((ω₁ : ℂ) * (p.1 : ℂ)) * oscPartialY φ p := by
      have hconst := oscPartialY_const_mul ((ω₁ : ℂ) * (p.1 : ℂ)) hφ1 p
      rw [oscPartialY_apply]
      have hslice : (fun v : ℝ ↦ (ω₁ : ℂ) * (p.1 : ℂ) * φ (p.1, v)) =
          fun v ↦ ((ω₁ : ℂ) * (p.1 : ℂ)) * φ (p.1, v) := funext fun v ↦ by ring
      rw [hslice]; simp only [oscPartialY_apply] at hconst; exact hconst
    simp only [rotMagMomY_def, rotPartialY_eq_oscPartialY, hd]; ring
  have h12 : rotMagMomX γ (fun q ↦ (ω₂ : ℂ) * (q.2 : ℂ) * φ q) p -
      (ω₂ : ℂ) * (p.2 : ℂ) * rotMagMomX γ φ p = 0 := by
    have hd : oscPartialX (fun q ↦ (ω₂ : ℂ) * (q.2 : ℂ) * φ q) p =
        ((ω₂ : ℂ) * (p.2 : ℂ)) * oscPartialX φ p := by
      have hconst := oscPartialX_const_mul ((ω₂ : ℂ) * (p.2 : ℂ)) hφ1 p
      rw [oscPartialX_apply]
      have hslice : (fun u : ℝ ↦ (ω₂ : ℂ) * (p.2 : ℂ) * φ (u, p.2)) =
          fun u ↦ ((ω₂ : ℂ) * (p.2 : ℂ)) * φ (u, p.2) := funext fun u ↦ by ring
      rw [hslice]; simp only [oscPartialX_apply] at hconst; exact hconst
    simp only [rotMagMomX_def, rotPartialX_eq_oscPartialX, hd]; ring
  have h23 : (ω₂ : ℂ) * (p.2 : ℂ) * rotMagMomY γ φ p -
      rotMagMomY γ (fun q ↦ (ω₂ : ℂ) * (q.2 : ℂ) * φ q) p =
      Complex.I * (ω₂ : ℂ) * φ p := by
    have hfun : (fun q : ℝ × ℝ ↦ (ω₂ : ℂ) * (q.2 : ℂ) * φ q) =
        fun q ↦ (ω₂ : ℂ) * ((q.2 : ℂ) * φ q) := funext fun q ↦ by ring
    have hyφ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * φ q) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hφ1
    simp only [hfun, rotMagMomY_def, rotPartialY_eq_oscPartialY,
      oscPartialY_const_mul (ω₂ : ℂ) hyφ p, oscPartialY_mul_snd hφ1 p]
    ring
  fin_cases i <;> fin_cases j <;>
    simp only [phaseSpaceVecOp_zero, phaseSpaceVecOp_one, phaseSpaceVecOp_two,
      phaseSpaceVecOp_three, phaseSpaceCommMatrix_apply,
      Fin.reduceFinMk, Fin.isValue, Complex.ofReal_zero, Complex.ofReal_neg,
      mul_zero, zero_mul, sub_self]
  · exact h01
  · ring
  · exact h03
  · linear_combination -h01
  · exact h12
  · exact rotMagMomX_rotMagMomY_comm γ hφ p
  · ring
  · linear_combination -h12
  · exact h23
  · linear_combination -h03
  · linear_combination -rotMagMomX_rotMagMomY_comm γ hφ p
  · linear_combination -h23

/-- Orthogonal energy preservation and canonical decoupling
$\frac{1}{2} U^T U = \frac{\Omega_+}{2}(x^2 + p_x^2) + \frac{\Omega_-}{2}(y^2 + p_y^2)$
under $v = O^T u$ and $w = D v$ for any $O \in O(4)$ and $\Omega_+, \Omega_- > 0$. -/
theorem orthogonal_blockDiag_quadratic_energy (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) (u : Fin 4 → ℝ) :
    let v := Oᵀ.mulVec u
    let w := canonicalRescale Ωp Ωm v
    (1 / 2 : ℝ) * ∑ i : Fin 4, u i ^ 2 =
      (Ωp / 2) * (w 0 ^ 2 + w 1 ^ 2) + (Ωm / 2) * (w 2 ^ 2 + w 3 ^ 2) := by
  dsimp only
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hentry : ∀ j k : Fin 4, ∑ i : Fin 4, O j i * O k i = if j = k then 1 else 0 := by
    intro j k
    have h := congr_fun (congr_fun hO' j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hnorm : ∑ i : Fin 4, (Oᵀ.mulVec u i) ^ 2 = ∑ i : Fin 4, u i ^ 2 := by
    have hswap :
        (∑ i : Fin 4, (Oᵀ.mulVec u i) ^ 2) =
          ∑ j : Fin 4, ∑ k : Fin 4, u j * u k * ∑ i : Fin 4, O j i * O k i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    rw [hswap]
    simp only [hentry, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      (by decide : (0 : Fin 4) ≠ 1), (by decide : (0 : Fin 4) ≠ 2),
      (by decide : (0 : Fin 4) ≠ 3), (by decide : (1 : Fin 4) ≠ 0),
      (by decide : (1 : Fin 4) ≠ 2), (by decide : (1 : Fin 4) ≠ 3),
      (by decide : (2 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 1),
      (by decide : (2 : Fin 4) ≠ 3), (by decide : (3 : Fin 4) ≠ 0),
      (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]
    ring
  rw [← hnorm, Fin.sum_univ_four]
  simpa [canonicalRescale] using canonicalRescale_quadratic_energy Ωp Ωm hΩp hΩm (Oᵀ.mulVec u)

/-- Complexified normal-mode energy spectrum
$E_{n,m} = (n + \frac{1}{2})\Omega_+ + (m + \frac{1}{2})\sqrt{\Omega_-^2}$ extending across both
the unbroken ($\Omega_-^2 > 0$) and broken ($\Omega_-^2 < 0$) $\mathcal{PT}$-symmetric phases
(`toda.tex:522-524`, `toda.tex:623-624`). -/
@[expose] def complexOscillatorEnergy (ω γ : ℝ) (n m : ℕ) : ℂ :=
  (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * (eigenFreqPlus ω γ : ℂ) +
    (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.sqrt (eigenFreqMinusSq ω γ)

@[simp]
theorem complexOscillatorEnergy_apply (ω γ : ℝ) (n m : ℕ) :
    complexOscillatorEnergy ω γ n m =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * (eigenFreqPlus ω γ : ℂ) +
        (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.sqrt (eigenFreqMinusSq ω γ) := rfl

/-- In the unbroken $\mathcal{PT}$-symmetric phase ($\omega^2 > \frac{4}{9}\gamma^2$), all
normal-mode eigenvalues $E_{n,m}$ are strictly real (`toda.tex:522-524`, `toda.tex:623-624`). -/
theorem complexOscillatorEnergy_im_eq_zero_of_unbroken (ω γ : ℝ) (h : (4 / 9) * γ ^ 2 < ω ^ 2)
    (n m : ℕ) :
    (complexOscillatorEnergy ω γ n m).im = 0 := by
  have hm_pos : 0 < Real.sqrt (eigenFreqMinusSq ω γ) := by
    simpa [eigenFreqMinus_def] using (unbroken_phase_eigenFreq_pos ω γ h).1
  have hm_sq_nonneg : 0 ≤ eigenFreqMinusSq ω γ := (Real.sqrt_pos.mp hm_pos).le
  rw [complexOscillatorEnergy_apply, Complex.sqrt_eq_real_add_ite]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.I_re, Complex.I_im, mul_one, mul_zero, le_refl, ↓reduceIte,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm_sq_nonneg, sub_self, zero_div,
    Real.sqrt_zero]

/-- In the broken $\mathcal{PT}$-symmetric phase ($0 < \omega^2 < \frac{4}{9}\gamma^2$),
$\Omega_-^2 < 0$ renders every eigenvalue $E_{n,m}$ genuinely complex with strictly positive
imaginary part (`toda.tex:522-524`, `toda.tex:623-624`). -/
theorem complexOscillatorEnergy_im_pos_of_broken (ω γ : ℝ) (hpos : 0 < ω ^ 2)
    (h : ω ^ 2 < (4 / 9) * γ ^ 2) (n m : ℕ) :
    0 < (complexOscillatorEnergy ω γ n m).im := by
  have hm_sq_neg : eigenFreqMinusSq ω γ < 0 :=
    (broken_phase_eigenFreqSq_neg ω γ hpos h).1
  rw [complexOscillatorEnergy_apply, Complex.sqrt_eq_real_add_ite]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, zero_add, Complex.I_re, Complex.I_im, mul_one, mul_zero, le_refl, ↓reduceIte,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hm_sq_neg]
  have hsub : (-eigenFreqMinusSq ω γ - eigenFreqMinusSq ω γ) / 2 = -eigenFreqMinusSq ω γ := by ring
  rw [hsub]
  have hm_half : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
  have hrad : 0 < Real.sqrt (-eigenFreqMinusSq ω γ) := Real.sqrt_pos.mpr (neg_pos.mpr hm_sq_neg)
  exact mul_pos hm_half hrad

end Papers.arxiv_2310_20217
