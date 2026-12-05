module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, Azin Shahiri, "The tilted
   CHSH games: an operator algebraic classification", arXiv:2302.08475 (v1),
   https://arxiv.org/abs/2302.08475. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quantum Value and Phase Separation of the Tilted CHSH Games

This module formalizes Section 3 (`Quantum-value.tex`, `\label{sec:QUANTUM-VALUE}`) and the
Appendix (`Optimisation.tex`) of Alexander Frei and Azin Shahiri, *The tilted CHSH games: an
operator algebraic classification*, `arXiv:2302.08475v1`, verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2302.08475».pauliU`, `Papers.«arxiv-2302.08475».pauliV`: canonical Pauli
  generators on `[-1, 1]` satisfying $U(s)^2 = V(s)^2 = 1$ and $\{U(s), V(s)\} = 2s \cdot 1$.
- `Papers.«arxiv-2302.08475».tiltedCHSHFiber`,
  `Papers.«arxiv-2302.08475».tiltedCHSHContinuous`: the tilted CHSH bias operator
  $\alpha\,u \otimes (u + v) + v \otimes (u - v) + 2\beta\,u \otimes 1$ on $[-1, 1]^2$.
- `Papers.«arxiv-2302.08475».spectrum_tiltedCHSHFiber_neg`,
  `Papers.«arxiv-2302.08475».norm_tiltedCHSHContinuous_neg_alpha`,
  `Papers.«arxiv-2302.08475».norm_tiltedCHSHContinuous_neg_beta`: spectrum reflection and
  parameter sign symmetries.
- `Papers.«arxiv-2302.08475».norm_pauli_triple_add_one`: operator norm identity
  $\|a u + b v + c w + d \cdot 1\| = \sqrt{a^2 + b^2 + c^2} + |d|$ for mutually anticommuting
  self-adjoint involutions $u, v, w$.
- `Papers.«arxiv-2302.08475».norm_tiltedCHSHFiber_sq`: exact squared operator norm of each fiber.
- `Papers.«arxiv-2302.08475».tiltedCHSH_quantumValue`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_localValue_one`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_localValue_alpha`,
  `Papers.«arxiv-2302.08475».valid_sBob_range_iff`,
  `Papers.«arxiv-2302.08475».localValue_one_le_quantumValue_iff`,
  `Papers.«arxiv-2302.08475».localValue_alpha_le_quantumValue`,
  `Papers.«arxiv-2302.08475».localValue_alpha_eq_quantumValue_iff`: Theorem
  `THEOREM:TILTED:QUANTUM-VALUE` and phase-separation equivalences.
- `Papers.«arxiv-2302.08475».tiltedCHSH_global_sup_norm_sq`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_unique_optimal_anticommutation`,
  `Papers.«arxiv-2302.08475».tiltedCHSH_not_inv_alpha_symmetric`: Appendix supremum optimization,
  uniqueness of the optimal anticommutation parameters in the strict quantum region, and failure
  of $\alpha \mapsto \alpha^{-1}$ norm symmetry.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_08475

open Complex Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator Pointwise

/-! ### Section 1: Canonical Pauli Generators on `[-1, 1]` -/

private lemma one_sub_sq_nonneg (s : Set.Icc (-1 : ℝ) 1) : 0 ≤ 1 - (s : ℝ) ^ 2 := by
  nlinarith [s.2.1, s.2.2]

private lemma dotProduct_fin3 (x y : Fin 3 → ℝ) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma pauli_mul_self_of_unit {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) :
    TauCeti.pauli x * TauCeti.pauli x = 1 := by
  rw [TauCeti.pauli_mul_self, hx, Complex.ofReal_one, one_smul]

private lemma pauli_anticomm_of_orth {x y : Fin 3 → ℝ} (hxy : x ⬝ᵥ y = 0) :
    TauCeti.pauli x * TauCeti.pauli y + TauCeti.pauli y * TauCeti.pauli x = 0 := by
  rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, dotProduct_comm y x, hxy, ← cross_anticomm,
    map_neg]
  simp

private lemma pauli_conj_of_unit {r x : Fin 3 → ℝ} (hr : r ⬝ᵥ r = 1) :
    TauCeti.pauli r * TauCeti.pauli x * TauCeti.pauli r =
      ((2 * (r ⬝ᵥ x) : ℝ) : ℂ) • TauCeti.pauli r - TauCeti.pauli x := by
  have h1 : TauCeti.pauli r * TauCeti.pauli x + TauCeti.pauli x * TauCeti.pauli r =
      ((2 * (r ⬝ᵥ x) : ℝ) : ℂ) • 1 := by
    rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, dotProduct_comm x r, ← cross_anticomm,
      map_neg]
    push_cast
    module
  calc TauCeti.pauli r * TauCeti.pauli x * TauCeti.pauli r
      = (TauCeti.pauli r * TauCeti.pauli x + TauCeti.pauli x * TauCeti.pauli r) *
          TauCeti.pauli r - TauCeti.pauli x * (TauCeti.pauli r * TauCeti.pauli r) := by
          noncomm_ring
    _ = ((2 * (r ⬝ᵥ x) : ℝ) : ℂ) • TauCeti.pauli r - TauCeti.pauli x := by
          rw [h1, pauli_mul_self_of_unit hr, smul_mul_assoc, one_mul, mul_one]

/-- First canonical Pauli generator $U(s) = Z$ on `[-1, 1]`. -/
def pauliU : Set.Icc (-1 : ℝ) 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ ↦ TauCeti.pauli ![0, 0, 1]

/-- Second canonical Pauli generator $V(s) = \sqrt{1 - s^2}\,X + s\,Z$ on `[-1, 1]`. -/
def pauliV (s : Set.Icc (-1 : ℝ) 1) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![Real.sqrt (1 - (s : ℝ) ^ 2), 0, (s : ℝ)]

lemma pauliU_eq (s : Set.Icc (-1 : ℝ) 1) : pauliU s = TauCeti.pauli ![0, 0, 1] := rfl

lemma pauliV_eq (s : Set.Icc (-1 : ℝ) 1) :
    pauliV s = TauCeti.pauli ![Real.sqrt (1 - (s : ℝ) ^ 2), 0, (s : ℝ)] := rfl

lemma pauliU_sq (s : Set.Icc (-1 : ℝ) 1) : pauliU s * pauliU s = 1 :=
  pauli_mul_self_of_unit (by rw [dotProduct_fin3]; norm_num)

lemma pauliV_sq (s : Set.Icc (-1 : ℝ) 1) : pauliV s * pauliV s = 1 := by
  refine pauli_mul_self_of_unit ?_
  rw [dotProduct_fin3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, add_zero]
  rw [Real.mul_self_sqrt (one_sub_sq_nonneg s)]
  ring

lemma pauliU_hermitian (s : Set.Icc (-1 : ℝ) 1) : (pauliU s).IsHermitian :=
  TauCeti.isHermitian_pauli _

lemma pauliV_hermitian (s : Set.Icc (-1 : ℝ) 1) : (pauliV s).IsHermitian :=
  TauCeti.isHermitian_pauli _

lemma pauliU_anticomm_pauliV (s : Set.Icc (-1 : ℝ) 1) :
    pauliU s * pauliV s + pauliV s * pauliU s =
      ((2 * (s : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  dsimp [pauliU, pauliV]
  rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, dotProduct_comm _ ![0, 0, 1],
    ← cross_anticomm, map_neg]
  have hdot : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![Real.sqrt (1 - (s : ℝ) ^ 2), 0, (s : ℝ)] = (s : ℝ) := by
    rw [dotProduct_fin3]; simp
  rw [hdot]; module

lemma continuous_pauliU : Continuous pauliU := continuous_const

lemma continuous_pauliV : Continuous pauliV := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [pauliV, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    fun_prop

lemma pauliV_one : pauliV ⟨1, by norm_num⟩ = pauliU ⟨1, by norm_num⟩ := by
  simp [pauliU, pauliV]

lemma pauliV_neg_one : pauliV ⟨-1, by norm_num⟩ = -pauliU ⟨-1, by norm_num⟩ := by
  have hv : (![Real.sqrt (1 - (-1 : ℝ) ^ 2), 0, (-1 : ℝ)] : Fin 3 → ℝ) = -![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  dsimp [pauliU, pauliV]; rw [hv, map_neg]

/-! ### Section 2: Tilted CHSH Fiber Operator and Continuous Family -/

/-- The tilted CHSH bias operator (`Quantum-value.tex`, Eq. (1)) at anticommutation parameters
`(sA, sB) ∈ [-1, 1]^2`:
$\alpha\,U(s_A) \otimes (U(s_B) + V(s_B)) + V(s_A) \otimes (U(s_B) - V(s_B))
+ 2\beta\,U(s_A) \otimes 1$. -/
def tiltedCHSHFiber (α β : ℝ) (sA sB : Set.Icc (-1 : ℝ) 1) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (α : ℂ) • (pauliU sA ⊗ₖ (pauliU sB + pauliV sB)) +
    (pauliV sA ⊗ₖ (pauliU sB - pauliV sB)) +
    ((2 * β : ℝ) : ℂ) • (pauliU sA ⊗ₖ 1)

lemma tiltedCHSHFiber_eq (α β : ℝ) (sA sB : Set.Icc (-1 : ℝ) 1) :
    tiltedCHSHFiber α β sA sB =
      (α : ℂ) • (pauliU sA ⊗ₖ (pauliU sB + pauliV sB)) +
        (pauliV sA ⊗ₖ (pauliU sB - pauliV sB)) +
        ((2 * β : ℝ) : ℂ) • (pauliU sA ⊗ₖ 1) := rfl

/-- The tilted CHSH bias element in `C([-1, 1] × [-1, 1], M_2(ℂ) ⊗ M_2(ℂ))`. -/
def tiltedCHSHContinuous (α β : ℝ) :
    C(Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) where
  toFun p := tiltedCHSHFiber α β p.1 p.2
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
    have huA : Continuous fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ pauliU p.1 i₁ j₁ :=
      (continuous_apply j₁).comp
        ((continuous_apply i₁).comp (continuous_pauliU.comp continuous_fst))
    have hvA : Continuous fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ pauliV p.1 i₁ j₁ :=
      (continuous_apply j₁).comp
        ((continuous_apply i₁).comp (continuous_pauliV.comp continuous_fst))
    have huB : Continuous fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ pauliU p.2 i₂ j₂ :=
      (continuous_apply j₂).comp
        ((continuous_apply i₂).comp (continuous_pauliU.comp continuous_snd))
    have hvB : Continuous fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ pauliV p.2 i₂ j₂ :=
      (continuous_apply j₂).comp
        ((continuous_apply i₂).comp (continuous_pauliV.comp continuous_snd))
    change Continuous fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      (α : ℂ) * (pauliU p.1 i₁ j₁ * (pauliU p.2 i₂ j₂ + pauliV p.2 i₂ j₂)) +
        pauliV p.1 i₁ j₁ * (pauliU p.2 i₂ j₂ - pauliV p.2 i₂ j₂) +
        ((2 * β : ℝ) : ℂ) * (pauliU p.1 i₁ j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂)
    fun_prop

@[simp]
lemma tiltedCHSHContinuous_apply (α β : ℝ) (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    tiltedCHSHContinuous α β p = tiltedCHSHFiber α β p.1 p.2 := rfl

private lemma star_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]

private lemma neg_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kronecker_neg (A B : Matrix (Fin 2) (Fin 2) ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kronecker_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_assoc]

private lemma kronecker_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_left_comm]

private lemma star_pauli (x : Fin 3 → ℝ) : star (TauCeti.pauli x) = TauCeti.pauli x :=
  TauCeti.isHermitian_pauli x

lemma isHermitian_tiltedCHSHFiber (α β : ℝ) (sA sB : Set.Icc (-1 : ℝ) 1) :
    (tiltedCHSHFiber α β sA sB).IsHermitian := by
  change star (tiltedCHSHFiber α β sA sB) = tiltedCHSHFiber α β sA sB
  have h1 : star (pauliU sA) = pauliU sA := pauliU_hermitian sA
  have h2 : star (pauliV sA) = pauliV sA := pauliV_hermitian sA
  have h3 : star (pauliU sB) = pauliU sB := pauliU_hermitian sB
  have h4 : star (pauliV sB) = pauliV sB := pauliV_hermitian sB
  simp only [tiltedCHSHFiber, star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_kronecker, star_sub, star_one, h1, h2, h3, h4]

/-! ### Section 3: Spectrum Symmetry -/

/-- Spectrum reflection symmetry (`Quantum-value.tex`, line 22): conjugating Alice's generators
by $Y$ negates `tiltedCHSHFiber α β sA sB`, so its spectrum is symmetric about `0`. -/
theorem spectrum_tiltedCHSHFiber_neg (α β : ℝ) (sA sB : Set.Icc (-1 : ℝ) 1) :
    spectrum ℂ (tiltedCHSHFiber α β sA sB) = -spectrum ℂ (tiltedCHSHFiber α β sA sB) := by
  let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    TauCeti.pauli ![0, 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hW_sq : W * W = 1 := by
    dsimp [W]
    rw [← Matrix.mul_kronecker_mul, pauli_mul_self_of_unit (by rw [dotProduct_fin3]; norm_num),
      one_mul, Matrix.one_kronecker_one]
  have hYU : TauCeti.pauli ![0, 1, 0] * pauliU sA * TauCeti.pauli ![0, 1, 0] = -pauliU sA := by
    have hr : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by rw [dotProduct_fin3]; norm_num
    dsimp [pauliU]; rw [pauli_conj_of_unit hr]
    have hdot : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by rw [dotProduct_fin3]; simp
    rw [hdot]; simp
  have hYV : TauCeti.pauli ![0, 1, 0] * pauliV sA * TauCeti.pauli ![0, 1, 0] = -pauliV sA := by
    have hr : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by rw [dotProduct_fin3]; norm_num
    dsimp [pauliV]; rw [pauli_conj_of_unit hr]
    have hdot : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![Real.sqrt (1 - (sA : ℝ) ^ 2), 0, (sA : ℝ)] = 0 := by
      rw [dotProduct_fin3]; simp
    rw [hdot]; simp
  have hconj : W * tiltedCHSHFiber α β sA sB * W = -tiltedCHSHFiber α β sA sB := by
    dsimp [W, tiltedCHSHFiber]
    rw [mul_add, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hYU, hYV]
    simp only [one_mul, mul_one, neg_kronecker, smul_neg]; module
  let φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ≃ₐ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    { toFun := fun M ↦ W * M * W
      invFun := fun M ↦ W * M * W
      left_inv := fun M ↦ by
        dsimp only; rw [← mul_assoc, ← mul_assoc, hW_sq, one_mul, mul_assoc, hW_sq, mul_one]
      right_inv := fun M ↦ by
        dsimp only; rw [← mul_assoc, ← mul_assoc, hW_sq, one_mul, mul_assoc, hW_sq, mul_one]
      map_mul' := fun M N ↦ by
        simp only [mul_assoc]; rw [← mul_assoc W W, hW_sq, one_mul]
      map_add' := fun _ _ ↦ by noncomm_ring
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hW_sq] }
  have hspec := AlgEquiv.spectrum_eq φ (tiltedCHSHFiber α β sA sB)
  change spectrum ℂ (W * tiltedCHSHFiber α β sA sB * W) = _ at hspec
  rw [hconj, ← spectrum.neg_eq] at hspec
  exact hspec.symm

/-! ### Section 4: Anticommuting Pauli Triple Norm Identity -/

private lemma trace_eq_zero_of_anticomm_involution {n : Type*} [Fintype n] [DecidableEq n]
    {u v : Matrix n n ℂ} (hv : v * v = 1) (huv : u * v + v * u = 0) :
    u.trace = 0 := by
  have hneg : u * v = -(v * u) := eq_neg_of_add_eq_zero_left huv
  have htr : u.trace = -u.trace := by
    calc u.trace = (u * (v * v)).trace := by rw [hv, mul_one]
      _ = ((u * v) * v).trace := by rw [mul_assoc]
      _ = (v * (u * v)).trace := Matrix.trace_mul_comm _ _
      _ = (v * (-(v * u))).trace := by rw [hneg]
      _ = -((v * v) * u).trace := by rw [mul_neg, ← mul_assoc, Matrix.trace_neg]
      _ = -u.trace := by rw [hv, one_mul]
  linear_combination htr / 2

/-- Anticommuting Pauli triple norm identity (`Quantum-value.tex`, line 273): for mutually
anticommuting self-adjoint involutions $u, v, w \in M_n(\mathbb{C})$ ($n$ nonempty) and
$a, b, c, d \in \mathbb{R}$,
$\|a u + b v + c w + d \cdot 1\| = \sqrt{a^2 + b^2 + c^2} + |d|$. -/
theorem norm_pauli_triple_add_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {u v w : Matrix n n ℂ}
    (hu_sa : u.IsHermitian) (hv_sa : v.IsHermitian) (hw_sa : w.IsHermitian)
    (hu_sq : u * u = 1) (hv_sq : v * v = 1) (hw_sq : w * w = 1)
    (huv : u * v + v * u = 0) (huw : u * w + w * u = 0) (hvw : v * w + w * v = 0)
    (a b c d : ℝ) :
    ‖(a : ℂ) • u + (b : ℂ) • v + (c : ℂ) • w + (d : ℂ) • (1 : Matrix n n ℂ)‖ =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) + |d| := by
  let P : Matrix n n ℂ := (a : ℂ) • u + (b : ℂ) • v + (c : ℂ) • w
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  change ‖P + (d : ℂ) • (1 : Matrix n n ℂ)‖ = r + |d|
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hP_sa : star P = P := by
    have h1 : star u = u := hu_sa; have h2 : star v = v := hv_sa; have h3 : star w = w := hw_sa
    simp only [P, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, h1, h2, h3]
  have hP_sq : P * P = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    dsimp [P]
    calc ((a : ℂ) • u + (b : ℂ) • v + (c : ℂ) • w) *
          ((a : ℂ) • u + (b : ℂ) • v + (c : ℂ) • w)
        = ((a : ℂ) ^ 2) • (u * u) + ((b : ℂ) ^ 2) • (v * v) + ((c : ℂ) ^ 2) • (w * w) +
            ((a : ℂ) * (b : ℂ)) • (u * v + v * u) +
            ((a : ℂ) * (c : ℂ)) • (u * w + w * u) +
            ((b : ℂ) * (c : ℂ)) • (v * w + w * v) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
      _ = ((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
            rw [hu_sq, hv_sq, hw_sq, huv, huw, hvw]; push_cast; module
      _ = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by rw [hr_sq]
  have hP_norm : ‖P‖ = r := by
    have hsq : ‖P‖ ^ 2 = r ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hP_sa, hP_sq, norm_smul, norm_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    nlinarith [norm_nonneg P]
  refine le_antisymm ?_ ?_
  · calc ‖P + (d : ℂ) • (1 : Matrix n n ℂ)‖
        ≤ ‖P‖ + ‖(d : ℂ) • (1 : Matrix n n ℂ)‖ := norm_add_le _ _
      _ = r + |d| := by
            rw [hP_norm, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · by_cases hr0 : r = 0
    · have hP0 : P = 0 := norm_eq_zero.mp (hP_norm.trans hr0)
      rw [hP0, zero_add, hr0, zero_add, norm_smul, norm_one, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      let s : ℝ := if 0 ≤ d then 1 else -1
      have hsd : s * d = |d| := by
        dsimp [s]; split_ifs with hd
        · rw [one_mul, abs_of_nonneg hd]
        · rw [neg_one_mul, abs_of_neg (not_le.mp hd)]
      have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hsid : s * |d| = d := by
        calc s * |d| = s * (s * d) := by rw [hsd]
          _ = s ^ 2 * d := by ring
          _ = d := by rw [hs2, one_mul]
      let E : Matrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix n n ℂ) + ((s / r : ℝ) : ℂ) • P)
      have hTE : (P + (d : ℂ) • (1 : Matrix n n ℂ)) * E =
          ((s * (r + |d|) : ℝ) : ℂ) • E := by
        have hinner : (P + (d : ℂ) • (1 : Matrix n n ℂ)) *
            ((1 : Matrix n n ℂ) + ((s / r : ℝ) : ℂ) • P) =
            ((s * (r + |d|) : ℝ) : ℂ) • ((1 : Matrix n n ℂ) + ((s / r : ℝ) : ℂ) • P) := by
          have hc1 : ((s / r : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) + (d : ℂ) =
              ((s * (r + |d|) : ℝ) : ℂ) := by
            have hreal : s / r * r ^ 2 + d = s * (r + |d|) := by
              field_simp [hr0]; linear_combination -hsid
            exact_mod_cast hreal
          have hc2 : (1 : ℂ) + (d : ℂ) * ((s / r : ℝ) : ℂ) =
              ((s * (r + |d|) : ℝ) : ℂ) * ((s / r : ℝ) : ℂ) := by
            have hreal : 1 + d * (s / r) = (s * (r + |d|)) * (s / r) := by
              apply mul_right_cancel₀ hr0
              calc (1 + d * (s / r)) * r = r + s * d * (r / r) := by ring
                _ = r + s * d := by rw [div_self hr0, mul_one]
                _ = s ^ 2 * (r + |d|) := by rw [hs2, hsd]; ring
                _ = s ^ 2 * (r + |d|) * (r / r) := by rw [div_self hr0, mul_one]
                _ = (s * (r + |d|)) * (s / r) * r := by ring
            exact_mod_cast hreal
          calc (P + (d : ℂ) • (1 : Matrix n n ℂ)) *
                ((1 : Matrix n n ℂ) + ((s / r : ℝ) : ℂ) • P)
              = P * 1 + ((d : ℂ) • (1 : Matrix n n ℂ)) * 1 +
                  P * (((s / r : ℝ) : ℂ) • P) +
                  ((d : ℂ) • (1 : Matrix n n ℂ)) * (((s / r : ℝ) : ℂ) • P) := by
                  simp only [mul_add, add_mul, add_assoc]
            _ = P + (((s / r : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) • (1 : Matrix n n ℂ) +
                  (d : ℂ) • (1 : Matrix n n ℂ) + ((d : ℂ) * ((s / r : ℝ) : ℂ)) • P := by
                  simp only [mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hP_sq, smul_smul]
                  rw [mul_comm ((s / r : ℝ) : ℂ) (d : ℂ)]
                  abel_nf
            _ = ((1 : ℂ) + (d : ℂ) * ((s / r : ℝ) : ℂ)) • P +
                  (((s / r : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) + (d : ℂ)) • (1 : Matrix n n ℂ) := by
                  module
            _ = (((s * (r + |d|) : ℝ) : ℂ) * ((s / r : ℝ) : ℂ)) • P +
                  ((s * (r + |d|) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by rw [hc1, hc2]
            _ = ((s * (r + |d|) : ℝ) : ℂ) • ((1 : Matrix n n ℂ) + ((s / r : ℝ) : ℂ) • P) := by
                  module
        calc (P + (d : ℂ) • (1 : Matrix n n ℂ)) * E
            = ((1 / 2 : ℝ) : ℂ) • ((P + (d : ℂ) • (1 : Matrix n n ℂ)) *
                ((1 : Matrix n n ℂ) + ((s / r : ℝ) : ℂ) • P)) := mul_smul_comm _ _ _
          _ = ((1 / 2 : ℝ) : ℂ) • (((s * (r + |d|) : ℝ) : ℂ) •
                ((1 : Matrix n n ℂ) + ((s / r : ℝ) : ℂ) • P)) := by rw [hinner]
          _ = ((s * (r + |d|) : ℝ) : ℂ) • E := by
                dsimp [E]; rw [smul_smul, mul_comm, ← smul_smul]
      have htrP : P.trace = 0 := by
        dsimp [P]
        rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_smul, trace_eq_zero_of_anticomm_involution hv_sq huv,
          trace_eq_zero_of_anticomm_involution hw_sq hvw,
          trace_eq_zero_of_anticomm_involution hv_sq (by rw [add_comm]; exact hvw)]
        simp
      have hE_ne : E ≠ 0 := by
        intro hE0
        have htr := congrArg Matrix.trace hE0
        dsimp [E] at htr
        rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htrP, Matrix.trace_one,
          Matrix.trace_zero, smul_zero, add_zero, Complex.real_smul] at htr
        norm_num [Fintype.card_ne_zero] at htr
      have hE_norm_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE_ne
      have habs_s : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hmul : (r + |d|) * ‖E‖ ≤ ‖P + (d : ℂ) • (1 : Matrix n n ℂ)‖ * ‖E‖ := by
        calc (r + |d|) * ‖E‖
            = ‖((s * (r + |d|) : ℝ) : ℂ) • E‖ := by
                have hnn : 0 ≤ r + |d| := add_nonneg hr_nonneg (abs_nonneg d)
                rw [norm_smul ((s * (r + |d|) : ℝ) : ℂ) E, Complex.norm_real, Real.norm_eq_abs,
                  abs_mul, habs_s, one_mul, abs_of_nonneg hnn]
          _ = ‖(P + (d : ℂ) • (1 : Matrix n n ℂ)) * E‖ := by rw [hTE]
          _ ≤ ‖P + (d : ℂ) • (1 : Matrix n n ℂ)‖ * ‖E‖ := norm_mul_le _ _
      exact le_of_mul_le_mul_right hmul hE_norm_pos

/-! ### Section 5: Exact Fiber Operator Norm Squared Formula -/

/-- Exact squared operator norm of the tilted CHSH fiber (`Quantum-value.tex`, line 280;
`Optimisation.tex`, line 23): for $s_A, s_B \in [-1, 1]$ with $x = \sqrt{(1 + s_B)/2}$ and
$y = \sqrt{(1 - s_B)/2}$,
$\|\mathrm{CHSH}(\alpha, \beta; s_A, s_B)\|^2 = 4\bigl((\alpha x)^2 + y^2 + \beta^2 +
2\sqrt{(\alpha\beta x)^2 + (\beta y)^2 s_A^2 + (\alpha x y)^2 (1 - s_A^2)}\bigr)$. -/
theorem norm_tiltedCHSHFiber_sq (α β : ℝ) (sA sB : Set.Icc (-1 : ℝ) 1) :
    ‖tiltedCHSHFiber α β sA sB‖ ^ 2 =
      4 * ((α * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 +
        (Real.sqrt ((1 - (sB : ℝ)) / 2)) ^ 2 + β ^ 2 +
        2 * Real.sqrt ((α * β * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 +
          (β * Real.sqrt ((1 - (sB : ℝ)) / 2)) ^ 2 * (sA : ℝ) ^ 2 +
          (α * Real.sqrt ((1 + (sB : ℝ)) / 2) * Real.sqrt ((1 - (sB : ℝ)) / 2)) ^ 2 *
            (1 - (sA : ℝ) ^ 2))) := by
  let x : ℝ := Real.sqrt ((1 + (sB : ℝ)) / 2)
  let y : ℝ := Real.sqrt ((1 - (sB : ℝ)) / 2)
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = (1 + (sB : ℝ)) / 2 := Real.sq_sqrt (by linarith [sB.2.1])
  have hy2 : y ^ 2 = (1 - (sB : ℝ)) / 2 := Real.sq_sqrt (by linarith [sB.2.2])
  have hxy2 : x ^ 2 + y ^ 2 = 1 := by linarith
  have h2xy : 2 * x * y = Real.sqrt (1 - (sB : ℝ) ^ 2) := by
    have hprod : (2 * x * y) ^ 2 = 1 - (sB : ℝ) ^ 2 := by
      calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
        _ = 1 - (sB : ℝ) ^ 2 := by linarith [show 4 * x ^ 2 * y ^ 2 =
              4 * ((1 + (sB : ℝ)) / 2) * ((1 - (sB : ℝ)) / 2) by rw [hx2, hy2]]
    rw [← hprod, Real.sqrt_sq (by positivity)]
  let uB' : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![y, 0, x]
  let vB' : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![-x, 0, y]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
  have huB'_sq : uB' * uB' = 1 := by
    refine pauli_mul_self_of_unit ?_; rw [dotProduct_fin3]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      add_zero]; linarith
  have hvB'_sq : vB' * vB' = 1 := by
    refine pauli_mul_self_of_unit ?_; rw [dotProduct_fin3]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      add_zero, neg_mul_neg]; linarith
  have hY_sq : Y * Y = 1 := pauli_mul_self_of_unit (by rw [dotProduct_fin3]; norm_num)
  have huB'vB'_anticomm : uB' * vB' + vB' * uB' = 0 := by
    refine pauli_anticomm_of_orth ?_; rw [dotProduct_fin3]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      add_zero]; ring
  have huB'Y_anticomm : uB' * Y + Y * uB' = 0 := by
    refine pauli_anticomm_of_orth ?_; rw [dotProduct_fin3]; simp
  have hvB'Y_anticomm : vB' * Y + Y * vB' = 0 := by
    refine pauli_anticomm_of_orth ?_; rw [dotProduct_fin3]; simp
  have huB'vB'_mul : uB' * vB' = (-I) • Y := by
    dsimp [uB', vB', Y]; rw [TauCeti.pauli_mul_pauli]
    have hdot : (![y, 0, x] : Fin 3 → ℝ) ⬝ᵥ ![-x, 0, y] = 0 := by
      rw [dotProduct_fin3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]; ring
    have hcross : (![y, 0, x] : Fin 3 → ℝ) ⨯₃ ![-x, 0, y] = -![0, 1, 0] := by
      ext i; fin_cases i <;> simp [cross_apply]; linarith
    rw [hdot, hcross, map_neg]; simp
  have hBob_add : pauliU sB + pauliV sB = ((2 * x : ℝ) : ℂ) • uB' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [pauliU, pauliV, uB', TauCeti.pauli_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] <;>
      apply Complex.ext <;> simp <;> linarith
  have hBob_sub : pauliU sB - pauliV sB = ((2 * y : ℝ) : ℂ) • vB' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [pauliU, pauliV, vB', TauCeti.pauli_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] <;>
      apply Complex.ext <;> simp <;> linarith
  let zA : Matrix (Fin 2) (Fin 2) ℂ := pauliU sA * pauliV sA
  have hzA_unit : star zA * zA = 1 := by
    dsimp [zA]; rw [star_mul]
    have h1 : star (pauliU sA) = pauliU sA := pauliU_hermitian sA
    have h2 : star (pauliV sA) = pauliV sA := pauliV_hermitian sA
    rw [h1, h2]
    calc pauliV sA * pauliU sA * (pauliU sA * pauliV sA)
        = pauliV sA * (pauliU sA * pauliU sA) * pauliV sA := by noncomm_ring
      _ = 1 := by rw [pauliU_sq, mul_one, pauliV_sq]
  have hzA_add_star : zA + star zA = ((2 * (sA : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [zA]; rw [star_mul]
    have h1 : star (pauliU sA) = pauliU sA := pauliU_hermitian sA
    have h2 : star (pauliV sA) = pauliV sA := pauliV_hermitian sA
    rw [h1, h2]; exact pauliU_anticomm_pauliV sA
  have hzA_sub_star : zA - star zA =
      (((2 * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) * I) • Y := by
    have hstar : star zA = pauliV sA * pauliU sA := by
      dsimp [zA]; rw [star_mul]
      have h1 : star (pauliU sA) = pauliU sA := pauliU_hermitian sA
      have h2 : star (pauliV sA) = pauliV sA := pauliV_hermitian sA
      rw [h1, h2]
    rw [hstar]; dsimp [zA, pauliU, pauliV, Y]; rw [TauCeti.pauli_mul_sub_mul_pauli]
    have hcross : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ ![Real.sqrt (1 - (sA : ℝ) ^ 2), 0, (sA : ℝ)] =
        (Real.sqrt (1 - (sA : ℝ) ^ 2)) • ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [cross_apply]
    rw [hcross, map_smul]
    change (2 * I) •
        (((Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) • TauCeti.pauli ![0, 1, 0]) =
      (((2 * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) * I) • TauCeti.pauli ![0, 1, 0]
    rw [smul_smul]; congr 1; push_cast; ring
  let U1 : Matrix (Fin 2) (Fin 2) ℂ := pauliU sA
  let G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (U1 ⊗ₖ 1) * tiltedCHSHFiber α β sA sB
  have hstar_sq : star (tiltedCHSHFiber α β sA sB) * tiltedCHSHFiber α β sA sB = star G * G := by
    have hU1_sa : star U1 = U1 := pauliU_hermitian sA
    dsimp [G]
    conv_rhs =>
      rw [star_mul, star_kronecker U1 (1 : Matrix (Fin 2) (Fin 2) ℂ), hU1_sa, star_one]
    have hU1_sq : (U1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (U1 ⊗ₖ 1) = 1 := by
      rw [← Matrix.mul_kronecker_mul, pauliU_sq sA, one_mul, Matrix.one_kronecker_one]
    calc star (tiltedCHSHFiber α β sA sB) * tiltedCHSHFiber α β sA sB
        = star (tiltedCHSHFiber α β sA sB) *
            ((U1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (U1 ⊗ₖ 1)) *
            tiltedCHSHFiber α β sA sB := by rw [hU1_sq, mul_one]
      _ = star (tiltedCHSHFiber α β sA sB) * (U1 ⊗ₖ 1) *
            ((U1 ⊗ₖ 1) * tiltedCHSHFiber α β sA sB) := by noncomm_ring
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((α * x : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ uB') +
      (y : ℂ) • (zA ⊗ₖ vB') + (β : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1)
  have hG : G = (2 : ℂ) • H := by
    dsimp [G, U1, tiltedCHSHFiber, H]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauliU_sq sA, one_mul, mul_one,
      hBob_add, hBob_sub, one_mul, kronecker_smul_right, kronecker_smul_right]
    change (α : ℂ) • (((2 * x : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ uB')) +
        ((2 * y : ℝ) : ℂ) • (zA ⊗ₖ vB') +
        ((2 * β : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) =
      (2 : ℂ) • (((α * x : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ uB') +
        (y : ℂ) • (zA ⊗ₖ vB') + (β : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1))
    rw [smul_smul]; push_cast; module
  let U' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ uB'
  let V' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ vB'
  let W' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Y ⊗ₖ Y
  let a : ℝ := 2 * α * β * x
  let b : ℝ := 2 * β * y * (sA : ℝ)
  let c : ℝ := 2 * α * x * y * Real.sqrt (1 - (sA : ℝ) ^ 2)
  let d : ℝ := (α * x) ^ 2 + y ^ 2 + β ^ 2
  have hstarH : star H * H = (a : ℂ) • U' + (b : ℂ) • V' + (c : ℂ) • W' + (d : ℂ) • 1 := by
    have huB'_sa : star uB' = uB' := TauCeti.isHermitian_pauli _
    have hvB'_sa : star vB' = vB' := TauCeti.isHermitian_pauli _
    have hvB'uB'_mul : vB' * uB' = I • Y := by
      have hneg := eq_neg_of_add_eq_zero_right huB'vB'_anticomm
      rw [hneg, huB'vB'_mul, neg_smul, neg_neg]
    dsimp [H, U', V', W', a, b, c, d]
    simp only [star_add, star_smul, star_kronecker, star_one, huB'_sa, hvB'_sa]
    calc (((α * x : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ uB') +
            (y : ℂ) • (star zA ⊗ₖ vB') + (β : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1)) *
          (((α * x : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ uB') +
            (y : ℂ) • (zA ⊗ₖ vB') + (β : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1))
        = (((α * x : ℝ) : ℂ) ^ 2) • (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1) ⊗ₖ (uB' * uB')) +
            ((y : ℂ) ^ 2) • ((star zA * zA) ⊗ₖ (vB' * vB')) +
            ((β : ℂ) ^ 2) • (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1) ⊗ₖ (1 * 1)) +
            (((α * x : ℝ) : ℂ) * (β : ℂ)) •
              (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1) ⊗ₖ (uB' * 1) +
               ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1) ⊗ₖ (1 * uB')) +
            ((β : ℂ) * (y : ℂ)) •
              (((1 : Matrix (Fin 2) (Fin 2) ℂ) * zA) ⊗ₖ (1 * vB') +
               (star zA * 1) ⊗ₖ (vB' * 1)) +
            (((α * x : ℝ) : ℂ) * (y : ℂ)) •
              (((1 : Matrix (Fin 2) (Fin 2) ℂ) * zA) ⊗ₖ (uB' * vB') +
               (star zA * 1) ⊗ₖ (vB' * uB')) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul]
            module
      _ = ((2 * α * β * x : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ uB') +
            ((2 * β * y * (sA : ℝ) : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ vB') +
            ((2 * α * x * y * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) • (Y ⊗ₖ Y) +
            (((α * x) ^ 2 + y ^ 2 + β ^ 2 : ℝ) : ℂ) • 1 := by
            have hcross_term :
                (-I) • (zA ⊗ₖ Y) + I • ((star zA) ⊗ₖ Y) =
                  (-I) • ((zA - star zA) ⊗ₖ Y) := by
              rw [sub_eq_add_neg, Matrix.add_kronecker, neg_kronecker]; module
            have hcoeff :
                (((α * x : ℝ) : ℂ) * (y : ℂ) * (-I)) *
                    (((2 * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) * I) =
                  ((2 * α * x * y * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) := by
              calc (((α * x : ℝ) : ℂ) * (y : ℂ) * (-I)) *
                      (((2 * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) * I)
                  = -(((α * x : ℝ) : ℂ) * (y : ℂ) *
                      ((2 * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ)) * (I * I) := by ring
                _ = ((2 * α * x * y * Real.sqrt (1 - (sA : ℝ) ^ 2) : ℝ) : ℂ) := by
                    rw [Complex.I_mul_I]; push_cast; ring
            simp only [one_mul, mul_one]
            rw [huB'_sq, hvB'_sq, hzA_unit,
              Matrix.one_kronecker_one, ← two_smul ℂ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ uB'),
              ← Matrix.add_kronecker zA (star zA) vB', hzA_add_star, kronecker_smul_left,
              huB'vB'_mul, hvB'uB'_mul, kronecker_smul_right, kronecker_smul_right,
              hcross_term, hzA_sub_star, kronecker_smul_left,
              smul_smul, smul_smul, smul_smul, smul_smul, hcoeff]
            push_cast; module
  have hU'_sa : U'.IsHermitian := by
    change star U' = U'; rw [star_kronecker, star_one, star_pauli]
  have hV'_sa : V'.IsHermitian := by
    change star V' = V'; rw [star_kronecker, star_one, star_pauli]
  have hW'_sa : W'.IsHermitian := by
    change star W' = W'; rw [star_kronecker, star_pauli]
  have hU'_sq : U' * U' = 1 := by
    dsimp [U']; rw [← Matrix.mul_kronecker_mul, one_mul, huB'_sq, Matrix.one_kronecker_one]
  have hV'_sq : V' * V' = 1 := by
    dsimp [V']; rw [← Matrix.mul_kronecker_mul, one_mul, hvB'_sq, Matrix.one_kronecker_one]
  have hW'_sq : W' * W' = 1 := by
    dsimp [W']; rw [← Matrix.mul_kronecker_mul, hY_sq, Matrix.one_kronecker_one]
  have hU'V' : U' * V' + V' * U' = 0 := by
    dsimp [U', V']; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
      ← Matrix.kronecker_add, huB'vB'_anticomm, Matrix.kronecker_zero]
  have hU'W' : U' * W' + W' * U' = 0 := by
    dsimp [U', W']; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      ← Matrix.kronecker_add, huB'Y_anticomm, Matrix.kronecker_zero]
  have hV'W' : V' * W' + W' * V' = 0 := by
    dsimp [V', W']; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      ← Matrix.kronecker_add, hvB'Y_anticomm, Matrix.kronecker_zero]
  have hnorm_H : ‖star H * H‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) + |d| := by
    rw [hstarH]
    exact norm_pauli_triple_add_one hU'_sa hV'_sa hW'_sa hU'_sq hV'_sq hW'_sq hU'V' hU'W' hV'W'
      a b c d
  have hstarG : star G * G = (4 : ℂ) • (star H * H) := by
    rw [hG, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
  have hd_nonneg : 0 ≤ d := by dsimp [d]; positivity
  have habc : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) =
      2 * Real.sqrt ((α * β * x) ^ 2 + (β * y) ^ 2 * (sA : ℝ) ^ 2 +
        (α * x * y) ^ 2 * (1 - (sA : ℝ) ^ 2)) := by
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 =
        4 * ((α * β * x) ^ 2 + (β * y) ^ 2 * (sA : ℝ) ^ 2 +
          (α * x * y) ^ 2 * (1 - (sA : ℝ) ^ 2)) := by
      dsimp [a, b, c]
      calc (2 * α * β * x) ^ 2 + (2 * β * y * (sA : ℝ)) ^ 2 +
            (2 * α * x * y * Real.sqrt (1 - (sA : ℝ) ^ 2)) ^ 2
          = 4 * ((α * β * x) ^ 2 + (β * y) ^ 2 * (sA : ℝ) ^ 2 +
              (α * x * y) ^ 2 * (Real.sqrt (1 - (sA : ℝ) ^ 2) ^ 2)) := by ring
        _ = 4 * ((α * β * x) ^ 2 + (β * y) ^ 2 * (sA : ℝ) ^ 2 +
              (α * x * y) ^ 2 * (1 - (sA : ℝ) ^ 2)) := by
            rw [Real.sq_sqrt (one_sub_sq_nonneg sA)]
    rw [hsq, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [sq, ← CStarRing.norm_star_mul_self, hstar_sq, hstarG, norm_smul, hnorm_H,
    abs_of_nonneg hd_nonneg, habc]
  norm_num [d, x, y]; ring

/-- Parameter sign symmetry in `α` (`Quantum-value.tex`, line 36):
`‖tiltedCHSHContinuous (-α) β‖ = ‖tiltedCHSHContinuous α β‖`. -/
theorem norm_tiltedCHSHContinuous_neg_alpha (α β : ℝ) :
    ‖tiltedCHSHContinuous (-α) β‖ = ‖tiltedCHSHContinuous α β‖ := by
  have hpt : ∀ sA sB : Set.Icc (-1 : ℝ) 1,
      ‖tiltedCHSHFiber (-α) β sA sB‖ = ‖tiltedCHSHFiber α β sA sB‖ := by
    intro sA sB
    have hsq : ‖tiltedCHSHFiber (-α) β sA sB‖ ^ 2 = ‖tiltedCHSHFiber α β sA sB‖ ^ 2 := by
      rw [norm_tiltedCHSHFiber_sq, norm_tiltedCHSHFiber_sq]
      simp only [neg_mul, neg_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine le_antisymm ?_ ?_ <;>
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    rintro ⟨sA, sB⟩
    rw [tiltedCHSHContinuous_apply]
    first
    | rw [hpt]
      exact ContinuousMap.norm_coe_le_norm (tiltedCHSHContinuous α β) (sA, sB)
    | rw [← hpt]
      exact ContinuousMap.norm_coe_le_norm (tiltedCHSHContinuous (-α) β) (sA, sB)

/-- Parameter sign symmetry in `β` (`Quantum-value.tex`, line 36):
`‖tiltedCHSHContinuous α (-β)‖ = ‖tiltedCHSHContinuous α β‖`. -/
theorem norm_tiltedCHSHContinuous_neg_beta (α β : ℝ) :
    ‖tiltedCHSHContinuous α (-β)‖ = ‖tiltedCHSHContinuous α β‖ := by
  have hpt : ∀ sA sB : Set.Icc (-1 : ℝ) 1,
      ‖tiltedCHSHFiber α (-β) sA sB‖ = ‖tiltedCHSHFiber α β sA sB‖ := by
    intro sA sB
    have hsq : ‖tiltedCHSHFiber α (-β) sA sB‖ ^ 2 = ‖tiltedCHSHFiber α β sA sB‖ ^ 2 := by
      rw [norm_tiltedCHSHFiber_sq, norm_tiltedCHSHFiber_sq]
      simp only [mul_neg, neg_mul, neg_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine le_antisymm ?_ ?_ <;>
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    rintro ⟨sA, sB⟩
    rw [tiltedCHSHContinuous_apply]
    first
    | rw [hpt]
      exact ContinuousMap.norm_coe_le_norm (tiltedCHSHContinuous α β) (sA, sB)
    | rw [← hpt]
      exact ContinuousMap.norm_coe_le_norm (tiltedCHSHContinuous α (-β)) (sA, sB)

/-! ### Section 6: Quantum and Local Values and Phase-Separation Equivalences -/

/-- Optimal Bob anticommutation parameter (`Quantum-value.tex`, Eq. `(*)`):
$s_B^*(\alpha, \beta) = \frac{\alpha^2 - 1}{\alpha^2 + 1}(\beta^2 + 1) + \beta^2$. -/
def optimalSBob (α β : ℝ) : ℝ :=
  (α ^ 2 - 1) / (α ^ 2 + 1) * (β ^ 2 + 1) + β ^ 2

lemma optimalSBob_eq (α β : ℝ) :
    optimalSBob α β = (α ^ 2 - 1) / (α ^ 2 + 1) * (β ^ 2 + 1) + β ^ 2 := rfl

private lemma neg_one_le_optimalSBob (α β : ℝ) : -1 ≤ optimalSBob α β := by
  have hpos : 0 < α ^ 2 + 1 := by positivity
  have hdiff : optimalSBob α β + 1 = 2 * α ^ 2 * (β ^ 2 + 1) / (α ^ 2 + 1) := by
    dsimp [optimalSBob]; field_simp [ne_of_gt hpos]; ring
  have hnonneg : 0 ≤ optimalSBob α β + 1 := by rw [hdiff]; positivity
  linarith

/-- Valid range equivalence (`Quantum-value.tex`, lines 62 & 97):
$-1 \le s_B^*(\alpha, \beta) \le 1 \iff |\alpha \beta| \le 1$. -/
theorem valid_sBob_range_iff (α β : ℝ) :
    -1 ≤ optimalSBob α β ∧ optimalSBob α β ≤ 1 ↔ |α * β| ≤ 1 := by
  have hpos : 0 < α ^ 2 + 1 := by positivity
  have hdiff : 1 - optimalSBob α β = 2 * (1 - (α * β) ^ 2) / (α ^ 2 + 1) := by
    dsimp [optimalSBob]; field_simp [ne_of_gt hpos]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨neg_one_le_optimalSBob α β, ?_⟩⟩
  · have h1 : 0 ≤ 2 * (1 - (α * β) ^ 2) / (α ^ 2 + 1) := by linarith [h.2]
    have h2 : 0 ≤ 2 * (1 - (α * β) ^ 2) := by
      have := mul_nonneg h1 (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    rw [abs_le]; constructor <;> nlinarith
  · have hsq : (α * β) ^ 2 ≤ 1 := by have := abs_le.mp h; nlinarith
    have h1 : 0 ≤ 1 - optimalSBob α β := by
      rw [hdiff]; exact div_nonneg (by linarith) (le_of_lt hpos)
    linarith

/-- Lower boundary equivalence (`Quantum-value.tex`, line 103):
$s_B^*(\alpha, \beta) = -1 \iff \alpha = 0$. -/
theorem optimalSBob_eq_neg_one_iff (α β : ℝ) :
    optimalSBob α β = -1 ↔ α = 0 := by
  have hpos : 0 < α ^ 2 + 1 := by positivity
  have hβpos : 0 < β ^ 2 + 1 := by positivity
  have hdiff : optimalSBob α β + 1 = 2 * α ^ 2 * (β ^ 2 + 1) / (α ^ 2 + 1) := by
    dsimp [optimalSBob]; field_simp [ne_of_gt hpos]; ring
  constructor
  · intro h
    have h0 : 2 * α ^ 2 * (β ^ 2 + 1) = 0 := by
      have : 2 * α ^ 2 * (β ^ 2 + 1) / (α ^ 2 + 1) = 0 := by linarith
      exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hpos)
    nlinarith
  · rintro rfl; simp [optimalSBob]

/-- Upper boundary equivalence (`Quantum-value.tex`, line 80):
$s_B^*(\alpha, \beta) = 1 \iff |\alpha \beta| = 1$. -/
theorem optimalSBob_eq_one_iff (α β : ℝ) :
    optimalSBob α β = 1 ↔ |α * β| = 1 := by
  have hpos : 0 < α ^ 2 + 1 := by positivity
  have hdiff : 1 - optimalSBob α β = 2 * (1 - (α * β) ^ 2) / (α ^ 2 + 1) := by
    dsimp [optimalSBob]; field_simp [ne_of_gt hpos]; ring
  constructor
  · intro h
    have h0 : 2 * (1 - (α * β) ^ 2) = 0 := by
      have : 2 * (1 - (α * β) ^ 2) / (α ^ 2 + 1) = 0 := by linarith
      exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hpos)
    rcases sq_eq_one_iff.mp (by linarith : (α * β) ^ 2 = 1) with h1 | h2
    · rw [h1, abs_one]
    · rw [h2, abs_neg, abs_one]
  · intro h
    have hsq : (α * β) ^ 2 = 1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    have h0 : 1 - optimalSBob α β = 0 := by rw [hdiff, hsq]; ring
    linarith

/-- Quantum value (`Quantum-value.tex`, Eq. `(Q)`): for $|\alpha \beta| \le 1$, at $s_A = 0$ and
$s_B = s_B^*(\alpha, \beta)$, the squared fiber norm equals $4(1 + \alpha^2)(1 + \beta^2)$. -/
theorem tiltedCHSH_quantumValue (α β : ℝ) (h : |α * β| ≤ 1) :
    ‖tiltedCHSHFiber α β ⟨0, by norm_num⟩ ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr h⟩‖ ^ 2 =
      4 * (1 + α ^ 2) * (1 + β ^ 2) := by
  rw [norm_tiltedCHSHFiber_sq]
  have hpos : 0 < α ^ 2 + 1 := by positivity
  have hx2 : (Real.sqrt ((1 + optimalSBob α β) / 2)) ^ 2 = α ^ 2 * (1 + β ^ 2) / (α ^ 2 + 1) := by
    rw [Real.sq_sqrt (by linarith [(valid_sBob_range_iff α β).mpr h |>.1])]
    dsimp [optimalSBob]; field_simp [ne_of_gt hpos]; ring
  have hy2 : (Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 = (1 - α ^ 2 * β ^ 2) / (α ^ 2 + 1) := by
    rw [Real.sq_sqrt (by linarith [(valid_sBob_range_iff α β).mpr h |>.2])]
    dsimp [optimalSBob]; field_simp [ne_of_gt hpos]; ring
  have hrad : (α * β * Real.sqrt ((1 + optimalSBob α β) / 2)) ^ 2 +
      (β * Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 * (0 : ℝ) ^ 2 +
      (α * Real.sqrt ((1 + optimalSBob α β) / 2) *
        Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 *
        (1 - (0 : ℝ) ^ 2) =
      (α ^ 2 * (1 + β ^ 2) / (α ^ 2 + 1)) ^ 2 := by
    have hsplit : (α * β * Real.sqrt ((1 + optimalSBob α β) / 2)) ^ 2 +
        (β * Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 * (0 : ℝ) ^ 2 +
        (α * Real.sqrt ((1 + optimalSBob α β) / 2) *
          Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 *
          (1 - (0 : ℝ) ^ 2) =
        α ^ 2 * (Real.sqrt ((1 + optimalSBob α β) / 2)) ^ 2 *
          ((Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 + β ^ 2) := by ring
    rw [hsplit, hx2, hy2]; field_simp [ne_of_gt hpos]; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  have houter : (α * Real.sqrt ((1 + optimalSBob α β) / 2)) ^ 2 +
      (Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 + β ^ 2 =
      (α ^ 4 + 1) * (1 + β ^ 2) / (α ^ 2 + 1) := by
    calc (α * Real.sqrt ((1 + optimalSBob α β) / 2)) ^ 2 +
          (Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 + β ^ 2
        = α ^ 2 * (Real.sqrt ((1 + optimalSBob α β) / 2)) ^ 2 +
            (Real.sqrt ((1 - optimalSBob α β) / 2)) ^ 2 + β ^ 2 := by ring
      _ = α ^ 2 * (α ^ 2 * (1 + β ^ 2) / (α ^ 2 + 1)) +
            (1 - α ^ 2 * β ^ 2) / (α ^ 2 + 1) + β ^ 2 := by rw [hx2, hy2]
      _ = (α ^ 4 + 1) * (1 + β ^ 2) / (α ^ 2 + 1) := by field_simp [ne_of_gt hpos]; ring
  rw [houter]; field_simp [ne_of_gt hpos]; ring

/-- First classical/local value (`Quantum-value.tex`, Eq. `(L1)`): for $\beta \ge 0$ and
$s_A \in \{\pm 1\}$ ($s_A^2 = 1$), at $s_B = -1$ the squared fiber norm equals $4(1 + \beta)^2$. -/
theorem tiltedCHSH_localValue_one (α β : ℝ) (hβ : 0 ≤ β) (sA : Set.Icc (-1 : ℝ) 1)
    (hsA : (sA : ℝ) ^ 2 = 1) :
    ‖tiltedCHSHFiber α β sA ⟨-1, by norm_num⟩‖ ^ 2 = 4 * (1 + β) ^ 2 := by
  rw [norm_tiltedCHSHFiber_sq]
  simp only [hsA, sub_self, mul_zero, add_zero]
  norm_num [Real.sqrt_one, Real.sqrt_sq hβ]; ring

/-- Second classical/local value (`Quantum-value.tex`, Eq. `(La)`): for $\alpha, \beta \ge 0$ and
any $s_A \in [-1, 1]$, at $s_B = 1$ the squared fiber norm equals $4(\alpha + \beta)^2$. -/
theorem tiltedCHSH_localValue_alpha (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (sA : Set.Icc (-1 : ℝ) 1) :
    ‖tiltedCHSHFiber α β sA ⟨1, by norm_num⟩‖ ^ 2 = 4 * (α + β) ^ 2 := by
  rw [norm_tiltedCHSHFiber_sq]
  have hab : 0 ≤ α * β := mul_nonneg hα hβ
  norm_num [Real.sqrt_one, Real.sqrt_sq hab]; ring

/-- Phase separation between `(L1)` and `(Q)` (`Quantum-value.tex`, line 68):
$4(1 + \beta)^2 \le 4(1 + \alpha^2)(1 + \beta^2) \iff \frac{2\beta}{1 + \beta^2} \le \alpha^2$. -/
theorem localValue_one_le_quantumValue_iff (α β : ℝ) :
    4 * (1 + β) ^ 2 ≤ 4 * (1 + α ^ 2) * (1 + β ^ 2) ↔ 2 * β / (1 + β ^ 2) ≤ α ^ 2 := by
  have hpos : 0 < 1 + β ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- Strict phase separation between `(L1)` and `(Q)`:
$4(1 + \beta)^2 < 4(1 + \alpha^2)(1 + \beta^2) \iff \frac{2\beta}{1 + \beta^2} < \alpha^2$. -/
theorem localValue_one_lt_quantumValue_iff (α β : ℝ) :
    4 * (1 + β) ^ 2 < 4 * (1 + α ^ 2) * (1 + β ^ 2) ↔ 2 * β / (1 + β ^ 2) < α ^ 2 := by
  have hpos : 0 < 1 + β ^ 2 := by positivity
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- `(La)` always lies below `(Q)` (`Quantum-value.tex`, line 83):
$4(\alpha + \beta)^2 \le 4(1 + \alpha^2)(1 + \beta^2)$. -/
theorem localValue_alpha_le_quantumValue (α β : ℝ) :
    4 * (α + β) ^ 2 ≤ 4 * (1 + α ^ 2) * (1 + β ^ 2) := by
  have h : 4 * (1 + α ^ 2) * (1 + β ^ 2) - 4 * (α + β) ^ 2 = 4 * (1 - α * β) ^ 2 := by ring
  nlinarith [sq_nonneg (1 - α * β)]

/-- Equality `(La) = (Q)` (`Quantum-value.tex`, line 70):
$4(\alpha + \beta)^2 = 4(1 + \alpha^2)(1 + \beta^2) \iff \alpha \beta = 1$. -/
theorem localValue_alpha_eq_quantumValue_iff (α β : ℝ) :
    4 * (α + β) ^ 2 = 4 * (1 + α ^ 2) * (1 + β ^ 2) ↔ α * β = 1 := by
  have h : 4 * (1 + α ^ 2) * (1 + β ^ 2) - 4 * (α + β) ^ 2 = 4 * (1 - α * β) ^ 2 := by ring
  constructor
  · intro heq
    have h0 : 1 - α * β = 0 := sq_eq_zero_iff.mp (by linarith : (1 - α * β) ^ 2 = 0)
    linarith
  · intro hab; linarith [show (1 - α * β) ^ 2 = 0 by rw [hab]; ring]

/-! ### Section 7: Global Supremum Optimization, Uniqueness, and Asymmetry -/

private lemma branch_one_bound {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx1 : x ^ 2 ≤ 1) :
    (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt (β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2))) ≤
      max ((1 + β) ^ 2) ((α + β) ^ 2) := by
  have hAB_nonneg : 0 ≤ (α * x) ^ 2 + (1 - x ^ 2) := by nlinarith [sq_nonneg (α * x)]
  have hsqrt_le : Real.sqrt (β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2))) ≤ β * max 1 α := by
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
    gcongr
    by_cases hα1 : α ≤ 1
    · rw [max_eq_left hα1]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [show α ^ 2 ≤ 1 by nlinarith]⟩
    · push Not at hα1
      rw [max_eq_right (le_of_lt hα1)]
      exact Real.sqrt_le_iff.mpr ⟨hα, by nlinarith [show 1 ≤ α ^ 2 by nlinarith]⟩
  have hAB_max : (α * x) ^ 2 + (1 - x ^ 2) ≤ (max 1 α) ^ 2 := by
    by_cases hα1 : α ≤ 1
    · rw [max_eq_left hα1]; nlinarith [show α ^ 2 ≤ 1 by nlinarith]
    · push Not at hα1; rw [max_eq_right (le_of_lt hα1)]; nlinarith [show 1 ≤ α ^ 2 by nlinarith]
  calc (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt (β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2)))
      ≤ (max 1 α) ^ 2 + β ^ 2 + 2 * (β * max 1 α) := by linarith
    _ = (max 1 α + β) ^ 2 := by ring
    _ ≤ max ((1 + β) ^ 2) ((α + β) ^ 2) := by
        by_cases hα1 : α ≤ 1
        · rw [max_eq_left hα1]; exact le_max_left _ _
        · push Not at hα1; rw [max_eq_right (le_of_lt hα1)]; exact le_max_right _ _

private lemma branch_two_identity_nonneg {α β x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (hx1 : x ^ 2 ≤ 1) :
    (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) =
      (1 + α ^ 2) * (1 + β ^ 2) - (α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x) ^ 2 := by
  have hyβ : 0 ≤ 1 - x ^ 2 + β ^ 2 := by nlinarith [sq_nonneg β]
  have hsq : Real.sqrt (1 - x ^ 2 + β ^ 2) ^ 2 = 1 - x ^ 2 + β ^ 2 := Real.sq_sqrt hyβ
  have hrad : Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) =
      α * x * Real.sqrt (1 - x ^ 2 + β ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hα hx)]
  rw [hrad]
  calc (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * (α * x * Real.sqrt (1 - x ^ 2 + β ^ 2))
      = (1 + α ^ 2) * (1 + β ^ 2) -
          (α ^ 2 * (1 - x ^ 2 + β ^ 2) -
            2 * α * x * Real.sqrt (1 - x ^ 2 + β ^ 2) + x ^ 2) := by ring
    _ = (1 + α ^ 2) * (1 + β ^ 2) -
          (α ^ 2 * Real.sqrt (1 - x ^ 2 + β ^ 2) ^ 2 -
            2 * α * x * Real.sqrt (1 - x ^ 2 + β ^ 2) + x ^ 2) := by rw [hsq]
    _ = (1 + α ^ 2) * (1 + β ^ 2) - (α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x) ^ 2 := by ring

private lemma branch_two_le_local_alpha {α β x : ℝ} (hα : 0 ≤ α)
    (hx : 0 ≤ x) (hx1 : x ^ 2 ≤ 1) (hαβ : 1 < α * β) :
    (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) ≤ (α + β) ^ 2 := by
  have hx_le : x ≤ 1 := by nlinarith
  have hβ_pos : 0 < β := by nlinarith
  have hyβ : 0 ≤ 1 - x ^ 2 + β ^ 2 := by nlinarith [sq_nonneg β]
  have hsq : Real.sqrt (1 - x ^ 2 + β ^ 2) ^ 2 = 1 - x ^ 2 + β ^ 2 := Real.sq_sqrt hyβ
  have hrad : Real.sqrt ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)) =
      α * x * Real.sqrt (1 - x ^ 2 + β ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hα hx)]
  rw [hrad]
  have hlhs : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * (α * x * Real.sqrt (1 - x ^ 2 + β ^ 2)) =
      (α * x + Real.sqrt (1 - x ^ 2 + β ^ 2)) ^ 2 := by
    calc (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * (α * x * Real.sqrt (1 - x ^ 2 + β ^ 2))
        = (α * x) ^ 2 + 2 * (α * x) * Real.sqrt (1 - x ^ 2 + β ^ 2) +
            Real.sqrt (1 - x ^ 2 + β ^ 2) ^ 2 := by rw [hsq]; ring
      _ = (α * x + Real.sqrt (1 - x ^ 2 + β ^ 2)) ^ 2 := by ring
  rw [hlhs]
  have hdiff : Real.sqrt (1 - x ^ 2 + β ^ 2) - β ≤ α * (1 - x) := by
    have hden_pos : 0 < Real.sqrt (1 - x ^ 2 + β ^ 2) + β := by positivity
    have hident : (Real.sqrt (1 - x ^ 2 + β ^ 2) - β) *
        (Real.sqrt (1 - x ^ 2 + β ^ 2) + β) = (1 - x) * (1 + x) := by linear_combination hsq
    have h2 : (1 - x) * (1 + x) ≤ α * (1 - x) * (Real.sqrt (1 - x ^ 2 + β ^ 2) + β) := by
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
      have hsq_ge : β ≤ Real.sqrt (1 - x ^ 2 + β ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      calc (1 - x) * (1 + x) ≤ (1 - x) * (α * (Real.sqrt (1 - x ^ 2 + β ^ 2) + β)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) h1x
        _ = α * (1 - x) * (Real.sqrt (1 - x ^ 2 + β ^ 2) + β) := by ring
    exact le_of_mul_le_mul_right (hident.trans_le h2) hden_pos
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)

private lemma fiber_norm_sq_eq_convex {α β : ℝ} (sA sB : Set.Icc (-1 : ℝ) 1) :
    ‖tiltedCHSHFiber α β sA sB‖ ^ 2 =
      4 * ((α * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 +
        (1 - (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2) + β ^ 2 +
        2 * Real.sqrt ((sA : ℝ) ^ 2 *
          (β ^ 2 * ((α * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 +
            (1 - (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2))) +
          (1 - (sA : ℝ) ^ 2) *
            ((α * Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 *
              ((1 - (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2) + β ^ 2)))) := by
  rw [norm_tiltedCHSHFiber_sq]
  have hx2 : (Real.sqrt ((1 + (sB : ℝ)) / 2)) ^ 2 = (1 + (sB : ℝ)) / 2 :=
    Real.sq_sqrt (by linarith [sB.2.1])
  have hy2 : (Real.sqrt ((1 - (sB : ℝ)) / 2)) ^ 2 = (1 - (sB : ℝ)) / 2 :=
    Real.sq_sqrt (by linarith [sB.2.2])
  simp only [mul_pow, hx2, hy2]
  have hy_sub : (1 - (sB : ℝ)) / 2 = 1 - (1 + (sB : ℝ)) / 2 := by ring
  have hrad :
      α ^ 2 * β ^ 2 * ((1 + (sB : ℝ)) / 2) +
        β ^ 2 * ((1 - (sB : ℝ)) / 2) * (sA : ℝ) ^ 2 +
        α ^ 2 * ((1 + (sB : ℝ)) / 2) * ((1 - (sB : ℝ)) / 2) * (1 - (sA : ℝ) ^ 2) =
      (sA : ℝ) ^ 2 * (β ^ 2 * (α ^ 2 * ((1 + (sB : ℝ)) / 2) + (1 - (1 + (sB : ℝ)) / 2))) +
        (1 - (sA : ℝ) ^ 2) *
          (α ^ 2 * ((1 + (sB : ℝ)) / 2) * (1 - (1 + (sB : ℝ)) / 2 + β ^ 2)) := by
    ring
  rw [hrad, hy_sub]

private lemma fiber_norm_sq_bound_of_abs_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (sA sB : Set.Icc (-1 : ℝ) 1) :
    ‖tiltedCHSHFiber α β sA sB‖ ^ 2 ≤
      max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2) := by
  rw [fiber_norm_sq_eq_convex]
  set x : ℝ := Real.sqrt ((1 + (sB : ℝ)) / 2)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x ^ 2 ≤ 1 := by rw [Real.sq_sqrt (by linarith [sB.2.1])]; linarith [sB.2.2]
  have hsA0 : 0 ≤ (sA : ℝ) ^ 2 := sq_nonneg _
  have hsA1 : (sA : ℝ) ^ 2 ≤ 1 := by nlinarith [sA.2.1, sA.2.2]
  set u : ℝ := β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2))
  set v : ℝ := (α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)
  have hrad_le : (sA : ℝ) ^ 2 * u + (1 - (sA : ℝ) ^ 2) * v ≤ max u v := by
    nlinarith [le_max_left u v, le_max_right u v]
  have hsqrt_le : Real.sqrt ((sA : ℝ) ^ 2 * u + (1 - (sA : ℝ) ^ 2) * v) ≤
      max (Real.sqrt u) (Real.sqrt v) := by
    refine le_trans (Real.sqrt_le_sqrt hrad_le) ?_
    rcases le_total u v with huv | huv
    · rw [max_eq_right huv]; exact le_max_right _ _
    · rw [max_eq_left huv]; exact le_max_left _ _
  have hb1 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt u ≤
      max ((1 + β) ^ 2) ((α + β) ^ 2) := branch_one_bound hα hβ hx1
  have hb2 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt v ≤
      (1 + α ^ 2) * (1 + β ^ 2) := by
    rw [branch_two_identity_nonneg hα hx hx1]
    nlinarith [sq_nonneg (α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x)]
  have h1 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt ((sA : ℝ) ^ 2 * u + (1 - (sA : ℝ) ^ 2) * v) ≤
      max ((1 + α ^ 2) * (1 + β ^ 2)) ((1 + β) ^ 2) := by
    rcases le_total (Real.sqrt u) (Real.sqrt v) with huv | huv
    · have : max (Real.sqrt u) (Real.sqrt v) = Real.sqrt v := max_eq_right huv
      linarith [le_max_left ((1 + α ^ 2) * (1 + β ^ 2)) ((1 + β) ^ 2)]
    · have : max (Real.sqrt u) (Real.sqrt v) = Real.sqrt u := max_eq_left huv
      have hla := localValue_alpha_le_quantumValue α β
      have hmax1 : max ((1 + β) ^ 2) ((α + β) ^ 2) ≤
          max ((1 + α ^ 2) * (1 + β ^ 2)) ((1 + β) ^ 2) :=
        max_le (le_max_right _ _) ((show (α + β) ^ 2 ≤ (1 + α ^ 2) * (1 + β ^ 2) by linarith).trans
          (le_max_left _ _))
      linarith
  rcases le_total ((1 + α ^ 2) * (1 + β ^ 2)) ((1 + β) ^ 2) with hcase | hcase
  · rw [max_eq_right hcase] at h1; rw [max_eq_right (by linarith)]; linarith
  · rw [max_eq_left hcase] at h1; rw [max_eq_left (by linarith)]; linarith

private lemma fiber_norm_sq_bound_of_one_lt {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : 1 < |α * β|) (sA sB : Set.Icc (-1 : ℝ) 1) :
    ‖tiltedCHSHFiber α β sA sB‖ ^ 2 ≤
      max (4 * (1 + β) ^ 2) (4 * (α + β) ^ 2) := by
  rw [fiber_norm_sq_eq_convex]
  have hαβ : 1 < α * β := by rwa [abs_of_nonneg (mul_nonneg hα hβ)] at h
  set x : ℝ := Real.sqrt ((1 + (sB : ℝ)) / 2)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x ^ 2 ≤ 1 := by rw [Real.sq_sqrt (by linarith [sB.2.1])]; linarith [sB.2.2]
  have hsA0 : 0 ≤ (sA : ℝ) ^ 2 := sq_nonneg _
  have hsA1 : (sA : ℝ) ^ 2 ≤ 1 := by nlinarith [sA.2.1, sA.2.2]
  set u : ℝ := β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2))
  set v : ℝ := (α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)
  have hrad_le : (sA : ℝ) ^ 2 * u + (1 - (sA : ℝ) ^ 2) * v ≤ max u v := by
    nlinarith [le_max_left u v, le_max_right u v]
  have hsqrt_le : Real.sqrt ((sA : ℝ) ^ 2 * u + (1 - (sA : ℝ) ^ 2) * v) ≤
      max (Real.sqrt u) (Real.sqrt v) := by
    refine le_trans (Real.sqrt_le_sqrt hrad_le) ?_
    rcases le_total u v with huv | huv
    · rw [max_eq_right huv]; exact le_max_right _ _
    · rw [max_eq_left huv]; exact le_max_left _ _
  have hb1 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt u ≤
      max ((1 + β) ^ 2) ((α + β) ^ 2) := branch_one_bound hα hβ hx1
  have hb2 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt v ≤ (α + β) ^ 2 :=
    branch_two_le_local_alpha hα hx hx1 hαβ
  have h1 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt ((sA : ℝ) ^ 2 * u + (1 - (sA : ℝ) ^ 2) * v) ≤
      max ((1 + β) ^ 2) ((α + β) ^ 2) := by
    rcases le_total (Real.sqrt u) (Real.sqrt v) with huv | huv
    · have : max (Real.sqrt u) (Real.sqrt v) = Real.sqrt v := max_eq_right huv
      linarith [le_max_right ((1 + β) ^ 2) ((α + β) ^ 2)]
    · have : max (Real.sqrt u) (Real.sqrt v) = Real.sqrt u := max_eq_left huv
      linarith
  rcases le_total ((1 + β) ^ 2) ((α + β) ^ 2) with hcase | hcase
  · rw [max_eq_right hcase] at h1; rw [max_eq_right (by linarith)]; linarith
  · rw [max_eq_left hcase] at h1; rw [max_eq_left (by linarith)]; linarith

/-- Global supremum norm squared of the tilted CHSH element (`Optimisation.tex`, lines 38–72):
for $\alpha, \beta \ge 0$,
$\|\mathrm{CHSH}(\alpha, \beta)\|^2 = \max(4(1+\alpha^2)(1+\beta^2), 4(1+\beta)^2)$ when
$|\alpha\beta| \le 1$, and $\max(4(1+\beta)^2, 4(\alpha+\beta)^2) = 4(\max(\alpha, 1) + \beta)^2$
when $|\alpha\beta| > 1$. -/
theorem tiltedCHSH_global_sup_norm_sq (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖tiltedCHSHContinuous α β‖ ^ 2 =
      if |α * β| ≤ 1 then max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2)
      else max (4 * (1 + β) ^ 2) (4 * (α + β) ^ 2) := by
  have hL1 : 4 * (1 + β) ^ 2 ≤ ‖tiltedCHSHContinuous α β‖ ^ 2 := by
    rw [← tiltedCHSH_localValue_one α β hβ ⟨1, by norm_num⟩ (by norm_num)]
    gcongr
    exact ContinuousMap.norm_coe_le_norm (tiltedCHSHContinuous α β)
      (⟨1, by norm_num⟩, ⟨-1, by norm_num⟩)
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · have hM : 0 ≤ max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2) := by positivity
      have hnorm : ‖tiltedCHSHContinuous α β‖ ≤
          Real.sqrt (max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2)) := by
        rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
        rintro ⟨sA, sB⟩
        rw [tiltedCHSHContinuous_apply]
        exact Real.le_sqrt_of_sq_le (fiber_norm_sq_bound_of_abs_le_one hα hβ sA sB)
      calc ‖tiltedCHSHContinuous α β‖ ^ 2
          ≤ Real.sqrt (max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2)) ^ 2 := by gcongr
        _ = max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2) := Real.sq_sqrt hM
    · refine max_le ?_ hL1
      rw [← tiltedCHSH_quantumValue α β h]
      gcongr
      exact ContinuousMap.norm_coe_le_norm (tiltedCHSHContinuous α β)
        (⟨0, by norm_num⟩, ⟨optimalSBob α β, (valid_sBob_range_iff α β).mpr h⟩)
  · push Not at h
    refine le_antisymm ?_ ?_
    · have hM : 0 ≤ max (4 * (1 + β) ^ 2) (4 * (α + β) ^ 2) := by positivity
      have hnorm : ‖tiltedCHSHContinuous α β‖ ≤
          Real.sqrt (max (4 * (1 + β) ^ 2) (4 * (α + β) ^ 2)) := by
        rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
        rintro ⟨sA, sB⟩
        rw [tiltedCHSHContinuous_apply]
        exact Real.le_sqrt_of_sq_le (fiber_norm_sq_bound_of_one_lt hα hβ h sA sB)
      calc ‖tiltedCHSHContinuous α β‖ ^ 2
          ≤ Real.sqrt (max (4 * (1 + β) ^ 2) (4 * (α + β) ^ 2)) ^ 2 := by gcongr
        _ = max (4 * (1 + β) ^ 2) (4 * (α + β) ^ 2) := Real.sq_sqrt hM
    · refine max_le hL1 ?_
      rw [← tiltedCHSH_localValue_alpha α β hα hβ ⟨0, by norm_num⟩]
      gcongr
      exact ContinuousMap.norm_coe_le_norm (tiltedCHSHContinuous α β)
        (⟨0, by norm_num⟩, ⟨1, by norm_num⟩)

/-- Corollary on the standard strip $0 \le \beta \le 1$ (`Quantum-value.tex`, line 125): when
$|\alpha \beta| > 1$ and $0 \le \beta \le 1$, we have $\alpha > 1$, so the global supremum
squared equals $4(\alpha + \beta)^2$. -/
theorem tiltedCHSH_global_sup_norm_sq_of_le_one (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    ‖tiltedCHSHContinuous α β‖ ^ 2 =
      if |α * β| ≤ 1 then max (4 * (1 + α ^ 2) * (1 + β ^ 2)) (4 * (1 + β) ^ 2)
      else 4 * (α + β) ^ 2 := by
  rw [tiltedCHSH_global_sup_norm_sq α β hα hβ]
  split_ifs with h
  · rfl
  · push Not at h
    have hαβ : 1 < α * β := by rwa [abs_of_nonneg (mul_nonneg hα hβ)] at h
    have h1α : 1 ≤ α := by nlinarith
    exact max_eq_right (by nlinarith)

private lemma optimalSBob_of_x_sq {α β sB x2 : ℝ}
    (hx2 : x2 = (1 + sB) / 2)
    (hopt : x2 = α ^ 2 * (1 + β ^ 2) / (α ^ 2 + 1)) :
    sB = optimalSBob α β := by
  have hpos : 0 < α ^ 2 + 1 := by positivity
  have hsB : sB = 2 * x2 - 1 := by linarith
  rw [hsB, hopt]
  dsimp [optimalSBob]
  field_simp [ne_of_gt hpos]
  ring

private lemma unique_optimal_inner_eq {α β x sA : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    (hx : 0 ≤ x) (hx1 : x ^ 2 ≤ 1) (hsA1 : sA ^ 2 ≤ 1)
    (heq_inner : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt (sA ^ 2 * (β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2))) +
        (1 - sA ^ 2) * ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2))) =
      (1 + α ^ 2) * (1 + β ^ 2)) :
    sA = 0 ∧ x ^ 2 = α ^ 2 * (1 + β ^ 2) / (α ^ 2 + 1) := by
  have hab_lt : |α * β| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ]
  have hL1_lt : 4 * (1 + β) ^ 2 < 4 * (1 + α ^ 2) * (1 + β ^ 2) :=
    (localValue_one_lt_quantumValue_iff α β).mpr hL1
  have hLa_lt : 4 * (α + β) ^ 2 < 4 * (1 + α ^ 2) * (1 + β ^ 2) := by
    refine lt_of_le_of_ne (localValue_alpha_le_quantumValue α β) fun heq ↦ ?_
    have hab1 : α * β = 1 := (localValue_alpha_eq_quantumValue_iff α β).mp heq
    rw [abs_of_nonneg (mul_nonneg hα hβ)] at hab_lt; linarith
  let u : ℝ := β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2))
  let v : ℝ := (α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2)
  have hb1 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt u <
      (1 + α ^ 2) * (1 + β ^ 2) :=
    lt_of_le_of_lt (branch_one_bound hα hβ hx1) (max_lt (by linarith) (by linarith))
  have hb2 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt v ≤
      (1 + α ^ 2) * (1 + β ^ 2) := by
    rw [branch_two_identity_nonneg hα hx hx1]
    nlinarith [sq_nonneg (α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x)]
  have hsA_zero : sA = 0 := by
    by_contra hsA_ne
    have hsA_pos : 0 < sA ^ 2 := sq_pos_of_ne_zero hsA_ne
    let C : ℝ := (1 + α ^ 2) * (1 + β ^ 2) - ((α * x) ^ 2 + (1 - x ^ 2) + β ^ 2)
    have hC_rad : 2 * Real.sqrt (sA ^ 2 * u + (1 - sA ^ 2) * v) = C := by linarith
    have hC_nonneg : 0 ≤ C := by rw [← hC_rad]; positivity
    have hu_lt : 2 * Real.sqrt u < C := by dsimp [C]; linarith
    have hv_le : 2 * Real.sqrt v ≤ C := by dsimp [C]; linarith
    have hu_sq : 4 * u < C ^ 2 := by
      have : (2 * Real.sqrt u) ^ 2 < C ^ 2 := by nlinarith [Real.sqrt_nonneg u]
      have hsq : (2 * Real.sqrt u) ^ 2 = 4 * u := by
        rw [mul_pow, Real.sq_sqrt (by dsimp [u]; positivity)]; ring
      linarith
    have hv_sq : 4 * v ≤ C ^ 2 := by
      have : (2 * Real.sqrt v) ^ 2 ≤ C ^ 2 := by nlinarith [Real.sqrt_nonneg v]
      have hsq : (2 * Real.sqrt v) ^ 2 = 4 * v := by
        rw [mul_pow, Real.sq_sqrt (by dsimp [v]; positivity)]; ring
      linarith
    have hrad_lt : 4 * (sA ^ 2 * u + (1 - sA ^ 2) * v) < C ^ 2 := by nlinarith
    have hC_sq : (2 * Real.sqrt (sA ^ 2 * u + (1 - sA ^ 2) * v)) ^ 2 =
        4 * (sA ^ 2 * u + (1 - sA ^ 2) * v) := by
      rw [mul_pow, Real.sq_sqrt (by dsimp [u, v]; positivity)]; ring
    rw [hC_rad] at hC_sq
    linarith
  refine ⟨hsA_zero, ?_⟩
  have heq_sA0 : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 + 2 * Real.sqrt v =
      (1 + α ^ 2) * (1 + β ^ 2) := by
    have h0 : sA ^ 2 * u + (1 - sA ^ 2) * v = v := by rw [hsA_zero]; ring
    rwa [h0] at heq_inner
  rw [branch_two_identity_nonneg hα hx hx1] at heq_sA0
  have hdiff0 : α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x = 0 :=
    sq_eq_zero_iff.mp (by linarith : (α * Real.sqrt (1 - x ^ 2 + β ^ 2) - x) ^ 2 = 0)
  have hx_eq : α * Real.sqrt (1 - x ^ 2 + β ^ 2) = x := sub_eq_zero.mp hdiff0
  have hsq : (α * Real.sqrt (1 - x ^ 2 + β ^ 2)) ^ 2 = x ^ 2 := congrArg (· ^ 2) hx_eq
  have hyβ : 0 ≤ 1 - x ^ 2 + β ^ 2 := add_nonneg (sub_nonneg.mpr hx1) (sq_nonneg β)
  rw [mul_pow, Real.sq_sqrt hyβ] at hsq
  have hpos : 0 < α ^ 2 + 1 := by positivity
  exact (eq_div_iff (ne_of_gt hpos)).mpr (by linear_combination -hsq)

/-- Uniqueness of optimal anticommutation parameters in the strict quantum region
(`Quantum-value.tex`, lines 66–81 & 188–202): for $\alpha, \beta \ge 0$ with
$\frac{2\beta}{1 + \beta^2} < \alpha^2$ and $\alpha^2 \beta^2 < 1$, $(0, s_B^*(\alpha, \beta))$
is the unique point in $[-1, 1]^2$ maximizing the fiber operator norm. -/
theorem tiltedCHSH_unique_optimal_anticommutation (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL1 : 2 * β / (1 + β ^ 2) < α ^ 2) (hLa : α ^ 2 * β ^ 2 < 1)
    (sA sB : Set.Icc (-1 : ℝ) 1)
    (hmax : ‖tiltedCHSHFiber α β sA sB‖ = ‖tiltedCHSHContinuous α β‖) :
    (sA : ℝ) = 0 ∧ (sB : ℝ) = optimalSBob α β := by
  have hab_le : |α * β| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hα hβ)]; nlinarith [mul_nonneg hα hβ]
  have hL1_lt : 4 * (1 + β) ^ 2 < 4 * (1 + α ^ 2) * (1 + β ^ 2) :=
    (localValue_one_lt_quantumValue_iff α β).mpr hL1
  have hsup : ‖tiltedCHSHContinuous α β‖ ^ 2 = 4 * (1 + α ^ 2) * (1 + β ^ 2) := by
    rw [tiltedCHSH_global_sup_norm_sq α β hα hβ,
      ite_eq_left_iff.mpr (fun h' ↦ absurd hab_le h'), max_eq_left (le_of_lt hL1_lt)]
  set x : ℝ := Real.sqrt ((1 + (sB : ℝ)) / 2)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = (1 + (sB : ℝ)) / 2 := Real.sq_sqrt (by linarith [sB.2.1])
  have hx1 : x ^ 2 ≤ 1 := by linarith [sB.2.2]
  have hsA1 : (sA : ℝ) ^ 2 ≤ 1 := by nlinarith [sA.2.1, sA.2.2]
  have heq_inner : (α * x) ^ 2 + (1 - x ^ 2) + β ^ 2 +
      2 * Real.sqrt ((sA : ℝ) ^ 2 * (β ^ 2 * ((α * x) ^ 2 + (1 - x ^ 2))) +
        (1 - (sA : ℝ) ^ 2) * ((α * x) ^ 2 * ((1 - x ^ 2) + β ^ 2))) =
      (1 + α ^ 2) * (1 + β ^ 2) := by
    have hfiber_sq : ‖tiltedCHSHFiber α β sA sB‖ ^ 2 = 4 * (1 + α ^ 2) * (1 + β ^ 2) := by
      rw [hmax, hsup]
    rw [fiber_norm_sq_eq_convex] at hfiber_sq
    linarith
  obtain ⟨hsA_zero, hx2_opt⟩ :=
    unique_optimal_inner_eq hα hβ hL1 hLa hx hx1 hsA1 heq_inner
  exact ⟨hsA_zero, optimalSBob_of_x_sq hx2 hx2_opt⟩

/-- Concrete disproof of $\alpha \mapsto \alpha^{-1}$ norm symmetry (`Quantum-value.tex`,
line 183): at $\alpha = 2, \beta = 0$, $\|\mathrm{CHSH}(2, 0)\|^2 = 20 \ne 5 =
\|\mathrm{CHSH}(2^{-1}, 0)\|^2$. -/
theorem tiltedCHSH_not_inv_alpha_symmetric :
    ¬ ∀ α β : ℝ, ‖tiltedCHSHContinuous α β‖ = ‖tiltedCHSHContinuous α⁻¹ β‖ := by
  intro hall
  have h2 : ‖tiltedCHSHContinuous 2 0‖ ^ 2 = 20 := by
    rw [tiltedCHSH_global_sup_norm_sq 2 0 (by norm_num) (by norm_num)]
    norm_num
  have hhalf : ‖tiltedCHSHContinuous (2 : ℝ)⁻¹ 0‖ ^ 2 = 5 := by
    rw [tiltedCHSH_global_sup_norm_sq (2 : ℝ)⁻¹ 0 (by norm_num) (by norm_num)]
    norm_num
  have heq := congrArg (· ^ 2) (hall 2 0)
  linarith

end Papers.arxiv_2302_08475
