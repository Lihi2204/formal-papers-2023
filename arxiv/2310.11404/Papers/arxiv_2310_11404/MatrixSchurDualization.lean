module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404v2, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Matrix Algebra, Augmented Quadratic Forms, and Block-Shear Dualization

Foundational matrix inequalities, homogeneous quadratic-form equivalences, Schur-complement
convexifications, and block-shear dualization lemmas for `arXiv:2310.11404v2` (*Synthesis of
constrained robust feedback policies and model predictive control*).

## Main declarations

- `Papers.arxiv_2310_11404.augVec`: augmented homogeneous coordinate vector `(1, xᵀ)ᵀ`.
- `Papers.arxiv_2310_11404.quadForm`: quadratic form evaluation `v ⬝ᵥ (M *ᵥ v)`.
- `Papers.arxiv_2310_11404.sigmaZero`, `Papers.arxiv_2310_11404.sqrtSigmaZero`: rank-one
  initial state outer product `Σ₀ = (1, x₀ᵀ)ᵀ (1, x₀ᵀ)` and its symmetric positive semidefinite
  square root `√Σ₀`.
- `Papers.arxiv_2310_11404.posSemidef_iff_forall_quadForm_augVec_nonneg`: characterization of
  positive semidefiniteness of a symmetric `(1 + n) × (1 + n)` matrix via `(1, xᵀ) M (1, xᵀ)ᵀ ≥ 0`.
- `Papers.arxiv_2310_11404.posDef_inv_le_inv_iff`: Loewner order antitonicity `P⁻¹ ≤ Q⁻¹ ↔ Q ≤ P`
  for positive definite matrices.
- `Papers.arxiv_2310_11404.dualization_block_shear`: dualization equivalence
  `(-(Rᵀ * Ψ * R)).PosSemidef ↔ (L * Ψ⁻¹ * Lᵀ).PosSemidef` for complementary block-shear matrices
  `R = fromRows 1 E` and `L = fromCols (-E) 1` and an invertible symmetric matrix `Ψ` of
  inertia `(card q, card p)`.

## Source correspondence

- Supports `Proposition 2.1` (`prop:PreliminaryInequaities`), `Theorem 2.3`
  (`thm:PeakGainControllerSynthesis`), `Theorem 2.4` (`thm:losslessCase`), `Proposition 3.1`
  (`prop:PreliminaryRobustInequaities`), `Theorem 3.2` (`thm:RobustPeakGainControllerSynthesis`),
  and `Theorem 4.2` (`thm:infiniteRobustPeakGainControllerSynthesis`) in `main.tex`
  (`arXiv:2310.11404v2`).
-/

public section

namespace Papers.arxiv_2310_11404

open Matrix
open scoped MatrixOrder

/-! ### 1. Augmented Vectors, Quadratic Forms, and Initial-State Outer Product -/

section Augmented

variable {n : ℕ}

/-- Augmented homogeneous coordinate vector `(1, xᵀ)ᵀ : Unit ⊕ Fin n → ℝ`. -/
def augVec (x : Fin n → ℝ) : Unit ⊕ Fin n → ℝ :=
  Sum.elim (fun _ ↦ (1 : ℝ)) x

theorem augVec_def (x : Fin n → ℝ) :
    augVec x = Sum.elim (fun _ ↦ (1 : ℝ)) x := by rfl

@[simp]
lemma augVec_inl (x : Fin n → ℝ) (u : Unit) : augVec x (Sum.inl u) = 1 := by rfl

@[simp]
lemma augVec_inr (x : Fin n → ℝ) (i : Fin n) : augVec x (Sum.inr i) = x i := by rfl

lemma augVec_ne_zero (x : Fin n → ℝ) : augVec x ≠ 0 := by
  intro h
  have h0 : augVec x (Sum.inl ()) = (0 : Unit ⊕ Fin n → ℝ) (Sum.inl ()) := congrFun h _
  simp at h0

/-- Real quadratic form `v ⬝ᵥ (M *ᵥ v)` associated to a square matrix `M`. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ (M *ᵥ v)

theorem quadForm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm M v = v ⬝ᵥ (M *ᵥ v) := by rfl

@[simp]
lemma quadForm_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    quadForm (0 : Matrix ι ι ℝ) v = 0 := by
  simp [quadForm]

@[simp]
lemma quadForm_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

@[simp]
lemma quadForm_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]

@[simp]
lemma quadForm_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (c • A) v = c * quadForm A v := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul]

theorem quadForm_conjTranspose_mul_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (v : κ → ℝ) :
    quadForm (Bᵀ * M * B) v = quadForm M (B *ᵥ v) := by
  calc
    v ⬝ᵥ ((Bᵀ * M * B) *ᵥ v)
        = v ⬝ᵥ (Bᵀ *ᵥ (M *ᵥ (B *ᵥ v))) := by simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (v ᵥ* Bᵀ) ⬝ᵥ (M *ᵥ (B *ᵥ v)) := Matrix.dotProduct_mulVec v Bᵀ (M *ᵥ (B *ᵥ v))
    _ = (B *ᵥ v) ⬝ᵥ (M *ᵥ (B *ᵥ v)) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- Rank-one initial-state matrix `Σ₀(x₀) = (1, x₀ᵀ)ᵀ (1, x₀ᵀ)`. -/
def sigmaZero (x₀ : Fin n → ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.vecMulVec (augVec x₀) (augVec x₀)

theorem sigmaZero_def (x₀ : Fin n → ℝ) :
    sigmaZero x₀ = Matrix.vecMulVec (augVec x₀) (augVec x₀) := by rfl

theorem sigmaZero_isSymm (x₀ : Fin n → ℝ) : (sigmaZero x₀).IsSymm := by
  ext i j
  simp [sigmaZero, Matrix.vecMulVec_apply, mul_comm]

theorem sigmaZero_posSemidef (x₀ : Fin n → ℝ) : (sigmaZero x₀).PosSemidef := by
  simpa [sigmaZero] using Matrix.posSemidef_vecMulVec_self_star (augVec x₀)

/-- Trace pairing identity `trace (P * Σ₀(x₀)) = (1, x₀ᵀ) P (1, x₀ᵀ)ᵀ`. -/
theorem trace_mul_sigmaZero (P : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (x₀ : Fin n → ℝ) :
    (P * sigmaZero x₀).trace = quadForm P (augVec x₀) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sigmaZero,
    Matrix.vecMulVec_apply, quadForm, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Explicit symmetric positive semidefinite square root `√Σ₀(x₀) = (1 + x₀ᵀ x₀)^(-1/2) Σ₀(x₀)`. -/
noncomputable def sqrtSigmaZero (x₀ : Fin n → ℝ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  (Real.sqrt (1 + x₀ ⬝ᵥ x₀))⁻¹ • sigmaZero x₀

theorem sqrtSigmaZero_def (x₀ : Fin n → ℝ) :
    sqrtSigmaZero x₀ = (Real.sqrt (1 + x₀ ⬝ᵥ x₀))⁻¹ • sigmaZero x₀ := by rfl

theorem sqrtSigmaZero_isSymm (x₀ : Fin n → ℝ) : (sqrtSigmaZero x₀).IsSymm :=
  (sigmaZero_isSymm x₀).smul _

theorem sqrtSigmaZero_posSemidef (x₀ : Fin n → ℝ) : (sqrtSigmaZero x₀).PosSemidef :=
  (sigmaZero_posSemidef x₀).smul (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma dotProduct_augVec_self (x₀ : Fin n → ℝ) :
    augVec x₀ ⬝ᵥ augVec x₀ = 1 + x₀ ⬝ᵥ x₀ := by
  simp [augVec, dotProduct, Fintype.sum_sum_type]

private lemma one_add_dotProduct_self_pos (x₀ : Fin n → ℝ) :
    0 < 1 + x₀ ⬝ᵥ x₀ := by
  have h0 : 0 ≤ x₀ ⬝ᵥ x₀ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x₀ i)
  linarith

private lemma sigmaZero_mul_sigmaZero (x₀ : Fin n → ℝ) :
    sigmaZero x₀ * sigmaZero x₀ = (1 + x₀ ⬝ᵥ x₀) • sigmaZero x₀ := by
  ext i j
  simp only [sigmaZero, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul]
  calc
    ∑ k, augVec x₀ i * augVec x₀ k * (augVec x₀ k * augVec x₀ j)
        = (augVec x₀ i * augVec x₀ j) * ∑ k, augVec x₀ k * augVec x₀ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = (1 + x₀ ⬝ᵥ x₀) * (augVec x₀ i * augVec x₀ j) := by
          rw [← dotProduct, dotProduct_augVec_self, mul_comm]

/-- Fundamental identity `(√Σ₀(x₀))² = Σ₀(x₀)`. -/
theorem sqrtSigmaZero_mul_self (x₀ : Fin n → ℝ) :
    sqrtSigmaZero x₀ * sqrtSigmaZero x₀ = sigmaZero x₀ := by
  have hpos := one_add_dotProduct_self_pos x₀
  have hsq : Real.sqrt (1 + x₀ ⬝ᵥ x₀) * Real.sqrt (1 + x₀ ⬝ᵥ x₀) = 1 + x₀ ⬝ᵥ x₀ :=
    Real.mul_self_sqrt hpos.le
  simp only [sqrtSigmaZero, Matrix.smul_mul, Matrix.mul_smul, sigmaZero_mul_sigmaZero,
    smul_smul]
  have hcoeff :
      (Real.sqrt (1 + x₀ ⬝ᵥ x₀))⁻¹ * ((Real.sqrt (1 + x₀ ⬝ᵥ x₀))⁻¹ * (1 + x₀ ⬝ᵥ x₀)) = 1 := by
    rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ hpos.ne']
  rw [hcoeff, one_smul]

end Augmented

/-! ### 2. Homogeneous Quadratic Forms and Matrix Inequality Equivalences -/

section QuadFormEquiv

variable {n : ℕ}

/-- A symmetric `(1 + n) × (1 + n)` matrix `M` is positive semidefinite if and only if
`(1, xᵀ) M (1, xᵀ)ᵀ ≥ 0` for all `x : Fin n → ℝ`. -/
theorem posSemidef_iff_forall_quadForm_augVec_nonneg
    {M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hM : M.IsSymm) :
    M.PosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ quadForm M (augVec x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ by simpa [quadForm] using h (augVec x), fun h ↦ ⟨by simpa using hM, ?_⟩⟩
  intro v
  have hnonzero : ∀ (t : ℝ) (y : Fin n → ℝ), t ≠ 0 →
      0 ≤ star (Sum.elim (fun _ ↦ t) y) ⬝ᵥ (M *ᵥ Sum.elim (fun _ ↦ t) y) := by
    intro t y ht
    have hv_eq : Sum.elim (fun _ ↦ t) y = t • augVec (t⁻¹ • y) := by
      ext (u | i)
      · simp [augVec]
      · simp [augVec, mul_inv_cancel_left₀ ht]
    have hx := h (t⁻¹ • y)
    simp only [hv_eq, star_trivial, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have hmul : 0 ≤ t * (t * quadForm M (augVec (t⁻¹ • y))) := by
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg t) hx
    simpa [quadForm] using hmul
  have hquad : ∀ (t : ℝ) (y : Fin n → ℝ),
      0 ≤ star (Sum.elim (fun _ ↦ t) y) ⬝ᵥ (M *ᵥ Sum.elim (fun _ ↦ t) y) := by
    intro t y
    by_cases ht : t = 0
    · subst ht
      let f : ℝ → ℝ := fun ε ↦
        star (Sum.elim (fun _ ↦ ε) y) ⬝ᵥ (M *ᵥ Sum.elim (fun _ ↦ ε) y)
      have hseq : ∀ k : ℕ, 0 ≤ f (1 / ((k : ℝ) + 1)) := fun k ↦
        hnonzero _ y (by positivity)
      have hcont : Continuous f := by
        unfold f
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
        fun_prop
      have hlim : Filter.Tendsto (fun k : ℕ ↦ f (1 / ((k : ℝ) + 1))) Filter.atTop (nhds (f 0)) :=
        hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto' hlim hseq
    · exact hnonzero t y ht
  have hv : v = Sum.elim (fun _ ↦ v (Sum.inl ())) (fun i ↦ v (Sum.inr i)) := by
    ext (u | i) <;> rfl
  rw [hv]
  exact hquad _ _

end QuadFormEquiv

/-! ### 3. Congruence, Inverse Antitonicity, and Block-Shear Dualization -/

section CongruenceAndInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric congruence invariance of `Matrix.PosSemidef` for invertible `P`. -/
theorem IsUnit.posSemidef_transpose_mul_self_iff {P X : Matrix ι ι ℝ} (hP : IsUnit P) :
    (Pᵀ * X * P).PosSemidef ↔ X.PosSemidef := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.posSemidef_star_left_conjugate_iff (x := X)

/-- Symmetric congruence invariance of `Matrix.PosDef` for invertible `P`. -/
theorem IsUnit.posDef_transpose_mul_self_iff {P X : Matrix ι ι ℝ} (hP : IsUnit P) :
    (Pᵀ * X * P).PosDef ↔ X.PosDef := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.posDef_star_left_conjugate_iff (x := X)

/-- Loewner order antitonicity of matrix inversion on positive definite matrices:
`P⁻¹ ≤ Q⁻¹ ↔ Q ≤ P` for `P, Q : Matrix ι ι ℝ` with `P.PosDef` and `Q.PosDef`. -/
theorem posDef_inv_le_inv_iff {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    P⁻¹ ≤ Q⁻¹ ↔ Q ≤ P := by
  let _ : Invertible P := hP.isUnit.invertible
  let _ : Invertible Q := hQ.isUnit.invertible
  have h1 : (Q⁻¹ - P⁻¹).PosSemidef ↔
      (fromBlocks P (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)ᴴ Q⁻¹).PosSemidef := by
    have h := Matrix.PosDef.fromBlocks₁₁ (1 : Matrix ι ι ℝ) Q⁻¹ hP
    simpa [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using h.symm
  have hQinv : Q⁻¹.PosDef := hQ.inv
  let _ : Invertible Q⁻¹ := hQinv.isUnit.invertible
  have h2 : (fromBlocks P (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)ᴴ Q⁻¹).PosSemidef ↔
      (P - Q).PosSemidef := by
    have h := Matrix.PosDef.fromBlocks₂₂ P (1 : Matrix ι ι ℝ) hQinv
    simpa [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.inv_inv_of_invertible] using h
  rw [Matrix.le_iff, Matrix.le_iff, h1, h2]

end CongruenceAndInverse

section Dualization

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- Complementary right block-shear matrix `R(E) = [I_p; E] : Matrix (p ⊕ q) p ℝ`. -/
def rightShear (E : Matrix q p ℝ) : Matrix (p ⊕ q) p ℝ :=
  Matrix.fromRows 1 E

omit [Fintype p] [Fintype q] [DecidableEq q] in
theorem rightShear_def (E : Matrix q p ℝ) :
    rightShear E = Matrix.fromRows 1 E := by rfl

/-- Complementary left block-shear matrix `L(E) = [-E, I_q] : Matrix q (p ⊕ q) ℝ`. -/
def leftShear (E : Matrix q p ℝ) : Matrix q (p ⊕ q) ℝ :=
  Matrix.fromCols (-E) 1

omit [Fintype p] [DecidableEq p] [Fintype q] in
theorem leftShear_def (E : Matrix q p ℝ) :
    leftShear E = Matrix.fromCols (-E) 1 := by rfl

/-- Ambient invertible lower block-triangular shear `S(E) = [I_p, 0; E, I_q]`. -/
def ambientShear (E : Matrix q p ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks 1 0 E 1

theorem ambientShear_isUnit (E : Matrix q p ℝ) : IsUnit (ambientShear E) := by
  simp [ambientShear, Matrix.isUnit_fromBlocks_zero₁₂]

theorem ambientShear_inv (E : Matrix q p ℝ) :
    (ambientShear E)⁻¹ = Matrix.fromBlocks 1 0 (-E) 1 := by
  simp [ambientShear, Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff]

theorem toBlocks₁₁_transpose_ambientShear_mul (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (E : Matrix q p ℝ) :
    ((ambientShear E)ᵀ * Ψ * ambientShear E).toBlocks₁₁ =
      (rightShear E)ᵀ * Ψ * rightShear E := by
  ext i j
  simp [ambientShear, rightShear, Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.fromBlocks,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Fintype.sum_sum_type,
    Matrix.one_apply, Function.swap, Sum.elim_inl, Sum.elim_inr]

theorem toBlocks₂₂_ambientShear_inv_mul (Φinv : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (E : Matrix q p ℝ) :
    ((ambientShear E)⁻¹ * Φinv * (ambientShear E)⁻¹ᵀ).toBlocks₂₂ =
      leftShear E * Φinv * (leftShear E)ᵀ := by
  rw [ambientShear_inv]
  ext i j
  simp [leftShear, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.fromBlocks, Matrix.fromCols,
    Fintype.sum_sum_type, Matrix.one_apply, Function.swap, Sum.elim_inl, Sum.elim_inr]

private lemma nondegenerate_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (hSu : IsUnit S) :
    S.toQuadraticForm'.Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    (hker := (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_)
  have hdet : S.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det S).mp hSu |>.ne_zero
  by_contra hv0
  have hmul_ne : S *ᵥ v ≠ 0 :=
    (Matrix.mulVec_injective_of_det_ne_zero hdet).ne_iff' (Matrix.mulVec_zero S) |>.2 hv0
  have hw : S.toQuadraticForm'.polarBilin v (S *ᵥ v) = 0 := by
    rw [LinearMap.mem_ker.mp hv, LinearMap.zero_apply]
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    Matrix.toQuadraticForm'_apply] at hw
  have hsym : (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ S *ᵥ (S *ᵥ v) := by
    have hq := quadForm_conjTranspose_mul_mul (1 : Matrix m m ℝ) S v
    simp only [quadForm, hS.eq, Matrix.mul_one, Matrix.one_mulVec] at hq
    rw [← Matrix.mulVec_mulVec] at hq
    exact hq.symm
  have hadd : (v + S *ᵥ v) ⬝ᵥ S *ᵥ (v + S *ᵥ v) =
      v ⬝ᵥ S *ᵥ v + (S *ᵥ v) ⬝ᵥ S *ᵥ (S *ᵥ v) + 2 * ((S *ᵥ v) ⬝ᵥ (S *ᵥ v)) := by
    simp only [Matrix.mulVec_add, dotProduct_add, hsym, dotProduct_comm]
    ring
  have hpos : 0 < (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hmul_ne
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_self_pos.mpr hi
  linarith

private lemma posDef_of_signature_eq_card {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (hsig : S.signature = (Fintype.card m : ℤ)) :
    S.PosDef := by
  classical
  rw [Matrix.signature_def] at hsig
  have hpos_le : sigPos S.toQuadraticForm' ≤ Fintype.card m := by
    simpa using _root_.sigPos_le_finrank S.toQuadraticForm'
  have hneg_zero : sigNeg S.toQuadraticForm' = 0 := by omega
  have hpos_eq : sigPos S.toQuadraticForm' = Fintype.card m := by omega
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := S.toQuadraticForm')
  have hfin : Module.finrank ℝ (m → ℝ) = Fintype.card m := by simp
  rw [hpos_eq, hneg_zero, hfin] at hsum
  have hrad_bot : S.toQuadraticForm'.radical = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hqf_pos : S.toQuadraticForm'.PosDef :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot S.toQuadraticForm').mpr
      ⟨hneg_zero, hrad_bot⟩
  exact Matrix.PosDef.of_toQuadraticForm' hS hqf_pos

private theorem dualization_block_forward {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (M : Matrix (a ⊕ b) (a ⊕ b) ℝ) (hM : M.IsSymm) (hMu : IsUnit M)
    (hMsig : M.signature = (Fintype.card b : ℤ) - (Fintype.card a : ℤ))
    (hM11 : (-M.toBlocks₁₁).PosSemidef) : M⁻¹.toBlocks₂₂.PosSemidef := by
  let Mε : ℝ → Matrix (a ⊕ b) (a ⊕ b) ℝ := fun ε ↦
    fromBlocks (M.toBlocks₁₁ - ε • 1) M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
  have hMε_psd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ((Mε ε)⁻¹.toBlocks₂₂).PosSemidef := by
    have hMnondeg : M.toQuadraticForm'.Nondegenerate := nondegenerate_of_isUnit hM hMu
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate M.toQuadraticForm' hMnondeg
    have hfin_ab : Module.finrank ℝ (a ⊕ b → ℝ) = Fintype.card a + Fintype.card b := by simp
    rw [Matrix.signature_def] at hMsig
    have hsigPos_eq : sigPos M.toQuadraticForm' = Fintype.card b := by omega
    obtain ⟨W, hW_dim, hW_pos⟩ :=
      QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef M.toQuadraticForm'
    rw [hsigPos_eq] at hW_dim
    obtain ⟨c, hc_pos, hc_bound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ W, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
      by_cases hb_empty : IsEmpty b
      · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
        have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp (by simp [hW_dim])
        rw [hW_bot, Submodule.mem_bot] at hv
        simp [hv]
      · have hb_nonempty : Nonempty b := not_isEmpty_iff.mp hb_empty
        have hW_pos_dim : 0 < Module.finrank ℝ W := by
          rw [hW_dim]
          exact Fintype.card_pos
        have hW_nontriv : Nontrivial W :=
          Module.nontrivial_of_finrank_pos (R := ℝ) (M := W) hW_pos_dim
        let toEuc : (a ⊕ b → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (a ⊕ b) :=
          (WithLp.linearEquiv 2 ℝ (a ⊕ b → ℝ)).symm
        let WE : Submodule ℝ (EuclideanSpace ℝ (a ⊕ b)) := W.map toEuc.toLinearMap
        have hWE_closed : IsClosed (WE : Set (EuclideanSpace ℝ (a ⊕ b))) :=
          Submodule.isClosed_of_finiteDimensional WE
        let S1 : Set (EuclideanSpace ℝ (a ⊕ b)) :=
          (WE : Set (EuclideanSpace ℝ (a ⊕ b))) ∩ Metric.sphere 0 1
        have hS1_compact : IsCompact S1 :=
          (isCompact_sphere (0 : EuclideanSpace ℝ (a ⊕ b)) 1).inter_left hWE_closed
        have hS1_nonempty : S1.Nonempty := by
          obtain ⟨⟨w0, hw0W⟩, hw0_ne⟩ := exists_ne (0 : W)
          have hw0_ne' : w0 ≠ 0 := fun h ↦ hw0_ne (Subtype.ext h)
          let u : EuclideanSpace ℝ (a ⊕ b) := toEuc w0
          have hu_ne : u ≠ 0 := by simpa [u] using hw0_ne'
          refine ⟨‖u‖⁻¹ • u, WE.smul_mem _ ⟨w0, hw0W, rfl⟩, ?_⟩
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
        let qf : EuclideanSpace ℝ (a ⊕ b) → ℝ := fun u ↦ (toEuc.symm u) ⬝ᵥ (M *ᵥ toEuc.symm u)
        have hqf_cont : Continuous qf := by
          unfold qf
          simp only [dotProduct, Matrix.mulVec]
          fun_prop
        obtain ⟨u0, hu0S1, hu0_min⟩ := hS1_compact.exists_isMinOn hS1_nonempty hqf_cont.continuousOn
        have hu0_norm : ‖u0‖ = 1 := by simpa using hu0S1.2
        have hu0_ne : u0 ≠ 0 := by intro h; simp [h] at hu0_norm
        obtain ⟨w0, hw0W, rfl⟩ := hu0S1.1
        have hw0_ne : w0 ≠ 0 := by intro h; simp [h] at hu0_ne
        have hc0 : 0 < qf (toEuc w0) := by
          have hw0_sub_ne : (⟨w0, hw0W⟩ : W) ≠ 0 := by simpa using hw0_ne
          have hpos0 := hW_pos ⟨w0, hw0W⟩ hw0_sub_ne
          simpa [qf, QuadraticMap.restrict_apply, Matrix.toQuadraticForm'_apply] using hpos0
        refine ⟨qf (toEuc w0), hc0, fun v hvW ↦ ?_⟩
        by_cases hv0 : v = 0
        · simp [hv0]
        · let u := toEuc v
          have hu_ne : u ≠ 0 := by simpa [u] using hv0
          have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
          have hunit : ‖u‖⁻¹ • u ∈ S1 :=
            ⟨WE.smul_mem _ ⟨v, hvW, rfl⟩, by simp [norm_smul, inv_mul_cancel₀ hu_norm_pos.ne']⟩
          have hle : qf (toEuc w0) ≤ qf (‖u‖⁻¹ • u) := hu0_min hunit
          have hquad_scale : qf (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * (v ⬝ᵥ (M *ᵥ v)) := by
            simp only [qf, map_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
              smul_eq_mul, LinearEquiv.symm_apply_apply, u]
            ring
          have hnorm_sq : u ⬝ᵥ u = ‖u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hquad_scale] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖u‖)
          rw [mul_inv_cancel_left₀ (sq_pos_of_pos hu_norm_pos).ne', ← hnorm_sq, mul_comm] at hmul
          exact hmul
    filter_upwards [Ioo_mem_nhdsGT hc_pos] with ε ⟨hε_pos, hε_lt⟩
    let Aε := M.toBlocks₁₁ - ε • (1 : Matrix a a ℝ)
    have hnegAε : (-Aε).PosDef := by
      have heq : -Aε = (-M.toBlocks₁₁) + ε • (1 : Matrix a a ℝ) := by
        simp [Aε, sub_eq_add_neg, add_comm]
      rw [heq]
      exact Matrix.PosDef.posSemidef_add hM11 (Matrix.PosDef.one.smul hε_pos)
    have hAε_symm : Aε.IsSymm := by
      have h1 : (-Aε).IsSymm := by simpa using hnegAε.1
      simpa using h1.neg
    have hAε_unit : IsUnit Aε := by
      simpa using hnegAε.isUnit.neg
    have hAε_sig : Aε.signature = -(Fintype.card a : ℤ) := by
      have hnegH : (-Aε).IsHermitian := by simpa using hnegAε.1
      have heig := (hnegH.posDef_iff_eigenvalues_pos).mp hnegAε
      have hcongr := hnegH.spectral_theorem
      have hUdet : IsUnit (hnegH.eigenvectorUnitary : Matrix a a ℝ).det := by
        rw [← Matrix.isUnit_iff_isUnit_det]
        exact ⟨⟨_, _, hnegH.eigenvectorUnitary.2.2, hnegH.eigenvectorUnitary.2.1⟩, rfl⟩
      have hsig_neg : (-Aε).signature = (Fintype.card a : ℤ) := by
        rw [hcongr]
        simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [Matrix.signature_congr hUdet, Matrix.signature_diagonal]
        have hsum_one : ∑ i : a, (if 0 < hnegH.eigenvalues i then (1 : ℤ)
            else if hnegH.eigenvalues i < 0 then -1 else 0) = (Fintype.card a : ℤ) := by
          simp [heig]
        exact hsum_one
      rw [Matrix.signature_neg] at hsig_neg
      omega
    have hMε_pos_on_W : (QuadraticMap.restrict (Mε ε).toQuadraticForm' W).PosDef := by
      intro w hw0
      have hwW : (w : a ⊕ b → ℝ) ∈ W := w.2
      have hw_ne : (w : a ⊕ b → ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hw0
      have hdot_pos : 0 < (w : a ⊕ b → ℝ) ⬝ᵥ (w : a ⊕ b → ℝ) := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
        refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
        exact mul_self_pos.mpr hi
      have hdiff : (w : a ⊕ b → ℝ) ⬝ᵥ ((Mε ε) *ᵥ (w : a ⊕ b → ℝ)) =
          (w : a ⊕ b → ℝ) ⬝ᵥ (M *ᵥ (w : a ⊕ b → ℝ)) -
            ε * ∑ i : a, ((w : a ⊕ b → ℝ) (Sum.inl i)) ^ 2 := by
        have hMε_eq : Mε ε = M - fromBlocks (ε • (1 : Matrix a a ℝ)) 0 0 0 := by
          ext (i | i) (j | j)
          · simp [Mε, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₁, sub_eq_add_neg]
          · simp [Mε, Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₂]
          · simp [Mε, Matrix.fromBlocks_apply₂₁, Matrix.toBlocks₂₁]
          · simp [Mε, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₂]
        rw [hMε_eq, Matrix.sub_mulVec, dotProduct_sub]
        congr 1
        have hsum_eq :
            (w : a ⊕ b → ℝ) ⬝ᵥ
                ((fromBlocks (ε • (1 : Matrix a a ℝ)) 0 0 0) *ᵥ (w : a ⊕ b → ℝ)) =
              ε * ∑ i : a, ((w : a ⊕ b → ℝ) (Sum.inl i)) ^ 2 := by
          suffices hsum_eq' :
              ∑ x : a, (w : a ⊕ b → ℝ) (Sum.inl x) * ((w : a ⊕ b → ℝ) (Sum.inl x) * ε) =
                (∑ x : a, (w : a ⊕ b → ℝ) (Sum.inl x) * (w : a ⊕ b → ℝ) (Sum.inl x)) * ε by
            simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.one_apply, sq, mul_comm (ε : ℝ)] using hsum_eq'
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        exact hsum_eq
      have hsub_le : ∑ i : a, ((w : a ⊕ b → ℝ) (Sum.inl i)) ^ 2 ≤
          (w : a ⊕ b → ℝ) ⬝ᵥ (w : a ⊕ b → ℝ) := by
        simp only [dotProduct, Fintype.sum_sum_type, sq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
      have hbound := hc_bound (w : a ⊕ b → ℝ) hwW
      have hlin1 : 0 ≤ ε * ((w : a ⊕ b → ℝ) ⬝ᵥ (w : a ⊕ b → ℝ) -
          ∑ i : a, ((w : a ⊕ b → ℝ) (Sum.inl i)) ^ 2) :=
        mul_nonneg hε_pos.le (sub_nonneg.mpr hsub_le)
      have hlin2 : 0 < (c - ε) * ((w : a ⊕ b → ℝ) ⬝ᵥ (w : a ⊕ b → ℝ)) :=
        mul_pos (sub_pos.mpr hε_lt) hdot_pos
      simp only [QuadraticMap.restrict_apply, Matrix.toQuadraticForm'_apply]
      linarith
    have hsigPos_Mε : Fintype.card b ≤ sigPos (Mε ε).toQuadraticForm' := by
      have hle := QuadraticForm.sigPos_restrict_le (Mε ε).toQuadraticForm' W
      have hpos_W : sigPos (QuadraticMap.restrict (Mε ε).toQuadraticForm' W) = Fintype.card b := by
        have hpos_fin :=
          (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot
            (QuadraticMap.restrict (Mε ε).toQuadraticForm' W)).mp hMε_pos_on_W
        have hnondeg_W : (QuadraticMap.restrict (Mε ε).toQuadraticForm' W).Nondegenerate := by
          refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
            (hker := (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
          by_contra hx0
          have hpos := hMε_pos_on_W x hx0
          have h0 : (QuadraticMap.restrict (Mε ε).toQuadraticForm' W).polarBilin x x = 0 := by
            rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply]
          simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
            nsmul_eq_mul, Nat.cast_ofNat] at h0
          linarith
        have hsum_W := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
          (QuadraticMap.restrict (Mε ε).toQuadraticForm' W) hnondeg_W
        rw [hW_dim, hpos_fin.1] at hsum_W
        omega
      omega
    have hsig_Mε_ge : (Fintype.card b : ℤ) - (Fintype.card a : ℤ) ≤ (Mε ε).signature := by
      have htot := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (Mε ε).toQuadraticForm')
      have hfin_ab' : Module.finrank ℝ (a ⊕ b → ℝ) = Fintype.card a + Fintype.card b := by simp
      rw [Matrix.signature_def]
      omega
    let Sε := M.toBlocks₂₂ - M.toBlocks₂₁ * Aε⁻¹ * M.toBlocks₁₂
    have hM21 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
      ext i j
      exact hM.apply (Sum.inl j) (Sum.inr i)
    have hM22 : M.toBlocks₂₂ᵀ = M.toBlocks₂₂ := by
      ext i j
      exact hM.apply (Sum.inr i) (Sum.inr j)
    have hSε_symm : Sε.IsSymm := by
      simp [Sε, hM21, hM22, IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
        hAε_symm.inv.eq, Matrix.mul_assoc]
    let _ : Invertible Aε := hAε_unit.invertible
    let L₀ : Matrix (a ⊕ b) (a ⊕ b) ℝ := fromBlocks 1 0 (M.toBlocks₂₁ * Aε⁻¹) 1
    have hL₀_det : IsUnit L₀.det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      simp [L₀, Matrix.isUnit_fromBlocks_zero₁₂]
    have hMε_ldu : Mε ε = L₀ * fromBlocks Aε 0 0 Sε * L₀ᵀ := by
      have hldu := Matrix.fromBlocks_eq_of_invertible₁₁ Aε M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
      have hL₀T : L₀ᵀ = fromBlocks 1 (Aε⁻¹ * M.toBlocks₁₂) 0 1 := by
        simp [L₀, Matrix.fromBlocks_transpose, hM21, hAε_symm.inv.eq]
      simpa [Mε, Aε, Sε, L₀, hL₀T, Matrix.invOf_eq_nonsing_inv] using hldu
    have hMε_sig_eq : (Mε ε).signature = Aε.signature + Sε.signature := by
      rw [hMε_ldu, Matrix.signature_congr hL₀_det, Matrix.signature_fromBlocks_zero]
    have hSε_sig_le : Sε.signature ≤ (Fintype.card b : ℤ) := by
      rw [Matrix.signature_def]
      have hpos_le : sigPos Sε.toQuadraticForm' ≤ Fintype.card b := by
        simpa using _root_.sigPos_le_finrank Sε.toQuadraticForm'
      omega
    have hSε_sig : Sε.signature = (Fintype.card b : ℤ) := by omega
    have hSε_posDef : Sε.PosDef := posDef_of_signature_eq_card hSε_symm hSε_sig
    let _ : Invertible Sε := hSε_posDef.isUnit.invertible
    have hMε_inv22 : (Mε ε)⁻¹.toBlocks₂₂ = Sε⁻¹ := by
      have hinv_eq : (Mε ε)⁻¹ = L₀ᵀ⁻¹ * fromBlocks Aε⁻¹ 0 0 Sε⁻¹ * L₀⁻¹ := by
        have h1 : (L₀ * fromBlocks Aε 0 0 Sε * L₀ᵀ)⁻¹ =
            L₀ᵀ⁻¹ * (L₀ * fromBlocks Aε 0 0 Sε)⁻¹ :=
          Matrix.mul_inv_rev _ _
        have h2 : (L₀ * fromBlocks Aε 0 0 Sε)⁻¹ =
            (fromBlocks Aε 0 0 Sε)⁻¹ * L₀⁻¹ :=
          Matrix.mul_inv_rev _ _
        have hdiag_inv : (fromBlocks Aε 0 0 Sε)⁻¹ = fromBlocks Aε⁻¹ 0 0 Sε⁻¹ := by
          rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff Aε 0 Sε
            ⟨fun _ ↦ hSε_posDef.isUnit, fun _ ↦ hAε_unit⟩]
          simp
        rw [hMε_ldu, h1, h2, hdiag_inv, Matrix.mul_assoc]
      have hL₀Tinv : L₀ᵀ⁻¹ = fromBlocks 1 (-(Aε⁻¹ * M.toBlocks₁₂)) 0 1 := by
        have hL₀T : L₀ᵀ = fromBlocks 1 (Aε⁻¹ * M.toBlocks₁₂) 0 1 := by
          simp [L₀, Matrix.fromBlocks_transpose, hM21, hAε_symm.inv.eq]
        rw [hL₀T, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff (1 : Matrix a a ℝ)
          (Aε⁻¹ * M.toBlocks₁₂) (1 : Matrix b b ℝ) ⟨fun _ ↦ isUnit_one, fun _ ↦ isUnit_one⟩]
        simp
      have hL₀inv : L₀⁻¹ = fromBlocks 1 0 (-(M.toBlocks₂₁ * Aε⁻¹)) 1 := by
        rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff (1 : Matrix a a ℝ)
          (M.toBlocks₂₁ * Aε⁻¹) (1 : Matrix b b ℝ) ⟨fun _ ↦ isUnit_one, fun _ ↦ isUnit_one⟩]
        simp
      rw [hinv_eq, hL₀Tinv, hL₀inv]
      ext i j
      simp [Matrix.fromBlocks_multiply, Matrix.toBlocks₂₂]
    rw [hMε_inv22]
    exact hSε_posDef.inv.posSemidef
  have hMε_cont : Continuous Mε := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Mε, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [Mε, Matrix.fromBlocks_apply₁₂]
      exact continuous_const
    · simp only [Mε, Matrix.fromBlocks_apply₂₁]
      exact continuous_const
    · simp only [Mε, Matrix.fromBlocks_apply₂₂]
      exact continuous_const
  have hMε_zero : Mε 0 = M := by
    ext (i | i) (j | j)
    · simp [Mε, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₁]
    · simp [Mε, Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₂]
    · simp [Mε, Matrix.fromBlocks_apply₂₁, Matrix.toBlocks₂₁]
    · simp [Mε, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₂]
  have hdet_cont : Continuous (fun ε ↦ (Mε ε).det) :=
    hMε_cont.matrix_det
  have hdet_ne : (Mε 0).det ≠ 0 := by
    rw [hMε_zero]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hMu |>.ne_zero
  have hadj_cont : Continuous (fun ε ↦ (Mε ε).adjugate) :=
    hMε_cont.matrix_adjugate
  have hinv_contAt : ContinuousAt (fun ε ↦ (Mε ε)⁻¹) 0 := by
    have hinv_eq : (fun ε ↦ (Mε ε)⁻¹) = fun ε ↦ (Mε ε).det⁻¹ • (Mε ε).adjugate := by
      ext ε : 1
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hinv_eq]
    exact (hdet_cont.continuousAt.inv₀ hdet_ne).smul hadj_cont.continuousAt
  have hMε_inv_tendsto :
      Filter.Tendsto (fun ε ↦ (Mε ε)⁻¹.toBlocks₂₂)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (M⁻¹.toBlocks₂₂)) := by
    have h1 : Filter.Tendsto (fun ε ↦ (Mε ε)⁻¹)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds M⁻¹) := by
      have h0 := hinv_contAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hMε_zero] at h0
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h1) (Sum.inr i))) (Sum.inr j)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hMε_inv_tendsto hMε_psd

/-- **Block-Matrix Dualization Lemma** (for complementary block-shear matrices `R(E) = [I_p; E]`
and `L(E) = [-E, I_q]`): if `Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ` is symmetric, invertible, and has
signature `card q - card p`, then `-(R(E)ᵀ * Ψ * R(E))` is positive semidefinite if and only if
`L(E) * Ψ⁻¹ * L(E)ᵀ` is positive semidefinite. -/
theorem dualization_block_shear {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (hΨu : IsUnit Ψ)
    (hsig : Ψ.signature = (Fintype.card q : ℤ) - (Fintype.card p : ℤ))
    (E : Matrix q p ℝ) :
    (-((rightShear E)ᵀ * Ψ * rightShear E)).PosSemidef ↔
      (leftShear E * Ψ⁻¹ * (leftShear E)ᵀ).PosSemidef := by
  let S := ambientShear E
  have hSu : IsUnit S := ambientShear_isUnit E
  let Φ : Matrix (p ⊕ q) (p ⊕ q) ℝ := Sᵀ * Ψ * S
  have hΦ : Φ.IsSymm := by
    simp [Φ, IsSymm, Matrix.transpose_mul, hΨ.eq, Matrix.mul_assoc]
  have hΦu : IsUnit Φ := by
    have hSTu : IsUnit Sᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det S).mp hSu
    exact (hSTu.mul hΨu).mul hSu
  have hΦsig : Φ.signature = (Fintype.card q : ℤ) - (Fintype.card p : ℤ) := by
    have hSTdet : IsUnit Sᵀ.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det S).mp hSu
    simpa [Φ, Matrix.transpose_transpose] using (Matrix.signature_congr hSTdet Ψ).trans hsig
  have hΦinv : Φ⁻¹ = S⁻¹ * Ψ⁻¹ * S⁻¹ᵀ := by
    have h1 : (Sᵀ * Ψ * S)⁻¹ = S⁻¹ * (Sᵀ * Ψ)⁻¹ :=
      Matrix.mul_inv_rev (Sᵀ * Ψ) S
    have h2 : (Sᵀ * Ψ)⁻¹ = Ψ⁻¹ * Sᵀ⁻¹ :=
      Matrix.mul_inv_rev Sᵀ Ψ
    rw [show Φ = Sᵀ * Ψ * S from rfl, h1, h2, ← Matrix.mul_assoc, Matrix.transpose_nonsing_inv]
  have h11 : Φ.toBlocks₁₁ = (rightShear E)ᵀ * Ψ * rightShear E :=
    toBlocks₁₁_transpose_ambientShear_mul Ψ E
  have h22 : Φ⁻¹.toBlocks₂₂ = leftShear E * Ψ⁻¹ * (leftShear E)ᵀ := by
    rw [hΦinv]
    exact toBlocks₂₂_ambientShear_inv_mul Ψ⁻¹ E
  rw [← h11, ← h22]
  refine ⟨dualization_block_forward Φ hΦ hΦu hΦsig, fun hR ↦ ?_⟩
  let e : q ⊕ p ≃ p ⊕ q := Equiv.sumComm q p
  let N : Matrix (q ⊕ p) (q ⊕ p) ℝ := (-Φ⁻¹).submatrix e e
  have hN : N.IsSymm := hΦ.inv.neg.submatrix e
  have hΦinv_u : IsUnit Φ⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hΦu
  have hNu : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det (-Φ⁻¹)).mp hΦinv_u.neg
  have hNsig : N.signature = (Fintype.card p : ℤ) - (Fintype.card q : ℤ) := by
    have hsub : N.signature = (-Φ⁻¹).signature := by
      have hrew : (-Φ⁻¹).submatrix e.symm.symm e.symm.symm = N := rfl
      rw [← hrew]
      exact Matrix.signature_submatrix_equiv_self e.symm (-Φ⁻¹)
    rw [hsub, Matrix.signature_neg]
    have hinv_sig : Φ⁻¹.signature = Φ.signature := by
      have hΦdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦu
      have hcongr : Φ⁻¹ * Φ * Φ⁻¹ᵀ = Φ⁻¹ := by
        rw [Matrix.nonsing_inv_mul Φ hΦdet, Matrix.one_mul, hΦ.inv.eq]
      have hdet : IsUnit Φ⁻¹.det := (Matrix.isUnit_iff_isUnit_det Φ⁻¹).mp hΦinv_u
      have hc := Matrix.signature_congr hdet Φ
      rwa [hcongr] at hc
    rw [hinv_sig, hΦsig]
    ring
  have hN11 : (-N.toBlocks₁₁).PosSemidef := by
    have heq : -N.toBlocks₁₁ = Φ⁻¹.toBlocks₂₂ := by
      ext i j
      simp [N, e, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
    rwa [heq]
  have hN22 := dualization_block_forward N hN hNu hNsig hN11
  have hNinv22 : N⁻¹.toBlocks₂₂ = -Φ.toBlocks₁₁ := by
    let _ : Invertible Φ := hΦu.invertible
    have hNinv : N⁻¹ = (-Φ).submatrix e e := by
      apply Matrix.inv_eq_right_inv
      rw [← Matrix.submatrix_mul _ _ _ e _ e.bijective]
      ext i j
      simp [Matrix.one_apply, e.injective.eq_iff]
    ext i j
    simp [hNinv, e, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
  rwa [hNinv22] at hN22

end Dualization

end Papers.arxiv_2310_11404
