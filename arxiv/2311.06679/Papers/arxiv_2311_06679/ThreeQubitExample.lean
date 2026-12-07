module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v3), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06679.BipartiteEntangledHamiltonian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Three-Qubit Entangled Metrology Benchmark

Formalizes the three-qubit non-interacting Hamiltonian benchmark
(`H_A = ω₀ (σ_z^{(1)} + σ_z^{(2)})`, `H_B = Δ σ_z^{(3)}`) with Bell-like subspace basis states on
subsystem `A` and orthogonal spin states `|φ_θ⟩`, `|φ_{θ - π}⟩` on subsystem `B`
(`LCC-main-v3.tex`, `L487-L497`, `L1040-L1050`), together with a concrete joint-hypothesis
non-vacuity instantiation, under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace
open scoped ComplexOrder Kronecker Matrix

section ThreeQubitExample

/-- Pauli `σ_z = diag(1, -1)` (`L488`). -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Two-qubit Hamiltonian `H_A = ω₀ (σ_z ⊗ I + I ⊗ σ_z)` (`L488`). -/
def threeQubitHA (ω₀ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (ω₀ : ℂ) • nonInteractingHam sigmaZ sigmaZ

/-- One-qubit Hamiltonian `H_B = Δ σ_z` (`L489`). -/
def threeQubitHB (Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Δ : ℂ) • sigmaZ

/-- Shifted one-qubit Hamiltonian `H_B - ⟨H_B⟩ I` with zero average energy (`L874`, `L1045`). -/
def threeQubitHBShifted (Δ p₁ p₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  threeQubitHB Δ - ((Δ * (p₁ - p₂) * Real.cos θ : ℝ) : ℂ) • 1

/-- Two-qubit Bell-like basis states `|φ_1^A⟩ = (|00⟩ + |11⟩)/√2` and
`|φ_2^A⟩ = (|01⟩ + |10⟩)/√2` (`L490-L491`). -/
def threeQubitPhiA : Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2)
  | 0 => WithLp.toLp 2 fun ij ↦
      if ij = (0, 0) ∨ ij = (1, 1) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
  | 1 => WithLp.toLp 2 fun ij ↦
      if ij = (0, 1) ∨ ij = (1, 0) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0

/-- Orthogonal two-qubit state `|φ_1^{⊥A}⟩ = (|00⟩ - |11⟩)/√2` (`L495`). -/
def threeQubitPhiPerpA : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun ij ↦
    if ij = (0, 0) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else if ij = (1, 1) then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- One-qubit orthonormal basis `|φ_1^B⟩ = |φ_θ⟩` and `|φ_2^B⟩ = |φ_{θ - π}⟩` (`L491-L492`). -/
def threeQubitPhiB (θ : ℝ) : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![((Real.cos (θ / 2) : ℝ) : ℂ), ((Real.sin (θ / 2) : ℝ) : ℂ)]
  | 1 => WithLp.toLp 2 ![((Real.sin (θ / 2) : ℝ) : ℂ), -((Real.cos (θ / 2) : ℝ) : ℂ)]

/-- Binary post-selection POVM on subsystem `A` (`L494`):
`E_✓^A = |φ_1^{⊥A}⟩⟨φ_1^{⊥A}| + ε |φ_2^A⟩⟨φ_2^A|`. -/
def threeQubitPOVM (ε : ℝ) : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => ketBra threeQubitPhiPerpA threeQubitPhiPerpA +
      (ε : ℂ) • ketBra (threeQubitPhiA 1) (threeQubitPhiA 1)
  | 1 => 1 - (ketBra threeQubitPhiPerpA threeQubitPhiPerpA +
      (ε : ℂ) • ketBra (threeQubitPhiA 1) (threeQubitPhiA 1))

private theorem sigmaZ_isHermitian : sigmaZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ]

theorem threeQubitHA_isHermitian (ω₀ : ℝ) : (threeQubitHA ω₀).IsHermitian := by
  rw [threeQubitHA, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal,
    (nonInteractingHam_isHermitian sigmaZ_isHermitian sigmaZ_isHermitian).eq]

theorem threeQubitHBShifted_isHermitian (Δ p₁ p₂ θ : ℝ) :
    (threeQubitHBShifted Δ p₁ p₂ θ).IsHermitian := by
  rw [threeQubitHBShifted, threeQubitHB, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, sigmaZ_isHermitian.eq]

theorem norm_threeQubitPhiA (k : Fin 2) : ‖threeQubitPhiA k‖ = 1 := by
  have h1 : ⟪threeQubitPhiA k, threeQubitPhiA k⟫_ℂ = 1 := by
    fin_cases k
    · simp only [threeQubitPhiA, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        RCLike.inner_apply]
      norm_num
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · simp only [threeQubitPhiA, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        RCLike.inner_apply]
      norm_num
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
  have h2 : ‖threeQubitPhiA k‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K] at h1
    change ((‖threeQubitPhiA k‖ : ℂ) ^ 2) = 1 at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (threeQubitPhiA k)]

theorem inner_threeQubitPhiA_eq_zero {k l : Fin 2} (hkl : k ≠ l) :
    ⟪threeQubitPhiA k, threeQubitPhiA l⟫_ℂ = 0 := by
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · simp [threeQubitPhiA, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [threeQubitPhiA, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · exact absurd rfl hkl

theorem norm_threeQubitPhiPerpA : ‖threeQubitPhiPerpA‖ = 1 := by
  have h1 : ⟪threeQubitPhiPerpA, threeQubitPhiPerpA⟫_ℂ = 1 := by
    simp only [threeQubitPhiPerpA, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      RCLike.inner_apply]
    norm_num
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2 : ‖threeQubitPhiPerpA‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K] at h1
    change ((‖threeQubitPhiPerpA‖ : ℂ) ^ 2) = 1 at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg threeQubitPhiPerpA]

theorem norm_threeQubitPhiB (θ : ℝ) (k : Fin 2) : ‖threeQubitPhiB θ k‖ = 1 := by
  have h1 : ⟪threeQubitPhiB θ k, threeQubitPhiB θ k⟫_ℂ = 1 := by
    fin_cases k
    · simp only [threeQubitPhiB, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, Complex.conj_ofReal, ← sq]
      norm_cast
      exact Real.cos_sq_add_sin_sq (θ / 2)
    · simp only [threeQubitPhiB, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_neg, Complex.conj_ofReal, ← sq, neg_sq]
      norm_cast
      exact Real.sin_sq_add_cos_sq (θ / 2)
  have h2 : ‖threeQubitPhiB θ k‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K] at h1
    change ((‖threeQubitPhiB θ k‖ : ℂ) ^ 2) = 1 at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (threeQubitPhiB θ k)]

theorem inner_threeQubitPhiB_eq_zero (θ : ℝ) {k l : Fin 2} (hkl : k ≠ l) :
    ⟪threeQubitPhiB θ k, threeQubitPhiB θ l⟫_ℂ = 0 := by
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · simp only [threeQubitPhiB, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, Complex.conj_ofReal]
    ring
  · simp only [threeQubitPhiB, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, map_neg, Complex.conj_ofReal]
    ring
  · exact absurd rfl hkl

theorem threeQubitHA_apply_zero (ω₀ : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHA ω₀) (threeQubitPhiA 0) =
      ((2 * ω₀ : ℝ) : ℂ) • threeQubitPhiPerpA := by
  ext ij; rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [threeQubitHA, threeQubitPhiA, threeQubitPhiPerpA, sigmaZ,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem threeQubitHA_apply_one (ω₀ : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHA ω₀) (threeQubitPhiA 1) = 0 := by
  ext ij; rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [threeQubitHA, threeQubitPhiA, sigmaZ, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem threeQubitHBShifted_inner_and_norm (Δ p₁ p₂ θ : ℝ) :
    ⟪threeQubitPhiB θ 0,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHBShifted Δ p₁ p₂ θ)
          (threeQubitPhiB θ 0)⟫_ℂ =
      ((Δ * (Real.cos θ - (p₁ - p₂) * Real.cos θ) : ℝ) : ℂ) ∧
    ⟪threeQubitPhiB θ 1,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHBShifted Δ p₁ p₂ θ)
          (threeQubitPhiB θ 1)⟫_ℂ =
      ((Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ) : ℝ) : ℂ) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHBShifted Δ p₁ p₂ θ)
        (threeQubitPhiB θ 0)‖ ^ 2 =
      Δ ^ 2 * ((1 - (p₁ - p₂) * Real.cos θ) ^ 2 * Real.cos (θ / 2) ^ 2 +
        (1 + (p₁ - p₂) * Real.cos θ) ^ 2 * Real.sin (θ / 2) ^ 2) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHBShifted Δ p₁ p₂ θ)
        (threeQubitPhiB θ 1)‖ ^ 2 =
      Δ ^ 2 * ((1 - (p₁ - p₂) * Real.cos θ) ^ 2 * Real.sin (θ / 2) ^ 2 +
        (1 + (p₁ - p₂) * Real.cos θ) ^ 2 * Real.cos (θ / 2) ^ 2) := by
  have hcos_half : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h; exact h.symm
  have hsin_cos_half : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  have hact0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHBShifted Δ p₁ p₂ θ)
      (threeQubitPhiB θ 0) =
      WithLp.toLp 2 ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ),
        ((Δ * (-1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ)] := by
    ext i; fin_cases i <;>
      simp only [threeQubitHBShifted, threeQubitHB, threeQubitPhiB, sigmaZ,
        Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero] <;>
      push_cast <;> ring
  have hact1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHBShifted Δ p₁ p₂ θ)
      (threeQubitPhiB θ 1) =
      WithLp.toLp 2 ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ),
        ((Δ * (1 + (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ)] := by
    ext i; fin_cases i <;>
      simp only [threeQubitHBShifted, threeQubitHB, threeQubitPhiB, sigmaZ,
        Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero] <;>
      push_cast <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hact0]
    have hc : ⟪threeQubitPhiB θ 0,
        WithLp.toLp 2 ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ),
          ((Δ * (-1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ)]⟫_ℂ =
        ((Δ * ((Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) -
          (p₁ - p₂) * Real.cos θ * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2)) : ℝ) : ℂ) := by
      simp only [threeQubitPhiB, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, Complex.conj_ofReal]
      push_cast; ring
    rw [hc, hcos_half, hsin_cos_half, mul_one]
  · rw [hact1]
    have hc : ⟪threeQubitPhiB θ 1,
        WithLp.toLp 2 ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ),
          ((Δ * (1 + (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ)]⟫_ℂ =
        ((Δ * (-(Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) -
          (p₁ - p₂) * Real.cos θ * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2)) : ℝ) : ℂ) := by
      simp only [threeQubitPhiB, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_neg, Complex.conj_ofReal]
      push_cast; ring
    rw [hc, hcos_half, hsin_cos_half, mul_one]
  · rw [hact0]
    have h1 : ((‖WithLp.toLp 2
        ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ),
          ((Δ * (-1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ)]‖ ^ 2 : ℝ) : ℂ) =
        ⟪WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ),
            ((Δ * (-1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ)],
          WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ),
            ((Δ * (-1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ)]⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ⟪WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ),
            ((Δ * (-1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ)],
          WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ),
            ((Δ * (-1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ)]⟫_ℂ =
        ((Δ ^ 2 * ((1 - (p₁ - p₂) * Real.cos θ) ^ 2 * Real.cos (θ / 2) ^ 2 +
          (1 + (p₁ - p₂) * Real.cos θ) ^ 2 * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, Complex.conj_ofReal]
      push_cast; ring
    exact_mod_cast h1.trans h2
  · rw [hact1]
    have h1 : ((‖WithLp.toLp 2
        ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ),
          ((Δ * (1 + (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ)]‖ ^ 2 : ℝ) : ℂ) =
        ⟪WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ),
            ((Δ * (1 + (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ)],
          WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ),
            ((Δ * (1 + (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ)]⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ⟪WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ),
            ((Δ * (1 + (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ)],
          WithLp.toLp 2
          ![((Δ * (1 - (p₁ - p₂) * Real.cos θ) * Real.sin (θ / 2) : ℝ) : ℂ),
            ((Δ * (1 + (p₁ - p₂) * Real.cos θ) * Real.cos (θ / 2) : ℝ) : ℂ)]⟫_ℂ =
        ((Δ ^ 2 * ((1 - (p₁ - p₂) * Real.cos θ) ^ 2 * Real.sin (θ / 2) ^ 2 +
          (1 + (p₁ - p₂) * Real.cos θ) ^ 2 * Real.cos (θ / 2) ^ 2) : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, Complex.conj_ofReal]
      push_cast; ring
    exact_mod_cast h1.trans h2

private theorem one_sub_ketBra_pair_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {u v : EuclideanSpace ℂ m} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    {c : ℝ} (hc : c ≤ 1) :
    (1 - (ketBra u u + (c : ℂ) • ketBra v v)).PosSemidef := by
  have hu1 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hv1 : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  let P : Matrix m m ℂ := 1 - ketBra u u - ketBra v v
  have hPh : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  have hPP : Pᴴ * P = P := by
    rw [hPh]
    simp only [P, sub_mul, mul_sub, one_mul, mul_one, ketBra_mul_ketBra, hu1, hv1, huv, hvu,
      one_smul, zero_smul]
    abel
  have hP : P.PosSemidef := hPP ▸ Matrix.posSemidef_conjTranspose_mul_self P
  have hdecomp : 1 - (ketBra u u + (c : ℂ) • ketBra v v) =
      P + ((1 - c : ℝ) : ℂ) • ketBra v v := by
    simp only [P, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [hdecomp]
  exact hP.add ((ketBra_self_posSemidef v).smul (by exact_mod_cast sub_nonneg.mpr hc))

private theorem nonInteractingHam_apply_entangledSubspaceState {κ m n : Type*}
    [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : κ → ℝ) (φA : κ → EuclideanSpace ℂ m) (φB : κ → EuclideanSpace ℂ n)
    (H_A : Matrix m m ℂ) (H_B : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B)
        (entangledSubspaceState p φA φB) =
      ∑ k, (Real.sqrt (p k) : ℂ) •
        (ketProd (Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (φA k)) (φB k) +
          ketProd (φA k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (φB k))) := by
  simp only [entangledSubspaceState_def, nonInteractingHam_def, map_add, map_sum, map_smul,
    add_apply, kronecker_toEuclideanCLM_ketProd, map_one, one_apply_eq_self]

/-- Exact three-qubit energy fluctuations `δh_A = 2 ω₀ √p_1` and
`δh_B = 2 Δ √(p_1 p_2 cos^2 θ + sin^2 θ / 4)`, pre-selection QFI, POVM validity, and compression
metrics (`L487-L497`, `L1040-L1050`). -/
theorem threeQubit_qfi_and_metrics {ω₀ Δ p₁ p₂ θ ε : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 < p₂) (hp_sum : p₁ + p₂ = 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hpos : 0 < 4 * ω₀ ^ 2 * p₁ +
      4 * Δ ^ 2 * (p₁ * p₂ * Real.cos θ ^ 2 + Real.sin θ ^ 2 / 4)) :
    let p : Fin 2 → ℝ := ![p₁, p₂]
    let H_A := threeQubitHA ω₀
    let H_B := threeQubitHBShifted Δ p₁ p₂ θ
    let ψ₀ := entangledSubspaceState p threeQubitPhiA (threeQubitPhiB θ)
    let ψ_x := entangledNonIntState H_A H_B ψ₀ 0
    let ψ'_x := entangledNonIntDeriv H_A H_B ψ₀ 0
    let E_AB := fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
      (threeQubitPOVM ε ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let δhA_sq := 4 * ω₀ ^ 2 * p₁
    let δhB_sq := 4 * Δ ^ 2 * (p₁ * p₂ * Real.cos θ ^ 2 + Real.sin θ ^ 2 / 4)
    (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (threeQubitPhiA k)‖ ^ 2) = δhA_sq ∧
      (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (threeQubitPhiB θ k)‖ ^ 2) = δhB_sq ∧
      pureQFI ψ_x ψ'_x = 4 * (δhA_sq + δhB_sq) ∧
      Matrix.IsPOVM (threeQubitPOVM ε) ∧
      outcomeProb ψ_x E_AB 0 = p₂ * ε ∧
      compressionCapacity ψ_x E_AB {0} = (p₂ * ε)⁻¹ ∧
      postStateQFI ψ_x ψ'_x E_AB 0 =
        4 * (δhA_sq / (p₂ * ε) + Δ ^ 2 * Real.sin θ ^ 2) ∧
      compressionLoss ψ_x ψ'_x E_AB {0} =
        (δhB_sq - p₂ * ε * Δ ^ 2 * Real.sin θ ^ 2) / (δhA_sq + δhB_sq) ∧
      compressionGain ψ_x ψ'_x E_AB {0} =
        (1 - compressionLoss ψ_x ψ'_x E_AB {0}) / (p₂ * ε) := by
  intro p H_A H_B ψ₀ ψ_x ψ'_x E_AB δhA_sq δhB_sq
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ by fin_cases k <;> simp [p, hp₁, hp₂.le]
  have hp_tot : ∑ k, p k = 1 := by simp [Fin.sum_univ_two, p, hp_sum]
  rcases threeQubitHBShifted_inner_and_norm Δ p₁ p₂ θ with ⟨hB0_in, hB1_in, hHB0_norm, hHB1_norm⟩
  have hcos_half : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h; exact h.symm
  have hsin_cos_half : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  have hδA : (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (threeQubitPhiA k)‖ ^ 2) =
      δhA_sq := by
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      H_A, threeQubitHA_apply_zero, threeQubitHA_apply_one, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_threeQubitPhiPerpA,
      mul_one, sq_abs, δhA_sq]
    ring
  have hδB : (∑ k, p k * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (threeQubitPhiB θ k)‖ ^ 2) =
      δhB_sq := by
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      H_B, hHB0_norm, hHB1_norm, δhB_sq]
    linear_combination
      (Δ ^ 2 * (p₁ + p₂) * (1 + (p₁ - p₂) ^ 2 * Real.cos θ ^ 2)) * hsin_cos_half +
      (-2 * Δ ^ 2 * (p₁ - p₂) ^ 2 * Real.cos θ) * hcos_half +
      (-Δ ^ 2) * Real.sin_sq_add_cos_sq θ +
      (Δ ^ 2 * (1 + (p₁ - p₂) ^ 2 * Real.cos θ ^ 2) -
        Δ ^ 2 * Real.cos θ ^ 2 * (p₁ + p₂ + 1)) * hp_sum
  have hHA_orth : ∀ k l,
      ⟪threeQubitPhiA k, Matrix.toEuclideanCLM (𝕜 := ℂ) H_A (threeQubitPhiA l)⟫_ℂ = 0 := by
    intro k l; fin_cases l
    · change ⟪threeQubitPhiA k, Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHA ω₀)
          (threeQubitPhiA 0)⟫_ℂ = 0
      rw [threeQubitHA_apply_zero, inner_smul_right]
      fin_cases k <;>
        simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          threeQubitPhiA, threeQubitPhiPerpA]
    · change ⟪threeQubitPhiA k, Matrix.toEuclideanCLM (𝕜 := ℂ) (threeQubitHA ω₀)
          (threeQubitPhiA 1)⟫_ℂ = 0
      rw [threeQubitHA_apply_one, inner_zero_right]
  have hHB_avg : ∑ k, p k * (⟪threeQubitPhiB θ k,
      Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (threeQubitPhiB θ k)⟫_ℂ).re = 0 := by
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one, H_B,
      hB0_in, hB1_in, Complex.ofReal_re]
    linear_combination (-Δ * (p₁ - p₂) * Real.cos θ) * hp_sum
  have hqfi := pureQFI_entangledSubspaceState hp_nonneg hp_tot norm_threeQubitPhiA
    (fun _ _ hkl ↦ inner_threeQubitPhiA_eq_zero hkl) (norm_threeQubitPhiB θ)
    (fun _ _ hkl ↦ inner_threeQubitPhiB_eq_zero θ hkl) (threeQubitHA_isHermitian ω₀)
    (threeQubitHBShifted_isHermitian Δ p₁ p₂ θ) hHA_orth hHB_avg 0
  rw [hδA, hδB] at hqfi
  have horth_p0 : ⟪threeQubitPhiPerpA, threeQubitPhiA 0⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      threeQubitPhiPerpA, threeQubitPhiA]
  have horth_p1 : ⟪threeQubitPhiPerpA, threeQubitPhiA 1⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      threeQubitPhiPerpA, threeQubitPhiA]
  have hPOVM : Matrix.IsPOVM (threeQubitPOVM ε) := by
    rw [Matrix.isPOVM_iff]
    refine ⟨fun ω ↦ ?_, by simp [threeQubitPOVM]⟩
    fin_cases ω
    · exact (ketBra_self_posSemidef threeQubitPhiPerpA).add
        ((ketBra_self_posSemidef (threeQubitPhiA 1)).smul (by exact_mod_cast hε_pos.le))
    · exact one_sub_ketBra_pair_posSemidef norm_threeQubitPhiPerpA
        (norm_threeQubitPhiA 1) horth_p1 hε_le
  have hnorm1 : ⟪threeQubitPhiA 1, threeQubitPhiA 1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_threeQubitPhiA 1]; simp
  have hprob0 : outcomeProb ψ_x E_AB 0 = p₂ * ε := by
    dsimp only [ψ_x, E_AB]
    rw [outcomeProb_kronecker_one, entangledNonIntState_zero]
    dsimp only [ψ₀]
    rw [partialTraceRight_entangledSubspaceState hp_nonneg threeQubitPhiA (norm_threeQubitPhiB θ)
        (fun _ _ hkl ↦ inner_threeQubitPhiB_eq_zero θ hkl)]
    simp [p, threeQubitPOVM, Matrix.add_mul, Matrix.mul_add, ketBra_mul_ketBra, horth_p0, horth_p1,
      inner_threeQubitPhiA_eq_zero (by decide : (1 : Fin 2) ≠ 0), norm_threeQubitPhiA]
  have hcap0 : compressionCapacity ψ_x E_AB {0} = (p₂ * ε)⁻¹ := by
    simp [compressionCapacity_def, hprob0]
  have hexp := inner_entangledSubspaceState_nonInteractingHam_eq_zero hp_nonneg norm_threeQubitPhiA
    (fun _ _ hkl ↦ inner_threeQubitPhiA_eq_zero hkl) (threeQubitPhiB θ)
    H_A (threeQubitHBShifted_isHermitian Δ p₁ p₂ θ) hHA_orth hHB_avg
  have horth_st : orthDeriv ψ_x ψ'_x =
      -Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀ := by
    rw [orthDeriv_entangledNonIntState (threeQubitHA_isHermitian ω₀)
      (threeQubitHBShifted_isHermitian Δ p₁ p₂ θ) ψ₀ hexp 0]
    simp only [entangledNonIntDeriv_zero]
    rfl
  have hM_A0 : (Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra threeQubitPhiPerpA threeQubitPhiPerpA) +
      (ε : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra (threeQubitPhiA 1) (threeQubitPhiA 1)))
      (threeQubitPhiA 0) = 0 := by
    simp only [add_apply, smul_apply, toEuclideanCLM_ketBra, rankOne_apply, horth_p0,
      inner_threeQubitPhiA_eq_zero (by decide : (1 : Fin 2) ≠ 0), zero_smul, smul_zero, add_zero]
  have hM_A1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra threeQubitPhiPerpA threeQubitPhiPerpA) +
      (ε : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra (threeQubitPhiA 1) (threeQubitPhiA 1)))
      (threeQubitPhiA 1) = (ε : ℂ) • threeQubitPhiA 1 := by
    simp only [add_apply, smul_apply, toEuclideanCLM_ketBra, rankOne_apply, horth_p1, hnorm1,
      zero_smul, one_smul, zero_add]
  have hE0_ψ₀ : E_AB 0 ψ₀ =
      ((Real.sqrt p₂ * ε : ℝ) : ℂ) • ketProd (threeQubitPhiA 1) (threeQubitPhiB θ 1) := by
    simp only [E_AB, threeQubitPOVM, ψ₀, entangledSubspaceState_def, Fin.sum_univ_two, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      kronecker_toEuclideanCLM_ketProd, map_one, one_apply_eq_self]
    rw [hM_A0, ketProd_zero_left, smul_zero, zero_add, hM_A1, ketProd_smul_left, smul_smul]
    push_cast; rfl
  have hE0_Hψ₀ : E_AB 0 (Matrix.toEuclideanCLM (𝕜 := ℂ) (nonInteractingHam H_A H_B) ψ₀) =
      ((Real.sqrt p₁ * (2 * ω₀) : ℝ) : ℂ) •
        ketProd threeQubitPhiPerpA (threeQubitPhiB θ 0) +
      ((Real.sqrt p₂ * ε : ℝ) : ℂ) •
        ketProd (threeQubitPhiA 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (threeQubitPhiB θ 1)) := by
    rw [nonInteractingHam_apply_entangledSubspaceState]
    simp only [E_AB, threeQubitPOVM, Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul, kronecker_toEuclideanCLM_ketProd, map_one, one_apply_eq_self, H_A,
      threeQubitHA_apply_zero, threeQubitHA_apply_one, ketProd_zero_left, zero_add]
    have hp_perp : ⟪threeQubitPhiPerpA, threeQubitPhiPerpA⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_threeQubitPhiPerpA]; simp
    have hM_perp : (Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra threeQubitPhiPerpA threeQubitPhiPerpA) +
        (ε : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (ketBra (threeQubitPhiA 1) (threeQubitPhiA 1)))
        threeQubitPhiPerpA = threeQubitPhiPerpA := by
      have horth_1p : ⟪threeQubitPhiA 1, threeQubitPhiPerpA⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth_p1, map_zero]
      simp only [add_apply, smul_apply, toEuclideanCLM_ketBra, rankOne_apply, hp_perp, horth_1p,
        one_smul, zero_smul, smul_zero, add_zero]
    rw [hM_perp, hM_A0, ketProd_zero_left, add_zero, hM_A1,
      ketProd_smul_left, ketProd_smul_left, smul_smul, smul_smul]
    push_cast; rfl
  have hterm1 : (⟪orthDeriv ψ_x ψ'_x, E_AB 0 (orthDeriv ψ_x ψ'_x)⟫_ℂ).re =
      δhA_sq + p₂ * ε * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (threeQubitPhiB θ 1)‖ ^ 2 := by
    have horth_0p : ⟪threeQubitPhiA 0, threeQubitPhiPerpA⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth_p0, map_zero]
    have horth_1p : ⟪threeQubitPhiA 1, threeQubitPhiPerpA⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth_p1, map_zero]
    rw [horth_st, map_smul, inner_smul_left, inner_smul_right]
    simp only [map_neg, Complex.conj_I, neg_neg]
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, hE0_Hψ₀,
      nonInteractingHam_apply_entangledSubspaceState]
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one, H_A,
      threeQubitHA_apply_zero, threeQubitHA_apply_one, ketProd_zero_left, zero_add,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_ketProd,
      Complex.conj_ofReal, horth_0p, horth_1p, horth_p1,
      inner_threeQubitPhiA_eq_zero (by decide : (0 : Fin 2) ≠ 1), hnorm1]
    have hp_perp : ⟪threeQubitPhiPerpA, threeQubitPhiPerpA⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_threeQubitPhiPerpA]; simp
    have hB0_norm : ⟪threeQubitPhiB θ 0, threeQubitPhiB θ 0⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_threeQubitPhiB θ 0]; simp
    rw [hp_perp, hB0_norm, inner_self_eq_norm_sq_to_K]
    simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Complex.add_re]
    have hsq1 : (Real.sqrt p₁ : ℂ) * (Real.sqrt p₁ : ℂ) = (p₁ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp₁]
    have hsq2 : (Real.sqrt p₂ : ℂ) * (Real.sqrt p₂ : ℂ) = (p₂ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp₂.le]
    have h1r : (((Real.sqrt p₁ * (2 * ω₀) : ℝ) : ℂ) *
        ((Real.sqrt p₁ : ℂ) * ((2 * ω₀ : ℝ) : ℂ))).re = δhA_sq := by
      have : ((Real.sqrt p₁ * (2 * ω₀) : ℝ) : ℂ) * ((Real.sqrt p₁ : ℂ) * ((2 * ω₀ : ℝ) : ℂ)) =
          ((Real.sqrt p₁ : ℂ) * (Real.sqrt p₁ : ℂ)) *
            (((2 * ω₀ : ℝ) : ℂ) * ((2 * ω₀ : ℝ) : ℂ)) := by
        push_cast; ring
      rw [this, hsq1]; norm_cast; simp [δhA_sq]; ring
    rw [h1r]
    congr 1
    have h2eq : ∀ (r : ℝ),
        (((Real.sqrt p₂ * ε : ℝ) : ℂ) * ((Real.sqrt p₂ : ℂ) * ((r : ℂ) ^ 2))).re =
        p₂ * ε * r ^ 2 := by
      intro r
      have heq : ((Real.sqrt p₂ * ε : ℝ) : ℂ) * ((Real.sqrt p₂ : ℂ) * ((r : ℂ) ^ 2)) =
          ((p₂ * ε * r ^ 2 : ℝ) : ℂ) := by
        calc ((Real.sqrt p₂ * ε : ℝ) : ℂ) * ((Real.sqrt p₂ : ℂ) * ((r : ℂ) ^ 2))
            = ((Real.sqrt p₂ : ℂ) * (Real.sqrt p₂ : ℂ)) * ((ε : ℂ) * ((r : ℂ) ^ 2)) := by
              push_cast; ring
          _ = (p₂ : ℂ) * ((ε : ℂ) * ((r : ℂ) ^ 2)) := by rw [hsq2]
          _ = ((p₂ * ε * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.ofReal_re]
    exact h2eq _
  have hterm2 : ‖⟪orthDeriv ψ_x ψ'_x, E_AB 0 ψ_x⟫_ℂ‖ ^ 2 =
      (p₂ * ε * (Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ))) ^ 2 := by
    have hB1_sym : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H_B (threeQubitPhiB θ 1),
        threeQubitPhiB θ 1⟫_ℂ = ((Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ) : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hB1_in, Complex.conj_ofReal]
    rw [horth_st, show ψ_x = ψ₀ from entangledNonIntState_zero H_A H_B ψ₀, hE0_ψ₀,
      inner_smul_left, inner_smul_right, nonInteractingHam_apply_entangledSubspaceState]
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one, H_A,
      threeQubitHA_apply_zero, threeQubitHA_apply_one, ketProd_zero_left, zero_add,
      inner_add_left, inner_smul_left, inner_ketProd, Complex.conj_ofReal, horth_p1,
      inner_threeQubitPhiA_eq_zero (by decide : (0 : Fin 2) ≠ 1), hnorm1, hB1_sym,
      map_neg, Complex.conj_I, neg_neg, zero_mul, mul_zero, add_zero, one_mul]
    have hsq2 : (Real.sqrt p₂ : ℂ) * (Real.sqrt p₂ : ℂ) = (p₂ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp₂.le]
    have hinner : Complex.I * (((Real.sqrt p₂ * ε : ℝ) : ℂ) *
        ((Real.sqrt p₂ : ℂ) * ((Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ) : ℝ) : ℂ))) =
        Complex.I * ((p₂ * ε * (Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ)) : ℝ) : ℂ) := by
      have : ((Real.sqrt p₂ * ε : ℝ) : ℂ) *
          ((Real.sqrt p₂ : ℂ) * ((Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ) : ℝ) : ℂ)) =
          ((Real.sqrt p₂ : ℂ) * (Real.sqrt p₂ : ℂ)) * ((ε : ℂ) *
          ((Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ) : ℝ) : ℂ)) := by push_cast; ring
      rw [this, hsq2]; push_cast; ring
    rw [hinner, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp2ε_ne : p₂ * ε ≠ 0 := mul_ne_zero hp₂.ne' hε_pos.ne'
  have hsum_ne : δhA_sq + δhB_sq ≠ 0 := hpos.ne'
  have hpost0 : postStateQFI ψ_x ψ'_x E_AB 0 =
      4 * (δhA_sq / (p₂ * ε) + Δ ^ 2 * Real.sin θ ^ 2) := by
    rw [postStateQFI_def, hterm1, hterm2, hprob0, hHB1_norm]
    have hvar : Δ ^ 2 * ((1 - (p₁ - p₂) * Real.cos θ) ^ 2 * Real.sin (θ / 2) ^ 2 +
        (1 + (p₁ - p₂) * Real.cos θ) ^ 2 * Real.cos (θ / 2) ^ 2) =
        Δ ^ 2 * Real.sin θ ^ 2 + (Δ * (-Real.cos θ - (p₁ - p₂) * Real.cos θ)) ^ 2 := by
      linear_combination
        (Δ ^ 2 * (1 + (p₁ - p₂) ^ 2 * Real.cos θ ^ 2)) * hsin_cos_half +
        (2 * Δ ^ 2 * (p₁ - p₂) * Real.cos θ) * hcos_half +
        (-Δ ^ 2) * Real.sin_sq_add_cos_sq θ
    rw [hvar]; field_simp [hp2ε_ne]; ring
  have hloss0 : compressionLoss ψ_x ψ'_x E_AB {0} =
      (δhB_sq - p₂ * ε * Δ ^ 2 * Real.sin θ ^ 2) / (δhA_sq + δhB_sq) := by
    rw [compressionLoss_def, Finset.sum_singleton, hprob0, hpost0, hqfi]
    field_simp [hsum_ne, hp2ε_ne]; ring
  have hgain0 : compressionGain ψ_x ψ'_x E_AB {0} =
      (1 - compressionLoss ψ_x ψ'_x E_AB {0}) / (p₂ * ε) := by
    rw [compressionGain_def, Finset.sum_singleton, compressionLoss_def, Finset.sum_singleton,
      sub_sub_cancel, hprob0]
    field_simp [hp2ε_ne]
  exact ⟨hδA, hδB, hqfi, hPOVM, hprob0, hcap0, hpost0, hloss0, hgain0⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `threeQubit_qfi_and_metrics`
(`ω₀ = 1`, `Δ = 1 / 10`, `p₁ = 2 / 3`, `p₂ = 1 / 3`, `θ = π / 3`, `ε = 1 / 100`, Fig. 2(b),
`L447`), showing all hypotheses hold simultaneously with `compressionLoss < 1 / 100`,
`1 < compressionCapacity`, and `1 < compressionGain`. -/
theorem nonvacuity_threeQubit_qfi_and_metrics :
    ∃ (ω₀ Δ p₁ p₂ θ ε : ℝ),
      0 ≤ p₁ ∧ 0 < p₂ ∧ p₁ + p₂ = 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      0 < 4 * ω₀ ^ 2 * p₁ +
        4 * Δ ^ 2 * (p₁ * p₂ * Real.cos θ ^ 2 + Real.sin θ ^ 2 / 4) ∧
      let p : Fin 2 → ℝ := ![p₁, p₂]
      let H_A := threeQubitHA ω₀
      let H_B := threeQubitHBShifted Δ p₁ p₂ θ
      let ψ₀ := entangledSubspaceState p threeQubitPhiA (threeQubitPhiB θ)
      let ψ_x := entangledNonIntState H_A H_B ψ₀ 0
      let ψ'_x := entangledNonIntDeriv H_A H_B ψ₀ 0
      let E_AB := fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
        (threeQubitPOVM ε ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      Matrix.IsPOVM (threeQubitPOVM ε) ∧
        compressionLoss ψ_x ψ'_x E_AB {0} < 1 / 100 ∧
        1 < compressionCapacity ψ_x E_AB {0} ∧
        1 < compressionGain ψ_x ψ'_x E_AB {0} := by
  have hp₁ : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hp₂ : (0 : ℝ) < 1 / 3 := by norm_num
  have hp_sum : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  have hε_pos : (0 : ℝ) < 1 / 100 := by norm_num
  have hε_le : (1 / 100 : ℝ) ≤ 1 := by norm_num
  have hcos_sq : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by
    rw [Real.cos_pi_div_three]; norm_num
  have hsin_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < 4 * (1 : ℝ) ^ 2 * (2 / 3) +
      4 * (1 / 10) ^ 2 * ((2 / 3) * (1 / 3) * Real.cos (Real.pi / 3) ^ 2 +
        Real.sin (Real.pi / 3) ^ 2 / 4) := by
    rw [hcos_sq, hsin_sq]; norm_num
  obtain ⟨_, _, _, hPOVM, _, hcap, _, hloss, hgain⟩ :=
    threeQubit_qfi_and_metrics hp₁ hp₂ hp_sum hε_pos hε_le hpos
  refine ⟨1, 1 / 10, 2 / 3, 1 / 3, Real.pi / 3, 1 / 100,
    hp₁, hp₂, hp_sum, hε_pos, hε_le, hpos, hPOVM, ?_, ?_, ?_⟩
  · rw [hloss, hcos_sq, hsin_sq]
    norm_num
  · rw [hcap]
    norm_num
  · rw [hgain, hloss, hcos_sq, hsin_sq]
    norm_num

end ThreeQubitExample

end Papers.arxiv_2311_06679
