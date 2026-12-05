module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Exposedness of elementary
   positive maps between matrix algebras", arXiv:2301.05788 (v1),
   https://arxiv.org/abs/2301.05788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05788.Reduction

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases

/-!
# Section 3: Proof of Exposedness via Choi Matrices

This module formalizes Section 3 of Kye (`arXiv:2301.05788v1`, L355–561):
* Explicit Choi matrix of the identity map `id_r` (`choi_id`),
* The `4 × 4` block matrix `ϱ_{a,b,α,β}` (`choi-phi-ff`) and reduction of block-positive matrices
  with vanishing `(0, 1)` and `(1, 0)` diagonal entries,
* **Lemma 3.1** (`2x2_block_pos`): `ϱ_{a,b,α,β}` is block-positive iff `‖α‖ + ‖β‖ ≤ √(a b)`,
* **Corollary 3.2** (`lem-exp_1`): a block-positive matrix in `M_2 ⊗ M_2` with at most one nonzero
  diagonal entry is diagonal,
* **Proposition 3.3** (`lem-exp_2`): `id_2` generates an exposed ray of `ℙ₁[M_2, M_2]`,
* Coordinate embeddings `λ_{i,j}`, `4 × 4` principal Choi submatrices, and exposedness of `id_r`,
* **Theorem 3.4** (`ad-exposed`, Marciniak): `Ad_s` and `Ad_s ∘ t` are exposed for all `s`.
-/

namespace Papers.arxiv_2301_05788

open scoped Matrix ComplexOrder

noncomputable section

public section

/-! ### Explicit Choi Matrix of `id_r` and Principal Submatrices of Block-Positive Matrices -/

/-- Explicit Choi matrix of the identity map `id_r` (Section 3, eq. `choi_id`, L388–397). -/
lemma choiMatrix_id (r : ℕ) (p q : Fin r × Fin r) :
    Matrix.choiMatrix (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)) p q =
      if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  simp [Matrix.choiMatrix_apply, Matrix.single]

private lemma isBlockPositive_diag_nonneg {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : IsBlockPositive ϱ)
    (p : Fin m × Fin n) :
    0 ≤ ϱ p p := by
  rw [isBlockPositive_def] at hϱ
  have h := hϱ (Pi.single p.1 1) (Pi.single p.2 1)
  have hvec : kronVec (Pi.single p.1 (1 : ℂ)) (Pi.single p.2 (1 : ℂ)) = Pi.single p 1 := by
    ext ⟨i, k⟩
    by_cases h1 : i = p.1 <;> by_cases h2 : k = p.2 <;>
      simp [kronVec_apply, Prod.ext_iff, h1, h2]
  rw [hvec] at h
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma isBlockPositive_same_fst_posSemidef {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : IsBlockPositive ϱ) (i : Fin m) :
    (Matrix.of fun k l : Fin n ↦ ϱ (i, k) (i, l)).PosSemidef := by
  rw [isBlockPositive_def] at hϱ
  refine posSemidef_of_forall_dotProduct_mulVec_nonneg fun η ↦ ?_
  have h := hϱ (Pi.single i 1) η
  suffices hEq : star (kronVec (Pi.single i (1 : ℂ)) η) ⬝ᵥ
      (ϱ *ᵥ kronVec (Pi.single i (1 : ℂ)) η) =
      star η ⬝ᵥ ((Matrix.of fun k l : Fin n ↦ ϱ (i, k) (i, l)) *ᵥ η) by
    rwa [hEq] at h
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, kronVec_apply, Pi.star_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.single_eq_same, one_mul]
    congr 1
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun l _ ↦ by simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun l _ ↦ by simp [Pi.single_eq_of_ne hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ ↦ by simp [Pi.single_eq_of_ne hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma isBlockPositive_same_snd_posSemidef {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : IsBlockPositive ϱ) (k : Fin n) :
    (Matrix.of fun i j : Fin m ↦ ϱ (i, k) (j, k)).PosSemidef := by
  rw [isBlockPositive_def] at hϱ
  refine posSemidef_of_forall_dotProduct_mulVec_nonneg fun ξ ↦ ?_
  have h := hϱ ξ (Pi.single k 1)
  suffices hEq : star (kronVec ξ (Pi.single k (1 : ℂ))) ⬝ᵥ
      (ϱ *ᵥ kronVec ξ (Pi.single k (1 : ℂ))) =
      star ξ ⬝ᵥ ((Matrix.of fun i j : Fin m ↦ ϱ (i, k) (j, k)) *ᵥ ξ) by
    rwa [hEq] at h
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, kronVec_apply, Pi.star_apply,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [Pi.single_eq_same, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-! ### The `4 × 4` Matrix `ϱ_{a,b,α,β}` and Lemma 3.1 -/

/-- The `4 × 4` Hermitian block matrix `ϱ_{a,b,α,β}` (Section 3, eq. `choi-phi-ff`, L406–412). -/
def rhoMat (a b : ℝ) (α β : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    match p, q with
    | (0, 0), (0, 0) => (a : ℂ)
    | (0, 0), (1, 1) => α
    | (1, 1), (0, 0) => star α
    | (1, 1), (1, 1) => (b : ℂ)
    | (0, 1), (1, 0) => β
    | (1, 0), (0, 1) => star β
    | _, _ => 0

lemma rhoMat_def (a b : ℝ) (α β : ℂ) :
    rhoMat a b α β = Matrix.of fun p q ↦
      match p, q with
      | (0, 0), (0, 0) => (a : ℂ)
      | (0, 0), (1, 1) => α
      | (1, 1), (0, 0) => star α
      | (1, 1), (1, 1) => (b : ℂ)
      | (0, 1), (1, 0) => β
      | (1, 0), (0, 1) => star β
      | _, _ => 0 := by
  rfl

@[simp]
lemma rhoMat_apply (a b : ℝ) (α β : ℂ) (p q : Fin 2 × Fin 2) :
    rhoMat a b α β p q =
      match p, q with
      | (0, 0), (0, 0) => (a : ℂ)
      | (0, 0), (1, 1) => α
      | (1, 1), (0, 0) => star α
      | (1, 1), (1, 1) => (b : ℂ)
      | (0, 1), (1, 0) => β
      | (1, 0), (0, 1) => star β
      | _, _ => 0 := by
  rfl

/-- Any block-positive matrix in `M_2 ⊗ M_2` whose `(0, 1)` and `(1, 0)` diagonal entries vanish
has the form `ϱ_{a,b,α,β}` with `a, b ≥ 0` (Section 3, eq. `choi-phi-ff`, L399–413). -/
theorem eq_rhoMat_of_isBlockPositive_diag_zero
    {ϱ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hϱ : IsBlockPositive ϱ) (h01 : ϱ (0, 1) (0, 1) = 0) (h10 : ϱ (1, 0) (1, 0) = 0) :
    ∃ (a b : ℝ) (α β : ℂ), 0 ≤ a ∧ 0 ≤ b ∧ ϱ = rhoMat a b α β := by
  have h00_nn : 0 ≤ ϱ (0, 0) (0, 0) := isBlockPositive_diag_nonneg hϱ (0, 0)
  have h11_nn : 0 ≤ ϱ (1, 1) (1, 1) := isBlockPositive_diag_nonneg hϱ (1, 1)
  rw [Complex.le_def] at h00_nn h11_nn
  have h00_eq : ϱ (0, 0) (0, 0) = ((ϱ (0, 0) (0, 0)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, ← Complex.zero_im, h00_nn.2])
  have h11_eq : ϱ (1, 1) (1, 1) = ((ϱ (1, 1) (1, 1)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, ← Complex.zero_im, h11_nn.2])
  have hH : ϱ.IsHermitian := hϱ.isHermitian
  have h_11_00 : ϱ (1, 1) (0, 0) = star (ϱ (0, 0) (1, 1)) := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH (1, 1)) (0, 0) |>.symm
  have h_10_01 : ϱ (1, 0) (0, 1) = star (ϱ (0, 1) (1, 0)) := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH (1, 0)) (0, 1) |>.symm
  have hF0 := posSemidef_row_col_eq_zero_of_diag_eq_zero
    (isBlockPositive_same_fst_posSemidef hϱ 0) (k := 1) (by simpa using h01)
  have hF1 := posSemidef_row_col_eq_zero_of_diag_eq_zero
    (isBlockPositive_same_fst_posSemidef hϱ 1) (k := 0) (by simpa using h10)
  have hS0 := posSemidef_row_col_eq_zero_of_diag_eq_zero
    (isBlockPositive_same_snd_posSemidef hϱ 0) (k := 1) (by simpa using h10)
  have hS1 := posSemidef_row_col_eq_zero_of_diag_eq_zero
    (isBlockPositive_same_snd_posSemidef hϱ 1) (k := 0) (by simpa using h01)
  refine ⟨(ϱ (0, 0) (0, 0)).re, (ϱ (1, 1) (1, 1)).re, ϱ (0, 0) (1, 1), ϱ (0, 1) (1, 0),
    h00_nn.1, h11_nn.1, ?_⟩
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l
  · simpa using h00_eq
  · simpa using hF0.2 0
  · simpa using hS0.2 0
  · simp
  · simpa using hF0.1 0
  · simpa using h01
  · simp
  · simpa using hS1.1 1
  · simpa using hS0.1 0
  · simpa using h_10_01
  · simpa using h10
  · simpa using hF1.1 1
  · simpa using h_11_00
  · simpa using hS1.2 1
  · simpa using hF1.2 1
  · simpa using h11_eq

private lemma quad_rhoMat_eq (a b : ℝ) (α β : ℂ) (ξ η : Fin 2 → ℂ) :
    star (kronVec ξ η) ⬝ᵥ (rhoMat a b α β *ᵥ kronVec ξ η) =
      ((a * ‖ξ 0 * η 0‖ ^ 2 + b * ‖ξ 1 * η 1‖ ^ 2 +
          2 * (star (ξ 0 * η 0) * α * (ξ 1 * η 1)).re +
          2 * (star (ξ 0 * η 1) * β * (ξ 1 * η 0)).re : ℝ) : ℂ) := by
  have hsum : star (kronVec ξ η) ⬝ᵥ (rhoMat a b α β *ᵥ kronVec ξ η) =
      (a : ℂ) * (star (ξ 0 * η 0) * (ξ 0 * η 0)) +
      (b : ℂ) * (star (ξ 1 * η 1) * (ξ 1 * η 1)) +
      (star (ξ 0 * η 0) * α * (ξ 1 * η 1) + star (star (ξ 0 * η 0) * α * (ξ 1 * η 1))) +
      (star (ξ 0 * η 1) * β * (ξ 1 * η 0) + star (star (ξ 0 * η 1) * β * (ξ 1 * η 0))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, kronVec_apply,
      Pi.star_apply, rhoMat_apply, zero_mul, add_zero, zero_add, star_mul', star_star]
    ring
  rw [hsum]
  have hconj : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hre : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.add_conj]
  rw [hconj, hconj, hre, hre]
  push_cast
  ring

private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ p q : ℝ, 0 ≤ p ^ 2 * a + q ^ 2 * b + 2 * p * q * c) :
    c ^ 2 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hc0 : c = 0 := by
      by_contra hc
      have h1 := h (-(b + 1) / (2 * c)) 1
      have hmul : 2 * (-(b + 1) / (2 * c)) * 1 * c = -(b + 1) := by field_simp [hc]
      nlinarith
    simp [hc0]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := h (-c / a) 1
    have hcalc : (-c / a) ^ 2 * a + 1 ^ 2 * b + 2 * (-c / a) * 1 * c = b - c ^ 2 / a := by
      field_simp [hapos.ne']; ring
    rw [hcalc] at h1
    have h2 : c ^ 2 / a ≤ b := by linarith
    rwa [div_le_iff₀ hapos, mul_comm] at h2

/-- **Lemma 3.1** (`2x2_block_pos`, Section 3, L417–439):
For `a, b ≥ 0` and `α, β ∈ ℂ`, `ϱ_{a,b,α,β}` is block-positive iff `‖α‖ + ‖β‖ ≤ √(a b)`. -/
theorem lemma_2x2_block_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (α β : ℂ) :
    IsBlockPositive (rhoMat a b α β) ↔ ‖α‖ + ‖β‖ ≤ Real.sqrt (a * b) := by
  constructor
  · intro hbp
    rw [isBlockPositive_def] at hbp
    have htrig : ∀ (θ τ p q : ℝ),
        0 ≤ p ^ 2 * a + q ^ 2 * b +
          2 * p * q * (Complex.exp ((θ : ℂ) * Complex.I) *
            (α + β * Complex.exp ((-2 * τ : ℝ) * Complex.I))).re := by
      intro θ τ p q
      let ξ : Fin 2 → ℂ := ![(p : ℂ), (q : ℂ) * Complex.exp (((θ - τ : ℝ) : ℂ) * Complex.I)]
      let η : Fin 2 → ℂ := ![1, Complex.exp ((τ : ℂ) * Complex.I)]
      have h := hbp ξ η
      rw [quad_rhoMat_eq, Complex.le_def] at h
      have hreal : 0 ≤ a * ‖ξ 0 * η 0‖ ^ 2 + b * ‖ξ 1 * η 1‖ ^ 2 +
          2 * (star (ξ 0 * η 0) * α * (ξ 1 * η 1)).re +
          2 * (star (ξ 0 * η 1) * β * (ξ 1 * η 0)).re := by
        have h1 := h.1
        rwa [Complex.zero_re, Complex.ofReal_re] at h1
      have h00 : ‖ξ 0 * η 0‖ ^ 2 = p ^ 2 := by simp [ξ, η]
      have h11_eq : ξ 1 * η 1 = (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp only [ξ, η, Matrix.cons_val_one, Matrix.cons_val_zero, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have h11 : ‖ξ 1 * η 1‖ ^ 2 = q ^ 2 := by
        rw [h11_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
          mul_one, sq_abs]
      have ht1 : (star (ξ 0 * η 0) * α * (ξ 1 * η 1)).re =
          p * q * (Complex.exp ((θ : ℂ) * Complex.I) * α).re := by
        rw [h11_eq]
        have h1 : star (ξ 0 * η 0) * α * ((q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            ((p * q : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * α) := by
          simp only [ξ, η, Matrix.cons_val_zero, mul_one, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [h1, Complex.re_ofReal_mul]
      have ht2 : (star (ξ 0 * η 1) * β * (ξ 1 * η 0)).re =
          p * q * (Complex.exp ((θ : ℂ) * Complex.I) *
            (β * Complex.exp ((-2 * τ : ℝ) * Complex.I))).re := by
        have hstar : star (Complex.exp ((τ : ℂ) * Complex.I)) =
            Complex.exp (-(τ : ℂ) * Complex.I) := by
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          congr 1; ring
        have h2 : star (ξ 0 * η 1) * β * (ξ 1 * η 0) =
            ((p * q : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
              (β * Complex.exp ((-2 * τ : ℝ) * Complex.I))) := by
          simp only [ξ, η, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, star_mul', hstar,
            Complex.star_def, Complex.conj_ofReal]
          calc (p : ℂ) * Complex.exp (-(τ : ℂ) * Complex.I) * β *
                ((q : ℂ) * Complex.exp (((θ - τ : ℝ) : ℂ) * Complex.I))
              = ((p * q : ℝ) : ℂ) * β *
                  (Complex.exp (-(τ : ℂ) * Complex.I) *
                    Complex.exp (((θ - τ : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
            _ = ((p * q : ℝ) : ℂ) * β *
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    Complex.exp ((-2 * τ : ℝ) * Complex.I)) := by
                rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
            _ = ((p * q : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
                  (β * Complex.exp ((-2 * τ : ℝ) * Complex.I))) := by ring
        rw [h2, Complex.re_ofReal_mul]
      rw [h00, h11, ht1, ht2] at hreal
      rw [mul_add, Complex.add_re]
      linarith
    let θ : ℝ := -α.arg
    let τ : ℝ := (β.arg - α.arg) / 2
    have hα : Complex.exp ((θ : ℂ) * Complex.I) * α = (‖α‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I α]
      rw [mul_left_comm, ← Complex.exp_add]
      have h0 : (θ : ℂ) * Complex.I + (α.arg : ℂ) * Complex.I = 0 := by
        dsimp [θ]; push_cast; ring
      rw [h0, Complex.exp_zero, mul_one]
    have hβ : Complex.exp ((θ : ℂ) * Complex.I) *
        (β * Complex.exp ((-2 * τ : ℝ) * Complex.I)) = (‖β‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I β]
      calc Complex.exp ((θ : ℂ) * Complex.I) *
            ((‖β‖ : ℂ) * Complex.exp ((β.arg : ℂ) * Complex.I) *
              Complex.exp ((-2 * τ : ℝ) * Complex.I))
          = (‖β‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
              (Complex.exp ((β.arg : ℂ) * Complex.I) *
                Complex.exp ((-2 * τ : ℝ) * Complex.I))) := by ring
        _ = (‖β‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I +
              ((β.arg : ℂ) * Complex.I + (-2 * τ : ℝ) * Complex.I)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
        _ = (‖β‖ : ℂ) := by
            have h0 : (θ : ℂ) * Complex.I +
                ((β.arg : ℂ) * Complex.I + (-2 * τ : ℝ) * Complex.I) = 0 := by
              dsimp [θ, τ]; push_cast; ring
            rw [h0, Complex.exp_zero, mul_one]
    have hre_val : (Complex.exp ((θ : ℂ) * Complex.I) *
        (α + β * Complex.exp ((-2 * τ : ℝ) * Complex.I))).re = ‖α‖ + ‖β‖ := by
      rw [mul_add, hα, hβ]; simp
    have hsq : (‖α‖ + ‖β‖) ^ 2 ≤ a * b := by
      rw [← hre_val]
      exact sq_le_mul_of_quad_nonneg ha (htrig θ τ)
    exact Real.le_sqrt_of_sq_le hsq
  · intro hle
    rw [isBlockPositive_def]
    intro ξ η
    rw [quad_rhoMat_eq, Complex.le_def]
    refine ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    have h1 : -(star (ξ 0 * η 0) * α * (ξ 1 * η 1)).re ≤ ‖α‖ * (‖ξ 0 * η 0‖ * ‖ξ 1 * η 1‖) := by
      have hle1 : -(star (ξ 0 * η 0) * α * (ξ 1 * η 1)).re ≤
          ‖star (ξ 0 * η 0) * α * (ξ 1 * η 1)‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using hle1
    have h2 : -(star (ξ 0 * η 1) * β * (ξ 1 * η 0)).re ≤ ‖β‖ * (‖ξ 0 * η 0‖ * ‖ξ 1 * η 1‖) := by
      have hle2 : -(star (ξ 0 * η 1) * β * (ξ 1 * η 0)).re ≤
          ‖star (ξ 0 * η 1) * β * (ξ 1 * η 0)‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      have hnorm : ‖star (ξ 0 * η 1) * β * (ξ 1 * η 0)‖ = ‖β‖ * (‖ξ 0 * η 0‖ * ‖ξ 1 * η 1‖) := by
        simp only [norm_mul, norm_star]; ring
      rwa [hnorm] at hle2
    have hbound : (‖α‖ + ‖β‖) * (‖ξ 0 * η 0‖ * ‖ξ 1 * η 1‖) ≤
        Real.sqrt (a * b) * (‖ξ 0 * η 0‖ * ‖ξ 1 * η 1‖) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    have hsqab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
    have hsq_nn : 0 ≤ (Real.sqrt a * ‖ξ 0 * η 0‖ - Real.sqrt b * ‖ξ 1 * η 1‖) ^ 2 := sq_nonneg _
    rw [hsqab] at hbound
    nlinarith

/-! ### Corollary 3.2 and Proposition 3.3 -/

private lemma isBlockPositive_reindex {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : IsBlockPositive ϱ)
    (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n) :
    IsBlockPositive (Matrix.of fun p q ↦ ϱ (e₁ p.1, e₂ p.2) (e₁ q.1, e₂ q.2)) := by
  rw [isBlockPositive_def] at hϱ ⊢
  intro ξ η
  have h := hϱ (ξ ∘ e₁.symm) (η ∘ e₂.symm)
  suffices hEq : star (kronVec ξ η) ⬝ᵥ
      ((Matrix.of fun p q ↦ ϱ (e₁ p.1, e₂ p.2) (e₁ q.1, e₂ q.2)) *ᵥ kronVec ξ η) =
      star (kronVec (ξ ∘ e₁.symm) (η ∘ e₂.symm)) ⬝ᵥ
        (ϱ *ᵥ kronVec (ξ ∘ e₁.symm) (η ∘ e₂.symm)) by
    rwa [hEq]
  let e : Fin m × Fin n ≃ Fin m × Fin n := Equiv.prodCongr e₁ e₂
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have hstar : star (kronVec ξ η p) = star (kronVec (ξ ∘ e₁.symm) (η ∘ e₂.symm) (e p)) := by
    simp [e, kronVec_apply]
  rw [hstar]
  congr 1
  refine Fintype.sum_equiv e _ _ fun q ↦ ?_
  have he : ∀ r : Fin m × Fin n, e r = (e₁ r.1, e₂ r.2) := fun _ ↦ rfl
  rw [he p, he q]
  simp [kronVec_apply]

/-- **Corollary 3.2** (`lem-exp_1`, Section 3, L442–446):
If a block-positive matrix `ϱ ∈ M_2 ⊗ M_2` has at most one nonzero diagonal entry, then all its
off-diagonal entries are zero. -/
theorem cor_lem_exp_1 {ϱ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hϱ : IsBlockPositive ϱ)
    (hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ ϱ p p ≠ 0).card ≤ 1) :
    ∀ p q : Fin 2 × Fin 2, p ≠ q → ϱ p q = 0 := by
  have hex : ∃ p₀ : Fin 2 × Fin 2, ∀ p : Fin 2 × Fin 2, p ≠ p₀ → ϱ p p = 0 := by
    by_cases hall : ∀ p : Fin 2 × Fin 2, ϱ p p = 0
    · exact ⟨(0, 0), fun p _ ↦ hall p⟩
    · push Not at hall
      obtain ⟨p₀, hp₀⟩ := hall
      refine ⟨p₀, fun p hp ↦ ?_⟩
      by_contra hpne
      have hsub : ({p₀, p} : Finset (Fin 2 × Fin 2)) ⊆
          Finset.univ.filter fun r : Fin 2 × Fin 2 ↦ ϱ r r ≠ 0 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hr with rfl | rfl
        · exact hp₀
        · exact hpne
      have h2 : 2 ≤ (Finset.univ.filter fun r : Fin 2 × Fin 2 ↦ ϱ r r ≠ 0).card := by
        calc 2 = ({p₀, p} : Finset (Fin 2 × Fin 2)).card := (Finset.card_pair hp.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
  obtain ⟨⟨i₀, k₀⟩, hp₀⟩ := hex
  let e₁ : Fin 2 ≃ Fin 2 := Equiv.swap 0 i₀
  let e₂ : Fin 2 ≃ Fin 2 := Equiv.swap 0 k₀
  let ϱ' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ ϱ (e₁ p.1, e₂ p.2) (e₁ q.1, e₂ q.2)
  have hϱ' : IsBlockPositive ϱ' := isBlockPositive_reindex hϱ e₁ e₂
  have hzero : ∀ p : Fin 2 × Fin 2, p ≠ (0, 0) → ϱ' p p = 0 := by
    intro p hp
    apply hp₀
    intro heq
    apply hp
    have h1 : e₁ p.1 = e₁ 0 := by simpa [e₁] using congr_arg Prod.fst heq
    have h2 : e₂ p.2 = e₂ 0 := by simpa [e₂] using congr_arg Prod.snd heq
    exact Prod.ext (e₁.injective h1) (e₂.injective h2)
  obtain ⟨a, b, α, β, ha, hb, hEq⟩ := eq_rhoMat_of_isBlockPositive_diag_zero hϱ'
    (hzero (0, 1) (by decide)) (hzero (1, 0) (by decide))
  have hb0 : b = 0 := by
    have h11 : ϱ' (1, 1) (1, 1) = 0 := hzero (1, 1) (by decide)
    rw [hEq, rhoMat_apply] at h11
    change (b : ℂ) = 0 at h11
    exact_mod_cast h11
  have hle : ‖α‖ + ‖β‖ ≤ Real.sqrt (a * b) :=
    (lemma_2x2_block_pos ha hb α β).mp (hEq ▸ hϱ')
  rw [hb0, mul_zero, Real.sqrt_zero] at hle
  have hα0 : α = 0 := norm_eq_zero.mp (by linarith [norm_nonneg α, norm_nonneg β])
  have hβ0 : β = 0 := norm_eq_zero.mp (by linarith [norm_nonneg α, norm_nonneg β])
  have hoff' : ∀ p' q' : Fin 2 × Fin 2, p' ≠ q' → ϱ' p' q' = 0 := by
    intro p' q' hne
    rw [hEq, hα0, hβ0, rhoMat_apply]
    rcases p' with ⟨i, k⟩
    rcases q' with ⟨j, l⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      first | exact (hne rfl).elim | simp
  intro p q hne
  let e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 := Equiv.prodCongr e₁ e₂
  have hne' : e.symm p ≠ e.symm q := fun h ↦ hne (e.symm.injective h)
  have hval := hoff' (e.symm p) (e.symm q) hne'
  simpa [ϱ', e] using hval

private lemma rank_eq_one_of_vecMulVec {m n : ℕ} {u : Fin m → ℂ} {v : Fin n → ℂ}
    (hne : Matrix.vecMulVec u v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  have hle : (Matrix.vecMulVec u v).rank ≤ 1 :=
    (rank_le_one_iff_exists_vecMulVec _).mpr ⟨u, v, rfl⟩
  have hpos : 1 ≤ (Matrix.vecMulVec u v).rank := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    apply hne
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h0
    ext i j
    exact congr_fun (h0 _ ⟨j, rfl⟩) i
  exact le_antisymm hle hpos

private lemma rank_single_one {m n : ℕ} (i : Fin m) (j : Fin n) :
    (Matrix.single i j (1 : ℂ)).rank = 1 := by
  have hvec : Matrix.single i j (1 : ℂ) = Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
    ext r c
    by_cases h1 : i = r <;> by_cases h2 : j = c
    · subst h1; subst h2; simp [Matrix.single, Matrix.vecMulVec_apply]
    · subst h1; simp [Matrix.single, Matrix.vecMulVec_apply, h2]
    · subst h2; simp [Matrix.single, Matrix.vecMulVec_apply, h1]
    · simp [Matrix.single, Matrix.vecMulVec_apply, h1]
  rw [hvec]
  refine rank_eq_one_of_vecMulVec fun h0 ↦ ?_
  have hij := congr_fun (congr_fun h0 i) j
  simp [Matrix.vecMulVec_apply] at hij

private lemma mapPairing_adMap_single {m n : ℕ} (i : Fin m) (j : Fin n) (φ : MatMap m n) :
    mapPairing (adMap (Matrix.single i j 1)) φ = Matrix.choiMatrix φ (i, j) (i, j) := by
  rw [mapPairing_def]
  have hc : Matrix.choiMatrix (adMap (Matrix.single i j 1)) =
      Matrix.single (i, j) (i, j) (1 : ℂ) := by
    ext ⟨r, c⟩ ⟨r', c'⟩
    rw [choiMatrix_adMap]
    simp only [Matrix.single, Matrix.of_apply, Prod.ext_iff]
    split_ifs <;> simp_all; grind
  rw [hc, matrixPairing_single_left]

private lemma nonnegRay_subset_bidualFace {m n : ℕ} {φ : MatMap m n}
    (hφ : φ ∈ positiveMapCone m n) :
    nonnegRay φ ⊆ bidualFace φ := by
  intro ψ hψ
  rw [mem_nonnegRay_iff] at hψ
  rcases hψ with ⟨t, ht, rfl⟩
  rw [mem_bidualFace_iff]
  refine ⟨?_, fun ϱ hϱ ↦ ?_⟩
  · by_cases ht0 : t = 0
    · rw [ht0, zero_smul ℝ]; exact zero_mem_positiveMapCone m n
    · exact (positiveMapCone m n).smul_mem (lt_of_le_of_ne ht (Ne.symm ht0)) hφ
  · rw [mem_dualFace_iff] at hϱ
    rw [mapPairing_def, choiMatrix_real_smul, matrixPairing_smul_right,
      ← mapPairing_def, mapPairing_comm, hϱ.2, mul_zero]

/-- **Proposition 3.3** (`lem-exp_2`, Section 3, L452–473):
The identity map `id_2` on `M_2` generates an exposed ray of `ℙ₁[M_2, M_2]`. -/
theorem prop_lem_exp_2 :
    IsExposedPositiveMap (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [isExposedPositiveMap_iff_bidualFace_eq_ray]
  have hid : ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ) ∈ positiveMapCone 2 2 :=
    mem_positiveMapCone_iff.mpr (isPositiveMap_id 2)
  refine ⟨hid, Set.Subset.antisymm ?_ (nonnegRay_subset_bidualFace hid)⟩
  intro ψ hψ
  have hψ_mem : ψ ∈ positiveMapCone 2 2 := (mem_bidualFace_iff.mp hψ).1
  have hψ_bp : IsBlockPositive (Matrix.choiMatrix ψ) :=
    (isPositiveMap_iff_choiMatrix_isBlockPositive ψ).mp (mem_positiveMapCone_iff.mp hψ_mem)
  have hbi := (mem_bidualFace_iff_rankOne_adMap hid hψ_mem).mp hψ
  have h01 : Matrix.choiMatrix ψ (0, 1) (0, 1) = 0 := by
    rw [← mapPairing_adMap_single]
    exact hbi _ (rank_single_one 0 1) (by rw [mapPairing_adMap_single, choiMatrix_id]; simp)
  have h10 : Matrix.choiMatrix ψ (1, 0) (1, 0) = 0 := by
    rw [← mapPairing_adMap_single]
    exact hbi _ (rank_single_one 1 0) (by rw [mapPairing_adMap_single, choiMatrix_id]; simp)
  obtain ⟨a, b, α, β, ha, hb, hC⟩ := eq_rhoMat_of_isBlockPositive_diag_zero hψ_bp h01 h10
  have hθ : ∀ θ : ℝ,
      a + b - 2 * (α + β * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re = 0 := by
    intro θ
    let u : Fin 2 → ℂ := ![1, -Complex.exp (-(θ : ℂ) * Complex.I)]
    let v : Fin 2 → ℂ := ![1, Complex.exp ((θ : ℂ) * Complex.I)]
    let s : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec u v
    have hs_rank : s.rank = 1 := by
      refine rank_eq_one_of_vecMulVec fun h0 ↦ ?_
      have h00 := congr_fun (congr_fun h0 0) 0
      simp [u, v, Matrix.vecMulVec_apply] at h00
    have hs00 : s 0 0 = 1 := by simp [s, u, v]
    have hs01 : s 0 1 = Complex.exp ((θ : ℂ) * Complex.I) := by simp [s, u, v]
    have hs10 : s 1 0 = -Complex.exp (-(θ : ℂ) * Complex.I) := by simp [s, u, v]
    have hs11 : s 1 1 = -1 := by
      simp only [s, u, v, Matrix.vecMulVec_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        neg_mul, ← Complex.exp_add]
      have h0 : -((θ : ℂ) * Complex.I) + (θ : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hid0 : mapPairing (adMap s)
        (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
      rw [mapPairing_def, matrixPairing_eq_sum]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, choiMatrix_adMap, choiMatrix_id,
        hs00, hs11]
      simp
    have hψ0 : mapPairing (adMap s) ψ = 0 := hbi s hs_rank hid0
    have hstar1 : star (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    have hstar2 : star (Complex.exp (-(θ : ℂ) * Complex.I)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
        Complex.conj_I]
      congr 1; ring
    have hpair : mapPairing (adMap s) ψ =
        ((a + b - 2 * (α + β * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re : ℝ) : ℂ) := by
      rw [mapPairing_def, hC, matrixPairing_eq_sum]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, choiMatrix_adMap, rhoMat_apply,
        hs00, hs01, hs10, hs11, mul_zero, add_zero, zero_add, star_one, star_neg, hstar1, hstar2]
      have hre_α : α + star α = (2 : ℂ) * (α.re : ℂ) := by
        simpa [Complex.star_def, mul_comm] using Complex.add_conj α
      have hre_β : β * Complex.exp ((-2 * θ : ℝ) * Complex.I) +
          star β * star (Complex.exp ((-2 * θ : ℝ) * Complex.I)) =
          (2 : ℂ) * ((β * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re : ℂ) := by
        have h := Complex.add_conj (β * Complex.exp ((-2 * θ : ℝ) * Complex.I))
        rw [← Complex.star_def, star_mul'] at h
        conv_rhs at h => rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        linear_combination h
      have hexp1 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) =
          Complex.exp ((-2 * θ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
          star (Complex.exp ((-2 * θ : ℝ) * Complex.I)) := by
        rw [← Complex.exp_add, Complex.star_def, ← Complex.exp_conj, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      rw [Complex.add_re, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_add]
      linear_combination -hre_α - hre_β - β * hexp1 - star β * hexp2
    rw [hpair] at hψ0
    exact_mod_cast hψ0
  have h0 := hθ 0
  have hpi2 := hθ (Real.pi / 2)
  have hpi4 := hθ (Real.pi / 4)
  have he0 : Complex.exp ((-2 * (0 : ℝ) : ℝ) * Complex.I) = 1 := by simp
  have hepi2 : Complex.exp ((-2 * (Real.pi / 2) : ℝ) * Complex.I) = -1 := by
    have : ((-2 * (Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hepi4 : Complex.exp ((-2 * (Real.pi / 4) : ℝ) * Complex.I) = -Complex.I := by
    have : ((-2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [he0, mul_one, Complex.add_re] at h0
  rw [hepi2, mul_neg_one, Complex.add_re, Complex.neg_re] at hpi2
  rw [hepi4, mul_neg, Complex.add_re, Complex.neg_re, Complex.mul_I_re] at hpi4
  have hβ0 : β = 0 :=
    Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith)
  have hab_re : a + b - 2 * α.re = 0 := by linarith
  have hbp_le : ‖α‖ + ‖β‖ ≤ Real.sqrt (a * b) :=
    (lemma_2x2_block_pos ha hb α β).mp (hC ▸ hψ_bp)
  rw [hβ0, norm_zero, add_zero] at hbp_le
  have hα_re_le : α.re ≤ ‖α‖ := Complex.re_le_norm α
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hsqab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  have hsq_eq : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by
    rw [hsqab] at hbp_le
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have hab : a = b := by
    rw [← hsqa, ← hsqb, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)]
  have hα_re_eq : α.re = a := by linarith
  have hα_norm_eq : ‖α‖ = a := by
    have : Real.sqrt (a * b) = a := by rw [← hab, Real.sqrt_mul_self ha]
    linarith
  have hα_im_eq : α.im = 0 := by
    have hnormsq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hα_norm_eq, hα_re_eq] at hnormsq
    nlinarith [sq_nonneg α.im]
  have hα_eq : α = (a : ℂ) := Complex.ext hα_re_eq hα_im_eq
  rw [mem_nonnegRay_iff]
  refine ⟨a, ha, ?_⟩
  apply choiMatrix_injective
  dsimp only
  rw [hC, ← hab, hα_eq, hβ0, choiMatrix_real_smul]
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [Complex.conj_ofReal]

/-! ### Coordinate Embeddings `λ_{i,j}`, `4 × 4` Submatrices, and Exposedness of `id_r` -/

private def lambdaMat {r : ℕ} (i j : Fin r) : Matrix (Fin 2) (Fin r) ℂ :=
  Matrix.of fun x p ↦ if p = ![i, j] x then 1 else 0

/-- The coordinate embedding `λ_{i,j} : M_2 → M_r` (Section 3, L496–503). -/
def lambdaMap {r : ℕ} (i j : Fin r) : MatMap 2 r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦
        a 0 0 • Matrix.single i i 1 + a 0 1 • Matrix.single i j 1 +
          a 1 0 • Matrix.single j i 1 + a 1 1 • Matrix.single j j 1
      map_add' := fun a b ↦ by
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c a ↦ by
        ext p q
        simp only [Matrix.smul_apply, Matrix.add_apply, RingHom.id_apply, smul_eq_mul]
        ring }

lemma lambdaMap_def {r : ℕ} (i j : Fin r) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    lambdaMap i j a =
      a 0 0 • Matrix.single i i 1 + a 0 1 • Matrix.single i j 1 +
        a 1 0 • Matrix.single j i 1 + a 1 1 • Matrix.single j j 1 := by
  rfl

@[simp]
lemma lambdaMap_apply {r : ℕ} (i j : Fin r) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    lambdaMap i j a =
      Matrix.single i i (a 0 0) + Matrix.single i j (a 0 1) +
        Matrix.single j i (a 1 0) + Matrix.single j j (a 1 1) := by
  simp [lambdaMap_def]

private lemma lambdaMap_eq_adMap {r : ℕ} (i j : Fin r) :
    lambdaMap i j = adMap (lambdaMat i j) := by
  ext a p q
  simp only [lambdaMap_def, adMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, lambdaMat, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.single, ite_and, apply_ite star,
    star_one, star_zero]
  have h1 : (i = p) ↔ (p = i) := eq_comm
  have h2 : (j = p) ↔ (p = j) := eq_comm
  have h3 : (i = q) ↔ (q = i) := eq_comm
  have h4 : (j = q) ↔ (q = j) := eq_comm
  simp only [h1, h2, h3, h4]
  grind

/-- The coordinate embedding `λ_{i,j} : M_2 → M_r` is a positive linear map. -/
lemma isPositiveMap_lambdaMap {r : ℕ} (i j : Fin r) :
    IsPositiveMap (lambdaMap i j) := by
  rw [lambdaMap_eq_adMap]
  exact isPositiveMap_adMap _

private lemma lambdaMap_single {r : ℕ} (i j : Fin r) (x y : Fin 2) :
    lambdaMap i j (Matrix.single x y 1) = Matrix.single (![i, j] x) (![i, j] y) 1 := by
  ext p q
  fin_cases x <;> fin_cases y <;>
    simp [lambdaMap_apply, Matrix.single, Fin.isValue]; grind

/-- Explicit entry formula for the adjoint map `(λ_{k,l})* : M_r → M_2` (Section 3, L504–509). -/
lemma adjointMap_lambdaMap_apply {r : ℕ} (k l : Fin r) (a : Matrix (Fin r) (Fin r) ℂ)
    (x y : Fin 2) :
    adjointMap (lambdaMap k l) a x y = a (![k, l] x) (![k, l] y) := by
  have h := matrixPairing_adjointMap (lambdaMap k l) (Matrix.single x y 1) a
  rw [matrixPairing_single_left, lambdaMap_single, matrixPairing_single_left] at h
  exact h

/-- The Choi matrix of `(λ_{k,l})* ∘ ψ ∘ λ_{i,j}` is the `4 × 4` principal submatrix `[C_ψ]_J`
for `J = {(i, k), (i, l), (j, k), (j, l)}` (Section 3, eq. `4x4-prib-sub`, L510–513). -/
lemma choiMatrix_adjointMap_lambdaMap_comp {r : ℕ} (ψ : MatMap r r) (i j k l : Fin r)
    (p q : Fin 2 × Fin 2) :
    Matrix.choiMatrix ((adjointMap (lambdaMap k l)).comp (ψ.comp (lambdaMap i j))) p q =
      Matrix.choiMatrix ψ (![i, j] p.1, ![k, l] p.2) (![i, j] q.1, ![k, l] q.2) := by
  rcases p with ⟨u, x⟩
  rcases q with ⟨v, y⟩
  simp only [Matrix.choiMatrix_apply, ContinuousLinearMap.comp_apply, adjointMap_lambdaMap_apply,
    lambdaMap_single]

private lemma adjointMap_lambdaMap_comp_id_lambdaMap {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    (adjointMap (lambdaMap i j)).comp
        ((ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)).comp (lambdaMap i j)) =
      ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
  apply choiMatrix_injective
  dsimp only
  ext ⟨u, x⟩ ⟨v, y⟩
  rw [choiMatrix_adjointMap_lambdaMap_comp, choiMatrix_id, choiMatrix_id]
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij hab).elim
    · exact (hij hab.symm).elim
    · rfl
  simp [hinj.eq_iff]

/-- The lifted matrix `ŝ = (V_{i,j})ᴴ s V_{k,l} ∈ M_r` (Section 3, L542–544). -/
private def sHat {r : ℕ} (i j k l : Fin r) (s : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (lambdaMat i j)ᴴ * s * lambdaMat k l

private lemma sHat_rank_le_one {r : ℕ} (i j k l : Fin r) {s : Matrix (Fin 2) (Fin 2) ℂ}
    (hs : s.rank ≤ 1) :
    (sHat i j k l s).rank ≤ 1 := by
  obtain ⟨u, v, rfl⟩ := (rank_le_one_iff_exists_vecMulVec s).mp hs
  rw [rank_le_one_iff_exists_vecMulVec]
  refine ⟨(lambdaMat i j)ᴴ *ᵥ u, (lambdaMat k l)ᵀ *ᵥ v, ?_⟩
  ext p q
  simp only [sHat, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma mapPairing_adMap_sHat {r : ℕ} (i j k l : Fin r) (s : Matrix (Fin 2) (Fin 2) ℂ)
    (θ : MatMap r r) :
    mapPairing (adMap (sHat i j k l s)) θ =
      mapPairing (adMap s) ((adjointMap (lambdaMap k l)).comp (θ.comp (lambdaMap i j))) := by
  have hsHat_eq : ∀ (t : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin r),
      sHat i j k l t p q =
        (if p = i then if q = k then t 0 0 else 0 else 0) +
        (if p = i then if q = l then t 0 1 else 0 else 0) +
        (if p = j then if q = k then t 1 0 else 0 else 0) +
        (if p = j then if q = l then t 1 1 else 0 else 0) := by
    intro t p q
    simp only [sHat, Matrix.mul_apply, Matrix.conjTranspose_apply, lambdaMat, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, apply_ite star, star_one,
      star_zero]
    grind
  have hsum_if : ∀ (a b : Fin r) (c : ℂ) (f : Fin r → Fin r → ℂ),
      (∑ p : Fin r, ∑ q : Fin r, if p = a then if q = b then c * f p q else 0 else 0) =
        c * f a b := by
    intro a b c f
    rw [Finset.sum_eq_single a]
    · simp
    · intro p _ hp; simp [hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hcollapse : ∀ (t : Matrix (Fin 2) (Fin 2) ℂ) (f : Fin r → Fin r → ℂ),
      (∑ p : Fin r, ∑ q : Fin r, sHat i j k l t p q * f p q) =
        ∑ u : Fin 2, ∑ x : Fin 2, t u x * f (![i, j] u) (![k, l] x) := by
    intro t f
    simp only [hsHat_eq, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, hsum_if,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hstar_sHat : ∀ p q : Fin r,
      star (sHat i j k l s p q) = sHat i j k l (Matrix.of fun u x ↦ star (s u x)) p q := by
    intro p q
    simp only [hsHat_eq, star_add, apply_ite star, star_zero, Matrix.of_apply]
  rw [mapPairing_def, mapPairing_def, matrixPairing_eq_sum, matrixPairing_eq_sum]
  simp only [Fintype.sum_prod_type, choiMatrix_adMap, choiMatrix_adjointMap_lambdaMap_comp]
  calc ∑ p : Fin r, ∑ q : Fin r, ∑ p' : Fin r, ∑ q' : Fin r,
          star (sHat i j k l s p q) * sHat i j k l s p' q' * Matrix.choiMatrix θ (p, q) (p', q')
      = ∑ p : Fin r, ∑ q : Fin r,
          sHat i j k l (Matrix.of fun u x ↦ star (s u x)) p q *
          (∑ p' : Fin r, ∑ q' : Fin r,
            sHat i j k l s p' q' * Matrix.choiMatrix θ (p, q) (p', q')) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hstar_sHat, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ by ring
    _ = ∑ u : Fin 2, ∑ x : Fin 2, star (s u x) *
          (∑ p' : Fin r, ∑ q' : Fin r,
            sHat i j k l s p' q' * Matrix.choiMatrix θ (![i, j] u, ![k, l] x) (p', q')) := by
        simpa using hcollapse (Matrix.of fun u x ↦ star (s u x)) _
    _ = ∑ u : Fin 2, ∑ x : Fin 2, star (s u x) *
          (∑ v : Fin 2, ∑ y : Fin 2,
            s v y * Matrix.choiMatrix θ (![i, j] u, ![k, l] x) (![i, j] v, ![k, l] y)) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hcollapse]
    _ = ∑ u : Fin 2, ∑ x : Fin 2, ∑ v : Fin 2, ∑ y : Fin 2,
          star (s u x) * s v y *
            Matrix.choiMatrix θ (![i, j] u, ![k, l] x) (![i, j] v, ![k, l] y) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Preservation of bi-dual faces under the `4 × 4` compression `(λ_{k,l})* ∘ (·) ∘ λ_{i,j}`
(Section 3, L529–549). -/
lemma bidualFace_adjointMap_lambdaMap_comp {r : ℕ} {ψ : MatMap r r}
    (hψ : ψ ∈ bidualFace (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)))
    (i j k l : Fin r) :
    (adjointMap (lambdaMap k l)).comp (ψ.comp (lambdaMap i j)) ∈
      bidualFace ((adjointMap (lambdaMap k l)).comp
        ((ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)).comp (lambdaMap i j))) := by
  have hid_mem : ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ) ∈ positiveMapCone r r :=
    mem_positiveMapCone_iff.mpr (isPositiveMap_id r)
  have hψ_mem : ψ ∈ positiveMapCone r r := (mem_bidualFace_iff.mp hψ).1
  have hφ₂_mem : (adjointMap (lambdaMap k l)).comp
      ((ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)).comp (lambdaMap i j)) ∈
      positiveMapCone 2 2 :=
    mem_positiveMapCone_iff.mpr <|
      (isPositiveMap_adjointMap (isPositiveMap_lambdaMap k l)).comp
        ((isPositiveMap_id r).comp (isPositiveMap_lambdaMap i j))
  have hψ₂_mem : (adjointMap (lambdaMap k l)).comp (ψ.comp (lambdaMap i j)) ∈
      positiveMapCone 2 2 :=
    mem_positiveMapCone_iff.mpr <|
      (isPositiveMap_adjointMap (isPositiveMap_lambdaMap k l)).comp
        ((mem_positiveMapCone_iff.mp hψ_mem).comp (isPositiveMap_lambdaMap i j))
  rw [mem_bidualFace_iff_rankOne_adMap hφ₂_mem hψ₂_mem]
  intro s hs h0
  rw [← mapPairing_adMap_sHat] at h0 ⊢
  by_cases hsh0 : sHat i j k l s = 0
  · rw [hsh0, adMap_zero, mapPairing_def, choiMatrix_zero, matrixPairing_zero_left]
  · obtain ⟨u, v, huv⟩ := (rank_le_one_iff_exists_vecMulVec _).mp (sHat_rank_le_one i j k l hs.le)
    have hsh_rank : (sHat i j k l s).rank = 1 := by
      rw [huv] at hsh0 ⊢
      exact rank_eq_one_of_vecMulVec hsh0
    exact (mem_bidualFace_iff_rankOne_adMap hid_mem hψ_mem).mp hψ _ hsh_rank h0

/-- Exposedness of `id_r` proved via Choi matrices, Corollary 3.2, and Proposition 3.3
(Section 3, L477–556). -/
theorem isExposedPositiveMap_id_via_choi (r : ℕ) :
    IsExposedPositiveMap (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)) := by
  rw [isExposedPositiveMap_iff_bidualFace_eq_ray]
  have hid : ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ) ∈ positiveMapCone r r :=
    mem_positiveMapCone_iff.mpr (isPositiveMap_id r)
  refine ⟨hid, Set.Subset.antisymm ?_ (nonnegRay_subset_bidualFace hid)⟩
  intro ψ hψ
  by_cases hr0 : r = 0
  · subst hr0
    rw [mem_nonnegRay_iff]
    refine ⟨0, le_rfl, ?_⟩
    ext a i j
    exact Fin.elim0 i
  · by_cases hr1 : r = 1
    · subst hr1
      have hψ_bp : IsBlockPositive (Matrix.choiMatrix ψ) :=
        (isPositiveMap_iff_choiMatrix_isBlockPositive ψ).mp
          (mem_positiveMapCone_iff.mp (mem_bidualFace_iff.mp hψ).1)
      have h00 := isBlockPositive_diag_nonneg hψ_bp (0, 0)
      rw [Complex.le_def] at h00
      rw [mem_nonnegRay_iff]
      refine ⟨(Matrix.choiMatrix ψ (0, 0) (0, 0)).re, h00.1, ?_⟩
      apply choiMatrix_injective
      dsimp only
      rw [choiMatrix_real_smul]
      ext ⟨i, k⟩ ⟨j, l⟩
      have hi : i = 0 := Subsingleton.elim i 0
      have hk : k = 0 := Subsingleton.elim k 0
      have hj : j = 0 := Subsingleton.elim j 0
      have hl : l = 0 := Subsingleton.elim l 0
      subst hi; subst hk; subst hj; subst hl
      simp only [Matrix.smul_apply, choiMatrix_id, true_and, ↓reduceIte, smul_eq_mul, mul_one]
      exact Complex.ext rfl (by rw [Complex.ofReal_im, ← Complex.zero_im, h00.2])
    · have hr2 : 2 ≤ r := by omega
      have hψ_mem : ψ ∈ positiveMapCone r r := (mem_bidualFace_iff.mp hψ).1
      have hψ_bp : IsBlockPositive (Matrix.choiMatrix ψ) :=
        (isPositiveMap_iff_choiMatrix_isBlockPositive ψ).mp (mem_positiveMapCone_iff.mp hψ_mem)
      have hbi := (mem_bidualFace_iff_rankOne_adMap hid hψ_mem).mp hψ
      have hdiag0 : ∀ i k : Fin r, i ≠ k → Matrix.choiMatrix ψ (i, k) (i, k) = 0 := by
        intro i k hik
        rw [← mapPairing_adMap_single]
        exact hbi _ (rank_single_one i k)
          (by rw [mapPairing_adMap_single, choiMatrix_id]; simp [hik])
      have hpair_ray : ∀ i j : Fin r, i ≠ j →
          ∃ t : ℝ, 0 ≤ t ∧
            Matrix.choiMatrix ψ (i, i) (i, i) = (t : ℂ) ∧
            Matrix.choiMatrix ψ (j, j) (j, j) = (t : ℂ) ∧
            Matrix.choiMatrix ψ (i, i) (j, j) = (t : ℂ) ∧
            Matrix.choiMatrix ψ (i, j) (j, i) = 0 := by
        intro i j hij
        have hsub := bidualFace_adjointMap_lambdaMap_comp hψ i j i j
        rw [adjointMap_lambdaMap_comp_id_lambdaMap hij] at hsub
        have hray := ((isExposedPositiveMap_iff_bidualFace_eq_ray _).mp prop_lem_exp_2).2
        rw [hray, mem_nonnegRay_iff] at hsub
        rcases hsub with ⟨t, ht, hEq⟩
        have hC := congr_arg (fun φ : MatMap 2 2 ↦ Matrix.choiMatrix φ) hEq
        have hentry : ∀ p q : Fin 2 × Fin 2,
            Matrix.choiMatrix ψ (![i, j] p.1, ![i, j] p.2) (![i, j] q.1, ![i, j] q.2) =
              (t : ℂ) * if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
          intro p q
          have hpq := congr_fun (congr_fun hC p) q
          rw [choiMatrix_adjointMap_lambdaMap_comp, choiMatrix_real_smul, Matrix.smul_apply,
            choiMatrix_id, smul_eq_mul] at hpq
          exact hpq
        refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
        · simpa using hentry (0, 0) (0, 0)
        · simpa using hentry (1, 1) (1, 1)
        · simpa using hentry (0, 0) (1, 1)
        · simpa using hentry (0, 1) (1, 0)
      let i₀ : Fin r := ⟨0, by omega⟩
      have h00_nn := isBlockPositive_diag_nonneg hψ_bp (i₀, i₀)
      rw [Complex.le_def] at h00_nn
      let t₀ : ℝ := (Matrix.choiMatrix ψ (i₀, i₀) (i₀, i₀)).re
      have ht₀_nn : 0 ≤ t₀ := h00_nn.1
      have ht₀_eq : Matrix.choiMatrix ψ (i₀, i₀) (i₀, i₀) = (t₀ : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im, ← Complex.zero_im, h00_nn.2])
      have hdiag_t₀ : ∀ i : Fin r, Matrix.choiMatrix ψ (i, i) (i, i) = (t₀ : ℂ) := by
        intro i
        by_cases hi : i = i₀
        · subst hi; exact ht₀_eq
        · obtain ⟨t, _, ht1, ht2, _, _⟩ := hpair_ray i₀ i (Ne.symm hi)
          rw [ht₀_eq] at ht1
          rw [ht2, ← ht1]
      rw [mem_nonnegRay_iff]
      refine ⟨t₀, ht₀_nn, ?_⟩
      apply choiMatrix_injective
      dsimp only
      rw [choiMatrix_real_smul]
      ext ⟨i, k⟩ ⟨j, l⟩
      rw [Matrix.smul_apply, choiMatrix_id, smul_eq_mul]
      by_cases hdiag : i = k ∧ j = l
      · rcases hdiag with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, mul_one]
        by_cases hij : i = j
        · subst hij; exact hdiag_t₀ i
        · obtain ⟨t, _, ht1, _, ht3, _⟩ := hpair_ray i j hij
          rw [hdiag_t₀ i] at ht1
          rw [ht3, ← ht1]
      · simp only [hdiag, ↓reduceIte, mul_zero]
        by_cases hij : i = j
        · subst hij
          by_cases hik : i = k
          · have hil : i ≠ l := fun h ↦ hdiag ⟨hik, h⟩
            exact (posSemidef_row_col_eq_zero_of_diag_eq_zero
              (isBlockPositive_same_fst_posSemidef hψ_bp i) (hdiag0 i l hil)).2 k
          · exact (posSemidef_row_col_eq_zero_of_diag_eq_zero
              (isBlockPositive_same_fst_posSemidef hψ_bp i) (hdiag0 i k hik)).1 l
        · by_cases hkl : k = l
          · subst hkl
            by_cases hik : i = k
            · have hjk : j ≠ k := fun h ↦ hdiag ⟨hik, h⟩
              exact (posSemidef_row_col_eq_zero_of_diag_eq_zero
                (isBlockPositive_same_snd_posSemidef hψ_bp k) (hdiag0 j k hjk)).2 i
            · exact (posSemidef_row_col_eq_zero_of_diag_eq_zero
                (isBlockPositive_same_snd_posSemidef hψ_bp k) (hdiag0 i k hik)).1 j
          · by_cases hswap : i = l ∧ j = k
            · rcases hswap with ⟨rfl, rfl⟩
              obtain ⟨_, _, _, _, _, h0⟩ := hpair_ray i j hij
              exact h0
            · let ψ₂ := (adjointMap (lambdaMap k l)).comp (ψ.comp (lambdaMap i j))
              have hψ₂_bp : IsBlockPositive (Matrix.choiMatrix ψ₂) :=
                (isPositiveMap_iff_choiMatrix_isBlockPositive ψ₂).mp
                  ((isPositiveMap_adjointMap (isPositiveMap_lambdaMap k l)).comp
                    ((mem_positiveMapCone_iff.mp hψ_mem).comp (isPositiveMap_lambdaMap i j)))
              have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
                  Matrix.choiMatrix ψ₂ p p ≠ 0).card ≤ 1 := by
                have hle : ∀ p q : Fin 2 × Fin 2,
                    Matrix.choiMatrix ψ₂ p p ≠ 0 → Matrix.choiMatrix ψ₂ q q ≠ 0 → p = q := by
                  intro ⟨u, x⟩ ⟨v, y⟩ hp hq
                  rw [choiMatrix_adjointMap_lambdaMap_comp] at hp hq
                  have hp_eq : ![i, j] u = ![k, l] x :=
                    by_contra fun h ↦ hp (hdiag0 _ _ h)
                  have hq_eq : ![i, j] v = ![k, l] y :=
                    by_contra fun h ↦ hq (hdiag0 _ _ h)
                  fin_cases u <;> fin_cases x <;> fin_cases v <;> fin_cases y <;>
                    dsimp only at hp_eq hq_eq <;>
                    first
                    | rfl
                    | exact (hkl (hp_eq.symm.trans hq_eq)).elim
                    | exact (hkl (hq_eq.symm.trans hp_eq)).elim
                    | exact (hij (hp_eq.trans hq_eq.symm)).elim
                    | exact (hij (hq_eq.trans hp_eq.symm)).elim
                    | exact (hdiag ⟨hp_eq, hq_eq⟩).elim
                    | exact (hdiag ⟨hq_eq, hp_eq⟩).elim
                    | exact (hswap ⟨hp_eq, hq_eq⟩).elim
                    | exact (hswap ⟨hq_eq, hp_eq⟩).elim
                exact Finset.card_le_one.mpr fun p hp q hq ↦
                  hle p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
              have h0 := cor_lem_exp_1 hψ₂_bp hcard (0, 0) (1, 1) (by decide)
              rw [choiMatrix_adjointMap_lambdaMap_comp] at h0
              simpa using h0

/-! ### Theorem 3.4 (Marciniak) -/

/-- **Theorem 3.4 (Part 1)** (`ad-exposed`, Marciniak, Section 3, L558–561):
For every `s ∈ M_{m × n}(ℂ)`, the elementary positive map `Ad_s : M_m → M_n` generates an exposed
ray of `ℙ₁[M_m, M_n]`. -/
theorem theorem_ad_exposed {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) :
    IsExposedPositiveMap (adMap s) :=
  isExposedPositiveMap_adMap_of_id_exposed s (isExposedPositiveMap_id_via_choi s.rank)

/-- **Theorem 3.4 (Part 2)** (`ad-exposed`, Marciniak, Section 3, L558–561):
For every `s ∈ M_{m × n}(ℂ)`, the elementary positive map `Ad_s ∘ t : M_m → M_n` generates an
exposed ray of `ℙ₁[M_m, M_n]`. -/
theorem theorem_ad_comp_transpose_exposed {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) :
    IsExposedPositiveMap ((adMap s).comp (transposeMap m)) :=
  isExposedPositiveMap_adMap_comp_transpose_of_id_exposed s
    (isExposedPositiveMap_id_via_choi s.rank)

end

end

end Papers.arxiv_2301_05788
