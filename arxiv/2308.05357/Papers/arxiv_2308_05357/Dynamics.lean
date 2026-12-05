module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Xueming Tang, Songfeng Lu, Hao
   Yang, "Quantum-inspired Hash Function Based on Parity-dependent Quantum Walks with Memory",
   arXiv:2308.05357, https://arxiv.org/abs/2308.05357. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05357.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Walk Dynamics, Table 4, and Amplitude Recurrences (`arXiv:2308.05357`, Sections 2 & 6)

This module proves the algebraic and dynamical properties of CQWM-P from Section 2
(`main.tex:56–98`) and Section 6 (`main.tex:316–354`):

- **Coin and direction-determine properties**: `coinMatrix_det`, `coinMatrix_transpose`, and exact
  specialization of the general `(s₀, s₁)`-step memory model (Eq. (4)) at `(1, 2)` to the focus
  1- and 2-step model (Eqs. (5)–(6), `main.tex:97`).
- **Probability distribution laws**: nonnegativity and unit total probability (`∑ x, p_x = 1`) for
  the evolved walk state `U_{msg} |ψ₀⟩`.
- **Basis expansion (Eq. (11)) and Table 4 (`main.tex:316–338`)**: exact closed-form action of
  `I_{4n} ⊗ C^{(1)}`, `(I_n ⊗ D^{(1)})(I_{4n} ⊗ C^{(1)})`, and
  `S(I_n ⊗ D^{(1)})(I_{4n} ⊗ C^{(1)})` on every computational basis state `|x, j⟩` (`j ∈ Fin 8`).
- **Amplitude recurrences (Eq. (12), `main.tex:340–354`)**: exact 8-equation recurrences for both
  QW2M-P and QW1M-P, and full equivalence between classical `O(n)`-per-step simulation and the
  `8n × 8n` unitary evolution `U_{msg}`.
- **Concrete witness**: exact 1-step sensitivity calculation on `QHFM-P-296` (`n = 37, θ₀ = π/4,
  θ₁ = π/3, α = π/4`).
-/

public section

namespace Papers.arxiv_2308_05357

open Matrix Finset

/-! ### Section 2: Coin Properties & General-to-Focus Specialization -/

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The coin operator `C(θ)` is symmetric: `C(θ)ᵀ = C(θ)` (Eq. (1)). -/
public theorem coinMatrix_transpose (θ : ℝ) : (coinMatrix θ)ᵀ = coinMatrix θ := by
  ext i j
  rw [Matrix.transpose_apply, coinMatrix_eq]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp only [coinMatrixOf_00, coinMatrixOf_01, coinMatrixOf_10, coinMatrixOf_11]

/-- The coin operator `C(θ)` has determinant `-1`: `det C(θ) = -1` (Eq. (1)). -/
public theorem coinMatrix_det (θ : ℝ) : Matrix.det (coinMatrix θ) = -1 := by
  have hdet : Matrix.det (coinMatrix θ) =
      coinMatrix θ 0 0 * coinMatrix θ 1 1 - coinMatrix θ 0 1 * coinMatrix θ 1 0 :=
    Matrix.det_fin_two (coinMatrix θ)
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [hdet, coinMatrix_eq, coinMatrixOf_00, coinMatrixOf_11, coinMatrixOf_01, coinMatrixOf_10]
  linear_combination -hcs

/-- Specialization of Eq. (4) at `(s₀, s₁) = (1, 2)` recovers `D^{(0)}` (`main.tex:97`):
`|d₂, d₁, c⟩ ↦ |d₂, c ⊕ 1 ⊕ d₁, c⟩`. -/
public theorem dirDetermineEmbedded_one_two (s : LocalBasis) :
    localBasisEquivFin2.symm
        (dirDetermineEmbeddedPerm 1 2 (by decide) (by decide) (localBasisEquivFin2 s)) =
      dirPermZero s := by
  rcases s with ⟨d₂, d₁, c⟩
  have h1 := dirDetermineEmbeddedPerm_fst 1 2 (by decide) (by decide) ![d₁, d₂] c 1
  have h0 := dirDetermineEmbeddedPerm_fst 1 2 (by decide) (by decide) ![d₁, d₂] c 0
  have hsnd := dirDetermineEmbeddedPerm_snd 1 2 (by decide) (by decide) ![d₁, d₂] c
  rw [localBasisEquivFin2_apply, dirPermZero_apply,
    ← Prod.mk.eta (p := dirDetermineEmbeddedPerm 1 2 (by decide) (by decide) (![d₁, d₂], c)),
    localBasisEquivFin2_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [h1]
    simp only [Fin.val_one, Nat.lt_irrefl, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · dsimp only
    rw [h0]
    simp only [Fin.val_zero, zero_lt_one, ↓reduceIte]
    rw [ifeven_eq_sum, Fin.sum_univ_one]
    change c + 1 + (1 + 1 + d₁) = c + 1 + d₁
    have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    linear_combination h11
  · exact hsnd

/-- Specialization of Eq. (2)/(4) at `(s₀, s₁) = (2, 2)` recovers `D^{(1)}` (`main.tex:97`):
`|d₂, d₁, c⟩ ↦ |d₁, c ⊕ (d₁ ⊕ d₂), c⟩`. -/
public theorem dirDetermineEmbedded_two_two (s : LocalBasis) :
    localBasisEquivFin2.symm
        (dirDetermineEmbeddedPerm 2 2 (by decide) (by decide) (localBasisEquivFin2 s)) =
      dirPermOne s := by
  rcases s with ⟨d₂, d₁, c⟩
  have h1 := dirDetermineEmbeddedPerm_fst 2 2 (by decide) (by decide) ![d₁, d₂] c 1
  have h0 := dirDetermineEmbeddedPerm_fst 2 2 (by decide) (by decide) ![d₁, d₂] c 0
  have hsnd := dirDetermineEmbeddedPerm_snd 2 2 (by decide) (by decide) ![d₁, d₂] c
  rw [localBasisEquivFin2_apply, dirPermOne_apply,
    ← Prod.mk.eta (p := dirDetermineEmbeddedPerm 2 2 (by decide) (by decide) (![d₁, d₂], c)),
    localBasisEquivFin2_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [h1]
    simp only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte, one_ne_zero, Nat.sub_self, Fin.mk_zero,
      Matrix.cons_val_zero]
  · dsimp only
    rw [h0]
    have h02 : (0 : ℕ) < 2 := by decide
    simp only [Fin.val_zero, h02, ↓reduceIte]
    rw [ifeven_eq_sum, Fin.sum_univ_two]
    have h2 : (2 : ZMod 2) = 0 := rfl
    change c + 1 + (1 + (2 : ZMod 2) + (d₁ + d₂)) = c + (d₁ + d₂)
    rw [h2, add_zero]
    have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    linear_combination h11
  · exact hsnd

/-- Full basis equivalence between the focus 1- and 2-step model (`WalkBasis n`) and the general
`s₁ = 2` model (`GeneralWalkBasis n 2`). -/
public def walkBasisEquivGeneral2 (n : ℕ) : WalkBasis n ≃ GeneralWalkBasis n 2 :=
  Equiv.prodCongr (Equiv.refl (ZMod n)) localBasisEquivFin2

/-- The general `(s₀, s₁)`-step CQWM-P evolution at `(1, 2)` agrees identically (under the canonical
basis equivalence `walkBasisEquivGeneral2 n`) with the 1- and 2-step evolution `evolutionUnitary`
(Eqs. (4)–(6), `main.tex:80–97`). -/
public theorem generalEvolutionUnitary_one_two_eq (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ)
    (msg : List Bool) :
    ((generalEvolutionUnitary n 1 2 (by decide) (by decide) θ₀ θ₁ msg : Matrix _ _ ℂ).submatrix
        (walkBasisEquivGeneral2 n) (walkBasisEquivGeneral2 n)) =
      (evolutionUnitary n θ₀ θ₁ msg : Matrix (WalkBasis n) (WalkBasis n) ℂ) := by
  have hstep (bit : Bool) :
      ((generalStepUnitary n 1 2 (by decide) (by decide) θ₀ θ₁ bit : Matrix _ _ ℂ).submatrix
          (walkBasisEquivGeneral2 n) (walkBasisEquivGeneral2 n)) =
        (stepUnitary n θ₀ θ₁ bit : Matrix (WalkBasis n) (WalkBasis n) ℂ) := by
    have hshift :
        ((generalShiftUnitary n 2 (by decide) : Matrix _ _ ℂ).submatrix
            (walkBasisEquivGeneral2 n) (walkBasisEquivGeneral2 n)) =
          (shiftUnitary n : Matrix (WalkBasis n) (WalkBasis n) ℂ) := by
      ext ⟨y, sy⟩ ⟨x, sx⟩
      rcases sy with ⟨yd₂, yd₁, yc⟩
      rcases sx with ⟨xd₂, xd₁, xc⟩
      simp only [Matrix.submatrix_apply, walkBasisEquivGeneral2, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, generalShiftUnitary_apply, generalShiftPerm_apply,
        shiftUnitary_apply, shiftPerm_apply, localBasisEquivFin2_apply, Matrix.cons_val_zero,
        Prod.mk.injEq, Fin.mk_zero]
      have hvec : (![yd₁, yd₂] : Fin 2 → ZMod 2) = ![xd₁, xd₂] ↔ yd₂ = xd₂ ∧ yd₁ = xd₁ := by
        constructor
        · intro h
          exact ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      simp only [hvec, and_assoc]
    have hcoin (θ : ℝ) :
        ((generalCoinLayerUnitary n 2 θ : Matrix _ _ ℂ).submatrix
            (walkBasisEquivGeneral2 n) (walkBasisEquivGeneral2 n)) =
          (coinLayerUnitary n θ : Matrix (WalkBasis n) (WalkBasis n) ℂ) := by
      ext ⟨y, sy⟩ ⟨x, sx⟩
      rcases sy with ⟨yd₂, yd₁, yc⟩
      rcases sx with ⟨xd₂, xd₁, xc⟩
      simp only [Matrix.submatrix_apply, walkBasisEquivGeneral2, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, generalCoinLayerUnitary_apply, coe_coinLayerUnitary,
        coinLayerMatOf_apply, localBasisEquivFin2_apply]
      have hvec : (![yd₁, yd₂] : Fin 2 → ZMod 2) = ![xd₁, xd₂] ↔ yd₂ = xd₂ ∧ yd₁ = xd₁ := by
        constructor
        · intro h
          exact ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      simp only [hvec]
    have hdir0 :
        ((generalDirLayerUnitary n 1 2 (by decide) (by decide) : Matrix _ _ ℂ).submatrix
            (walkBasisEquivGeneral2 n) (walkBasisEquivGeneral2 n)) =
          (dirLayerUnitary n false : Matrix (WalkBasis n) (WalkBasis n) ℂ) := by
      ext ⟨y, sy⟩ ⟨x, sx⟩
      simp only [Matrix.submatrix_apply, walkBasisEquivGeneral2, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, generalDirLayerUnitary_apply, dirLayerUnitary_apply,
        Bool.false_eq_true, ↓reduceIte]
      have hiff : localBasisEquivFin2 sy =
            dirDetermineEmbeddedPerm 1 2 (by decide) (by decide) (localBasisEquivFin2 sx) ↔
          sy = dirPermZero sx := by
        rw [← dirDetermineEmbedded_one_two sx]
        exact (Equiv.eq_symm_apply localBasisEquivFin2).symm
      simp only [hiff]
    have hdir1 :
        ((generalDirLayerUnitary n 2 2 (by decide) le_rfl : Matrix _ _ ℂ).submatrix
            (walkBasisEquivGeneral2 n) (walkBasisEquivGeneral2 n)) =
          (dirLayerUnitary n true : Matrix (WalkBasis n) (WalkBasis n) ℂ) := by
      ext ⟨y, sy⟩ ⟨x, sx⟩
      simp only [Matrix.submatrix_apply, walkBasisEquivGeneral2, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, generalDirLayerUnitary_apply, dirLayerUnitary_apply,
        ↓reduceIte]
      have hiff : localBasisEquivFin2 sy =
            dirDetermineEmbeddedPerm 2 2 (by decide) le_rfl (localBasisEquivFin2 sx) ↔
          sy = dirPermOne sx := by
        rw [← dirDetermineEmbedded_two_two sx]
        exact (Equiv.eq_symm_apply localBasisEquivFin2).symm
      simp only [hiff]
    cases bit
    · rw [generalStepUnitary_false, stepUnitary_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_mul]
      rw [← Matrix.submatrix_mul_equiv _ _ _ (walkBasisEquivGeneral2 n),
        ← Matrix.submatrix_mul_equiv _ _ _ (walkBasisEquivGeneral2 n), hshift, hdir0, hcoin]
    · rw [generalStepUnitary_true, stepUnitary_eq]
      simp only [↓reduceIte, Submonoid.coe_mul]
      rw [← Matrix.submatrix_mul_equiv _ _ _ (walkBasisEquivGeneral2 n),
        ← Matrix.submatrix_mul_equiv _ _ _ (walkBasisEquivGeneral2 n), hshift, hdir1, hcoin]
  induction msg with
  | nil =>
    simp only [generalEvolutionUnitary_nil, evolutionUnitary_nil, OneMemClass.coe_one,
      Matrix.submatrix_one_equiv]
  | cons b bs ih =>
    simp only [generalEvolutionUnitary_cons, evolutionUnitary_cons, Submonoid.coe_mul]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (walkBasisEquivGeneral2 n), ih, hstep]

/-! ### Multi-step Evolution Laws and Probability Distribution Validity -/

/-- Concatenating two messages composes their evolution unitaries in reverse order:
`U_{msg₁ ++ msg₂} = U_{msg₂} U_{msg₁}` (Eq. (5), `main.tex:90`). -/
public theorem evolutionUnitary_append (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ)
    (msg₁ msg₂ : List Bool) :
    evolutionUnitary n θ₀ θ₁ (msg₁ ++ msg₂) =
      evolutionUnitary n θ₀ θ₁ msg₂ * evolutionUnitary n θ₀ θ₁ msg₁ := by
  induction msg₁ with
  | nil => simp
  | cons b bs ih => simp [ih, mul_assoc]

/-- Empty message leaves the initial state unchanged. -/
public theorem finalState_nil (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) :
    finalState n θ₀ θ₁ α [] = initialState n α := by
  rw [finalState_eq, evolutionUnitary_nil, Cslib.Quantum.unitaryEquiv_one]

/-- Appending one message bit `b` applies the one-step unitary `U^{(b)}` (Eq. (5)). -/
public theorem finalState_snoc (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ)
    (msg : List Bool) (b : Bool) :
    finalState n θ₀ θ₁ α (msg ++ [b]) =
      Cslib.Quantum.unitaryEquiv (stepUnitary n θ₀ θ₁ b) (finalState n θ₀ θ₁ α msg) := by
  rw [finalState_eq, evolutionUnitary_append, evolutionUnitary_cons, evolutionUnitary_nil,
    one_mul, Cslib.Quantum.unitaryEquiv_mul, ← finalState_eq]

/-- Node probabilities are nonnegative: `0 ≤ p_x`. -/
public theorem posProb_nonneg {n : ℕ} [NeZero n] (ψ : EuclideanSpace ℂ (WalkBasis n))
    (x : ZMod n) : 0 ≤ posProb ψ x := by
  rw [posProb_eq_sum_local]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Summing node probabilities over all `x ∈ ZMod n` yields `‖ψ‖²`. -/
public theorem sum_posProb_eq_norm_sq {n : ℕ} [NeZero n] (ψ : EuclideanSpace ℂ (WalkBasis n)) :
    ∑ x : ZMod n, posProb ψ x = ‖ψ‖ ^ 2 := by
  simp_rw [posProb_eq_sum_local]
  rw [← Fintype.sum_prod_type (f := fun p : WalkBasis n ↦ ‖ψ.ofLp p‖ ^ 2),
    EuclideanSpace.norm_sq_eq]

/-- The final position probabilities sum to `1`: `∑_{x ∈ ZMod n} p_x = 1` (Section 3, Step 2,
`main.tex:107`). -/
public theorem sum_posProb_finalState (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ∑ x : ZMod n, posProb (finalState n θ₀ θ₁ α msg) x = 1 := by
  rw [sum_posProb_eq_norm_sq, norm_finalState, one_pow]

/-- Each final node probability lies in `[0, 1]`. -/
public theorem posProb_finalState_le_one (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ)
    (msg : List Bool) (x : ZMod n) :
    posProb (finalState n θ₀ θ₁ α msg) x ≤ 1 := by
  rw [← sum_posProb_finalState n θ₀ θ₁ α msg]
  exact Finset.single_le_sum (fun y _ ↦ posProb_nonneg _ y) (Finset.mem_univ x)

/-! ### Section 6: Eq. (11) Basis Expansion & Layer Actions -/

/-- State expansion in the 2-term basis `|x, j⟩` (`j ∈ Fin 8`):
`|ψ⟩ = ∑_{x ∈ ZMod n} ∑_{j ∈ Fin 8} A^{x, j} |x, j⟩` (Eq. (11), `main.tex:318`). -/
public theorem state_eq_sum_amp_ketXJ {n : ℕ} [NeZero n] (ψ : EuclideanSpace ℂ (WalkBasis n)) :
    ψ = ∑ x : ZMod n, ∑ j : Fin 8, amp ψ x j • ketXJ x j := by
  ext ⟨y, s⟩
  have hsum : (∑ x : ZMod n, ∑ j : Fin 8, amp ψ x j • ketXJ x j).ofLp (y, s) =
      ∑ x : ZMod n, ∑ j : Fin 8, amp ψ x j * (ketXJ x j).ofLp (y, s) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  have hinner (x : ZMod n) :
      (∑ j : Fin 8, amp ψ x j * (ketXJ x j).ofLp (y, s)) =
        if x = y then ψ.ofLp (y, s) else 0 := by
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have hterm (j : Fin 8) :
          amp ψ x j * (ketXJ x j).ofLp (x, s) =
            if j = basisToFin8 s then ψ.ofLp (x, s) else 0 := by
        rw [ketXJ_ofLp, amp_eq]
        have hiff : (x, s) = (x, basisToFin8.symm j) ↔ j = basisToFin8 s := by
          constructor
          · intro h
            have hs : s = basisToFin8.symm j := congrArg Prod.snd h
            rw [hs, Equiv.apply_symm_apply]
          · intro hj
            rw [hj, Equiv.symm_apply_apply]
        by_cases hj : j = basisToFin8 s
        · simp only [hiff.mpr hj, hj, ↓reduceIte, Equiv.symm_apply_apply, mul_one]
        · simp only [mt hiff.mp hj, hj, ↓reduceIte, mul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ketXJ_ofLp]
      have hne : (y, s) ≠ (x, basisToFin8.symm j) := fun h ↦ hxy (congrArg Prod.fst h).symm
      simp only [hne, ↓reduceIte, mul_zero]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Linear action of an `8n × 8n` matrix on a state vector in `EuclideanSpace ℂ (WalkBasis n)`. -/
public noncomputable def applyMat {n : ℕ} [NeZero n] (M : Matrix (WalkBasis n) (WalkBasis n) ℂ)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) : EuclideanSpace ℂ (WalkBasis n) :=
  WithLp.toLp 2 (M *ᵥ ψ.ofLp)

/-- Component evaluation of `applyMat`. -/
public theorem applyMat_ofLp {n : ℕ} [NeZero n] (M : Matrix (WalkBasis n) (WalkBasis n) ℂ)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) (y : WalkBasis n) :
    (applyMat M ψ).ofLp y = (M *ᵥ ψ.ofLp) y := by rfl

/-- On unitary matrices, `applyMat` coincides with `Cslib.Quantum.unitaryEquiv`. -/
public theorem applyMat_coe_unitary {n : ℕ} [NeZero n] (U : Matrix.unitaryGroup (WalkBasis n) ℂ)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) :
    applyMat (U : Matrix (WalkBasis n) (WalkBasis n) ℂ) ψ = Cslib.Quantum.unitaryEquiv U ψ := by
  ext y
  rfl

/-- Multiplicativity of `applyMat`. -/
public theorem applyMat_mul {n : ℕ} [NeZero n] (A B : Matrix (WalkBasis n) (WalkBasis n) ℂ)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) :
    applyMat (A * B) ψ = applyMat A (applyMat B ψ) := by
  ext y
  rw [applyMat_ofLp, applyMat_ofLp, ← Matrix.mulVec_mulVec]
  rfl

/-- Exact amplitude action of the coin layer `I_{4n} ⊗ [[a, b], [c, d]]`. -/
public theorem applyMat_coinLayer_ofLp {n : ℕ} [NeZero n] (a b c d : ℂ)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (d₂ d₁ cbit : ZMod 2) :
    (applyMat (coinLayerMatOf n (coinMatrixOf a b c d)) ψ).ofLp (x, (d₂, d₁, cbit)) =
      (if cbit = 0 then a else c) * ψ.ofLp (x, (d₂, d₁, 0)) +
      (if cbit = 0 then b else d) * ψ.ofLp (x, (d₂, d₁, 1)) := by
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct]
  have hsub : ({(x, (d₂, d₁, (0 : ZMod 2))), (x, (d₂, d₁, (1 : ZMod 2)))} : Finset (WalkBasis n)) ⊆
      Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hne : ((x, (d₂, d₁, (0 : ZMod 2))) : WalkBasis n) ≠ (x, (d₂, d₁, 1)) := by
      intro h
      exact zero_ne_one (congrArg (fun p : WalkBasis n ↦ p.2.2.2) h)
    rw [Finset.sum_pair hne, coinLayerMatOf_apply, coinLayerMatOf_apply]
    simp only [true_and, ↓reduceIte]
    rcases zmod2_cases cbit with rfl | rfl <;>
      simp only [↓reduceIte, one_ne_zero, coinMatrixOf_00, coinMatrixOf_01, coinMatrixOf_10,
        coinMatrixOf_11]
  · intro ⟨x', ⟨d₂', d₁', c'⟩⟩ _ hnot
    rw [coinLayerMatOf_apply]
    have hfalse : ¬(x = x' ∧ d₂ = d₂' ∧ d₁ = d₁') := by
      rintro ⟨rfl, rfl, rfl⟩
      rcases zmod2_cases c' with rfl | rfl <;> simp at hnot
    simp only [hfalse, ↓reduceIte, zero_mul]

/-- Exact amplitude action of the direction-determine layer `I_n ⊗ D^{(bit)}`. -/
public theorem applyMat_dirLayer_ofLp {n : ℕ} [NeZero n] (bit : Bool)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (s : LocalBasis) :
    (applyMat (dirLayerUnitary n bit : Matrix _ _ ℂ) ψ).ofLp (x, s) =
      ψ.ofLp (x, (if bit then dirPermOne else dirPermZero).symm s) := by
  set σ : Equiv.Perm LocalBasis := if bit then dirPermOne else dirPermZero
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct]
  have hrow (p : WalkBasis n) :
      (dirLayerUnitary n bit : Matrix _ _ ℂ) (x, s) p =
        if p = (x, σ.symm s) then 1 else 0 := by
    rw [dirLayerUnitary_apply]
    have hiff : x = p.1 ∧ s = σ p.2 ↔ p = (x, σ.symm s) := by
      rcases p with ⟨x', s'⟩
      constructor
      · rintro ⟨rfl, hs⟩
        exact Prod.ext rfl (by rw [hs, Equiv.symm_apply_apply])
      · intro hp
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        exact ⟨rfl, (Equiv.apply_symm_apply σ s).symm⟩
    exact if_congr hiff rfl rfl
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact amplitude action of the shift layer `S`. -/
public theorem applyMat_shift_ofLp {n : ℕ} [NeZero n]
    (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (d₂ d₁ cbit : ZMod 2) :
    (applyMat (shiftUnitary n : Matrix _ _ ℂ) ψ).ofLp (x, (d₂, d₁, cbit)) =
      ψ.ofLp (x - cycleStepDir n d₁, (d₂, d₁, cbit)) := by
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct]
  have hrow (p : WalkBasis n) :
      (shiftUnitary n : Matrix _ _ ℂ) (x, (d₂, d₁, cbit)) p =
        if p = (x - cycleStepDir n d₁, (d₂, d₁, cbit)) then 1 else 0 := by
    rw [shiftUnitary_apply]
    have hiff : (x, (d₂, d₁, cbit)) = shiftPerm n p ↔
        p = (x - cycleStepDir n d₁, (d₂, d₁, cbit)) := by
      rcases p with ⟨x', ⟨d₂', d₁', c'⟩⟩
      rw [shiftPerm_apply]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hx, rfl, rfl, rfl⟩
        exact ⟨by linear_combination -hx, rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨by ring, rfl, rfl, rfl⟩
    exact if_congr hiff rfl rfl
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Private Lookup Lemmas for `dirPermOne` and `dirPermZero` on `Fin 8` -/

private theorem basisToFin8_eq_of_symm (s : LocalBasis) (k : Fin 8) (h : basisToFin8.symm k = s) :
    basisToFin8 s = k := by
  rw [← h, Equiv.apply_symm_apply]

private theorem dirPermOne_fin8_0 : basisToFin8 (dirPermOne (0, 0, 0)) = 0 :=
  basisToFin8_eq_of_symm _ 0 (by rw [dirPermOne_apply, basisToFin8_symm_0]; decide)
private theorem dirPermOne_fin8_1 : basisToFin8 (dirPermOne (0, 0, 1)) = 3 :=
  basisToFin8_eq_of_symm _ 3 (by rw [dirPermOne_apply, basisToFin8_symm_3]; decide)
private theorem dirPermOne_fin8_2 : basisToFin8 (dirPermOne (0, 1, 0)) = 6 :=
  basisToFin8_eq_of_symm _ 6 (by rw [dirPermOne_apply, basisToFin8_symm_6]; decide)
private theorem dirPermOne_fin8_3 : basisToFin8 (dirPermOne (0, 1, 1)) = 5 :=
  basisToFin8_eq_of_symm _ 5 (by rw [dirPermOne_apply, basisToFin8_symm_5]; decide)
private theorem dirPermOne_fin8_4 : basisToFin8 (dirPermOne (1, 0, 0)) = 2 :=
  basisToFin8_eq_of_symm _ 2 (by rw [dirPermOne_apply, basisToFin8_symm_2]; decide)
private theorem dirPermOne_fin8_5 : basisToFin8 (dirPermOne (1, 0, 1)) = 1 :=
  basisToFin8_eq_of_symm _ 1 (by rw [dirPermOne_apply, basisToFin8_symm_1]; decide)
private theorem dirPermOne_fin8_6 : basisToFin8 (dirPermOne (1, 1, 0)) = 4 :=
  basisToFin8_eq_of_symm _ 4 (by rw [dirPermOne_apply, basisToFin8_symm_4]; decide)
private theorem dirPermOne_fin8_7 : basisToFin8 (dirPermOne (1, 1, 1)) = 7 :=
  basisToFin8_eq_of_symm _ 7 (by rw [dirPermOne_apply, basisToFin8_symm_7]; decide)

private theorem dirPermOne_symm_0 : dirPermOne.symm (0, 0, 0) = (0, 0, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)
private theorem dirPermOne_symm_1 : dirPermOne.symm (0, 0, 1) = (1, 0, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)
private theorem dirPermOne_symm_2 : dirPermOne.symm (0, 1, 0) = (1, 0, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)
private theorem dirPermOne_symm_3 : dirPermOne.symm (0, 1, 1) = (0, 0, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)
private theorem dirPermOne_symm_4 : dirPermOne.symm (1, 0, 0) = (1, 1, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)
private theorem dirPermOne_symm_5 : dirPermOne.symm (1, 0, 1) = (0, 1, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)
private theorem dirPermOne_symm_6 : dirPermOne.symm (1, 1, 0) = (0, 1, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)
private theorem dirPermOne_symm_7 : dirPermOne.symm (1, 1, 1) = (1, 1, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermOne_apply]; decide)

private theorem dirPermZero_symm_0 : dirPermZero.symm (0, 0, 0) = (0, 1, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)
private theorem dirPermZero_symm_1 : dirPermZero.symm (0, 0, 1) = (0, 0, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)
private theorem dirPermZero_symm_2 : dirPermZero.symm (0, 1, 0) = (0, 0, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)
private theorem dirPermZero_symm_3 : dirPermZero.symm (0, 1, 1) = (0, 1, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)
private theorem dirPermZero_symm_4 : dirPermZero.symm (1, 0, 0) = (1, 1, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)
private theorem dirPermZero_symm_5 : dirPermZero.symm (1, 0, 1) = (1, 0, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)
private theorem dirPermZero_symm_6 : dirPermZero.symm (1, 1, 0) = (1, 0, 0) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)
private theorem dirPermZero_symm_7 : dirPermZero.symm (1, 1, 1) = (1, 1, 1) :=
  (Equiv.symm_apply_eq _).mpr (by rw [dirPermZero_apply]; decide)

/-! ### Section 6: Table 4 (`main.tex:322–338`) -/

/-- Exact action of `I_{4n} ⊗ C^{(1)}` on every basis state `|x, j⟩` (Table 4, column 2,
`main.tex:328–335`). -/
public theorem table4_col2 {n : ℕ} [NeZero n] (a₁ b₁ c₁ d₁ : ℂ) (x : ZMod n) (j : Fin 8) :
    applyMat (coinLayerMatOf n (coinMatrixOf a₁ b₁ c₁ d₁)) (ketXJ x j) =
      match j with
      | 0 => a₁ • ketXJ x 0 + c₁ • ketXJ x 1
      | 1 => b₁ • ketXJ x 0 + d₁ • ketXJ x 1
      | 2 => a₁ • ketXJ x 2 + c₁ • ketXJ x 3
      | 3 => b₁ • ketXJ x 2 + d₁ • ketXJ x 3
      | 4 => a₁ • ketXJ x 4 + c₁ • ketXJ x 5
      | 5 => b₁ • ketXJ x 4 + d₁ • ketXJ x 5
      | 6 => a₁ • ketXJ x 6 + c₁ • ketXJ x 7
      | 7 => b₁ • ketXJ x 6 + d₁ • ketXJ x 7 := by
  ext ⟨y, ⟨d₂, d₁', cbit⟩⟩
  rw [applyMat_coinLayer_ofLp]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ketXJ_ofLp, basisToFin8_symm_0,
      basisToFin8_symm_1, basisToFin8_symm_2, basisToFin8_symm_3, basisToFin8_symm_4,
      basisToFin8_symm_5, basisToFin8_symm_6, basisToFin8_symm_7, Prod.mk.injEq] <;>
    rcases zmod2_cases cbit with rfl | rfl <;>
    by_cases hy : y = x <;>
    rcases zmod2_cases d₂ with rfl | rfl <;>
    rcases zmod2_cases d₁' with rfl | rfl <;>
    simp [hy]

/-- Exact action of `(I_n ⊗ D^{(1)})(I_{4n} ⊗ C^{(1)})` on every basis state `|x, j⟩` (Table 4,
column 3, `main.tex:328–335`). -/
public theorem table4_col3 {n : ℕ} [NeZero n] (a₁ b₁ c₁ d₁ : ℂ) (x : ZMod n) (j : Fin 8) :
    applyMat ((dirLayerUnitary n true : Matrix _ _ ℂ) *
        coinLayerMatOf n (coinMatrixOf a₁ b₁ c₁ d₁)) (ketXJ x j) =
      match j with
      | 0 => a₁ • ketXJ x 0 + c₁ • ketXJ x 3
      | 1 => b₁ • ketXJ x 0 + d₁ • ketXJ x 3
      | 2 => a₁ • ketXJ x 6 + c₁ • ketXJ x 5
      | 3 => b₁ • ketXJ x 6 + d₁ • ketXJ x 5
      | 4 => a₁ • ketXJ x 2 + c₁ • ketXJ x 1
      | 5 => b₁ • ketXJ x 2 + d₁ • ketXJ x 1
      | 6 => a₁ • ketXJ x 4 + c₁ • ketXJ x 7
      | 7 => b₁ • ketXJ x 4 + d₁ • ketXJ x 7 := by
  have hdir_ket (k : Fin 8) :
      applyMat (dirLayerUnitary n true : Matrix _ _ ℂ) (ketXJ x k) =
        ketXJ x (basisToFin8 (dirPermOne (basisToFin8.symm k))) := by
    ext ⟨y, s⟩
    rw [applyMat_dirLayer_ofLp, ketXJ_ofLp, ketXJ_ofLp]
    simp only [↓reduceIte, Equiv.symm_apply_apply, Prod.mk.injEq]
    have hiff : dirPermOne.symm s = basisToFin8.symm k ↔ s = dirPermOne (basisToFin8.symm k) :=
      Equiv.symm_apply_eq dirPermOne
    simp only [hiff]
  have hlin (u v : ℂ) (k₁ k₂ : Fin 8) :
      applyMat (dirLayerUnitary n true : Matrix _ _ ℂ) (u • ketXJ x k₁ + v • ketXJ x k₂) =
        u • ketXJ x (basisToFin8 (dirPermOne (basisToFin8.symm k₁))) +
        v • ketXJ x (basisToFin8 (dirPermOne (basisToFin8.symm k₂))) := by
    rw [applyMat_coe_unitary, map_add, map_smul, map_smul, ← applyMat_coe_unitary,
      ← applyMat_coe_unitary, hdir_ket, hdir_ket]
  rw [applyMat_mul, table4_col2]
  fin_cases j <;>
    simp only [hlin, basisToFin8_symm_0,
      basisToFin8_symm_1, basisToFin8_symm_2, basisToFin8_symm_3, basisToFin8_symm_4,
      basisToFin8_symm_5, basisToFin8_symm_6, basisToFin8_symm_7, dirPermOne_fin8_0,
      dirPermOne_fin8_1, dirPermOne_fin8_2, dirPermOne_fin8_3, dirPermOne_fin8_4,
      dirPermOne_fin8_5, dirPermOne_fin8_6, dirPermOne_fin8_7]

/-- Exact action of `S(I_n ⊗ D^{(1)})(I_{4n} ⊗ C^{(1)})` on every basis state `|x, j⟩` (Table 4,
column 4, `main.tex:328–335`). -/
public theorem table4_col4 {n : ℕ} [NeZero n] (a₁ b₁ c₁ d₁ : ℂ) (x : ZMod n) (j : Fin 8) :
    applyMat (stepMatOf n (coinMatrixOf a₁ b₁ c₁ d₁) true) (ketXJ x j) =
      match j with
      | 0 => a₁ • ketXJ (x - 1) 0 + c₁ • ketXJ (x + 1) 3
      | 1 => b₁ • ketXJ (x - 1) 0 + d₁ • ketXJ (x + 1) 3
      | 2 => a₁ • ketXJ (x + 1) 6 + c₁ • ketXJ (x - 1) 5
      | 3 => b₁ • ketXJ (x + 1) 6 + d₁ • ketXJ (x - 1) 5
      | 4 => a₁ • ketXJ (x + 1) 2 + c₁ • ketXJ (x - 1) 1
      | 5 => b₁ • ketXJ (x + 1) 2 + d₁ • ketXJ (x - 1) 1
      | 6 => a₁ • ketXJ (x - 1) 4 + c₁ • ketXJ (x + 1) 7
      | 7 => b₁ • ketXJ (x - 1) 4 + d₁ • ketXJ (x + 1) 7 := by
  have hshift_ket (k : Fin 8) :
      applyMat (shiftUnitary n : Matrix _ _ ℂ) (ketXJ x k) =
        ketXJ (x + cycleStepDir n (basisToFin8.symm k).2.1) k := by
    ext ⟨y, ⟨d₂, d₁, cbit⟩⟩
    rw [applyMat_shift_ofLp, ketXJ_ofLp, ketXJ_ofLp]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, h2⟩
      have hd : d₁ = (basisToFin8.symm k).2.1 := congrArg (fun p : LocalBasis ↦ p.2.1) h2
      rw [hd] at h1
      linear_combination h1
    · refine ⟨?_, h2⟩
      have hd : d₁ = (basisToFin8.symm k).2.1 := congrArg (fun p : LocalBasis ↦ p.2.1) h2
      rw [hd]
      linear_combination h1
  have hlin (u v : ℂ) (k₁ k₂ : Fin 8) :
      applyMat (shiftUnitary n : Matrix _ _ ℂ) (u • ketXJ x k₁ + v • ketXJ x k₂) =
        u • ketXJ (x + cycleStepDir n (basisToFin8.symm k₁).2.1) k₁ +
        v • ketXJ (x + cycleStepDir n (basisToFin8.symm k₂).2.1) k₂ := by
    rw [applyMat_coe_unitary, map_add, map_smul, map_smul, ← applyMat_coe_unitary,
      ← applyMat_coe_unitary, hshift_ket, hshift_ket]
  rw [stepMatOf_eq, Matrix.mul_assoc, applyMat_mul, table4_col3]
  fin_cases j <;>
    simp only [hlin, basisToFin8_symm_0,
      basisToFin8_symm_1, basisToFin8_symm_2, basisToFin8_symm_3, basisToFin8_symm_4,
      basisToFin8_symm_5, basisToFin8_symm_6, basisToFin8_symm_7, cycleStepDir_zero,
      cycleStepDir_one, ← sub_eq_add_neg]

/-! ### Section 6: Eq. (12) QW2M-P Recurrence & QW1M-P Recurrence -/

/-- One-step classical amplitude recurrence for QW2M-P (`bit = true`, Eq. (12),
`main.tex:341–352`). -/
public def qw2mAmpStep {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ) :
    ZMod n → Fin 8 → ℂ := fun x j ↦
  match j with
  | 0 => a₁ * A (x + 1) 0 + b₁ * A (x + 1) 1
  | 1 => c₁ * A (x + 1) 4 + d₁ * A (x + 1) 5
  | 2 => a₁ * A (x - 1) 4 + b₁ * A (x - 1) 5
  | 3 => c₁ * A (x - 1) 0 + d₁ * A (x - 1) 1
  | 4 => a₁ * A (x + 1) 6 + b₁ * A (x + 1) 7
  | 5 => c₁ * A (x + 1) 2 + d₁ * A (x + 1) 3
  | 6 => a₁ * A (x - 1) 2 + b₁ * A (x - 1) 3
  | 7 => c₁ * A (x - 1) 6 + d₁ * A (x - 1) 7

@[simp] public theorem qw2mAmpStep_0 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 0 = a₁ * A (x + 1) 0 + b₁ * A (x + 1) 1 := by rfl
@[simp] public theorem qw2mAmpStep_1 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 1 = c₁ * A (x + 1) 4 + d₁ * A (x + 1) 5 := by rfl
@[simp] public theorem qw2mAmpStep_2 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 2 = a₁ * A (x - 1) 4 + b₁ * A (x - 1) 5 := by rfl
@[simp] public theorem qw2mAmpStep_3 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 3 = c₁ * A (x - 1) 0 + d₁ * A (x - 1) 1 := by rfl
@[simp] public theorem qw2mAmpStep_4 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 4 = a₁ * A (x + 1) 6 + b₁ * A (x + 1) 7 := by rfl
@[simp] public theorem qw2mAmpStep_5 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 5 = c₁ * A (x + 1) 2 + d₁ * A (x + 1) 3 := by rfl
@[simp] public theorem qw2mAmpStep_6 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 6 = a₁ * A (x - 1) 2 + b₁ * A (x - 1) 3 := by rfl
@[simp] public theorem qw2mAmpStep_7 {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw2mAmpStep a₁ b₁ c₁ d₁ A x 7 = c₁ * A (x - 1) 6 + d₁ * A (x - 1) 7 := by rfl

/-- One-step classical amplitude recurrence for QW1M-P (`bit = false`, `main.tex:354`). -/
public def qw1mAmpStep {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ) :
    ZMod n → Fin 8 → ℂ := fun x j ↦
  match j with
  | 0 => a₀ * A (x + 1) 2 + b₀ * A (x + 1) 3
  | 1 => c₀ * A (x + 1) 0 + d₀ * A (x + 1) 1
  | 2 => a₀ * A (x - 1) 0 + b₀ * A (x - 1) 1
  | 3 => c₀ * A (x - 1) 2 + d₀ * A (x - 1) 3
  | 4 => a₀ * A (x + 1) 6 + b₀ * A (x + 1) 7
  | 5 => c₀ * A (x + 1) 4 + d₀ * A (x + 1) 5
  | 6 => a₀ * A (x - 1) 4 + b₀ * A (x - 1) 5
  | 7 => c₀ * A (x - 1) 6 + d₀ * A (x - 1) 7

@[simp] public theorem qw1mAmpStep_0 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 0 = a₀ * A (x + 1) 2 + b₀ * A (x + 1) 3 := by rfl
@[simp] public theorem qw1mAmpStep_1 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 1 = c₀ * A (x + 1) 0 + d₀ * A (x + 1) 1 := by rfl
@[simp] public theorem qw1mAmpStep_2 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 2 = a₀ * A (x - 1) 0 + b₀ * A (x - 1) 1 := by rfl
@[simp] public theorem qw1mAmpStep_3 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 3 = c₀ * A (x - 1) 2 + d₀ * A (x - 1) 3 := by rfl
@[simp] public theorem qw1mAmpStep_4 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 4 = a₀ * A (x + 1) 6 + b₀ * A (x + 1) 7 := by rfl
@[simp] public theorem qw1mAmpStep_5 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 5 = c₀ * A (x + 1) 4 + d₀ * A (x + 1) 5 := by rfl
@[simp] public theorem qw1mAmpStep_6 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 6 = a₀ * A (x - 1) 4 + b₀ * A (x - 1) 5 := by rfl
@[simp] public theorem qw1mAmpStep_7 {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) : qw1mAmpStep a₀ b₀ c₀ d₀ A x 7 = c₀ * A (x - 1) 6 + d₀ * A (x - 1) 7 := by rfl

/-- **Equation (12) (`main.tex:340–352`)**: applying one step of QW2M-P with arbitrary coin matrix
`[[a₁, b₁], [c₁, d₁]]` updates the `8n` amplitudes `{A^{x, j}}` exactly by `qw2mAmpStep`. -/
public theorem qw2m_amplitude_recurrence {n : ℕ} [NeZero n] (a₁ b₁ c₁ d₁ : ℂ)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (j : Fin 8) :
    amp (applyMat (stepMatOf n (coinMatrixOf a₁ b₁ c₁ d₁) true) ψ) x j =
      qw2mAmpStep a₁ b₁ c₁ d₁ (amp ψ) x j := by
  rw [amp_eq, stepMatOf_eq, applyMat_mul, applyMat_mul]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, qw2mAmpStep, amp_eq,
      basisToFin8_symm_0, basisToFin8_symm_1, basisToFin8_symm_2, basisToFin8_symm_3,
      basisToFin8_symm_4, basisToFin8_symm_5, basisToFin8_symm_6, basisToFin8_symm_7,
      applyMat_shift_ofLp, applyMat_dirLayer_ofLp, ↓reduceIte,
      dirPermOne_symm_0, dirPermOne_symm_1, dirPermOne_symm_2, dirPermOne_symm_3,
      dirPermOne_symm_4, dirPermOne_symm_5, dirPermOne_symm_6, dirPermOne_symm_7,
      applyMat_coinLayer_ofLp, one_ne_zero, cycleStepDir_zero, cycleStepDir_one, sub_neg_eq_add]

/-- **QW1M-P Amplitude Recurrence (`main.tex:354`)**: applying one step of QW1M-P with arbitrary
coin matrix `[[a₀, b₀], [c₀, d₀]]` updates the `8n` amplitudes `{A^{x, j}}` exactly by
`qw1mAmpStep`. -/
public theorem qw1m_amplitude_recurrence {n : ℕ} [NeZero n] (a₀ b₀ c₀ d₀ : ℂ)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (j : Fin 8) :
    amp (applyMat (stepMatOf n (coinMatrixOf a₀ b₀ c₀ d₀) false) ψ) x j =
      qw1mAmpStep a₀ b₀ c₀ d₀ (amp ψ) x j := by
  rw [amp_eq, stepMatOf_eq, applyMat_mul, applyMat_mul]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, qw1mAmpStep, amp_eq,
      basisToFin8_symm_0, basisToFin8_symm_1, basisToFin8_symm_2, basisToFin8_symm_3,
      basisToFin8_symm_4, basisToFin8_symm_5, basisToFin8_symm_6, basisToFin8_symm_7,
      applyMat_shift_ofLp, applyMat_dirLayer_ofLp, Bool.false_eq_true, ↓reduceIte,
      dirPermZero_symm_0, dirPermZero_symm_1, dirPermZero_symm_2, dirPermZero_symm_3,
      dirPermZero_symm_4, dirPermZero_symm_5, dirPermZero_symm_6, dirPermZero_symm_7,
      applyMat_coinLayer_ofLp, one_ne_zero, cycleStepDir_zero, cycleStepDir_one, sub_neg_eq_add]

/-! ### Classical Fast Simulation Equivalence (`main.tex:354–356`) -/

/-- Initial amplitude array `{A_0^{x, j}}` for `|ψ₀⟩ = cos α |0, 1, 0, 0⟩ + sin α |0, 1, 0, 1⟩`
(`|0, 4⟩` and `|0, 5⟩` in the `Fin 8` encoding). -/
public noncomputable def initialAmp (n : ℕ) (α : ℝ) : ZMod n → Fin 8 → ℂ :=
  fun x j ↦
    if x = 0 then
      if j = 4 then (Real.cos α : ℂ)
      else if j = 5 then (Real.sin α : ℂ)
      else 0
    else 0

/-- `initialAmp` equals the exact amplitudes of `initialState`. -/
public theorem initialAmp_eq_amp_initialState (n : ℕ) (α : ℝ) (x : ZMod n)
    (j : Fin 8) :
    initialAmp n α x j = amp (initialState n α) x j := by
  rw [amp_eq, initialState_ofLp, initialAmp]
  by_cases hx : x = 0
  · subst hx
    fin_cases j <;> simp [basisToFin8_symm_0, basisToFin8_symm_1, basisToFin8_symm_2,
      basisToFin8_symm_3, basisToFin8_symm_4, basisToFin8_symm_5, basisToFin8_symm_6,
      basisToFin8_symm_7]
  · simp [hx]

/-- One step of the classical recurrence simulation controlled by message bit `bit`. -/
public noncomputable def classicalAmpStep {n : ℕ} (θ₀ θ₁ : ℝ) (bit : Bool)
    (A : ZMod n → Fin 8 → ℂ) : ZMod n → Fin 8 → ℂ :=
  if bit then
    qw2mAmpStep (Real.cos θ₁) (Real.sin θ₁) (Real.sin θ₁) (-(Real.cos θ₁ : ℂ)) A
  else
    qw1mAmpStep (Real.cos θ₀) (Real.sin θ₀) (Real.sin θ₀) (-(Real.cos θ₀ : ℂ)) A

/-- `classicalAmpStep` on bit `false` performs QW1M-P. -/
@[simp] public theorem classicalAmpStep_false {n : ℕ} (θ₀ θ₁ : ℝ) (A : ZMod n → Fin 8 → ℂ) :
    classicalAmpStep θ₀ θ₁ false A =
      qw1mAmpStep (Real.cos θ₀) (Real.sin θ₀) (Real.sin θ₀) (-(Real.cos θ₀ : ℂ)) A := by
  rfl

/-- `classicalAmpStep` on bit `true` performs QW2M-P. -/
@[simp] public theorem classicalAmpStep_true {n : ℕ} (θ₀ θ₁ : ℝ) (A : ZMod n → Fin 8 → ℂ) :
    classicalAmpStep θ₀ θ₁ true A =
      qw2mAmpStep (Real.cos θ₁) (Real.sin θ₁) (Real.sin θ₁) (-(Real.cos θ₁ : ℂ)) A := by
  rfl

/-- Full classical recurrence simulation processing `msg = [m_1, ..., m_t]` left-to-right. -/
public noncomputable def classicalAmpRun (n : ℕ) (θ₀ θ₁ α : ℝ)
    (msg : List Bool) : ZMod n → Fin 8 → ℂ :=
  msg.foldl (fun A b ↦ classicalAmpStep θ₀ θ₁ b A) (initialAmp n α)

/-- Unfolding of `classicalAmpRun` as a `List.foldl`. -/
public theorem classicalAmpRun_eq_foldl (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    classicalAmpRun n θ₀ θ₁ α msg =
      msg.foldl (fun A b ↦ classicalAmpStep θ₀ θ₁ b A) (initialAmp n α) := by
  rfl

/-- One step of `classicalAmpStep` agrees identically with `stepUnitary`. -/
public theorem amp_stepUnitary_eq_classicalAmpStep (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (bit : Bool)
    (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (j : Fin 8) :
    amp (Cslib.Quantum.unitaryEquiv (stepUnitary n θ₀ θ₁ bit) ψ) x j =
      classicalAmpStep θ₀ θ₁ bit (amp ψ) x j := by
  rw [← applyMat_coe_unitary, ← stepMatOf_coinMatrix]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, coinMatrix_eq, classicalAmpStep]
    exact qw1m_amplitude_recurrence _ _ _ _ ψ x j
  · simp only [↓reduceIte, coinMatrix_eq, classicalAmpStep]
    exact qw2m_amplitude_recurrence _ _ _ _ ψ x j

/-- **Exact Classical-Quantum Equivalence (Section 6, `main.tex:354–356`)**: iterating the `O(n)`
classical recurrence `classicalAmpRun` produces the exact same `8n` amplitudes as applying the
`8n × 8n` unitary matrix product `U_{msg}` to `|ψ₀⟩`. -/
public theorem classicalAmpRun_eq_amp_finalState (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ)
    (msg : List Bool) (x : ZMod n) (j : Fin 8) :
    classicalAmpRun n θ₀ θ₁ α msg x j = amp (finalState n θ₀ θ₁ α msg) x j := by
  revert x j
  induction msg using List.reverseRecOn with
  | nil =>
    intro x j
    rw [classicalAmpRun, List.foldl_nil, finalState_nil]
    exact initialAmp_eq_amp_initialState n α x j
  | append_singleton bs b ih =>
    intro x j
    rw [classicalAmpRun, List.foldl_append, List.foldl_cons, List.foldl_nil, finalState_snoc,
      amp_stepUnitary_eq_classicalAmpStep]
    have hfun : bs.foldl (fun A bit ↦ classicalAmpStep θ₀ θ₁ bit A) (initialAmp n α) =
        amp (finalState n θ₀ θ₁ α bs) := by
      funext y k
      exact ih y k
    rw [hfun]

/-- Node probabilities computed from `classicalAmpRun` agree identically with `posProb` of the
unitarily evolved quantum state `finalState`. -/
public theorem posProb_finalState_eq_classical (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ)
    (msg : List Bool) (x : ZMod n) :
    posProb (finalState n θ₀ θ₁ α msg) x =
      ∑ j : Fin 8, ‖classicalAmpRun n θ₀ θ₁ α msg x j‖ ^ 2 := by
  rw [posProb_eq_sum_fin8]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [classicalAmpRun_eq_amp_finalState]

/-! ### Concrete Non-Degenerate Witness on `QHFM-P-296` (`main.tex:114`) -/

/-- Exact 1-step probability at node `1 ∈ ZMod n` after message `[false]` when
`(1 : ZMod n) + 1 ≠ 0` is `(cos θ₀ · cos α + sin θ₀ · sin α)² = cos²(θ₀ - α)`. -/
public theorem oneStep_false_prob_one (n : ℕ) [NeZero n] (h2 : (1 : ZMod n) + 1 ≠ 0)
    (θ₀ θ₁ α : ℝ) :
    posProb (finalState n θ₀ θ₁ α [false]) 1 =
      (Real.cos θ₀ * Real.cos α + Real.sin θ₀ * Real.sin α) ^ 2 := by
  rw [posProb_finalState_eq_classical, Fin.sum_univ_eight]
  have h1sub : (1 : ZMod n) - 1 = 0 := sub_self 1
  simp only [classicalAmpRun, List.foldl_cons, List.foldl_nil, classicalAmpStep,
    Bool.false_eq_true, ↓reduceIte, qw1mAmpStep, initialAmp, h2, h1sub, Fin.isValue]
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  have hr : ((Real.cos θ₀ : ℂ) * Real.cos α + (Real.sin θ₀ : ℂ) * Real.sin α) =
      ((Real.cos θ₀ * Real.cos α + Real.sin θ₀ * Real.sin α : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact 1-step probability at node `1 ∈ ZMod n` after message `[true]` when `(1 : ZMod n) + 1 ≠ 0`
is `(cos θ₁ · cos α + sin θ₁ · sin α)² = cos²(θ₁ - α)`. -/
public theorem oneStep_true_prob_one (n : ℕ) [NeZero n] (h2 : (1 : ZMod n) + 1 ≠ 0)
    (θ₀ θ₁ α : ℝ) :
    posProb (finalState n θ₀ θ₁ α [true]) 1 =
      (Real.cos θ₁ * Real.cos α + Real.sin θ₁ * Real.sin α) ^ 2 := by
  rw [posProb_finalState_eq_classical, Fin.sum_univ_eight]
  have h1sub : (1 : ZMod n) - 1 = 0 := sub_self 1
  simp only [classicalAmpRun, List.foldl_cons, List.foldl_nil, classicalAmpStep, ↓reduceIte,
    qw2mAmpStep, initialAmp, h2, h1sub, Fin.isValue]
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  have hr : ((Real.cos θ₁ : ℂ) * Real.cos α + (Real.sin θ₁ : ℂ) * Real.sin α) =
      ((Real.cos θ₁ * Real.cos α + Real.sin θ₁ * Real.sin α : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact 1-step probability at node `1 ∈ ZMod 37` on `QHFM-P-296` for message `[false]` is `1`. -/
public theorem qhfmP296_oneStep_false_prob_one :
    posProb (finalState qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁
      qhfmP296Params.α [false]) 1 = 1 := by
  have h2 : (1 : ZMod qhfmP296Params.n) + 1 ≠ 0 := by
    intro h
    have h' : (2 : ZMod qhfmP296Params.n) = 0 := by simpa [one_add_one_eq_two] using h
    have hdvd : qhfmP296Params.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 qhfmP296Params.n).mp h'
    rw [qhfmP296Params_n] at hdvd
    omega
  rw [oneStep_false_prob_one _ h2, qhfmP296Params_θ₀, qhfmP296Params_α]
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 4)
  nlinarith [hcs]

/-- Exact 1-step probability at node `1 ∈ ZMod 37` on `QHFM-P-296` for message `[true]` is
`(2 + √3) / 4 ≠ 1`, witnessing non-degenerate message sensitivity on the paper's actual
`QHFM-P-296` parameter instance. -/
public theorem qhfmP296_oneStep_true_prob_one :
    posProb (finalState qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁
      qhfmP296Params.α [true]) 1 = (2 + Real.sqrt 3) / 4 := by
  have h2 : (1 : ZMod qhfmP296Params.n) + 1 ≠ 0 := by
    intro h
    have h' : (2 : ZMod qhfmP296Params.n) = 0 := by simpa [one_add_one_eq_two] using h
    have hdvd : qhfmP296Params.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 qhfmP296Params.n).mp h'
    rw [qhfmP296Params_n] at hdvd
    omega
  rw [oneStep_true_prob_one _ h2, qhfmP296Params_θ₁, qhfmP296Params_α, Real.cos_pi_div_three,
    Real.cos_pi_div_four, Real.sin_pi_div_three, Real.sin_pi_div_four]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hs2, hs3]

/-- Flipping a single message bit (`[false]` vs. `[true]`) strictly changes the `QHFM-P-296`
output probability distribution (`p_1([false]) ≠ p_1([true])`). -/
public theorem qhfmP296_oneStep_sensitivity :
    posProb (finalState qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁
      qhfmP296Params.α [false]) 1 ≠
    posProb (finalState qhfmP296Params.n qhfmP296Params.θ₀ qhfmP296Params.θ₁
      qhfmP296Params.α [true]) 1 := by
  rw [qhfmP296_oneStep_false_prob_one, qhfmP296_oneStep_true_prob_one]
  intro h
  have hsq : Real.sqrt 3 = 2 := by linarith
  have h3 : (3 : ℝ) = 4 := by
    calc (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    _ = 2 ^ 2 := by rw [hsq]
    _ = 4 := by norm_num
  norm_num at h3

end Papers.arxiv_2308_05357
