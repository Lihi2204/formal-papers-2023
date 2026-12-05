module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Fredrik Rusek,
   "Trade-Offs in Decentralized Multi-Antenna Architectures: Sparse Combining Modules for WAX
   Decomposition", arXiv:2309.04297 (v1), https://arxiv.org/abs/2309.04297v1, DOI:
   https://doi.org/10.1109/TSP.2023.3302939. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04297.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Converse Trade-Off and Equivalent Formulations of WAX Decomposition

This module formalizes Section III and Appendix A of `arXiv:2309.04297v1` under standard Lean
axioms:

1. **Vectorized WAX system and unconditional converse trade-off (`Section III-A`, `Appendix A`)**:
   - The vectorized homogeneous linear system `waxVecMat A H` (`\eqref{eq:vec_WAX}`) and its rank
     upper bounds `rank_waxVecMat_le`.
   - A concrete rank-concentrated counterexample `erratum_appendixA_waxVecMat_rank` showing that
     the intermediate full-rank claim in Appendix A (`main.tex` line 682) fails for `A = [I_2; 0]`
     at `M = 4, L = 1, T = 2, K = 2` (where `(waxVecMat A H).rank ≤ 6 < 8` for all `H`).
   - An unconditional measure-theoretic proof of Theorem 1 (`ae_not_hasWAXDecomp_of_not_bound`,
     `thm_wax_conv`, `thm_wax_conv_of_isValidWAXCombining`) valid for **every** deterministic
     combining matrix `A : Matrix (p × l) t ℂ` via scaling normalization and Haar measure nullity
     of low-dimensional smooth images.
2. **CPU-free equivalent formulation and Kronecker face-splitting (`Section III-B`)**:
   - Block partitioning `topBlock`, `botBlock`, `waxNullMatrix`, `waxCpuMatrix`, and Theorem 2
     (`hasFullRankWAXDecomp_iff_waxNullMatrix_mul_eq_zero`,
     `hasWAXDecomp_iff_waxNullMatrix_mul_eq_zero`).
   - Kronecker combining specialization `reducedNullMatrix`, `panelFaceSplit`, `blockRowMatrix`,
     and Corollary 1 (`hasFullRankWAXDecomp_kronecker_iff_faceSplit`,
     `hasWAXDecomp_kronecker_iff_faceSplit`).

## Main declarations

* `panelDiagSelection`, `waxVecMat`, `waxVecMat_mulVec_eq_zero_iff`, `rank_waxVecMat_le`:
  vectorized WAX linear system (`\eqref{eq:vec_WAX}`).
* `erratum_appendixA_waxVecMat_rank`: rank counterexample for the Appendix A intermediate step.
* `ae_not_hasWAXDecomp_of_not_bound`, `thm_wax_conv`, `thm_wax_conv_of_isValidWAXCombining`:
  unconditional measure-theoretic converse trade-off (`\label{thm:wax_conv}`, `\eqref{eq:boundRA}`,
  `\eqref{eq:cond_wax}`).
* `topBlock`, `botBlock`, `waxNullMatrix`, `waxCpuMatrix`,
  `hasFullRankWAXDecomp_iff_waxNullMatrix_mul_eq_zero`,
  `hasWAXDecomp_iff_waxNullMatrix_mul_eq_zero`: Theorem 2.
* `reducedNullMatrix`, `panelFaceSplit`, `blockRowMatrix`,
  `hasFullRankWAXDecomp_kronecker_iff_faceSplit`, `hasWAXDecomp_kronecker_iff_faceSplit`:
  Corollary 1.

## Source correspondence

* `\label{thm:wax_conv}`, `\eqref{eq:vec_WAX}`, `\eqref{eq:wax_vec2}`, `\eqref{eq:boundRA}`:
  `waxVecMat`, `ae_not_hasWAXDecomp_of_not_bound`, `thm_wax_conv`,
  `thm_wax_conv_of_isValidWAXCombining`.
* `\label{thm:AT_AB}`, `\eqref{eq:AT_AB}`, `\eqref{eq:WAX_eq}`, `\eqref{eq:X}`,
  `\eqref{eq:AB_cond}`: `topBlock`, `botBlock`, `waxNullMatrix`, `waxCpuMatrix`,
  `isWAXDecomp_waxCpuMatrix_iff`, `hasFullRankWAXDecomp_iff_waxNullMatrix_mul_eq_zero`,
  `hasWAXDecomp_iff_waxNullMatrix_mul_eq_zero`.
* `\label{cor:Akron}`, `\eqref{eq:A_kron}`, `\eqref{eq:tAT_tAD}`, `\eqref{eq:B_def}`,
  `\eqref{eq:WAX_IL}`, `\eqref{eq:WAX_IL_face}`: `reducedNullMatrix`, `panelFaceSplit`,
  `blockRowMatrix`, `hasFullRankWAXDecomp_kronecker_iff_faceSplit`,
  `hasWAXDecomp_kronecker_iff_faceSplit`.

## Formalization Notes

* `main.tex` line 682 (`Appendix A`): the intermediate step asserts that for an arbitrary fixed
  `A` of rank `R_A` and randomly chosen `H`, the `MK × (K R_A + M L)` matrix
  `[C, -(Hᵀ ⊗ I_M) Ĩ_W]` has full rank `min(MK, K R_A + M L)` with probability `1`. Theorem
  `erratum_appendixA_waxVecMat_rank` shows that for `M = 4, L = 1, T = 2, K = 2` and
  `A = [I_2; 0_{2×2}]` (`R_A = 2`), `(waxVecMat A H).rank ≤ 6 < 8 = min(8, 8)` for **every** `H`.
  Theorem 1 itself (`thm_wax_conv`, `thm_wax_conv_of_isValidWAXCombining`) remains unconditionally
  true for all `A` and is proved directly via scaling-normalized smooth parameterization and
  low-dimensional Haar measure nullity. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_04297

open Matrix MeasureTheory
open scoped Kronecker

/-! ### 1. Vectorized WAX system, Appendix A rank counterexample, and Theorem 1 -/

section Converse

/-- Selection matrix embedding stacked vectorized `l × l` blocks `(W m).vec` into
`(panelDiag W).vec`. -/
def panelDiagSelection (p l R : Type*) [DecidableEq p] [DecidableEq l] [Zero R] [One R] :
    Matrix ((p × l) × (p × l)) (p × l × l) R :=
  Matrix.of fun ((m₂, i₂), (m₁, i₁)) (m, j₁, j₂) ↦
    if m₂ = m ∧ m₁ = m ∧ i₂ = j₁ ∧ i₁ = j₂ then 1 else 0

/-- Definitional expansion of `panelDiagSelection`. -/
theorem panelDiagSelection_def (p l R : Type*) [DecidableEq p] [DecidableEq l] [Zero R] [One R] :
    panelDiagSelection p l R = Matrix.of fun ((m₂, i₂), (m₁, i₁)) (m, j₁, j₂) ↦
      if m₂ = m ∧ m₁ = m ∧ i₂ = j₁ ∧ i₁ = j₂ then 1 else 0 := by rfl

/-- Entrywise evaluation of `panelDiagSelection`. -/
@[simp, grind =]
theorem panelDiagSelection_apply {p l R : Type*} [DecidableEq p] [DecidableEq l] [Zero R] [One R]
    (m₂ m₁ m : p) (i₂ i₁ j₁ j₂ : l) :
    panelDiagSelection p l R ((m₂, i₂), (m₁, i₁)) (m, j₁, j₂) =
      if m₂ = m ∧ m₁ = m ∧ i₂ = j₁ ∧ i₁ = j₂ then 1 else 0 := by rfl

/-- Multiplying `panelDiagSelection` on the right by the stacked vectorizations of `W m`
recovers `(panelDiag W).vec`. -/
theorem panelDiagSelection_mulVec {p l R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [DecidableEq l] [Semiring R] (W : p → Matrix l l R) :
    panelDiagSelection p l R *ᵥ (fun (m, j₁, j₂) ↦ (W m).vec (j₁, j₂)) = (panelDiag W).vec := by
  ext ⟨⟨m₂, i₂⟩, ⟨m₁, i₁⟩⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.vec, panelDiag_apply]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [Finset.sum_eq_single (m₁, i₂, i₁)]
    · simp
    · rintro ⟨m', j₁', j₂'⟩ _ hne
      have hcond : ¬ (m₁ = m' ∧ m₁ = m' ∧ i₂ = j₁' ∧ i₁ = j₂') :=
        fun ⟨h1, _, h3, h4⟩ ↦ hne (by subst h1 h3 h4; rfl)
      rw [panelDiagSelection_apply, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, zero_mul]
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    refine Finset.sum_eq_zero fun ⟨m', j₁', j₂'⟩ _ ↦ ?_
    have hcond : ¬ (m₂ = m' ∧ m₁ = m' ∧ i₂ = j₁' ∧ i₁ = j₂') :=
      fun ⟨h1, h2, _⟩ ↦ hm (h2.trans h1.symm)
    rw [panelDiagSelection_apply, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, zero_mul]

/-- Homogeneous linear system matrix `[I_K ⊗ A, -(Hᵀ ⊗ I_M) I_W]` for `A * X = panelDiag V * H`.
-/
def waxVecMat {p l t k R : Type*} [Fintype p] [Fintype l] [DecidableEq p] [DecidableEq l]
    [DecidableEq k] [CommRing R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R) :
    Matrix (k × (p × l)) ((k × t) ⊕ (p × l × l)) R :=
  Matrix.fromCols ((1 : Matrix k k R) ⊗ₖ A)
    (-((Hᵀ ⊗ₖ (1 : Matrix (p × l) (p × l) R)) * panelDiagSelection p l R))

/-- Definitional expansion of `waxVecMat`. -/
theorem waxVecMat_def {p l t k R : Type*} [Fintype p] [Fintype l] [DecidableEq p] [DecidableEq l]
    [DecidableEq k] [CommRing R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R) : waxVecMat A H =
      Matrix.fromCols ((1 : Matrix k k R) ⊗ₖ A)
        (-((Hᵀ ⊗ₖ (1 : Matrix (p × l) (p × l) R)) * panelDiagSelection p l R)) := by rfl

/-- Left column block evaluation of `waxVecMat`. -/
@[simp, grind =]
theorem waxVecMat_apply_inl {p l t k R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [DecidableEq l] [DecidableEq k] [CommRing R] (A : Matrix (p × l) t R)
    (H : Matrix (p × l) k R) (r : k × (p × l)) (c : k × t) :
    waxVecMat A H r (Sum.inl c) = ((1 : Matrix k k R) ⊗ₖ A) r c := by rfl

/-- Right column block evaluation of `waxVecMat`. -/
@[simp, grind =]
theorem waxVecMat_apply_inr {p l t k R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [DecidableEq l] [DecidableEq k] [CommRing R] (A : Matrix (p × l) t R)
    (H : Matrix (p × l) k R) (r : k × (p × l)) (c : p × l × l) : waxVecMat A H r (Sum.inr c) =
      -((Hᵀ ⊗ₖ (1 : Matrix (p × l) (p × l) R)) * panelDiagSelection p l R) r c := by rfl

/-- `waxVecMat A H` vanishes on stacked `(X.vec, V)` iff `A * X = panelDiag V * H`. -/
theorem waxVecMat_mulVec_eq_zero_iff {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t]
    [Fintype k] [DecidableEq p] [DecidableEq l] [DecidableEq k] [CommRing R]
    (A : Matrix (p × l) t R) (H : Matrix (p × l) k R) (X : Matrix t k R) (V : p → Matrix l l R) :
    waxVecMat A H *ᵥ Sum.elim X.vec (fun (m, j₁, j₂) ↦ (V m).vec (j₁, j₂)) = 0 ↔
      A * X = panelDiag V * H := by
  rw [waxVecMat_def, Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    panelDiagSelection_mulVec, Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one,
    Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose, add_neg_eq_zero,
    Matrix.vec_inj]

private lemma rank_one_kronecker {p l t k F : Type*} [Fintype k] [Fintype t] [DecidableEq k]
    [Field F] (A : Matrix (p × l) t F) :
    ((1 : Matrix k k F) ⊗ₖ A).rank = Fintype.card k * A.rank := by
  rw [Matrix.rank_kronecker, Matrix.rank_one]

/-- Any WAX decomposition `H = panelDiag W * A * X` forces `H.rank ≤ A.rank ≤ card t`. -/
theorem rank_le_of_hasWAXDecomp {p l t k F : Type*} [Fintype p] [Fintype l] [Fintype t]
    [Fintype k] [DecidableEq p] [Field F] {A : Matrix (p × l) t F} {H : Matrix (p × l) k F}
    (h : HasWAXDecomp A H) : H.rank ≤ A.rank ∧ A.rank ≤ Fintype.card t := by
  rw [hasWAXDecomp_def] at h
  rcases h with ⟨W, X, hWAX⟩
  rw [isWAXDecomp_iff] at hWAX
  refine ⟨?_, Matrix.rank_le_card_width A⟩
  rw [hWAX]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Upper bounds on the rank of the vectorized WAX system matrix `waxVecMat A H`. -/
theorem rank_waxVecMat_le {p l t k F : Type*} [Fintype p] [Fintype l] [Fintype t] [Fintype k]
    [DecidableEq p] [DecidableEq l] [DecidableEq k] [Field F]
    (A : Matrix (p × l) t F) (H : Matrix (p × l) k F) :
    (waxVecMat A H).rank ≤ Fintype.card k * A.rank + Fintype.card p * Fintype.card l ^ 2 ∧
      (waxVecMat A H).rank ≤ Fintype.card (k × (p × l)) := by
  refine ⟨?_, Matrix.rank_le_card_height _⟩
  let B₁ : Matrix (k × (p × l)) (k × t) F := (1 : Matrix k k F) ⊗ₖ A
  let B₂ : Matrix (k × (p × l)) (p × l × l) F :=
    -((Hᵀ ⊗ₖ (1 : Matrix (p × l) (p × l) F)) * panelDiagSelection p l F)
  have hrange : LinearMap.range (waxVecMat A H).mulVecLin ≤
      LinearMap.range B₁.mulVecLin ⊔ LinearMap.range B₂.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, waxVecMat_def, Matrix.fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨v ∘ Sum.inl, rfl⟩ ⟨v ∘ Sum.inr, rfl⟩
  have hfin : (waxVecMat A H).rank ≤ B₁.rank + B₂.rank := by
    rw [Matrix.rank, Matrix.rank, Matrix.rank]
    exact (Submodule.finrank_mono hrange).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hB₁ : B₁.rank = Fintype.card k * A.rank := rank_one_kronecker A
  have hB₂ : B₂.rank ≤ Fintype.card p * Fintype.card l ^ 2 := by
    simpa [Fintype.card_prod, pow_two, mul_assoc] using Matrix.rank_le_card_width B₂
  omega

/-- If every panel block `panelBlock H m` has full row rank `Fintype.card l`, then
`panelDiag V * H = 0` forces `V = 0`. -/
theorem eq_zero_of_panelDiag_mul_eq_zero_of_rank_panelBlock {p l k F : Type*} [Fintype p]
    [Fintype l] [Fintype k] [DecidableEq p] [Field F] {H : Matrix (p × l) k F}
    (hrank : ∀ m, (panelBlock H m).rank = Fintype.card l) {V : p → Matrix l l F}
    (hVH : panelDiag V * H = 0) : V = 0 := by
  ext m i j
  have hblk : V m * panelBlock H m = 0 := by
    rw [← panelBlock_panelDiag_mul, hVH]
    ext i' j'; simp
  have hinj : Function.Injective (panelBlock H m).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective (panelBlock H m)).mp (hrank m)
  have hrow : (V m i) ᵥ* panelBlock H m = (0 : l → F) ᵥ* panelBlock H m := by
    ext j'
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (congr_fun hblk i) j'
  exact congr_fun (hinj hrow) j

/-- Counterexample to the intermediate full-rank step in Appendix A (`main.tex` line 682): for
`M = 4, L = 1, T = 2, K = 2` (`M ≥ T ≥ K ≥ L ≥ 1`) and `A = [I_2; 0_{2×2}]` (`A.rank = 2`),
every channel matrix `H` satisfies `(waxVecMat A H).rank ≤ 6`, strictly below
`min (M * K) (K * A.rank + M * L) = 8`. -/
theorem erratum_appendixA_waxVecMat_rank :
    let A : Matrix (Fin 4 × Fin 1) (Fin 2) ℂ :=
      Matrix.of fun (m, _) c ↦ if m.1 = c.1 then 1 else 0
    A.rank = 2 ∧
      min (Fintype.card (Fin 4) * Fintype.card (Fin 1) * Fintype.card (Fin 2))
        (Fintype.card (Fin 2) * A.rank + Fintype.card (Fin 4) * Fintype.card (Fin 1) ^ 2) = 8 ∧
      ∀ H : Matrix (Fin 4 × Fin 1) (Fin 2) ℂ, (waxVecMat A H).rank ≤ 6 := by
  intro A
  have hA : A.rank = 2 := by
    change A.rank = Fintype.card (Fin 2)
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    intro x y hxy
    ext c
    have hc := congr_fun hxy (⟨c.1, by omega⟩, 0)
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply] at hc
    rw [Finset.sum_eq_single c, Finset.sum_eq_single c] at hc
    · simpa using hc
    · intro c' _ hc'
      have hne : c.1 ≠ c'.1 := fun h ↦ hc' (Fin.ext h.symm)
      simp [hne]
    · simp
    · intro c' _ hc'
      have hne : c.1 ≠ c'.1 := fun h ↦ hc' (Fin.ext h.symm)
      simp [hne]
    · simp
  refine ⟨hA, by simp [hA], fun H ↦ ?_⟩
  let G : Matrix (Fin 2 × (Fin 4 × Fin 1)) ((Fin 2 × Fin 2) ⊕ Fin 2) ℂ :=
    Matrix.of fun r s ↦ match s with
      | Sum.inl c => waxVecMat A H r (Sum.inl c)
      | Sum.inr b => waxVecMat A H r (Sum.inr (⟨b.1 + 2, by omega⟩, 0, 0))
  let R : Matrix ((Fin 2 × Fin 2) ⊕ Fin 2)
      ((Fin 2 × Fin 2) ⊕ (Fin 4 × Fin 1 × Fin 1)) ℂ :=
    Matrix.of fun s col ↦ match s, col with
      | Sum.inl c, Sum.inl c' => if c = c' then 1 else 0
      | Sum.inl (j, c), Sum.inr (m, _, _) =>
        if m.1 = c.1 then -H (m, 0) j else 0
      | Sum.inr b, Sum.inl _ => 0
      | Sum.inr b, Sum.inr (m, _, _) => if m.1 = b.1 + 2 then 1 else 0
  have hfac : waxVecMat A H = G * R := by
    ext ⟨j, ⟨m, i⟩⟩ col
    rw [Fin.eq_zero i]
    cases col with
    | inl c =>
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h2 : ∑ b : Fin 2, G (j, (m, 0)) (Sum.inr b) * R (Sum.inr b) (Sum.inl c) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [R]
      rw [h2, add_zero, Finset.sum_eq_single c]
      · simp [G, R]
      · intro c' _ hc'; simp [R, hc']
      · simp
    | inr mll =>
      rcases mll with ⟨m', i₁, i₂⟩
      rw [Fin.eq_zero i₁, Fin.eq_zero i₂]
      have hrhs_entry : waxVecMat A H (j, (m, 0)) (Sum.inr (m', 0, 0)) =
          if m = m' then -H (m', 0) j else 0 := by
        rw [waxVecMat_apply_inr, Matrix.mul_apply, Finset.sum_eq_single ((m', 0), (m', 0))]
        · simp only [Matrix.kronecker_apply, Matrix.transpose_apply, panelDiagSelection_apply,
            and_self, ↓reduceIte, mul_one, Matrix.one_apply]
          by_cases hm : m = m'
          · subst hm; simp
          · have hne : (m, (0 : Fin 1)) ≠ (m', 0) := fun h ↦ hm (Prod.mk.inj h).1
            simp [hm, hne]
        · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ _ hne
          rw [Fin.eq_zero y₁, Fin.eq_zero y₂] at hne ⊢
          by_cases hx1 : x₁ = m'
          · subst hx1
            have hx2 : x₂ ≠ x₁ := fun h ↦ hne (by subst h; rfl)
            simp [panelDiagSelection_apply, hx2]
          · simp [panelDiagSelection_apply, hx1]
        · simp
      rw [hrhs_entry, Matrix.mul_apply, Fintype.sum_sum_type]
      by_cases hm2 : m'.1 < 2
      · have h2 : ∑ b : Fin 2, G (j, (m, 0)) (Sum.inr b) * R (Sum.inr b) (Sum.inr (m', 0, 0)) =
            0 := Finset.sum_eq_zero fun b _ ↦ by
          have hne : m'.1 ≠ b.1 + 2 := by omega
          simp [R, hne]
        rw [h2, add_zero, Finset.sum_eq_single (j, ⟨m'.1, hm2⟩)]
        · simp only [G, R, Matrix.of_apply, waxVecMat_apply_inl, Matrix.kronecker_apply,
            Matrix.one_apply_eq, one_mul, A, ↓reduceIte]
          by_cases hm : m = m'
          · subst hm; simp
          · have hne : m.1 ≠ m'.1 := fun h ↦ hm (Fin.ext h)
            simp [hm, hne]
        · rintro ⟨j', c'⟩ _ hne
          simp only [G, R, Matrix.of_apply, waxVecMat_apply_inl, Matrix.kronecker_apply,
            Matrix.one_apply, A]
          by_cases hj : j = j'
          · subst hj
            have hc : m'.1 ≠ c'.1 := fun h ↦ hne (Prod.ext rfl (Fin.ext h.symm))
            simp [hc]
          · simp [hj]
        · simp
      · have h1 : ∑ c : Fin 2 × Fin 2, G (j, (m, 0)) (Sum.inl c) *
            R (Sum.inl c) (Sum.inr (m', 0, 0)) = 0 := Finset.sum_eq_zero fun ⟨j', c'⟩ _ ↦ by
          have hc : m'.1 ≠ c'.1 := by omega
          simp [R, hc]
        rw [h1, zero_add]
        let b₀ : Fin 2 := ⟨m'.1 - 2, by omega⟩
        rw [Finset.sum_eq_single b₀]
        · have hb₀ : (⟨b₀.1 + 2, by omega⟩ : Fin 4) = m' := by
            ext; dsimp [b₀]; omega
          have hm'_eq : m'.1 = b₀.1 + 2 := by dsimp [b₀]; omega
          simp only [G, R, Matrix.of_apply, hb₀, hm'_eq, ↓reduceIte, mul_one, hrhs_entry]
        · intro b _ hb
          have hne : m'.1 ≠ b.1 + 2 := fun h ↦ hb (Fin.ext (by dsimp [b₀]; omega))
          simp [R, hne]
        · simp
  rw [hfac]
  calc (G * R).rank ≤ G.rank := Matrix.rank_mul_le_left G R
    _ ≤ Fintype.card ((Fin 2 × Fin 2) ⊕ Fin 2) := Matrix.rank_le_card_width G
    _ = 6 := by decide

private lemma volume_singleton_zero_eq_zero {σ : Type*} [Fintype σ] [Nonempty σ] :
    (volume : Measure (σ → ℂ)) {0} = 0 := by
  let f : (Fin 0 → ℝ) → (σ → ℂ) := fun _ ↦ 0
  have hrange : ({0} : Set (σ → ℂ)) = Set.range f := by
    ext x
    simp [f]
  have hdiff : Differentiable ℝ f := differentiable_const 0
  have hdim : Module.finrank ℝ (Fin 0 → ℝ) < Module.finrank ℝ (σ → ℂ) := by
    rw [Module.finrank_pi, Module.finrank_pi_fintype ℝ]
    simp only [Fintype.card_fin, Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    have hpos : 0 < Fintype.card σ := Fintype.card_pos
    omega
  rw [hrange]
  exact hdiff.addHaar_range_eq_zero_of_finrank_lt_finrank volume hdim

private lemma rank_entryToMatrix_ae_eq_card {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (hkm : Fintype.card k ≤ Fintype.card m) :
    ∀ᵐ ω ∂stdComplexGaussianMeasure m k, (entryToMatrix ω).rank = Fintype.card k := by
  filter_upwards [ae_submatrix_rank_eq_min m k] with ω hω
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let ek : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  have hsub := hω em.toEmbedding ek.toEmbedding
  rw [min_eq_right hkm] at hsub
  let L : Matrix (Fin (Fintype.card m)) m ℂ := (1 : Matrix m m ℂ).submatrix em id
  let R : Matrix k (Fin (Fintype.card k)) ℂ := (1 : Matrix k k ℂ).submatrix id ek
  have hfac : (entryToMatrix ω).submatrix em.toEmbedding ek.toEmbedding =
      L * entryToMatrix ω * R := by
    ext i j
    simp only [Matrix.mul_apply, L, R, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Equiv.toEmbedding_apply]
    rw [Finset.sum_eq_single (ek j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (em i)]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
    · intro y _ hy; simp [hy]
    · simp
  have hge : Fintype.card k ≤ (entryToMatrix ω).rank := by
    rw [← hsub, hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm (Matrix.rank_le_card_width _) hge

/-- Unconditional measure-theoretic converse bound: for **any** fixed combining matrix
`A : Matrix (p × l) t ℂ` with `Fintype.card k ≤ Fintype.card (p × l)`, if either
`A.rank < Fintype.card k` or
`Fintype.card k * A.rank + Fintype.card (p × l) * Fintype.card l ≤
  Fintype.card (p × l) * Fintype.card k`,
then a random IID proper complex Gaussian channel matrix admits a WAX decomposition with
probability `0`. -/
theorem ae_not_hasWAXDecomp_of_not_bound {p l t k : Type*} [Fintype p] [Fintype l] [Fintype t]
    [Fintype k] [DecidableEq p] [DecidableEq l] [DecidableEq k] [Nonempty p] [Nonempty l]
    [Nonempty k] (hKM : Fintype.card k ≤ Fintype.card (p × l)) (A : Matrix (p × l) t ℂ)
    (hfail : A.rank < Fintype.card k ∨
      Fintype.card k * A.rank + Fintype.card (p × l) * Fintype.card l ≤
        Fintype.card (p × l) * Fintype.card k) :
    ∀ᵐ ω ∂stdComplexGaussianMeasure (p × l) k, ¬ HasWAXDecomp A (entryToMatrix ω) := by
  rcases hfail with hrk | hdim
  · filter_upwards [rank_entryToMatrix_ae_eq_card hKM] with ω hω hwax
    have hle := (rank_le_of_hasWAXDecomp hwax).1
    omega
  · rw [ae_stdComplexGaussianMeasure_iff_ae_volume, MeasureTheory.ae_iff]
    simp only [Classical.not_not]
    let SA : Submodule ℂ (p × l → ℂ) := LinearMap.range A.mulVecLin
    have hfinSA : Module.finrank ℂ SA = A.rank := rfl
    let b : Module.Basis (Fin A.rank) ℂ SA := Module.finBasisOfFinrankEq ℂ SA hfinSA
    let Dom (idx₀ : p × l × l) :=
      ({idx : p × l × l // idx ≠ idx₀} ⊕ (k × Fin A.rank)) → ℂ
    let Φ (idx₀ : p × l × l) : Dom idx₀ → ((p × l) × k → ℂ) := fun x ⟨⟨m, i⟩, j⟩ ↦
      ∑ i' : l,
        (if h : (m, i, i') = idx₀ then (1 : ℂ) else x (Sum.inl ⟨(m, i, i'), h⟩)) *
          ∑ q : Fin A.rank, x (Sum.inr (j, q)) * (b q : p × l → ℂ) (m, i')
    have hdiff : ∀ idx₀ : p × l × l, Differentiable ℝ (Φ idx₀) := fun idx₀ ↦ by
      rw [differentiable_pi]
      rintro ⟨⟨m, i⟩, j⟩
      refine Differentiable.fun_sum fun i' _ ↦ Differentiable.fun_mul ?_ ?_
      · by_cases h : (m, i, i') = idx₀
        · simp only [h, ↓reduceDIte]
          exact differentiable_const (1 : ℂ)
        · simp only [h, ↓reduceDIte]
          let u : {idx : p × l × l // idx ≠ idx₀} ⊕ (k × Fin A.rank) :=
            Sum.inl ⟨(m, i, i'), h⟩
          exact differentiable_apply u
      · exact Differentiable.fun_sum fun q _ ↦
          (differentiable_apply (Sum.inr (j, q))).fun_mul
            (differentiable_const ((b q : p × l → ℂ) (m, i')))
    have hnull_range : ∀ idx₀ : p × l × l,
        (volume : Measure ((p × l) × k → ℂ)) (Set.range (Φ idx₀)) = 0 := fun idx₀ ↦ by
      refine (hdiff idx₀).addHaar_range_eq_zero_of_finrank_lt_finrank volume ?_
      rw [Module.finrank_pi_fintype ℝ, Module.finrank_pi_fintype ℝ]
      simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_sum]
      have hcard_sub : Fintype.card {idx : p × l × l // idx ≠ idx₀} =
          Fintype.card (p × l) * Fintype.card l - 1 := by
        rw [Fintype.card_subtype_compl (· = idx₀)]
        have huniq : Fintype.card {idx : p × l × l // idx = idx₀} = 1 := Fintype.card_unique
        rw [huniq]
        simp [Fintype.card_prod, mul_assoc]
      have hcard_kr : Fintype.card (k × Fin A.rank) = Fintype.card k * A.rank := by
        simp [Fintype.card_prod]
      have hcard_cod : Fintype.card ((p × l) × k) = Fintype.card (p × l) * Fintype.card k := by
        simp [Fintype.card_prod]
      have hpos_pll : 0 < Fintype.card (p × l) * Fintype.card l :=
        Nat.mul_pos Fintype.card_pos Fintype.card_pos
      rw [hcard_sub, hcard_kr, hcard_cod]
      omega
    have hsub : {ω : (p × l) × k → ℂ | HasWAXDecomp A (entryToMatrix ω)} ⊆
        ({0} : Set ((p × l) × k → ℂ)) ∪ ⋃ idx₀ : p × l × l, Set.range (Φ idx₀) := by
      rintro ω hω
      rw [Set.mem_ofPred_eq, hasWAXDecomp_def] at hω
      rcases hω with ⟨W, X, hWAX⟩
      rw [isWAXDecomp_iff, Matrix.mul_assoc] at hWAX
      by_cases hW0 : W = 0
      · left
        rw [Set.mem_singleton_iff]
        ext ⟨⟨m, i⟩, j⟩
        have hent := congr_fun (congr_fun hWAX (m, i)) j
        have hpd0 : panelDiag W = 0 := by
          ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
          by_cases hm : m₁ = m₂ <;> simp [panelDiag_apply, hm, hW0]
        rw [hpd0, Matrix.zero_mul] at hent
        simpa using hent
      · right
        have hex : ∃ idx₀ : p × l × l, W idx₀.1 idx₀.2.1 idx₀.2.2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hW0
          ext m i j
          exact hall (m, i, j)
        rcases hex with ⟨idx₀, hμ₀⟩
        rw [Set.mem_iUnion]
        refine ⟨idx₀, ?_⟩
        let μ₀ : ℂ := W idx₀.1 idx₀.2.1 idx₀.2.2
        let W' : p → Matrix l l ℂ := fun m ↦ μ₀⁻¹ • W m
        let U : Matrix (p × l) k ℂ := μ₀ • (A * X)
        have hcol : ∀ j : k, (fun r : p × l ↦ U r j) ∈ SA := fun j ↦ by
          refine ⟨fun col : t ↦ μ₀ * X col j, ?_⟩
          ext r
          simp [U, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
        let w : {idx : p × l × l // idx ≠ idx₀} → ℂ := fun idx ↦ W' idx.1.1 idx.1.2.1 idx.1.2.2
        let c : k × Fin A.rank → ℂ := fun ⟨j, q⟩ ↦ b.repr ⟨fun r ↦ U r j, hcol j⟩ q
        refine ⟨Sum.elim w c, ?_⟩
        ext ⟨⟨m, i⟩, j⟩
        dsimp only [Φ, Sum.elim_inl, Sum.elim_inr]
        have hU_exp : ∀ i' : l, U (m, i') j =
            ∑ q : Fin A.rank, c (j, q) * (b q : p × l → ℂ) (m, i') := fun i' ↦ by
          have hrepr : (SA.subtype (∑ q : Fin A.rank,
              (b.repr ⟨fun r ↦ U r j, hcol j⟩) q • b q)) (m, i') = U (m, i') j :=
            congr_arg (fun v : SA ↦ (SA.subtype v) (m, i')) (b.sum_repr ⟨fun r ↦ U r j, hcol j⟩)
          rw [← hrepr, map_sum, Finset.sum_apply]
          rfl
        have hW'_exp : ∀ i' : l,
            (if h : (m, i, i') = idx₀ then (1 : ℂ) else w ⟨(m, i, i'), h⟩) = W' m i i' :=
          fun i' ↦ by
          by_cases h : (m, i, i') = idx₀
          · subst h
            simp [W', μ₀, inv_mul_cancel₀ hμ₀]
          · simp [h, w]
        calc ∑ i' : l,
              (if h : (m, i, i') = idx₀ then (1 : ℂ) else w ⟨(m, i, i'), h⟩) *
                ∑ q : Fin A.rank, c (j, q) * (b q : p × l → ℂ) (m, i')
            = ∑ i' : l, W' m i i' * U (m, i') j := by
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [hW'_exp i', hU_exp i']
          _ = (panelDiag W' * U) (m, i) j := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
              · refine Finset.sum_congr rfl fun i' _ ↦ ?_
                simp [panelDiag_apply]
              · intro m' _ hm'
                refine Finset.sum_eq_zero fun i' _ ↦ ?_
                rw [panelDiag_apply_ne W' i i' (Ne.symm hm'), zero_mul]
              · simp
          _ = ω ((m, i), j) := by
              have hpd : panelDiag W' = μ₀⁻¹ • panelDiag W := by
                ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
                by_cases hm : m₁ = m₂ <;> simp [panelDiag_apply, hm, W']
              have hprod : panelDiag W' * U = entryToMatrix ω := by
                rw [hpd]
                dsimp only [U]
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ₀, one_smul,
                  ← hWAX]
              simpa using congr_fun (congr_fun hprod (m, i)) j
    have hnull_union : (volume : Measure ((p × l) × k → ℂ))
        (({0} : Set ((p × l) × k → ℂ)) ∪ ⋃ idx₀ : p × l × l, Set.range (Φ idx₀)) = 0 :=
      measure_union_null volume_singleton_zero_eq_zero (measure_iUnion_null hnull_range)
    exact measure_mono_null hsub hnull_union

/-- **Theorem 1**: For **any** deterministic `M × T` combining matrix
`A : Matrix (p × l) t ℂ` in the multi-antenna regime `K ≤ M`, if a randomly chosen IID proper
complex Gaussian channel `H` admits a WAX decomposition with nonzero probability, then the rank
bounds `K ≤ A.rank ≤ T`, the Appendix A inequality `M K < K A.rank + M L` (`\eqref{eq:boundRA}`),
and the fundamental trade-off `waxTradeoffT M K L T` (`\eqref{eq:cond_wax}`) hold; moreover, at
any minimal `T` attaining `waxTradeoffT M K L T`, `A` must have full column rank `T`. -/
theorem thm_wax_conv {p l t k : Type*} [Fintype p] [Fintype l] [Fintype t] [Fintype k]
    [DecidableEq p] [DecidableEq l] [DecidableEq k] [Nonempty p] [Nonempty l] [Nonempty k]
    (hKM : Fintype.card k ≤ Fintype.card (p × l)) {A : Matrix (p × l) t ℂ}
    (hpos : ¬ ∀ᵐ ω ∂stdComplexGaussianMeasure (p × l) k, ¬ HasWAXDecomp A (entryToMatrix ω)) :
    (Fintype.card k ≤ A.rank ∧ A.rank ≤ Fintype.card t) ∧
      Fintype.card (p × l) * Fintype.card k <
        Fintype.card k * A.rank + Fintype.card (p × l) * Fintype.card l ∧
      waxTradeoffT (Fintype.card (p × l)) (Fintype.card k) (Fintype.card l) (Fintype.card t) ∧
      ((¬ waxTradeoffT (Fintype.card (p × l)) (Fintype.card k)
            (Fintype.card l) (Fintype.card t - 1)) →
        A.rank = Fintype.card t) := by
  have h1 : Fintype.card k ≤ A.rank := by
    by_contra hlt
    exact hpos (ae_not_hasWAXDecomp_of_not_bound hKM A (Or.inl (Nat.lt_of_not_ge hlt)))
  have h2 : A.rank ≤ Fintype.card t := Matrix.rank_le_card_width A
  have hbound : Fintype.card (p × l) * Fintype.card k <
      Fintype.card k * A.rank + Fintype.card (p × l) * Fintype.card l := by
    by_contra hle
    exact hpos (ae_not_hasWAXDecomp_of_not_bound hKM A (Or.inr (Nat.le_of_not_lt hle)))
  have hT : waxTradeoffT (Fintype.card (p × l)) (Fintype.card k)
      (Fintype.card l) (Fintype.card t) := by
    rw [waxTradeoffT_iff_nat _ _ _ _ Fintype.card_pos]
    refine ⟨?_, h1.trans h2⟩
    have hmul : Fintype.card k * A.rank ≤ Fintype.card k * Fintype.card t :=
      Nat.mul_le_mul_left _ h2
    linarith
  refine ⟨⟨h1, h2⟩, hbound, hT, fun hmin ↦ ?_⟩
  rw [waxTradeoffT_iff_nat _ _ _ _ Fintype.card_pos] at hmin
  by_contra hne
  have hle_sub : A.rank ≤ Fintype.card t - 1 := by omega
  apply hmin
  refine ⟨?_, ?_⟩
  · have hmul : Fintype.card k * A.rank ≤ Fintype.card k * (Fintype.card t - 1) :=
      Nat.mul_le_mul_left _ hle_sub
    linarith
  · exact h1.trans hle_sub

/-- **Theorem 1 for valid combining modules**: Any combining matrix
`A : Matrix (p × l) t ℂ` satisfying `IsValidWAXCombining k A` in the multi-antenna regime
`Fintype.card k ≤ Fintype.card (p × l)` satisfies the fundamental trade-off `waxTradeoffT` and
has full column rank `Fintype.card t` whenever `Fintype.card t - 1` does not satisfy
`waxTradeoffT`. -/
theorem thm_wax_conv_of_isValidWAXCombining {p l t k : Type*} [Fintype p] [Fintype l]
    [Fintype t] [Fintype k] [DecidableEq p] [DecidableEq l] [DecidableEq k] [Nonempty p]
    [Nonempty l] [Nonempty k] (hKM : Fintype.card k ≤ Fintype.card (p × l))
    {A : Matrix (p × l) t ℂ} (hvalid : IsValidWAXCombining k A) :
    (Fintype.card k ≤ A.rank ∧ A.rank ≤ Fintype.card t) ∧
      Fintype.card (p × l) * Fintype.card k <
        Fintype.card k * A.rank + Fintype.card (p × l) * Fintype.card l ∧
      waxTradeoffT (Fintype.card (p × l)) (Fintype.card k) (Fintype.card l) (Fintype.card t) ∧
      ((¬ waxTradeoffT (Fintype.card (p × l)) (Fintype.card k)
            (Fintype.card l) (Fintype.card t - 1)) →
        A.rank = Fintype.card t) := by
  refine thm_wax_conv hKM fun hnot ↦ ?_
  rw [isValidWAXCombining_iff_ae_volume] at hvalid
  rw [ae_stdComplexGaussianMeasure_iff_ae_volume] at hnot
  have hfalse : ∀ᵐ _ : (p × l) × k → ℂ ∂volume, False := by
    filter_upwards [hvalid, hnot] with ω h1 h2
    exact h2 h1
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true] at hfalse
  exact IsOpen.measure_ne_zero volume isOpen_univ Set.univ_nonempty hfalse

/-- Concrete non-vacuity witness showing that the hypotheses of
`thm_wax_conv_of_isValidWAXCombining` and the minimal-`T` equality threshold hold simultaneously
on a non-degenerate multi-panel system (`M_P = 2, L = 1, T = 2, K = 2`). -/
theorem thm_wax_conv_witness :
    let A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ := 1
    Fintype.card (Fin 2) ≤ Fintype.card (Fin 2 × Fin 1) ∧
      IsValidWAXCombining (Fin 2) A ∧
      ¬ waxTradeoffT (Fintype.card (Fin 2 × Fin 1)) (Fintype.card (Fin 2))
          (Fintype.card (Fin 1)) (Fintype.card (Fin 2 × Fin 1) - 1) := by
  intro A
  refine ⟨by decide, ?_, ?_⟩
  · rw [isValidWAXCombining_def]
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [hasWAXDecomp_def]
      exact ⟨1, entryToMatrix ω, by simp [A]⟩
  · rw [waxTradeoffT_iff_nat _ _ _ _ (by decide)]
    simp

end Converse

/-! ### 2. Block-partitioned equivalent formulation and Kronecker face-splitting -/

section EquivalentFormulationSection

/-- Top `T × T` block `(p₁ × l) × t` of a combining matrix `A`. -/
def topBlock {p₁ p₂ l t R : Type*} (A : Matrix ((p₁ ⊕ p₂) × l) t R) : Matrix (p₁ × l) t R :=
  A.submatrix (Prod.map Sum.inl id) id

/-- Definitional expansion of `topBlock`. -/
theorem topBlock_def {p₁ p₂ l t R : Type*} (A : Matrix ((p₁ ⊕ p₂) × l) t R) :
    topBlock A = A.submatrix (Prod.map Sum.inl id) id := by rfl

/-- Entrywise evaluation of `topBlock`. -/
@[simp, grind =]
theorem topBlock_apply {p₁ p₂ l t R : Type*} (A : Matrix ((p₁ ⊕ p₂) × l) t R)
    (m : p₁) (i : l) (j : t) : topBlock A (m, i) j = A (Sum.inl m, i) j := by rfl

/-- Bottom `(M - T) × T` block `(p₂ × l) × t` of a combining matrix `A`. -/
def botBlock {p₁ p₂ l t R : Type*} (A : Matrix ((p₁ ⊕ p₂) × l) t R) : Matrix (p₂ × l) t R :=
  A.submatrix (Prod.map Sum.inr id) id

/-- Definitional expansion of `botBlock`. -/
theorem botBlock_def {p₁ p₂ l t R : Type*} (A : Matrix ((p₁ ⊕ p₂) × l) t R) :
    botBlock A = A.submatrix (Prod.map Sum.inr id) id := by rfl

/-- Entrywise evaluation of `botBlock`. -/
@[simp, grind =]
theorem botBlock_apply {p₁ p₂ l t R : Type*} (A : Matrix ((p₁ ⊕ p₂) × l) t R)
    (m : p₂) (i : l) (j : t) : botBlock A (m, i) j = A (Sum.inr m, i) j := by rfl

/-- Equivalent null-space matrix `B = [A_B A_T⁻¹  -I_{M-T}]ᵀ` eliminating `X` from WAX. -/
noncomputable def waxNullMatrix {p₁ p₂ l R : Type*} [Fintype p₁] [Fintype l] [DecidableEq p₁]
    [DecidableEq p₂] [DecidableEq l] [CommRing R] (A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R) :
    Matrix ((p₁ ⊕ p₂) × l) (p₂ × l) R :=
  Matrix.of fun (m, i) j ↦ match m with
    | Sum.inl m₁ => (botBlock A * (topBlock A)⁻¹) j (m₁, i)
    | Sum.inr m₂ => -(1 : Matrix (p₂ × l) (p₂ × l) R) (m₂, i) j

/-- Definitional expansion of `waxNullMatrix`. -/
theorem waxNullMatrix_def {p₁ p₂ l R : Type*} [Fintype p₁] [Fintype l] [DecidableEq p₁]
    [DecidableEq p₂] [DecidableEq l] [CommRing R] (A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R) :
    waxNullMatrix A = Matrix.of fun (m, i) j ↦ match m with
      | Sum.inl m₁ => (botBlock A * (topBlock A)⁻¹) j (m₁, i)
      | Sum.inr m₂ => -(1 : Matrix (p₂ × l) (p₂ × l) R) (m₂, i) j := by rfl

/-- Top-block entry of `waxNullMatrix A`. -/
@[simp, grind =]
theorem waxNullMatrix_apply_inl {p₁ p₂ l R : Type*} [Fintype p₁] [Fintype l] [DecidableEq p₁]
    [DecidableEq p₂] [DecidableEq l] [CommRing R] (A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R)
    (m₁ : p₁) (i : l) (j : p₂ × l) :
    waxNullMatrix A (Sum.inl m₁, i) j = (botBlock A * (topBlock A)⁻¹) j (m₁, i) := by rfl

/-- Bottom-block entry of `waxNullMatrix A`. -/
@[simp, grind =]
theorem waxNullMatrix_apply_inr {p₁ p₂ l R : Type*} [Fintype p₁] [Fintype l] [DecidableEq p₁]
    [DecidableEq p₂] [DecidableEq l] [CommRing R] (A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R)
    (m₂ : p₂) (i : l) (j : p₂ × l) :
    waxNullMatrix A (Sum.inr m₂, i) j = -(1 : Matrix (p₂ × l) (p₂ × l) R) (m₂, i) j := by rfl

/-- Explicit CPU processing matrix `X = A_T⁻¹ * diag(W_1, ..., W_{T_P})⁻¹ * H_T`
(`\eqref{eq:X}`). -/
noncomputable def waxCpuMatrix {p₁ p₂ l k R : Type*} [Fintype p₁] [Fintype l] [DecidableEq p₁]
    [DecidableEq l] [CommRing R] (A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R)
    (W : p₁ ⊕ p₂ → Matrix l l R) (H : Matrix ((p₁ ⊕ p₂) × l) k R) : Matrix (p₁ × l) k R :=
  (topBlock A)⁻¹ * (panelDiag (fun m₁ ↦ (W (Sum.inl m₁))⁻¹) * topBlock H)

/-- Definitional expansion of `waxCpuMatrix`. -/
theorem waxCpuMatrix_def {p₁ p₂ l k R : Type*} [Fintype p₁] [Fintype l] [DecidableEq p₁]
    [DecidableEq l] [CommRing R] (A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R)
    (W : p₁ ⊕ p₂ → Matrix l l R) (H : Matrix ((p₁ ⊕ p₂) × l) k R) : waxCpuMatrix A W H =
      (topBlock A)⁻¹ * (panelDiag (fun m₁ ↦ (W (Sum.inl m₁))⁻¹) * topBlock H) := by rfl

private lemma topBlock_mul {p₁ p₂ l t k R : Type*} [Fintype t] [NonUnitalNonAssocSemiring R]
    (A : Matrix ((p₁ ⊕ p₂) × l) t R) (B : Matrix t k R) :
    topBlock (A * B) = topBlock A * B := by
  ext ⟨m₁, i⟩ j; simp [Matrix.mul_apply]

private lemma botBlock_mul {p₁ p₂ l t k R : Type*} [Fintype t] [NonUnitalNonAssocSemiring R]
    (A : Matrix ((p₁ ⊕ p₂) × l) t R) (B : Matrix t k R) :
    botBlock (A * B) = botBlock A * B := by
  ext ⟨m₂, i⟩ j; simp [Matrix.mul_apply]

private lemma topBlock_panelDiag_mul {p₁ p₂ l k R : Type*} [Fintype p₁] [Fintype p₂]
    [Fintype l] [DecidableEq p₁] [DecidableEq p₂] [NonUnitalNonAssocSemiring R]
    (V : p₁ ⊕ p₂ → Matrix l l R) (H : Matrix ((p₁ ⊕ p₂) × l) k R) :
    topBlock (panelDiag V * H) = panelDiag (fun m₁ ↦ V (Sum.inl m₁)) * topBlock H := by
  ext ⟨m₁, i⟩ j
  simp only [topBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  rw [add_comm]
  have h2 : ∑ x : p₂, ∑ i' : l, panelDiag V (Sum.inl m₁, i) (Sum.inr x, i') * H (Sum.inr x, i') j =
      0 := Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
    rw [panelDiag_apply_ne V i i' Sum.inl_ne_inr, zero_mul]
  rw [h2, zero_add]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  by_cases hm : m₁ = x <;> simp [panelDiag_apply, hm]

private lemma waxNullMatrix_transpose_mul {p₁ p₂ l k R : Type*} [Fintype p₁] [Fintype p₂]
    [Fintype l] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l] [CommRing R]
    (A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R) (M : Matrix ((p₁ ⊕ p₂) × l) k R) :
    (waxNullMatrix A)ᵀ * M = botBlock A * (topBlock A)⁻¹ * topBlock M - botBlock M := by
  ext ⟨m₂, i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h1 : (∑ m₁ : p₁, ∑ i' : l, (waxNullMatrix A)ᵀ (m₂, i) (Sum.inl m₁, i') *
      M (Sum.inl m₁, i') j) = (botBlock A * (topBlock A)⁻¹ * topBlock M) (m₂, i) j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  have h2 : (∑ m₂' : p₂, ∑ i' : l, (waxNullMatrix A)ᵀ (m₂, i) (Sum.inr m₂', i') *
      M (Sum.inr m₂', i') j) = -botBlock M (m₂, i) j := by
    rw [Finset.sum_eq_single m₂]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun i' _ ↦ ?_; simp [hx]
    · simp
  rw [h1, h2, Matrix.sub_apply, sub_eq_add_neg]

/-- Equivalence between `IsWAXDecomp A H W (waxCpuMatrix A W H)` and the CPU-free equation
`(waxNullMatrix A)ᵀ * (panelDiag (fun m ↦ (W m)⁻¹) * H) = 0`. -/
theorem isWAXDecomp_waxCpuMatrix_iff {p₁ p₂ l k R : Type*} [Fintype p₁] [Fintype p₂]
    [Fintype l] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l] [CommRing R]
    {A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R} {H : Matrix ((p₁ ⊕ p₂) × l) k R}
    {W : p₁ ⊕ p₂ → Matrix l l R} (hAT : IsUnit (topBlock A)) (hW : ∀ m, IsUnit (W m)) :
    IsWAXDecomp A H W (waxCpuMatrix A W H) ↔
      (waxNullMatrix A)ᵀ * (panelDiag (fun m ↦ (W m)⁻¹) * H) = 0 := by
  have hATdet : IsUnit (topBlock A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAT
  let M : Matrix ((p₁ ⊕ p₂) × l) k R := panelDiag (fun m ↦ (W m)⁻¹) * H
  have hwax_eq : IsWAXDecomp A H W (waxCpuMatrix A W H) ↔ M = A * waxCpuMatrix A W H := by
    rw [isWAXDecomp_iff, Matrix.mul_assoc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc M = (panelDiag (fun m ↦ (W m)⁻¹) * panelDiag W) * (A * waxCpuMatrix A W H) := by
            rw [Matrix.mul_assoc, ← h]
        _ = A * waxCpuMatrix A W H := by rw [inv_mul_panelDiag hW, Matrix.one_mul]
    · calc H = (panelDiag W * panelDiag (fun m ↦ (W m)⁻¹)) * H := by
            rw [panelDiag_mul_inv hW, Matrix.one_mul]
        _ = panelDiag W * (A * waxCpuMatrix A W H) := by rw [Matrix.mul_assoc, ← h]
  have hM_top : topBlock M = topBlock A * waxCpuMatrix A W H := by
    rw [waxCpuMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hATdet, Matrix.one_mul]
    exact topBlock_panelDiag_mul _ H
  rw [hwax_eq, waxNullMatrix_transpose_mul]
  constructor
  · intro h
    have hbot : botBlock M = botBlock A * waxCpuMatrix A W H := by rw [h, botBlock_mul]
    have hM_top' : topBlock M = panelDiag (fun m₁ ↦ (W (Sum.inl m₁))⁻¹) * topBlock H :=
      topBlock_panelDiag_mul _ H
    rw [hbot, waxCpuMatrix_def, hM_top', Matrix.mul_assoc (botBlock A), sub_self]
  · intro h0
    have hbot : botBlock M = botBlock A * waxCpuMatrix A W H := by
      have heq := sub_eq_zero.mp h0
      rw [Matrix.mul_assoc, topBlock_panelDiag_mul, ← waxCpuMatrix_def] at heq
      exact heq.symm
    ext ⟨m, i⟩ j
    cases m with
    | inl m₁ => simpa [topBlock_apply, ← topBlock_mul] using congr_fun (congr_fun hM_top (m₁, i)) j
    | inr m₂ => simpa [botBlock_apply, ← botBlock_mul] using congr_fun (congr_fun hbot (m₂, i)) j

/-- Fixed-`W` equivalence between existence of `X` solving WAX and the CPU-free condition
`(waxNullMatrix A)ᵀ * (panelDiag (fun m ↦ (W m)⁻¹) * H) = 0`. -/
theorem exists_isWAXDecomp_iff_waxNullMatrix_mul_eq_zero {p₁ p₂ l k R : Type*} [Fintype p₁]
    [Fintype p₂] [Fintype l] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l] [CommRing R]
    {A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R} {H : Matrix ((p₁ ⊕ p₂) × l) k R}
    {W : p₁ ⊕ p₂ → Matrix l l R} (hAT : IsUnit (topBlock A)) (hW : ∀ m, IsUnit (W m)) :
    (∃ X, IsWAXDecomp A H W X) ↔
      (waxNullMatrix A)ᵀ * (panelDiag (fun m ↦ (W m)⁻¹) * H) = 0 := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_,
    fun h0 ↦ ⟨waxCpuMatrix A W H, (isWAXDecomp_waxCpuMatrix_iff hAT hW).mpr h0⟩⟩
  have hATdet : IsUnit (topBlock A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAT
  rw [isWAXDecomp_iff, Matrix.mul_assoc] at hX
  have htop : topBlock H = panelDiag (fun m₁ ↦ W (Sum.inl m₁)) * (topBlock A * X) := by
    have := congr_arg topBlock hX
    rwa [topBlock_panelDiag_mul, topBlock_mul] at this
  have hXeq : X = waxCpuMatrix A W H := by
    have hinv1 : panelDiag (fun m₁ ↦ (W (Sum.inl m₁))⁻¹) *
        panelDiag (fun m₁ ↦ W (Sum.inl m₁)) = 1 := inv_mul_panelDiag fun m₁ ↦ hW (Sum.inl m₁)
    calc X = (topBlock A)⁻¹ * (topBlock A * X) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hATdet, Matrix.one_mul]
      _ = (topBlock A)⁻¹ * ((panelDiag (fun m₁ ↦ (W (Sum.inl m₁))⁻¹) *
            panelDiag (fun m₁ ↦ W (Sum.inl m₁))) * (topBlock A * X)) := by
          rw [hinv1, Matrix.one_mul]
      _ = waxCpuMatrix A W H := by rw [Matrix.mul_assoc (panelDiag _), ← htop, waxCpuMatrix_def]
  rw [hXeq, ← Matrix.mul_assoc, ← isWAXDecomp_iff] at hX
  exact (isWAXDecomp_waxCpuMatrix_iff hAT hW).mp hX

/-- **Theorem 2 (`\label{thm:AT_AB}`, full-rank `W` form)**: Over any commutative ring `R`, when
`IsUnit (topBlock A)`, full-rank WAX decomposability is equivalent to finding invertible blocks
`W m` satisfying `(waxNullMatrix A)ᵀ * (panelDiag (fun m ↦ (W m)⁻¹) * H) = 0`. -/
theorem hasFullRankWAXDecomp_iff_waxNullMatrix_mul_eq_zero {p₁ p₂ l k R : Type*} [Fintype p₁]
    [Fintype p₂] [Fintype l] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l] [CommRing R]
    {A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) R} {H : Matrix ((p₁ ⊕ p₂) × l) k R}
    (hAT : IsUnit (topBlock A)) :
    HasFullRankWAXDecomp A H ↔
      ∃ W : p₁ ⊕ p₂ → Matrix l l R,
        (∀ m, IsUnit (W m)) ∧ (waxNullMatrix A)ᵀ * (panelDiag (fun m ↦ (W m)⁻¹) * H) = 0 := by
  rw [hasFullRankWAXDecomp_def]
  refine ⟨fun ⟨W, X, hW, hWAX⟩ ↦ ⟨W, hW,
      (exists_isWAXDecomp_iff_waxNullMatrix_mul_eq_zero hAT hW).mp ⟨X, hWAX⟩⟩,
    fun ⟨W, hW, h0⟩ ↦ ?_⟩
  obtain ⟨X, hX⟩ := (exists_isWAXDecomp_iff_waxNullMatrix_mul_eq_zero hAT hW).mpr h0
  exact ⟨W, X, hW, hX⟩

/-- **Theorem 2**: Over a field `F`, when every local channel block has full
row rank `Fintype.card l` and `IsUnit (topBlock A)`, WAX decomposability is equivalent to the
CPU-free equation `\eqref{eq:WAX_eq}`. -/
theorem hasWAXDecomp_iff_waxNullMatrix_mul_eq_zero {p₁ p₂ l k F : Type*} [Fintype p₁]
    [Fintype p₂] [Fintype l] [Fintype k] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l]
    [Field F] {A : Matrix ((p₁ ⊕ p₂) × l) (p₁ × l) F} {H : Matrix ((p₁ ⊕ p₂) × l) k F}
    (hAT : IsUnit (topBlock A)) (hrank : ∀ m, (panelBlock H m).rank = Fintype.card l) :
    HasWAXDecomp A H ↔
      ∃ W : p₁ ⊕ p₂ → Matrix l l F,
        (∀ m, IsUnit (W m)) ∧ (waxNullMatrix A)ᵀ * (panelDiag (fun m ↦ (W m)⁻¹) * H) = 0 :=
  (hasWAXDecomp_iff_hasFullRankWAXDecomp_of_rank_panelBlock hrank).trans
    (hasFullRankWAXDecomp_iff_waxNullMatrix_mul_eq_zero hAT)

/-- Top block of `Atil ⊗ₖ 1_L` splits as `(topPanelBlock Atil) ⊗ₖ 1_L`. -/
theorem topBlock_kronecker_one {p₁ p₂ l t R : Type*} [DecidableEq l] [Mul R] [Zero R] [One R]
    (Atil : Matrix (p₁ ⊕ p₂) t R) :
    topBlock (Atil ⊗ₖ (1 : Matrix l l R)) = topPanelBlock Atil ⊗ₖ (1 : Matrix l l R) := by
  ext ⟨m₁, i⟩ ⟨j, i'⟩; simp

/-- Bottom block of `Atil ⊗ₖ 1_L` splits as `(botPanelBlock Atil) ⊗ₖ 1_L`. -/
theorem botBlock_kronecker_one {p₁ p₂ l t R : Type*} [DecidableEq l] [Mul R] [Zero R] [One R]
    (Atil : Matrix (p₁ ⊕ p₂) t R) :
    botBlock (Atil ⊗ₖ (1 : Matrix l l R)) = botPanelBlock Atil ⊗ₖ (1 : Matrix l l R) := by
  ext ⟨m₂, i⟩ ⟨j, i'⟩; simp

/-- If `topPanelBlock Atil` is invertible, then `topBlock (Atil ⊗ₖ 1_L)` is invertible. -/
theorem isUnit_topBlock_kronecker_one {p₁ p₂ l R : Type*} [Fintype p₁] [Fintype l]
    [DecidableEq p₁] [DecidableEq l] [CommRing R] {Atil : Matrix (p₁ ⊕ p₂) p₁ R}
    (hT : IsUnit (topPanelBlock Atil)) :
    IsUnit (topBlock (Atil ⊗ₖ (1 : Matrix l l R))) := by
  rw [topBlock_kronecker_one]
  have hdet : IsUnit (topPanelBlock Atil).det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  refine isUnit_iff_exists_inv.mpr ⟨(topPanelBlock Atil)⁻¹ ⊗ₖ (1 : Matrix l l R), ?_⟩
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- Reduced panel-level null matrix `B̃ = [Ã_B Ã_T⁻¹  -I_Φ]ᵀ` (`\eqref{eq:B_def}`). -/
noncomputable def reducedNullMatrix {p₁ p₂ R : Type*} [Fintype p₁] [DecidableEq p₁] [DecidableEq p₂]
    [CommRing R] (Atil : Matrix (p₁ ⊕ p₂) p₁ R) : Matrix (p₁ ⊕ p₂) p₂ R :=
  Matrix.of fun m j ↦ match m with
    | Sum.inl m₁ => (botPanelBlock Atil * (topPanelBlock Atil)⁻¹) j m₁
    | Sum.inr m₂ => -(1 : Matrix p₂ p₂ R) m₂ j

/-- Definitional expansion of `reducedNullMatrix`. -/
theorem reducedNullMatrix_def {p₁ p₂ R : Type*} [Fintype p₁] [DecidableEq p₁] [DecidableEq p₂]
    [CommRing R] (Atil : Matrix (p₁ ⊕ p₂) p₁ R) :
    reducedNullMatrix Atil = Matrix.of fun m j ↦ match m with
      | Sum.inl m₁ => (botPanelBlock Atil * (topPanelBlock Atil)⁻¹) j m₁
      | Sum.inr m₂ => -(1 : Matrix p₂ p₂ R) m₂ j := by rfl

/-- Top-block entry of `reducedNullMatrix`. -/
@[simp, grind =]
theorem reducedNullMatrix_apply_inl {p₁ p₂ R : Type*} [Fintype p₁] [DecidableEq p₁]
    [DecidableEq p₂] [CommRing R] (Atil : Matrix (p₁ ⊕ p₂) p₁ R) (m₁ : p₁) (j : p₂) :
    reducedNullMatrix Atil (Sum.inl m₁) j = (botPanelBlock Atil * (topPanelBlock Atil)⁻¹) j m₁ :=
  by rfl

/-- Bottom-block entry of `reducedNullMatrix`. -/
@[simp, grind =]
theorem reducedNullMatrix_apply_inr {p₁ p₂ R : Type*} [Fintype p₁] [DecidableEq p₁]
    [DecidableEq p₂] [CommRing R] (Atil : Matrix (p₁ ⊕ p₂) p₁ R) (m₂ j : p₂) :
    reducedNullMatrix Atil (Sum.inr m₂) j = -(1 : Matrix p₂ p₂ R) m₂ j := by rfl

/-- When `Atil = fromBotPanelBlock AtilB`, `reducedNullMatrix Atil` has top block `AtilBᵀ`. -/
theorem reducedNullMatrix_fromBotPanelBlock_inl {p₁ p₂ R : Type*} [Fintype p₁] [DecidableEq p₁]
    [DecidableEq p₂] [CommRing R] (AtilB : Matrix p₂ p₁ R) (m₁ : p₁) (j : p₂) :
    reducedNullMatrix (fromBotPanelBlock AtilB) (Sum.inl m₁) j = AtilB j m₁ := by
  simp

/-- Under `A = Atil ⊗ₖ 1_L` with `IsUnit (topPanelBlock Atil)`, `waxNullMatrix A` factors as
`reducedNullMatrix Atil ⊗ₖ 1_L`. -/
theorem waxNullMatrix_kronecker_one {p₁ p₂ l R : Type*} [Fintype p₁] [Fintype l]
    [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l] [CommRing R]
    {Atil : Matrix (p₁ ⊕ p₂) p₁ R} (hT : IsUnit (topPanelBlock Atil)) :
    waxNullMatrix (Atil ⊗ₖ (1 : Matrix l l R)) =
      reducedNullMatrix Atil ⊗ₖ (1 : Matrix l l R) := by
  have hdet : IsUnit (topPanelBlock Atil).det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hinv : (topBlock (Atil ⊗ₖ (1 : Matrix l l R)))⁻¹ =
      (topPanelBlock Atil)⁻¹ ⊗ₖ (1 : Matrix l l R) := by
    rw [topBlock_kronecker_one]
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  ext ⟨m, i⟩ ⟨j₂, i₂⟩
  cases m with
  | inl m₁ =>
    simp only [waxNullMatrix_apply_inl, hinv, botBlock_kronecker_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.kronecker_apply, reducedNullMatrix_apply_inl]
    by_cases hi : i = i₂ <;> simp [Matrix.one_apply, hi, eq_comm]
  | inr m₂ =>
    simp only [waxNullMatrix_apply_inr, Matrix.kronecker_apply, reducedNullMatrix_apply_inr,
      neg_mul]
    congr 1
    by_cases hm : m₂ = j₂ <;> by_cases hi : i = i₂ <;> simp [Matrix.one_apply, hm, hi]

/-- Panel-wise face-splitting product `B̃ • H` of `Btil : Matrix p q R` and `H`. -/
def panelFaceSplit {p q l k R : Type*} [Mul R] (Btil : Matrix p q R) (H : Matrix (p × l) k R) :
    Matrix (p × l) (q × k) R := Matrix.of fun (m, i) (r, j) ↦ Btil m r * H (m, i) j

/-- Definitional expansion of `panelFaceSplit`. -/
theorem panelFaceSplit_def {p q l k R : Type*} [Mul R] (Btil : Matrix p q R)
    (H : Matrix (p × l) k R) :
    panelFaceSplit Btil H = Matrix.of fun (m, i) (r, j) ↦ Btil m r * H (m, i) j := by rfl

/-- Entrywise evaluation of `panelFaceSplit`. -/
@[simp, grind =]
theorem panelFaceSplit_apply {p q l k R : Type*} [Mul R] (Btil : Matrix p q R)
    (H : Matrix (p × l) k R) (m : p) (i : l) (r : q) (j : k) :
    panelFaceSplit Btil H (m, i) (r, j) = Btil m r * H (m, i) j := by rfl

/-- Horizontal block-row matrix `[V_1  V_2  ...  V_{M_P}]` of size `L × M`. -/
def blockRowMatrix {p l R : Type*} (V : p → Matrix l l R) : Matrix l (p × l) R :=
  Matrix.of fun i (m, i') ↦ V m i i'

/-- Definitional expansion of `blockRowMatrix`. -/
theorem blockRowMatrix_def {p l R : Type*} (V : p → Matrix l l R) :
    blockRowMatrix V = Matrix.of fun i (m, i') ↦ V m i i' := by rfl

/-- Entrywise evaluation of `blockRowMatrix`. -/
@[simp, grind =]
theorem blockRowMatrix_apply {p l R : Type*} (V : p → Matrix l l R) (i : l) (m : p) (i' : l) :
    blockRowMatrix V i (m, i') = V m i i' := by rfl

/-- Block-row multiplication `blockRowMatrix V * panelFaceSplit Btil H` evaluated on column block
`r : q` equals `∑ m : p, Btil m r • (V m * panelBlock H m)`. -/
theorem blockRowMatrix_mul_panelFaceSplit_colBlock {p q l k R : Type*} [Fintype p] [Fintype l]
    [CommSemiring R] (V : p → Matrix l l R) (Btil : Matrix p q R) (H : Matrix (p × l) k R)
    (r : q) :
    Matrix.of (fun i j ↦ (blockRowMatrix V * panelFaceSplit Btil H) i (r, j)) =
      ∑ m : p, Btil m r • (V m * panelBlock H m) := by
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [blockRowMatrix_apply, panelFaceSplit_apply, panelBlock_apply]
  ring

/-- Entrywise identity relating `blockRowMatrix V * panelFaceSplit Btil H` to
`(Btil ⊗ₖ 1_L)ᵀ * (panelDiag V * H)`. -/
theorem blockRowMatrix_mul_panelFaceSplit_apply {p q l k R : Type*} [Fintype p] [Fintype l]
    [DecidableEq p] [DecidableEq l] [CommSemiring R] (V : p → Matrix l l R)
    (Btil : Matrix p q R) (H : Matrix (p × l) k R) (i : l) (r : q) (j : k) :
    (blockRowMatrix V * panelFaceSplit Btil H) i (r, j) =
      ((Btil ⊗ₖ (1 : Matrix l l R))ᵀ * (panelDiag V * H)) (r, i) j := by
  have hL : (blockRowMatrix V * panelFaceSplit Btil H) i (r, j) =
      ∑ m : p, Btil m r * ∑ i' : l, V m i i' * H (m, i') j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [blockRowMatrix_apply, panelFaceSplit_apply]
    ring
  have hR : ((Btil ⊗ₖ (1 : Matrix l l R))ᵀ * (panelDiag V * H)) (r, i) j =
      ∑ m : p, Btil m r * ∑ i'' : l, V m i i'' * H (m, i'') j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
      congr 1
      have hblk := congr_fun (congr_fun (panelBlock_panelDiag_mul V H m) i) j
      simpa [Matrix.mul_apply] using hblk
    · intro i' _ hi'; simp [Matrix.transpose_apply, Matrix.one_apply_ne hi']
    · simp
  exact hL.trans hR.symm

/-- Vanishing of the face-splitting product is equivalent to vanishing of the Kronecker product
equation `(Btil ⊗ₖ 1_L)ᵀ * (panelDiag V * H) = 0`. -/
theorem blockRowMatrix_mul_panelFaceSplit_eq_zero_iff {p q l k R : Type*} [Fintype p] [Fintype l]
    [DecidableEq p] [DecidableEq l] [CommSemiring R] (V : p → Matrix l l R)
    (Btil : Matrix p q R) (H : Matrix (p × l) k R) :
    blockRowMatrix V * panelFaceSplit Btil H = 0 ↔
      (Btil ⊗ₖ (1 : Matrix l l R))ᵀ * (panelDiag V * H) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext ⟨r, i⟩ j; rw [← blockRowMatrix_mul_panelFaceSplit_apply, h]; rfl
  · ext i ⟨r, j⟩; rw [blockRowMatrix_mul_panelFaceSplit_apply, h]; rfl

/-- **Corollary 1 (`\label{cor:Akron}`, full-rank `W` form)**: Equivalent face-splitting
characterization of full-rank WAX decomposability for Kronecker combining modules
`Atil ⊗ₖ 1_L`. -/
theorem hasFullRankWAXDecomp_kronecker_iff_faceSplit {p₁ p₂ l k R : Type*} [Fintype p₁]
    [Fintype p₂] [Fintype l] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l] [CommRing R]
    {Atil : Matrix (p₁ ⊕ p₂) p₁ R} {H : Matrix ((p₁ ⊕ p₂) × l) k R}
    (hT : IsUnit (topPanelBlock Atil)) :
    HasFullRankWAXDecomp (Atil ⊗ₖ (1 : Matrix l l R)) H ↔
      ∃ W : p₁ ⊕ p₂ → Matrix l l R, (∀ m, IsUnit (W m)) ∧
        blockRowMatrix (fun m ↦ (W m)⁻¹) * panelFaceSplit (reducedNullMatrix Atil) H = 0 := by
  rw [hasFullRankWAXDecomp_iff_waxNullMatrix_mul_eq_zero (isUnit_topBlock_kronecker_one hT),
    waxNullMatrix_kronecker_one hT]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ ?_
  exact (blockRowMatrix_mul_panelFaceSplit_eq_zero_iff
    (fun m ↦ (W m)⁻¹) (reducedNullMatrix Atil) H).symm

/-- **Corollary 1**: Over a field `F`, when every local channel block has
full row rank `Fintype.card l` and `IsUnit (topPanelBlock Atil)`, WAX decomposability for
`Atil ⊗ₖ 1_L` is equivalent to the face-splitting equation `\eqref{eq:WAX_IL_face}`. -/
theorem hasWAXDecomp_kronecker_iff_faceSplit {p₁ p₂ l k F : Type*} [Fintype p₁] [Fintype p₂]
    [Fintype l] [Fintype k] [DecidableEq p₁] [DecidableEq p₂] [DecidableEq l] [Field F]
    {Atil : Matrix (p₁ ⊕ p₂) p₁ F} {H : Matrix ((p₁ ⊕ p₂) × l) k F}
    (hT : IsUnit (topPanelBlock Atil)) (hrank : ∀ m, (panelBlock H m).rank = Fintype.card l) :
    HasWAXDecomp (Atil ⊗ₖ (1 : Matrix l l F)) H ↔
      ∃ W : p₁ ⊕ p₂ → Matrix l l F, (∀ m, IsUnit (W m)) ∧
        blockRowMatrix (fun m ↦ (W m)⁻¹) * panelFaceSplit (reducedNullMatrix Atil) H = 0 :=
  (hasWAXDecomp_iff_hasFullRankWAXDecomp_of_rank_panelBlock hrank).trans
    (hasFullRankWAXDecomp_kronecker_iff_faceSplit hT)

end EquivalentFormulationSection

end Papers.arxiv_2309_04297
