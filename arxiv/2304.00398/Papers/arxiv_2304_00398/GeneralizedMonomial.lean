module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Mustapha Najmeddine,
   Maria Isabel Garcia-Planas, Hassan Ouazzou, "Monomial codes under linear algebra point of
   view", arXiv:2304.00398 (v1), https://arxiv.org/abs/2304.00398. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2304_00398.CharacteristicSubspaces

/-!
# Generalized Monomial Codes, Example 2, and Block-Diagonal Centralizers

Formalizes the definition, existential-versus-universal remark, Section 4 counterexample, and
block-diagonal centralizer criterion in Section 4 of E. M. Mouloua, M. Najmeddine, M. I.
Garcia-Planas, and H. Ouazzou, "Monomial codes under linear algebra point of view"
(`arXiv:2304.00398v1`):

1. Generalized monomial codes (`IsMatrixMonomialCode`, `IsGeneralizedMonomialCode`) and a
   clarifying remark explaining why simultaneous invariance under all monomial matrices collapses
   to `⊥` or `⊤` when `∃ c : F, c ≠ 0 ∧ c ≠ 1`.
2. Explicit Section 4 counterexample (`example2`) over `ZMod 5` showing that an invariant
   subspace of a generalized monomial matrix need not be characteristic or hyperinvariant.
3. Block-diagonal centralizer characterization `mem_centralizer_blockDiagonal'_iff` and
   cross-block vanishing propositions (`mul_eq_mul_eq_zero_of_isCoprime_charpoly`,
   `mul_eq_mul_eq_zero_of_simpleMonomialMatrix`,
   `mem_centralizer_blockDiagonal'_iff_of_pairwise_isCoprime_charpoly`).

## Main declarations

* `Papers.arxiv_2304_00398.IsMatrixMonomialCode`,
  `Papers.arxiv_2304_00398.IsGeneralizedMonomialCode`,
  `Papers.arxiv_2304_00398.eq_bot_or_eq_top_of_forall_isMonomialMatrix_invtSubmodule`.
* `Papers.arxiv_2304_00398.example2Matrix`, `Papers.arxiv_2304_00398.example2Subspace`,
  `Papers.arxiv_2304_00398.example2_spec`.
* `Papers.arxiv_2304_00398.mem_centralizer_blockDiagonal'_iff`,
  `Papers.arxiv_2304_00398.mul_eq_mul_eq_zero_of_isCoprime_charpoly`,
  `Papers.arxiv_2304_00398.mul_eq_mul_eq_zero_of_simpleMonomialMatrix`,
  `Papers.arxiv_2304_00398.mem_centralizer_blockDiagonal'_iff_of_pairwise_isCoprime_charpoly`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2304.00398v1`), Section 4:
  * Definition `\label{GMC}` (L567-569): `IsMatrixMonomialCode`, `IsGeneralizedMonomialCode`.
  * Example 2 (L642-679): `example2_spec`.
  * Block-diagonal centralizer & cross-block vanishing proposition (L682-731):
    `mem_centralizer_blockDiagonal'_iff`, `mul_eq_mul_eq_zero_of_isCoprime_charpoly`,
    `mul_eq_mul_eq_zero_of_simpleMonomialMatrix`,
    `mem_centralizer_blockDiagonal'_iff_of_pairwise_isCoprime_charpoly`.

## Formalization Notes

None directly in these definitions and results; see `OrbitDecomposition.lean` and `Errata.lean`
for Section 4 Proposition `\label{PP.1}` and Theorem `\label{TT.2}`.
-/

public section

open Matrix Polynomial Finset

namespace Papers.arxiv_2304_00398

/-! ### Generalized monomial codes -/

section GeneralizedCodeDefs

/-- A linear code `C` is a **monomial code with respect to a monomial matrix `A`** if `A` is
monomial and `C` is `A`-invariant. -/
def IsMatrixMonomialCode {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  IsMonomialMatrix A ∧ C ∈ Module.End.invtSubmodule (Matrix.toLin' A)

/-- Defining equation for `IsMatrixMonomialCode`. -/
theorem isMatrixMonomialCode_def {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (C : TauCeti.LinearCode R (Fin n)) :
    IsMatrixMonomialCode A C =
      (IsMonomialMatrix A ∧ C ∈ Module.End.invtSubmodule (Matrix.toLin' A)) := by
  rfl

/-- Unfolding `IsMatrixMonomialCode`. -/
@[simp, grind =]
theorem isMatrixMonomialCode_iff {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {C : TauCeti.LinearCode R (Fin n)} :
    IsMatrixMonomialCode A C ↔
      IsMonomialMatrix A ∧ C ∈ Module.End.invtSubmodule (Matrix.toLin' A) := by
  exact Iff.rfl

/-- Over a field `F`, `C` is a monomial code wrt `simpleMonomialMatrix a` iff all `a i ≠ 0` and
`IsMonomialCode a C`. -/
theorem isMatrixMonomialCode_simpleMonomialMatrix_iff {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (C : TauCeti.LinearCode F (Fin n)) :
    IsMatrixMonomialCode (simpleMonomialMatrix a) C ↔ (∀ i, a i ≠ 0) ∧ IsMonomialCode a C := by
  rw [isMatrixMonomialCode_iff, isMonomialMatrix_simpleMonomialMatrix_iff, ← simpleMonomialLin_def,
    isMonomialCode_iff_mem_invtSubmodule]

/-- A linear code `C` is a **generalized monomial code** if it is invariant under some monomial
matrix `A`. -/
def IsGeneralizedMonomialCode {R : Type*} [CommRing R] {n : ℕ}
    (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) R,
    IsMonomialMatrix A ∧ C ∈ Module.End.invtSubmodule (Matrix.toLin' A)

/-- Defining equation for `IsGeneralizedMonomialCode`. -/
theorem isGeneralizedMonomialCode_def {R : Type*} [CommRing R] {n : ℕ}
    (C : TauCeti.LinearCode R (Fin n)) :
    IsGeneralizedMonomialCode C =
      ∃ A : Matrix (Fin n) (Fin n) R,
        IsMonomialMatrix A ∧ C ∈ Module.End.invtSubmodule (Matrix.toLin' A) := by
  rfl

/-- Unfolding `IsGeneralizedMonomialCode`. -/
@[simp, grind =]
theorem isGeneralizedMonomialCode_iff {R : Type*} [CommRing R] {n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} :
    IsGeneralizedMonomialCode C ↔
      ∃ A : Matrix (Fin n) (Fin n) R, IsMatrixMonomialCode A C := by
  exact Iff.rfl

/-- Every simple monomial code with nonzero weights `∀ i, a i ≠ 0` is a generalized monomial
code. -/
theorem IsMonomialCode.isGeneralizedMonomialCode {F : Type*} [Field F] {n : ℕ} {a : Fin n → F}
    (ha : ∀ i, a i ≠ 0) {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    IsGeneralizedMonomialCode C :=
  ⟨simpleMonomialMatrix a, (isMatrixMonomialCode_simpleMonomialMatrix_iff a C).mpr ⟨ha, hC⟩⟩

/-- Every cyclic code is a generalized monomial code. -/
theorem isGeneralizedMonomialCode_of_isCyclicCode {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    IsGeneralizedMonomialCode C :=
  (isMonomialCode_one_iff_isCyclicCode.mpr hC).isGeneralizedMonomialCode fun _ ↦ one_ne_zero

/-- Every `u`-constacyclic code (`n ≥ 1`) is a generalized monomial code. -/
theorem isGeneralizedMonomialCode_of_isConstacyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (u : Fˣ) {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsConstacyclicCode u C) :
    IsGeneralizedMonomialCode C := by
  refine (isMonomialCode_update_last_iff_isConstacyclicCode u |>.mpr hC).isGeneralizedMonomialCode
    fun i ↦ ?_
  by_cases hi : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  · rw [hi, Function.update_self]
    exact u.ne_zero
  · rw [Function.update_of_ne hi]
    exact one_ne_zero

/-- Over a field `F` containing an element `c ∉ {0, 1}`, any subspace invariant under *every*
monomial matrix is either `⊥` or `⊤` (so a non-trivial generalized monomial code means invariant
under *some* monomial matrix). -/
theorem eq_bot_or_eq_top_of_forall_isMonomialMatrix_invtSubmodule {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (hC : ∀ A : Matrix (Fin n) (Fin n) F,
      IsMonomialMatrix A → C ∈ Module.End.invtSubmodule (Matrix.toLin' A)) :
    C = ⊥ ∨ C = ⊤ := by
  by_cases hbot : C = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    obtain ⟨c, hc0, hc1⟩ := hc
    obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let d : Fin n → Fˣ := Function.update (fun _ ↦ 1) i₀ (Units.mk0 c hc0)
    let D : Matrix (Fin n) (Fin n) F := Matrix.diagonal fun i ↦ (d i : F)
    have hD_mono : IsMonomialMatrix D := by
      rw [isMonomialMatrix_iff_exists_diagonal_mul_permMat]
      exact ⟨d, 1, by simp [D]⟩
    have hDv : D *ᵥ v ∈ C := by
      have hmem := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (Matrix.toLin' D)).mp
        (hC D hD_mono) v hvC
      simpa only [Matrix.toLin'_apply] using hmem
    have hdiff : D *ᵥ v - v = ((c - 1) * v i₀) • Pi.single i₀ (1 : F) := by
      ext j
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hj : i₀ = j
      · subst hj
        simp only [d, Function.update_self, Units.val_mk0, ↓reduceIte, mul_one]
        ring
      · simp only [d, Function.update_of_ne (Ne.symm hj), Units.val_one, one_mul, sub_self]
        rw [ite_eq_right (Ne.symm hj), mul_zero]
    have he₀ : Pi.single i₀ (1 : F) ∈ C := by
      have hmem_diff : ((c - 1) * v i₀) • Pi.single i₀ (1 : F) ∈ C := by
        rw [← hdiff]
        exact C.sub_mem hDv hvC
      have hcoeff_ne : (c - 1) * v i₀ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hc1) hi₀
      simpa only [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] using
        C.smul_mem ((c - 1) * v i₀)⁻¹ hmem_diff
    have he_all : ∀ j : Fin n, Pi.single j (1 : F) ∈ C := by
      intro j
      let P : Matrix (Fin n) (Fin n) F := permMat F (Equiv.swap i₀ j)
      have hPv : P *ᵥ Pi.single i₀ (1 : F) ∈ C := by
        have hmem := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (Matrix.toLin' P)).mp
          (hC P (isMonomialMatrix_permMat F _)) _ he₀
        simpa only [Matrix.toLin'_apply] using hmem
      have hswap : P *ᵥ Pi.single i₀ (1 : F) = Pi.single j (1 : F) := by
        ext k
        rw [permMat_mulVec]
        dsimp only
        rw [Pi.single_apply, Pi.single_apply]
        have hiff : (Equiv.swap i₀ j)⁻¹ k = i₀ ↔ k = j := by
          rw [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
        by_cases hk : k = j
        · rw [ite_eq_left hk, ite_eq_left (hiff.mpr hk)]
        · rw [ite_eq_right hk, ite_eq_right (mt hiff.mp hk)]
      rwa [hswap] at hPv
    intro w _
    have hw_sum : w = ∑ j : Fin n, w j • Pi.single j (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw_sum]
    exact C.sum_mem fun j _ ↦ C.smul_mem (w j) (he_all j)

end GeneralizedCodeDefs

/-! ### Example 2 over `ZMod 5` and block-diagonal centralizer -/

section Example2AndCentralizer

/-- Concrete `6 × 6` generalized monomial matrix over `ZMod 5` with two `3`-cycle blocks
of weights `(2, 3, 1)`. -/
def example2Matrix : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  Matrix.of ![![0, 0, 1, 0, 0, 0],
              ![2, 0, 0, 0, 0, 0],
              ![0, 3, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 1],
              ![0, 0, 0, 2, 0, 0],
              ![0, 0, 0, 0, 3, 0]]

/-- Defining equation for `example2Matrix`. -/
theorem example2Matrix_def :
    example2Matrix =
      Matrix.of ![![0, 0, 1, 0, 0, 0],
                  ![2, 0, 0, 0, 0, 0],
                  ![0, 3, 0, 0, 0, 0],
                  ![0, 0, 0, 0, 0, 1],
                  ![0, 0, 0, 2, 0, 0],
                  ![0, 0, 0, 0, 3, 0]] := by
  rfl

/-- Generating vector `v = (1, 2, 1, 0, 0, 0)` over `ZMod 5` fixed by `example2Matrix`. -/
def example2Vec : Fin 6 → ZMod 5 := ![1, 2, 1, 0, 0, 0]

/-- The `1`-dimensional subspace `V = span {example2Vec}` over `ZMod 5`. -/
def example2Subspace : TauCeti.LinearCode (ZMod 5) (Fin 6) :=
  Submodule.span (ZMod 5) {example2Vec}

/-- Concrete `6 × 6` matrix over `ZMod 5` commuting with `example2Matrix` that maps `example2Vec`
outside `example2Subspace`. -/
def example2CommMatrix : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  Matrix.of ![![0, 0, 0, 1, 3, 1],
              ![0, 0, 0, 2, 1, 2],
              ![0, 0, 0, 1, 3, 1],
              ![1, 3, 1, 0, 0, 0],
              ![2, 1, 2, 0, 0, 0],
              ![1, 3, 1, 0, 0, 0]]

/-- Invertible `6 × 6` block-swap permutation matrix over `ZMod 5` commuting with
`example2Matrix` that maps `example2Vec` outside `example2Subspace`. -/
def example2SwapMatrix : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  Matrix.of ![![0, 0, 0, 1, 0, 0],
              ![0, 0, 0, 0, 1, 0],
              ![0, 0, 0, 0, 0, 1],
              ![1, 0, 0, 0, 0, 0],
              ![0, 1, 0, 0, 0, 0],
              ![0, 0, 1, 0, 0, 0]]

private def example2Perm : Equiv.Perm (Fin 6) :=
  ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩

private def example2SwapPerm : Equiv.Perm (Fin 6) :=
  ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩

private lemma ex2_weights_ne : ∀ i : Fin 6, (![2, 3, 1, 2, 3, 1] : Fin 6 → ZMod 5) i ≠ 0 := by
  intro i; fin_cases i <;> decide

private lemma ex2_mat_eq :
    example2Matrix = permMat (ZMod 5) example2Perm * Matrix.diagonal ![2, 3, 1, 2, 3, 1] := by
  ext i j
  rw [example2Matrix_def, Matrix.mul_diagonal, permMat_apply]
  dsimp only [example2Perm]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2_swap_eq : example2SwapMatrix = permMat (ZMod 5) example2SwapPerm := by
  ext i j
  rw [permMat_apply]
  dsimp only [example2SwapMatrix, example2SwapPerm]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2_mul_vec : example2Matrix *ᵥ example2Vec = example2Vec := by
  ext i
  rw [example2Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  dsimp only [example2Vec]
  fin_cases i <;> decide

private lemma ex2_comm_mul :
    example2CommMatrix * example2Matrix = example2Matrix * example2CommMatrix := by
  ext i j
  rw [example2Matrix_def]
  dsimp only [example2CommMatrix]
  simp only [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2_swap_mul :
    example2SwapMatrix * example2Matrix = example2Matrix * example2SwapMatrix := by
  ext i j
  rw [example2Matrix_def]
  dsimp only [example2SwapMatrix]
  simp only [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2_comm_vec_not_mem :
    ∀ c : ZMod 5, example2CommMatrix *ᵥ example2Vec ≠ c • example2Vec := by
  intro c h
  have h0 := congrFun h 0
  have h3 := congrFun h 3
  dsimp only [example2CommMatrix, example2Vec] at h0 h3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul] at h0 h3
  revert c h0 h3
  decide

private lemma ex2_swap_vec_not_mem :
    ∀ c : ZMod 5, example2SwapMatrix *ᵥ example2Vec ≠ c • example2Vec := by
  intro c h
  have h3 := congrFun h 3
  dsimp only [example2SwapMatrix, example2Vec] at h3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul] at h3
  revert c h3
  decide

/-- Counterexample over `ZMod 5` showing that an invariant subspace of a generalized monomial
matrix need not be characteristic or hyperinvariant: `example2Subspace` is invariant under the
monomial matrix `example2Matrix`, yet both `example2CommMatrix` and the invertible matrix
`example2SwapMatrix` commute with `example2Matrix` while moving `example2Vec` out of
`example2Subspace`. -/
theorem example2_spec :
    IsMonomialMatrix example2Matrix ∧
      IsMatrixMonomialCode example2Matrix example2Subspace ∧
      IsGeneralizedMonomialCode example2Subspace ∧
      example2CommMatrix * example2Matrix = example2Matrix * example2CommMatrix ∧
      example2CommMatrix *ᵥ example2Vec ∉ example2Subspace ∧
      IsUnit example2SwapMatrix.det ∧
      example2SwapMatrix * example2Matrix = example2Matrix * example2SwapMatrix ∧
      example2SwapMatrix *ᵥ example2Vec ∉ example2Subspace ∧
      ¬IsCharacteristicSubspace (Matrix.toLin' example2Matrix) example2Subspace ∧
      ¬IsHyperinvariantSubspace (Matrix.toLin' example2Matrix) example2Subspace := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmono : IsMonomialMatrix example2Matrix := by
    rw [ex2_mat_eq, isMonomialMatrix_iff_exists_permMat_mul_diagonal]
    refine ⟨fun i ↦ Units.mk0 (![2, 3, 1, 2, 3, 1] i) (ex2_weights_ne i), example2Perm, ?_⟩
    rfl
  have hinv : example2Subspace ∈ Module.End.invtSubmodule (Matrix.toLin' example2Matrix) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro w hw
    rw [example2Subspace, Submodule.mem_span_singleton] at hw ⊢
    obtain ⟨c, rfl⟩ := hw
    refine ⟨c, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_smul, ex2_mul_vec]
  have hcomm_nmem : example2CommMatrix *ᵥ example2Vec ∉ example2Subspace := by
    rw [example2Subspace, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    exact ex2_comm_vec_not_mem c hc.symm
  have hswap_nmem : example2SwapMatrix *ᵥ example2Vec ∉ example2Subspace := by
    rw [example2Subspace, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    exact ex2_swap_vec_not_mem c hc.symm
  have hswap_unit : IsUnit example2SwapMatrix.det := by
    rw [ex2_swap_eq]
    exact (isMonomialMatrix_iff.mp (isMonomialMatrix_permMat (ZMod 5) example2SwapPerm)).1
  have hnot_char : ¬IsCharacteristicSubspace (Matrix.toLin' example2Matrix) example2Subspace := by
    intro hchar
    have hsinv := (Matrix.isUnit_iff_isUnit_det example2SwapMatrix).mpr hswap_unit
    let _ : Invertible example2SwapMatrix := hsinv.invertible
    let S : (Fin 6 → ZMod 5) ≃ₗ[ZMod 5] (Fin 6 → ZMod 5) :=
      { toFun := Matrix.toLin' example2SwapMatrix
        invFun := Matrix.toLin' example2SwapMatrix⁻¹
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun v ↦ by
          rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.inv_mul_of_invertible,
            Matrix.toLin'_one, LinearMap.id_apply]
        right_inv := fun v ↦ by
          rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_inv_of_invertible,
            Matrix.toLin'_one, LinearMap.id_apply] }
    have hScomm : Commute (S : Module.End (ZMod 5) (Fin 6 → ZMod 5))
        (Matrix.toLin' example2Matrix) := by
      change Matrix.toLin' example2SwapMatrix ∘ₗ Matrix.toLin' example2Matrix =
        Matrix.toLin' example2Matrix ∘ₗ Matrix.toLin' example2SwapMatrix
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ex2_swap_mul]
    have hSinv := (isCharacteristicSubspace_iff.mp hchar).2 S hScomm
    have hv : example2Vec ∈ example2Subspace := Submodule.subset_span (Set.mem_singleton _)
    have hmem := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem
      (S : Module.End (ZMod 5) (Fin 6 → ZMod 5))).mp hSinv example2Vec hv
    exact hswap_nmem hmem
  have hnot_hyp : ¬IsHyperinvariantSubspace (Matrix.toLin' example2Matrix) example2Subspace :=
    fun hhyp ↦ hnot_char hhyp.isCharacteristicSubspace
  exact ⟨hmono, ⟨hmono, hinv⟩, ⟨example2Matrix, hmono, hinv⟩, ex2_comm_mul, hcomm_nmem,
    hswap_unit, ex2_swap_mul, hswap_nmem, hnot_char, hnot_hyp⟩

/-- Block-wise characterization of the centralizer of `Matrix.blockDiagonal' A`. -/
theorem mem_centralizer_blockDiagonal'_iff {R o : Type*} [CommRing R] [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : ∀ i, Matrix (m i) (m i) R) (X : Matrix (Σ i, m i) (Σ i, m i) R) :
    X ∈ Subalgebra.centralizer R ({Matrix.blockDiagonal' A} :
        Set (Matrix (Σ i, m i) (Σ i, m i) R)) ↔
      ∀ i j : o,
        A i * X.submatrix (Sigma.mk i) (Sigma.mk j) =
          X.submatrix (Sigma.mk i) (Sigma.mk j) * A j := by
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h i j
    ext r s
    have hij := congrFun (congrFun h ⟨i, r⟩) ⟨j, s⟩
    simp only [Matrix.mul_apply, Matrix.submatrix_apply] at hij ⊢
    rw [Fintype.sum_sigma, Finset.sum_eq_single i] at hij
    · rw [Fintype.sum_sigma, Finset.sum_eq_single j] at hij
      · simpa only [Matrix.blockDiagonal'_apply_eq] using hij
      · intro k _ hk
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    · intro k _ hk
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · intro h
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [Matrix.mul_apply]
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · have hij := congrFun (congrFun (h i j) r) s
      simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq] using
        hij
    · intro k _ hk
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
    · intro k _ hk
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

private lemma aeval_mul_eq_mul_aeval {R m₁ m₂ : Type*} [CommRing R] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {A₁ : Matrix m₁ m₁ R} {A₂ : Matrix m₂ m₂ R}
    {X : Matrix m₁ m₂ R} (hAX : A₁ * X = X * A₂) (p : R[X]) :
    aeval A₁ p * X = X * aeval A₂ p := by
  have hpow : ∀ k : ℕ, A₁ ^ k * X = X * A₂ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAX, Matrix.mul_assoc, ← pow_succ']
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, Matrix.add_mul, hq, hr, ← Matrix.mul_add, ← map_add]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mul, Matrix.mul_smul, hpow k]

/-- Cross-block vanishing (Sylvester criterion): if `A₁.charpoly` and `A₂.charpoly` are coprime
over `R`, then `A₁ * X = X * A₂` has unique solution `X = 0`. -/
theorem mul_eq_mul_eq_zero_of_isCoprime_charpoly {R m₁ m₂ : Type*} [CommRing R]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {A₁ : Matrix m₁ m₁ R} {A₂ : Matrix m₂ m₂ R} {X : Matrix m₁ m₂ R}
    (hcop : IsCoprime A₁.charpoly A₂.charpoly) (hAX : A₁ * X = X * A₂) :
    X = 0 := by
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : (1 : Matrix m₁ m₁ R) =
      aeval A₁ v * aeval A₁ A₂.charpoly := by
    have hev := congrArg (aeval A₁) huv
    rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly, mul_zero, zero_add] at hev
    exact hev.symm
  calc
    X = (1 : Matrix m₁ m₁ R) * X := (Matrix.one_mul X).symm
    _ = (aeval A₁ v * aeval A₁ A₂.charpoly) * X := by rw [← h1]
    _ = aeval A₁ v * (aeval A₁ A₂.charpoly * X) := Matrix.mul_assoc _ _ _
    _ = aeval A₁ v * (X * aeval A₂ A₂.charpoly) := by rw [aeval_mul_eq_mul_aeval hAX]
    _ = 0 := by rw [Matrix.aeval_self_charpoly, Matrix.mul_zero, Matrix.mul_zero]

/-- Equal-size simple monomial cross-block vanishing: if `∏ i, a₁ i ≠ ∏ i, a₂ i` over a field
`F` (`n ≥ 1`), then `simpleMonomialMatrix a₁ * X = X * simpleMonomialMatrix a₂` implies `X = 0`. -/
theorem mul_eq_mul_eq_zero_of_simpleMonomialMatrix {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {a₁ a₂ : Fin n → F} (hne : ∏ i : Fin n, a₁ i ≠ ∏ i : Fin n, a₂ i)
    {X : Matrix (Fin n) (Fin n) F}
    (hAX : simpleMonomialMatrix a₁ * X = X * simpleMonomialMatrix a₂) :
    X = 0 := by
  have hpow : simpleMonomialMatrix a₁ ^ n * X = X * simpleMonomialMatrix a₂ ^ n := by
    have hrec : ∀ k : ℕ, simpleMonomialMatrix a₁ ^ k * X = X * simpleMonomialMatrix a₂ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAX, Matrix.mul_assoc, ← pow_succ']
    exact hrec n
  rw [simpleMonomialMatrix_pow_self, simpleMonomialMatrix_pow_self, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at hpow
  have hsub : (∏ i : Fin n, a₁ i - ∏ i : Fin n, a₂ i) • X = 0 := by
    rw [sub_smul, hpow, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- If the block characteristic polynomials `(A i).charpoly` are pairwise coprime, then `X`
commutes with `Matrix.blockDiagonal' A` iff `X` is block diagonal with blocks in the
centralizers of `A i`. -/
theorem mem_centralizer_blockDiagonal'_iff_of_pairwise_isCoprime_charpoly {R o : Type*} [CommRing R]
    [Fintype o] [DecidableEq o] {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (A : ∀ i, Matrix (m i) (m i) R)
    (hcop : (Set.univ : Set o).Pairwise fun i j ↦ IsCoprime (A i).charpoly (A j).charpoly)
    (X : Matrix (Σ i, m i) (Σ i, m i) R) :
    X ∈ Subalgebra.centralizer R ({Matrix.blockDiagonal' A} :
        Set (Matrix (Σ i, m i) (Σ i, m i) R)) ↔
      ∃ D : ∀ i, Matrix (m i) (m i) R,
        (∀ i, A i * D i = D i * A i) ∧ X = Matrix.blockDiagonal' D := by
  rw [mem_centralizer_blockDiagonal'_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ X.submatrix (Sigma.mk i) (Sigma.mk i), fun i ↦ h i i, ?_⟩
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.submatrix_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      have h0 := mul_eq_mul_eq_zero_of_isCoprime_charpoly
        (hcop (Set.mem_univ i) (Set.mem_univ j) hij) (h i j)
      exact congrFun (congrFun h0 r) s
  · rintro ⟨D, hD, rfl⟩ i j
    by_cases hij : i = j
    · subst hij
      have hsub : (Matrix.blockDiagonal' D).submatrix (Sigma.mk i) (Sigma.mk i) = D i := by
        ext r s
        simp [Matrix.blockDiagonal'_apply_eq]
      rw [hsub]
      exact hD i
    · have hsub : (Matrix.blockDiagonal' D).submatrix (Sigma.mk i) (Sigma.mk j) = 0 := by
        ext r s
        simp [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      rw [hsub, Matrix.mul_zero, Matrix.zero_mul]

end Example2AndCentralizer

end Papers.arxiv_2304_00398
