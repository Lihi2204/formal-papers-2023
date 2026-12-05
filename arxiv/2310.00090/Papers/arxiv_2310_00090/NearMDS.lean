module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanta Samanta, "On the Counting of
   Involutory MDS Matrices", arXiv:2310.00090 (v4), https://arxiv.org/abs/2310.00090, DOI:
   https://doi.org/10.1007/s12095-024-00756-5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00090.Defs
public import Papers.arxiv_2310_00090.SubmatrixCharacterization

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# Near-MDS Matrices from Finite Field Hadamard, Circulant, and Circulant-Like Constructions

This module formalizes Section 5 (`\label{Sec:Near-MDS}`) of Susanta Samanta, *On the Counting of
Involutory MDS Matrices* (`arXiv:2310.00090v4`), over fields of characteristic `2`:

* **Theorem 4** (`isUnit_of_ffHadamard_isNMDSMatrix`, `\label{Th_Hadamard_singular}`, repaired for
  `2 ≤ m`): every Near-MDS Finite Field Hadamard matrix of order `2^m ≥ 4` is nonsingular.
* **Lemma 8** (`isNMDSMatrix_ffHadamard4_zero_first`, `\label{Lemma_4Hadamard_NMDS}`) and
  **Proposition 3** (`isNMDSMatrix_ffHadamard4_one_zero`): nonsingular `4 × 4` Finite Field
  Hadamamard matrices with exactly one zero entry in the first row are NMDS.
* **Corollary 3** (`card_ffHadamard4_one_zero_isNMDSMatrix`, `\label{Coro_4Hadamard_counting}`) and
  **Corollary 4** (`card_ffHadamard4_one_zero_isInvolutory_isNMDSMatrix`,
  `\label{Coro_4INVHadamard_counting}`): exact counts `4(2^r - 1)(2^{2r} - 3·2^r + 3)` and
  `4(2^{2r} - 3·2^r + 3)` of `4 × 4` Hadamard and involutory Hadamard NMDS matrices with one
  zero per row and column over `𝔽_{2^r}`.
* **Lemma 9** (`isNMDSMatrix_rowCirculant4_zero_first`, `\label{Lemma_4circulant_NMDS}`),
  **Proposition 4** (`isNMDSMatrix_rowCirculant4_one_zero`), and
  **Corollary 5** (`card_rowCirculant4_one_zero_isNMDSMatrix`, `\label{Coro_4circulant_counting}`):
  every `4 × 4` circulant matrix with exactly one zero entry in the first row is NMDS, yielding
  `4(2^r - 1)^3` such matrices over `𝔽_{2^r}`.
* **Remark 3** (`midori_skinny_nmds_witness`, `\label{Remark_4NMDS}`): `Circ(0, 1, 1, 1)` (which
  coincides with `Hada(0, 1, 1, 1)`) is an NMDS matrix over every field of characteristic `2`.
* **Lemma 10** (`not_isInvolutory_typeICirculantLike`) and **Proposition 5**
  (`existsUnique_two_orthogonal_typeICirculantLike4_isNMDSMatrix`): non-involutivity of Type-I
  circulant-like matrices and classification of the unique two `4 × 4` orthogonal Type-I
  circulant-like NMDS matrices over `𝔽_{2^r}`.
* **Theorem 5** (`not_isNMDSMatrix_typeIICirculantLike_of_even`, `\label{Th_TypeII_NMDS}`, repaired
  for even `n ≥ 4`): no `2n × 2n` Type-II circulant-like matrix with even `n ≥ 4` is Near-MDS.

## Main declarations

* `Papers.arxiv_2310_00090.isUnit_of_ffHadamard_isNMDSMatrix`: Theorem 4.
* `Papers.arxiv_2310_00090.isNMDSMatrix_ffHadamard4_zero_first`: Lemma 8.
* `Papers.arxiv_2310_00090.isNMDSMatrix_ffHadamard4_one_zero`: Proposition 3.
* `Papers.arxiv_2310_00090.card_ffHadamard4_one_zero_isNMDSMatrix`: Corollary 3.
* `Papers.arxiv_2310_00090.card_ffHadamard4_one_zero_isInvolutory_isNMDSMatrix`: Corollary 4.
* `Papers.arxiv_2310_00090.isNMDSMatrix_rowCirculant4_zero_first`: Lemma 9.
* `Papers.arxiv_2310_00090.isNMDSMatrix_rowCirculant4_one_zero`: Proposition 4.
* `Papers.arxiv_2310_00090.card_rowCirculant4_one_zero_isNMDSMatrix`: Corollary 5.
* `Papers.arxiv_2310_00090.midori_skinny_nmds_witness`: Remark 3.
* `Papers.arxiv_2310_00090.not_isInvolutory_typeICirculantLike`: Lemma 10.
* `Papers.arxiv_2310_00090.existsUnique_two_orthogonal_typeICirculantLike4_isNMDSMatrix`:
  Proposition 5.
* `Papers.arxiv_2310_00090.not_isNMDSMatrix_typeIICirculantLike_of_even`: Theorem 5.
-/

@[expose] public section

open Matrix TauCeti
open scoped Matrix

namespace Papers.arxiv_2310_00090

/-! ### Private combinatorics and submatrix helpers -/

section Helpers

private lemma exists_perm_strictMono {k n : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (f ∘ σ) := by
  let s : Finset (Fin n) := Finset.univ.image f
  have hcard : s.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let e : Fin k ≃o s := s.orderIsoOfFin hcard
  have hmem : ∀ x : Fin n, x ∈ s ↔ x ∈ Set.range f := by
    intro x
    simp [s]
  let σ : Equiv.Perm (Fin k) :=
    (e.toEquiv.trans (Equiv.subtypeEquivRight hmem)).trans (Equiv.ofInjective f hf).symm
  refine ⟨σ, ?_⟩
  have hcomp : f ∘ σ = fun i ↦ (e i).1 := by
    funext i
    exact congrArg Subtype.val
      ((Equiv.ofInjective f hf).apply_symm_apply ((Equiv.subtypeEquivRight hmem) (e i)))
  rw [hcomp]
  intro i j hij
  exact e.strictMono hij

private lemma isUnit_submatrix_perm_iff {F : Type*} [Field F] {p q g : ℕ}
    (M : Matrix (Fin p) (Fin q) F)
    {r₁ : Fin g → Fin p} {c₁ : Fin g → Fin q} {r₂ : Fin g → Fin p} {c₂ : Fin g → Fin q}
    (er : Fin g ≃ Fin g) (ec : Fin g ≃ Fin g)
    (hr : r₁ = r₂ ∘ er) (hc : c₁ = c₂ ∘ ec) :
    IsUnit (M.submatrix r₁ c₁) ↔ IsUnit (M.submatrix r₂ c₂) := by
  classical
  rw [← Matrix.linearIndependent_col_iff_isUnit, ← Matrix.linearIndependent_col_iff_isUnit]
  have hsub : (M.submatrix r₁ c₁).col =
      (LinearEquiv.funCongrLeft F F er) ∘ ((M.submatrix r₂ c₂).col ∘ ec) := by
    ext j i
    subst hr hc
    rfl
  rw [hsub]
  let eL := LinearEquiv.funCongrLeft F F er
  exact (LinearMap.linearIndependent_iff eL.toLinearMap (LinearEquiv.ker eL)).trans
    (linearIndependent_equiv ec)

private lemma strictMono_fin2_fin4 (f : Fin 2 → Fin 4) (hf : StrictMono f) :
    f = ![0, 1] ∨ f = ![0, 2] ∨ f = ![0, 3] ∨ f = ![1, 2] ∨ f = ![1, 3] ∨ f = ![2, 3] := by
  have h01 : (f 0).1 < (f 1).1 := hf (by decide : (0 : Fin 2) < 1)
  generalize h0 : f 0 = x0
  generalize h1 : f 1 = x1
  fin_cases x0 <;> fin_cases x1 <;> dsimp only at h0 h1 <;> simp only [h0, h1] at h01
  all_goals
    solve
    | exact absurd h01 (by decide)
    | (left; ext i; fin_cases i <;> simp [h0, h1])
    | (right; left; ext i; fin_cases i <;> simp [h0, h1])
    | (right; right; left; ext i; fin_cases i <;> simp [h0, h1])
    | (right; right; right; left; ext i; fin_cases i <;> simp [h0, h1])
    | (right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1])
    | (right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1])

private lemma strictMono_fin3_fin4 (f : Fin 3 → Fin 4) (hf : StrictMono f) :
    f = ![0, 1, 2] ∨ f = ![0, 1, 3] ∨ f = ![0, 2, 3] ∨ f = ![1, 2, 3] := by
  have h01 : (f 0).1 < (f 1).1 := hf (by decide : (0 : Fin 3) < 1)
  have h12 : (f 1).1 < (f 2).1 := hf (by decide : (1 : Fin 3) < 2)
  generalize h0 : f 0 = x0; generalize h1 : f 1 = x1; generalize h2 : f 2 = x2
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> dsimp only at h0 h1 h2 <;>
    simp only [h0, h1, h2] at h01 h12
  all_goals
    solve
    | exact absurd h01 (by decide)
    | exact absurd h12 (by decide)
    | (left; ext i; fin_cases i <;> simp [h0, h1, h2])
    | (right; left; ext i; fin_cases i <;> simp [h0, h1, h2])
    | (right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2])
    | (right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2])

private lemma strictMono_fin4_fin4 (f : Fin 4 → Fin 4) (hf : StrictMono f) :
    f = id := by
  have h01 : (f 0).1 < (f 1).1 := hf (by decide : (0 : Fin 4) < 1)
  have h12 : (f 1).1 < (f 2).1 := hf (by decide : (1 : Fin 4) < 2)
  have h23 : (f 2).1 < (f 3).1 := hf (by decide : (2 : Fin 4) < 3)
  generalize h0 : f 0 = x0; generalize h1 : f 1 = x1
  generalize h2 : f 2 = x2; generalize h3 : f 3 = x3
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
    dsimp only at h0 h1 h2 h3 <;> simp only [h0, h1, h2, h3] at h01 h12 h23
  all_goals
    first
    | exact absurd h01 (by decide)
    | exact absurd h12 (by decide)
    | exact absurd h23 (by decide)
    | (ext i; fin_cases i <;> simp [h0, h1, h2, h3])

private lemma exists_colSub_of_strictMono {F : Type*} [Field F] {p q g : ℕ}
    (M : Matrix (Fin p) (Fin q) F)
    (hstrict : ∀ (r₀ : Fin g → Fin p) (c₀ : Fin (g + 1) → Fin q),
      StrictMono r₀ → StrictMono c₀ →
      ∃ c' : Fin g → Fin (g + 1), Function.Injective c' ∧
        IsUnit ((M.submatrix r₀ c₀).submatrix id c'))
    (r : Fin g → Fin p) (c : Fin (g + 1) → Fin q)
    (hr : Function.Injective r) (hc : Function.Injective c) :
    ∃ c' : Fin g → Fin (g + 1), Function.Injective c' ∧
      IsUnit ((M.submatrix r c).submatrix id c') := by
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono r hr
  obtain ⟨τ, hτ⟩ := exists_perm_strictMono c hc
  obtain ⟨c', hc', hu⟩ := hstrict (r ∘ σ) (c ∘ τ) hσ hτ
  refine ⟨τ ∘ c', τ.injective.comp hc', ?_⟩
  have heq : (M.submatrix r c).submatrix id (τ ∘ c') =
      ((M.submatrix (r ∘ σ) (c ∘ τ)).submatrix id c').submatrix σ.symm id := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [heq]
  exact (isUnit_submatrix_perm_iff ((M.submatrix (r ∘ σ) (c ∘ τ)).submatrix id c')
    (r₁ := σ.symm) (c₁ := id) (r₂ := id) (c₂ := id) σ.symm (Equiv.refl _) rfl rfl).mpr hu

private lemma exists_rowSub_of_transpose_colSub {F : Type*} [Field F] {p q g : ℕ}
    (M : Matrix (Fin p) (Fin q) F)
    (hcolT : ∀ (r : Fin g → Fin q) (c : Fin (g + 1) → Fin p),
      Function.Injective r → Function.Injective c →
      ∃ c' : Fin g → Fin (g + 1), Function.Injective c' ∧
        IsUnit ((Mᵀ.submatrix r c).submatrix id c'))
    (r : Fin (g + 1) → Fin p) (c : Fin g → Fin q)
    (hr : Function.Injective r) (hc : Function.Injective c) :
    ∃ r' : Fin g → Fin (g + 1), Function.Injective r' ∧
      IsUnit ((M.submatrix r c).submatrix r' id) := by
  obtain ⟨r', hr', hu⟩ := hcolT c r hc hr
  refine ⟨r', hr', ?_⟩
  have htr : ((M.submatrix r c).submatrix r' id)ᵀ = (Mᵀ.submatrix c r).submatrix id r' := by
    ext i j
    rfl
  rw [← Matrix.isUnit_transpose, htr]
  exact hu

private lemma isNMDSMatrix_fin4_of_row_cases {F : Type*} [Field F] [DecidableEq F]
    (M : Matrix (Fin 4) (Fin 4) F)
    (hnotMDS : ¬ IsMDSMatrix M)
    (h1 : ∀ (i j₀ j₁ : Fin 4), j₀ ≠ j₁ → M i j₀ ≠ 0 ∨ M i j₁ ≠ 0)
    (h1T : ∀ (j i₀ i₁ : Fin 4), i₀ ≠ i₁ → M i₀ j ≠ 0 ∨ M i₁ j ≠ 0)
    (h2 : ∀ (r : Fin 2 → Fin 4) (c : Fin 3 → Fin 4), StrictMono r → StrictMono c →
      ∃ c' : Fin 2 → Fin 3, Function.Injective c' ∧ IsUnit ((M.submatrix r c).submatrix id c'))
    (h2T : ∀ (r : Fin 2 → Fin 4) (c : Fin 3 → Fin 4), StrictMono r → StrictMono c →
      ∃ c' : Fin 2 → Fin 3, Function.Injective c' ∧ IsUnit ((Mᵀ.submatrix r c).submatrix id c'))
    (h3 : ∀ (r : Fin 3 → Fin 4), StrictMono r →
      ∃ c' : Fin 3 → Fin 4, Function.Injective c' ∧ IsUnit ((M.submatrix r id).submatrix id c'))
    (h3T : ∀ (r : Fin 3 → Fin 4), StrictMono r →
      ∃ c' : Fin 3 → Fin 4, Function.Injective c' ∧ IsUnit ((Mᵀ.submatrix r id).submatrix id c')) :
    IsNMDSMatrix M := by
  have hcol : ∀ (g : ℕ), 1 ≤ g → g ≤ 3 →
      ∀ (r : Fin g → Fin 4) (c : Fin (g + 1) → Fin 4),
        Function.Injective r → Function.Injective c →
        ∃ c' : Fin g → Fin (g + 1), Function.Injective c' ∧
          IsUnit ((M.submatrix r c).submatrix id c') := by
    intro g hg1 hg3 r c hr hc
    interval_cases g
    · have hc01 : c 0 ≠ c 1 := fun h ↦ absurd (hc h) (by decide)
      rcases h1 (r 0) (c 0) (c 1) hc01 with h0 | h1'
      · refine ⟨![0], fun i j _ ↦ Subsingleton.elim i j, ?_⟩
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
        simpa using h0
      · refine ⟨![1], fun i j _ ↦ Subsingleton.elim i j, ?_⟩
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
        simpa using h1'
    · exact exists_colSub_of_strictMono M h2 r c hr hc
    · refine exists_colSub_of_strictMono M ?_ r c hr hc
      intro r₀ c₀ hr₀ hc₀
      rw [strictMono_fin4_fin4 c₀ hc₀]
      exact h3 r₀ hr₀
  have hcolT : ∀ (g : ℕ), 1 ≤ g → g ≤ 3 →
      ∀ (r : Fin g → Fin 4) (c : Fin (g + 1) → Fin 4),
        Function.Injective r → Function.Injective c →
        ∃ c' : Fin g → Fin (g + 1), Function.Injective c' ∧
          IsUnit ((Mᵀ.submatrix r c).submatrix id c') := by
    intro g hg1 hg3 r c hr hc
    interval_cases g
    · have hc01 : c 0 ≠ c 1 := fun h ↦ absurd (hc h) (by decide)
      rcases h1T (r 0) (c 0) (c 1) hc01 with h0 | h1'
      · refine ⟨![0], fun i j _ ↦ Subsingleton.elim i j, ?_⟩
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
        simpa using h0
      · refine ⟨![1], fun i j _ ↦ Subsingleton.elim i j, ?_⟩
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
        simpa using h1'
    · exact exists_colSub_of_strictMono Mᵀ h2T r c hr hc
    · refine exists_colSub_of_strictMono Mᵀ ?_ r c hr hc
      intro r₀ c₀ hr₀ hc₀
      rw [strictMono_fin4_fin4 c₀ hc₀]
      exact h3T r₀ hr₀
  rw [isNMDSMatrix_iff_forall_submatrix (by omega : 2 ≤ 4) M]
  refine ⟨hnotMDS, ?_, ?_⟩
  · intro g hg1 hg3 r c hr hc
    exact exists_rowSub_of_transpose_colSub M (hcolT g hg1 hg3) r c hr hc
  · exact hcol

private lemma fin2_inj_01 : Function.Injective (![0, 1] : Fin 2 → Fin 3) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma fin2_inj_02 : Function.Injective (![0, 2] : Fin 2 → Fin 3) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma fin2_inj_12 : Function.Injective (![1, 2] : Fin 2 → Fin 3) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma fin3_inj_012 : Function.Injective (![0, 1, 2] : Fin 3 → Fin 4) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma fin3_inj_013 : Function.Injective (![0, 1, 3] : Fin 3 → Fin 4) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma fin3_inj_023 : Function.Injective (![0, 2, 3] : Fin 3 → Fin 4) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma fin3_inj_123 : Function.Injective (![1, 2, 3] : Fin 3 → Fin 4) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma permMatrix_mul_permMatrix_apply {R : Type*} [Semiring R] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (σ.permMatrix R * M * τ.permMatrix R) i j = M (σ i) (τ.symm j) := by
  classical
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix]
  rw [Finset.sum_eq_single (τ.symm j)]
  · simp
  · intro x _ hx
    have hne : τ x ≠ j := fun h ↦ hx ((τ.symm_apply_eq (x := j) (y := x)).mpr h.symm).symm
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma charTwo_sum_three_sq {F : Type*} [Field F] [CharP F 2] (x y z : F) :
    (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  calc (x + y + z) ^ 2 = (x + y) ^ 2 + z ^ 2 + (2 : F) * (x + y) * z := by ring
    _ = x ^ 2 + y ^ 2 + (2 : F) * x * y + z ^ 2 + (2 : F) * (x + y) * z := by ring
    _ = x ^ 2 + y ^ 2 + z ^ 2 := by rw [h2]; ring

private lemma charTwo_add_cancel_right {F : Type*} [Field F] [CharP F 2] (x y : F) :
    (x + y) + y = x := by
  have h2 := CharTwo.add_self_eq_zero y
  calc (x + y) + y = x + (y + y) := by ring
    _ = x + 0 := by rw [h2]
    _ = x := add_zero x

private lemma charTwo_add_cancel_left {F : Type*} [Field F] [CharP F 2] (x y : F) :
    x + (x + y) = y := by
  have h2 := CharTwo.add_self_eq_zero x
  calc x + (x + y) = y + (x + x) := by ring
    _ = y + 0 := by rw [h2]
    _ = y := add_zero y

private lemma charTwo_eq_of_add_eq_zero {F : Type*} [Field F] [CharP F 2] {x y : F}
    (h : x + y = 0) : x = y := by
  calc x = (x + y) + y := (charTwo_add_cancel_right x y).symm
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

private def predAbove4 (k i : Fin 4) : Fin 3 :=
  ⟨if i.1 < k.1 then i.1 else i.1 - 1, by split_ifs <;> omega⟩

private def insertZero4 {F : Type*} [Zero F] (k : Fin 4) (u : Fin 3 → {x : F // x ≠ 0}) :
    Fin 4 → F :=
  fun i ↦ if i = k then 0 else (u (predAbove4 k i)).1

private lemma insertZero4_self {F : Type*} [Zero F] (k : Fin 4)
    (u : Fin 3 → {x : F // x ≠ 0}) :
    insertZero4 k u k = 0 := by
  simp [insertZero4]

private lemma insertZero4_ne {F : Type*} [Zero F] (k : Fin 4)
    (u : Fin 3 → {x : F // x ≠ 0}) {i : Fin 4} (hi : i ≠ k) :
    insertZero4 k u i = (u (predAbove4 k i)).1 := by
  simp [insertZero4, hi]

private lemma succAbove_predAbove_fin4 (k i : Fin 4) (hi : i ≠ k) :
    Fin.succAbove (n := 3) k (predAbove4 k i) = i := by
  fin_cases k <;> fin_cases i <;> first | contradiction | decide

private lemma predAbove4_succAbove (k : Fin 4) (j : Fin 3) :
    predAbove4 k (Fin.succAbove (n := 3) k j) = j := by
  fin_cases k <;> fin_cases j <;> rfl

private lemma insertZero4_succAbove {F : Type*} [Zero F] (k : Fin 4)
    (u : Fin 3 → {x : F // x ≠ 0}) (j : Fin 3) :
    insertZero4 k u (Fin.succAbove (n := 3) k j) = (u j).1 := by
  rw [insertZero4_ne k u (Fin.succAbove_ne k j), predAbove4_succAbove]

private lemma insertZero4_filter_card {F : Type*} [Zero F] [DecidableEq F] (k : Fin 4)
    (u : Fin 3 → {x : F // x ≠ 0}) :
    (Finset.univ.filter fun i ↦ insertZero4 k u i = 0).card = 1 := by
  have hfilt : (Finset.univ.filter fun i ↦ insertZero4 k u i = 0) = {k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hik : i = k
    · subst hik
      simp [insertZero4_self]
    · simp [hik, insertZero4_ne k u hik, (u _).2]
  rw [hfilt, Finset.card_singleton]

private lemma insertZero4_sum {F : Type*} [AddCommMonoid F] (k : Fin 4)
    (u : Fin 3 → {x : F // x ≠ 0}) :
    ∑ i : Fin 4, insertZero4 k u i = (u 0).1 + (u 1).1 + (u 2).1 := by
  rw [Fin.sum_univ_succAbove _ k, insertZero4_self, zero_add]
  simp_rw [insertZero4_succAbove]
  rw [Fin.sum_univ_three]

private noncomputable def oneZeroEquiv {F : Type*} [Zero F] [DecidableEq F] :
    {a : Fin 4 → F // (Finset.univ.filter fun i ↦ a i = 0).card = 1} ≃
      Fin 4 × (Fin 3 → {x : F // x ≠ 0}) where
  toFun a :=
    let k := (Finset.card_eq_one.mp a.2).choose
    have hk : (Finset.univ.filter fun i ↦ a.1 i = 0) = {k} :=
      (Finset.card_eq_one.mp a.2).choose_spec
    have hk_iff : ∀ i : Fin 4, a.1 i = 0 ↔ i = k := by
      intro i
      have hi : i ∈ Finset.univ.filter (fun i ↦ a.1 i = 0) ↔ i ∈ ({k} : Finset (Fin 4)) := by
        rw [hk]
      simpa using hi
    ⟨k, fun j ↦ ⟨a.1 (Fin.succAbove (n := 3) k j),
      fun h0 ↦ Fin.succAbove_ne k j ((hk_iff _).mp h0)⟩⟩
  invFun p := ⟨insertZero4 p.1 p.2, insertZero4_filter_card p.1 p.2⟩
  left_inv a := by
    ext i
    dsimp only
    set k := (Finset.card_eq_one.mp a.2).choose
    have hk : (Finset.univ.filter fun i ↦ a.1 i = 0) = {k} :=
      (Finset.card_eq_one.mp a.2).choose_spec
    have hk_iff : ∀ i : Fin 4, a.1 i = 0 ↔ i = k := by
      intro i
      have hi : i ∈ Finset.univ.filter (fun i ↦ a.1 i = 0) ↔ i ∈ ({k} : Finset (Fin 4)) := by
        rw [hk]
      simpa using hi
    by_cases hik : i = k
    · subst hik
      rw [insertZero4_self, (hk_iff _).mpr rfl]
    · rw [insertZero4_ne _ _ hik]
      exact congrArg a.1 (succAbove_predAbove_fin4 k i hik)
  right_inv p := by
    rcases p with ⟨k, u⟩
    dsimp only
    set k' := (Finset.card_eq_one.mp (insertZero4_filter_card k u)).choose
    have hk' : (Finset.univ.filter fun i ↦ insertZero4 k u i = 0) = {k'} :=
      (Finset.card_eq_one.mp (insertZero4_filter_card k u)).choose_spec
    have hkk' : k = k' := by
      have hmem : k ∈ Finset.univ.filter (fun i ↦ insertZero4 k u i = 0) := by
        simp [insertZero4_self]
      rw [hk', Finset.mem_singleton] at hmem
      exact hmem
    have hk'_eq : (Finset.card_eq_one.mp (insertZero4_filter_card k u)).choose = k := hkk'.symm
    refine Prod.ext hk'_eq (funext fun j ↦ Subtype.ext ?_)
    simp only [hk'_eq, insertZero4_succAbove]

private lemma card_nonzero_of_card_eq {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : Fintype.card F = 2 ^ r) :
    Fintype.card {x : F // x ≠ 0} = 2 ^ r - 1 := by
  have hcomp := Fintype.card_subtype_compl (fun x : F ↦ x = 0)
  have h0 : Fintype.card {x : F // x = 0} = 1 := Fintype.card_unique
  rw [h0, hr] at hcomp
  exact hcomp

private lemma typeICirculantLike4_apply {F : Type*} [Semiring F] (a a₁ a₂ : F) (i j : Fin 4) :
    typeICirculantLike a ![a₁, a₂] i j =
      ![![a, 1, 1, 1], ![1, 1, a₁, a₂], ![1, a₂, 1, a₁], ![1, a₁, a₂, 1]] i j := by
  let h (r c : Fin 3) : typeICirculantLike a ![a₁, a₂] r.succ c.succ =
      ![![a, 1, 1, 1], ![1, 1, a₁, a₂], ![1, a₂, 1, a₁], ![1, a₁, a₂, 1]] r.succ c.succ := by
    rw [typeICirculantLike_succ_succ]; fin_cases r <;> fin_cases c <;>
      simp [Matrix.rowCirculant_apply]
  refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun c ↦ ?_) j
  · exact typeICirculantLike_zero_zero a ![a₁, a₂]
  · fin_cases c <;> exact typeICirculantLike_zero_succ a ![a₁, a₂] _
  · fin_cases r <;> exact typeICirculantLike_succ_zero a ![a₁, a₂] _
  · exact h r c

end Helpers

/-! ### Main results of Section 5 (`\label{Sec:Near-MDS}`) -/

section NearMDS

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2]

/-- **Theorem 4 (`\label{Th_Hadamard_singular}`, repaired for `2 ≤ m`)**:
Every Near-MDS Finite Field Hadamard matrix `ffHadamard a` of order `2^m` (`m ≥ 2`) over a field of
characteristic `2` is nonsingular (`IsUnit (ffHadamard a)`). -/
theorem isUnit_of_ffHadamard_isNMDSMatrix {m : ℕ} (hm : 2 ≤ m) {a : Fin (2 ^ m) → F}
    (hNMDS : IsNMDSMatrix (ffHadamard a)) :
    IsUnit (ffHadamard a) := by
  set M := ffHadamard a
  set c : F := ∑ j, a j
  have hsq : M * M = (c ^ 2) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) := ffHadamard_sq a
  by_cases hc : c = 0
  · exfalso
    have hM2 : M * M = 0 := by simp [hsq, hc]
    have h4le : 4 ≤ 2 ^ m := by
      change 2 ^ 2 ≤ 2 ^ m
      exact Nat.pow_le_pow_right (by omega) hm
    let g := 2 ^ m - 1
    let r : Fin (g + 1) → Fin (2 ^ m) := fun i ↦ ⟨i.1, by omega⟩
    let c₀ : Fin g → Fin (2 ^ m) := fun j ↦ ⟨j.1, by omega⟩
    have hr : Function.Injective r :=
      fun i j hij ↦ Fin.ext (by simpa [r] using congrArg Fin.val hij)
    have hc₀ : Function.Injective c₀ :=
      fun i j hij ↦ Fin.ext (by simpa [c₀] using congrArg Fin.val hij)
    obtain ⟨_, hsub⟩ := (isNMDSMatrix_iff_forall_submatrix (by omega : 2 ≤ 2 ^ m) M).mp hNMDS
    obtain ⟨r', _, hunit⟩ := hsub.1 g (by omega) (by omega) r c₀ hr hc₀
    have hli_sub : LinearIndependent F ((M.submatrix r c₀).submatrix r' id).col :=
      Matrix.linearIndependent_col_iff_isUnit.mpr hunit
    have hcol_eq : ((M.submatrix r c₀).submatrix r' id).col =
        (LinearMap.funLeft F F (r ∘ r')) ∘ (M.submatrix id c₀).col := by
      ext j i
      rfl
    rw [hcol_eq] at hli_sub
    have hli_c₀ : LinearIndependent F (M.submatrix id c₀).col :=
      hli_sub.of_comp (LinearMap.funLeft F F (r ∘ r'))
    have hg_le_rank : g ≤ M.rank := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
      change g ≤ Module.finrank F (Submodule.span F (Set.range M.col))
      have hspan_le : Submodule.span F (Set.range (M.submatrix id c₀).col) ≤
          Submodule.span F (Set.range M.col) :=
        Submodule.span_mono (Set.range_comp_subset_range c₀ M.col)
      calc g = Fintype.card (Fin g) := (Fintype.card_fin g).symm
        _ = Module.finrank F (Submodule.span F (Set.range (M.submatrix id c₀).col)) :=
          (finrank_span_eq_card hli_c₀).symm
        _ ≤ Module.finrank F (Submodule.span F (Set.range M.col)) :=
          Submodule.finrank_mono hspan_le
    have hrange_le_ker : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hM2, Matrix.zero_mulVec]
    have hrk_null := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk_null
    change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = 2 ^ m at hrk_null
    have hrank_le_ker : M.rank ≤ Module.finrank F (LinearMap.ker M.mulVecLin) :=
      Submodule.finrank_mono hrange_le_ker
    have hg_eq : g + 1 = 2 ^ m := Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ m)
    omega
  · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    let N : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F := (c ^ 2)⁻¹ • M
    have hMN : M * N = 1 := by
      rw [Matrix.mul_smul, hsq, smul_smul, inv_mul_cancel₀ hc2, one_smul]
    have hNM : N * M = 1 := by
      rw [Matrix.smul_mul, hsq, smul_smul, inv_mul_cancel₀ hc2, one_smul]
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

omit [DecidableEq F] [CharP F 2] in
private lemma isUnit_submatrix_fin2_of_det_ne_zero
    (M : Matrix (Fin 4) (Fin 4) F) (r : Fin 2 → Fin 4) (c : Fin 3 → Fin 4)
    (c' : Fin 2 → Fin 3) (hc' : Function.Injective c')
    (hdet : M (r 0) (c (c' 0)) * M (r 1) (c (c' 1)) -
      M (r 0) (c (c' 1)) * M (r 1) (c (c' 0)) ≠ 0) :
    ∃ c'' : Fin 2 → Fin 3,
      Function.Injective c'' ∧ IsUnit ((M.submatrix r c).submatrix id c'') := by
  refine ⟨c', hc', ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  exact hdet

omit [DecidableEq F] [CharP F 2] in
private lemma ffHadamard4_zero_first_apply (a₁ a₂ a₃ : F) (i j : Fin 4) :
    ffHadamard (m := 2) (![0, a₁, a₂, a₃] : Fin 4 → F) i j =
      ![![0, a₁, a₂, a₃], ![a₁, 0, a₃, a₂], ![a₂, a₃, 0, a₁], ![a₃, a₂, a₁, 0]] i j := by
  rw [ffHadamard_apply_xor]
  fin_cases i <;> fin_cases j <;> rfl

/-- **Lemma 8 (`\label{Lemma_4Hadamard_NMDS}`)**:
Any nonsingular `4 × 4` Finite Field Hadamard matrix `ffHadamard ![0, a₁, a₂, a₃]`
(`a₁, a₂, a₃ ≠ 0`, `a₁ + a₂ + a₃ ≠ 0`) over a field of characteristic `2` is an NMDS matrix. -/
theorem isNMDSMatrix_ffHadamard4_zero_first {a₁ a₂ a₃ : F}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hsum : a₁ + a₂ + a₃ ≠ 0) :
    IsNMDSMatrix (ffHadamard (m := 2) (![0, a₁, a₂, a₃] : Fin 4 → F)) := by
  set M := ffHadamard (m := 2) (![0, a₁, a₂, a₃] : Fin 4 → F)
  have hnotMDS : ¬ IsMDSMatrix M := by
    intro hMDS
    have hu := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega : 1 ≤ 4) M).mp hMDS 1 le_rfl
      (by omega) ![0] ![0] (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _)
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one] at hu
    simp [M] at hu
  have h1 : ∀ (i j₀ j₁ : Fin 4), j₀ ≠ j₁ → M i j₀ ≠ 0 ∨ M i j₁ ≠ 0 := fun i j₀ j₁ hne ↦ by
    fin_cases i <;> fin_cases j₀ <;> fin_cases j₁ <;> simp_all [M, ffHadamard4_zero_first_apply]
  have h2 : ∀ (r : Fin 2 → Fin 4) (c : Fin 3 → Fin 4), StrictMono r → StrictMono c →
      ∃ c' : Fin 2 → Fin 3, Function.Injective c' ∧ IsUnit ((M.submatrix r c).submatrix id c') := by
    intro r c hr hc
    rcases strictMono_fin2_fin4 r hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases strictMono_fin3_fin4 c hc with rfl | rfl | rfl | rfl
    all_goals
      solve
      | (refine isUnit_submatrix_fin2_of_det_ne_zero M _ _ ![0, 1] fin2_inj_01 ?_
         simp [M, ffHadamard4_zero_first_apply, CharTwo.sub_eq_add, ha₁, ha₂, ha₃])
      | (refine isUnit_submatrix_fin2_of_det_ne_zero M _ _ ![0, 2] fin2_inj_02 ?_
         simp [M, ffHadamard4_zero_first_apply, CharTwo.sub_eq_add, ha₁, ha₂, ha₃])
  have h3 : ∀ (r : Fin 3 → Fin 4), StrictMono r →
      ∃ c' : Fin 3 → Fin 4, Function.Injective c' ∧
        IsUnit ((M.submatrix r id).submatrix id c') := by
    have hsq : (a₁ + a₂ + a₃) ^ 2 ≠ 0 := pow_ne_zero 2 hsum
    have h2eq : (2 : F) = 0 := CharTwo.two_eq_zero
    intro r hr
    rcases strictMono_fin3_fin4 r hr with rfl | rfl | rfl | rfl
    · refine ⟨![1, 2, 3], fin3_inj_123, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![0, 1, 2] id).submatrix id ![1, 2, 3]).det =
          a₃ * (a₁ + a₂ + a₃) ^ 2 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          ffHadamard4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        rw [charTwo_sum_three_sq]
        calc _ = a₃ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - (2 : F) * a₃ ^ 3 := by ring
          _ = a₃ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by rw [h2eq]; ring
      rw [hdet]
      exact mul_ne_zero ha₃ hsq
    · refine ⟨![1, 2, 3], fin3_inj_123, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![0, 1, 3] id).submatrix id ![1, 2, 3]).det =
          a₂ * (a₁ + a₂ + a₃) ^ 2 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          ffHadamard4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        rw [charTwo_sum_three_sq]
        calc _ = a₂ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) -
              (2 : F) * (a₁ ^ 2 * a₂ + a₂ * a₃ ^ 2) := by ring
          _ = a₂ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by rw [h2eq]; ring
      rw [hdet]
      exact mul_ne_zero ha₂ hsq
    · refine ⟨![1, 2, 3], fin3_inj_123, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![0, 2, 3] id).submatrix id ![1, 2, 3]).det =
          a₁ * (a₁ + a₂ + a₃) ^ 2 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          ffHadamard4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        rw [charTwo_sum_three_sq]
        calc _ = a₁ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - (2 : F) * a₁ ^ 3 := by ring
          _ = a₁ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by rw [h2eq]; ring
      rw [hdet]
      exact mul_ne_zero ha₁ hsq
    · refine ⟨![0, 2, 3], fin3_inj_023, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![1, 2, 3] id).submatrix id ![0, 2, 3]).det =
          a₁ * (a₁ + a₂ + a₃) ^ 2 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          ffHadamard4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        rw [charTwo_sum_three_sq]
        calc _ = a₁ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - (2 : F) * a₁ ^ 3 := by ring
          _ = a₁ * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by rw [h2eq]; ring
      rw [hdet]
      exact mul_ne_zero ha₁ hsq
  have hT : Mᵀ = M := transpose_ffHadamard _
  refine isNMDSMatrix_fin4_of_row_cases M hnotMDS h1 ?_ h2 ?_ h3 ?_
  · intro j i₀ i₁ hne
    rw [← Matrix.transpose_apply M j i₀, ← Matrix.transpose_apply M j i₁, hT]
    exact h1 j i₀ i₁ hne
  · intro r c hr hc
    rw [hT]
    exact h2 r c hr hc
  · intro r hr
    rw [hT]
    exact h3 r hr

/-- **Proposition 3**:
Any nonsingular `4 × 4` Finite Field Hadamard matrix `ffHadamard a` over a field of characteristic
`2` in which exactly one entry of `a` is `0` is an NMDS matrix. -/
theorem isNMDSMatrix_ffHadamard4_one_zero {a : Fin 4 → F}
    (hsum : a 0 + a 1 + a 2 + a 3 ≠ 0)
    (hzero : (Finset.univ.filter fun i ↦ a i = 0).card = 1) :
    IsNMDSMatrix (ffHadamard (m := 2) a) := by
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hzero
  have hk_iff : ∀ i : Fin 4, a i = 0 ↔ i = k := by
    intro i
    have hi : i ∈ Finset.univ.filter (fun i ↦ a i = 0) ↔ i ∈ ({k} : Finset (Fin 4)) := by
      rw [hk_eq]
    simpa using hi
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ ⟨i.1 ^^^ k.1, xor_lt_two_pow 2 i.1 k.1 i.2 k.2⟩
      invFun := fun i ↦ ⟨i.1 ^^^ k.1, xor_lt_two_pow 2 i.1 k.1 i.2 k.2⟩
      left_inv := fun i ↦ by ext; simp [Nat.xor_assoc]
      right_inv := fun i ↦ by ext; simp [Nat.xor_assoc] }
  let b : Fin 4 → F := a ∘ σ
  have hb0 : b 0 = 0 := by
    apply (hk_iff _).mpr
    ext
    simp [σ]
  have hb_ne : ∀ j : Fin 4, j ≠ 0 → b j ≠ 0 := by
    intro j hj hb_eq
    apply hj
    have hσj : σ j = k := (hk_iff _).mp hb_eq
    apply σ.injective
    rw [hσj]
    ext
    simp [σ]
  have hb_vec : b = ![0, b 1, b 2, b 3] := by
    ext i
    fin_cases i <;> simp [hb0]
  have hb_sum : b 1 + b 2 + b 3 ≠ 0 := by
    have hsum_eq : b 1 + b 2 + b 3 = a 0 + a 1 + a 2 + a 3 := by
      calc b 1 + b 2 + b 3 = ∑ i : Fin 4, b i := by
            rw [Fin.sum_univ_four, hb0, zero_add, add_assoc]
        _ = ∑ i : Fin 4, a (σ i) := rfl
        _ = ∑ i : Fin 4, a i := Equiv.sum_comp σ a
        _ = a 0 + a 1 + a 2 + a 3 := by rw [Fin.sum_univ_four]
    rwa [hsum_eq]
  have hNMDS_b : IsNMDSMatrix (ffHadamard (m := 2) b) := by
    rw [hb_vec]
    exact isNMDSMatrix_ffHadamard4_zero_first
      (hb_ne 1 (by decide)) (hb_ne 2 (by decide)) (hb_ne 3 (by decide)) hb_sum
  have hperm : σ.permMatrix F * ffHadamard (m := 2) a * (1 : Equiv.Perm (Fin 4)).permMatrix F =
      ffHadamard (m := 2) b := by
    ext i j
    rw [permMatrix_mul_permMatrix_apply]
    simp only [ffHadamard_apply_xor, b, Function.comp_apply]
    congr 1
    ext
    change (i.1 ^^^ k.1) ^^^ j.1 = (i.1 ^^^ j.1) ^^^ k.1
    rw [Nat.xor_assoc, Nat.xor_comm k.1 j.1, ← Nat.xor_assoc]
  rw [← isNMDSMatrix_permMatrix_mul_permMatrix_iff σ 1, hperm]
  exact hNMDS_b

omit [DecidableEq F] [CharP F 2] in
private lemma rowCirculant4_zero_first_apply (b₁ b₂ b₃ : F) (i j : Fin 4) :
    Matrix.rowCirculant (![0, b₁, b₂, b₃] : Fin 4 → F) i j =
      ![![0, b₁, b₂, b₃], ![b₃, 0, b₁, b₂], ![b₂, b₃, 0, b₁], ![b₁, b₂, b₃, 0]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

omit [DecidableEq F] in
private lemma rowCirculant4_zero_first_row_cases {b₁ b₂ b₃ : F}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    let M := Matrix.rowCirculant (![0, b₁, b₂, b₃] : Fin 4 → F)
    (∀ (i j₀ j₁ : Fin 4), j₀ ≠ j₁ → M i j₀ ≠ 0 ∨ M i j₁ ≠ 0) ∧
    (∀ (r : Fin 2 → Fin 4) (c : Fin 3 → Fin 4), StrictMono r → StrictMono c →
      ∃ c' : Fin 2 → Fin 3, Function.Injective c' ∧ IsUnit ((M.submatrix r c).submatrix id c')) ∧
    (∀ (r : Fin 3 → Fin 4), StrictMono r →
      ∃ c' : Fin 3 → Fin 4, Function.Injective c' ∧
        IsUnit ((M.submatrix r id).submatrix id c')) := by
  intro M
  have h1 : ∀ (i j₀ j₁ : Fin 4), j₀ ≠ j₁ → M i j₀ ≠ 0 ∨ M i j₁ ≠ 0 := fun i j₀ j₁ hne ↦ by
    fin_cases i <;> fin_cases j₀ <;> fin_cases j₁ <;> simp_all [M]
  have h2 : ∀ (r : Fin 2 → Fin 4) (c : Fin 3 → Fin 4), StrictMono r → StrictMono c →
      ∃ c' : Fin 2 → Fin 3, Function.Injective c' ∧ IsUnit ((M.submatrix r c).submatrix id c') := by
    intro r c hr hc
    rcases strictMono_fin2_fin4 r hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases strictMono_fin3_fin4 c hc with rfl | rfl | rfl | rfl
    all_goals
      first
      | (refine isUnit_submatrix_fin2_of_det_ne_zero M _ _ ![0, 1] fin2_inj_01 ?_
         simp [M, hb₁, hb₂, hb₃]; done)
      | (refine isUnit_submatrix_fin2_of_det_ne_zero M _ _ ![0, 2] fin2_inj_02 ?_
         simp [M, hb₁, hb₂, hb₃])
  have h3 : ∀ (r : Fin 3 → Fin 4), StrictMono r →
      ∃ c' : Fin 3 → Fin 4, Function.Injective c' ∧
        IsUnit ((M.submatrix r id).submatrix id c') := by
    have hb₂_pow : b₂ ^ 3 ≠ 0 := pow_ne_zero 3 hb₂; have h2eq : (2 : F) = 0 := CharTwo.two_eq_zero
    intro r hr
    rcases strictMono_fin3_fin4 r hr with rfl | rfl | rfl | rfl
    · refine ⟨![0, 2, 3], fin3_inj_023, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![0, 1, 2] id).submatrix id ![0, 2, 3]).det = b₂ ^ 3 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          rowCirculant4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        calc _ = b₂ ^ 3 - (2 : F) * b₁ * b₂ * b₃ := by ring
          _ = b₂ ^ 3 := by rw [h2eq]; ring
      rw [hdet]
      exact hb₂_pow
    · refine ⟨![1, 2, 3], fin3_inj_123, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![0, 1, 3] id).submatrix id ![1, 2, 3]).det = b₂ ^ 3 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          rowCirculant4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        calc _ = b₂ ^ 3 - (2 : F) * b₁ * b₂ * b₃ := by ring
          _ = b₂ ^ 3 := by rw [h2eq]; ring
      rw [hdet]
      exact hb₂_pow
    · refine ⟨![0, 1, 2], fin3_inj_012, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![0, 2, 3] id).submatrix id ![0, 1, 2]).det = b₂ ^ 3 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          rowCirculant4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        calc _ = b₂ ^ 3 - (2 : F) * b₁ * b₂ * b₃ := by ring
          _ = b₂ ^ 3 := by rw [h2eq]; ring
      rw [hdet]
      exact hb₂_pow
    · refine ⟨![0, 1, 3], fin3_inj_013, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hdet : ((M.submatrix ![1, 2, 3] id).submatrix id ![0, 1, 3]).det = b₂ ^ 3 := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, M,
          rowCirculant4_zero_first_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        calc _ = b₂ ^ 3 - (2 : F) * b₁ * b₂ * b₃ := by ring
          _ = b₂ ^ 3 := by rw [h2eq]; ring
      rw [hdet]
      exact hb₂_pow
  exact ⟨h1, h2, h3⟩

/-- **Lemma 9 (`\label{Lemma_4circulant_NMDS}`)**:
Any `4 × 4` circulant matrix `Matrix.rowCirculant ![0, a₁, a₂, a₃]` (`a₁, a₂, a₃ ≠ 0`) over a
field of characteristic `2` is an NMDS matrix. -/
theorem isNMDSMatrix_rowCirculant4_zero_first {a₁ a₂ a₃ : F}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    IsNMDSMatrix (Matrix.rowCirculant (![0, a₁, a₂, a₃] : Fin 4 → F)) := by
  set M := Matrix.rowCirculant (![0, a₁, a₂, a₃] : Fin 4 → F)
  have hnotMDS : ¬ IsMDSMatrix M := by
    intro hMDS
    have hu := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega : 1 ≤ 4) M).mp hMDS
      1 le_rfl (by omega) ![0] ![0] (fun i j _ ↦ Subsingleton.elim i j)
      (fun i j _ ↦ Subsingleton.elim i j)
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one] at hu
    simp [M] at hu
  have hT : Mᵀ = Matrix.rowCirculant (![0, a₃, a₂, a₁] : Fin 4 → F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨h1, h2, h3⟩ := rowCirculant4_zero_first_row_cases ha₁ ha₂ ha₃
  obtain ⟨h1', h2', h3'⟩ := rowCirculant4_zero_first_row_cases ha₃ ha₂ ha₁
  refine isNMDSMatrix_fin4_of_row_cases M hnotMDS h1 ?_ h2 ?_ h3 ?_
  · intro j i₀ i₁ hne
    rw [← Matrix.transpose_apply M j i₀, ← Matrix.transpose_apply M j i₁, hT]
    exact h1' j i₀ i₁ hne
  · intro r c hr hc
    rw [hT]
    exact h2' r c hr hc
  · intro r hr
    rw [hT]
    exact h3' r hr

/-- **Proposition 4**:
Any `4 × 4` circulant matrix `Matrix.rowCirculant a` over a field of characteristic `2` in which
exactly one entry of `a` is `0` is an NMDS matrix. -/
theorem isNMDSMatrix_rowCirculant4_one_zero {a : Fin 4 → F}
    (hzero : (Finset.univ.filter fun i ↦ a i = 0).card = 1) :
    IsNMDSMatrix (Matrix.rowCirculant a) := by
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hzero
  have hk_iff : ∀ i : Fin 4, a i = 0 ↔ i = k := by
    intro i
    have hi : i ∈ Finset.univ.filter (fun i ↦ a i = 0) ↔ i ∈ ({k} : Finset (Fin 4)) := by
      rw [hk_eq]
    simpa using hi
  let τ : Equiv.Perm (Fin 4) := Equiv.addRight (-k)
  let b : Fin 4 → F := fun t ↦ a (k + t)
  have hb0 : b 0 = 0 := by
    apply (hk_iff _).mpr
    simp
  have hb_ne : ∀ t : Fin 4, t ≠ 0 → b t ≠ 0 := by
    intro t ht hb_eq
    apply ht
    have hkt : k + t = k := (hk_iff _).mp hb_eq
    simpa using hkt
  have hb_vec : b = ![0, b 1, b 2, b 3] := by
    ext i
    fin_cases i <;> simp [hb0]
  have hNMDS_b : IsNMDSMatrix (Matrix.rowCirculant b) := by
    rw [hb_vec]
    exact isNMDSMatrix_rowCirculant4_zero_first
      (hb_ne 1 (by decide)) (hb_ne 2 (by decide)) (hb_ne 3 (by decide))
  have hperm : (1 : Equiv.Perm (Fin 4)).permMatrix F * Matrix.rowCirculant a * τ.permMatrix F =
      Matrix.rowCirculant b := by
    ext i j
    rw [permMatrix_mul_permMatrix_apply]
    have hτ : τ.symm j = j + k := by
      apply τ.injective
      simp [τ]
    simp only [Equiv.Perm.coe_one, id_eq, Matrix.rowCirculant_apply, b, hτ]
    congr 1
    abel
  rw [← isNMDSMatrix_permMatrix_mul_permMatrix_iff 1 τ, hperm]
  exact hNMDS_b

/-- **Remark 3 (`\label{Remark_4NMDS}`)**:
The binary-entry matrix `Hada(0, 1, 1, 1) = Circ(0, 1, 1, 1)` used in the Midori and SKINNY block
ciphers is an NMDS matrix over every field of characteristic `2`. -/
theorem midori_skinny_nmds_witness :
    IsNMDSMatrix (ffHadamard (m := 2) (![0, 1, 1, 1] : Fin 4 → F)) ∧
      IsNMDSMatrix (Matrix.rowCirculant (![0, 1, 1, 1] : Fin 4 → F)) := by
  refine ⟨?_, ?_⟩
  · refine isNMDSMatrix_ffHadamard4_zero_first one_ne_zero one_ne_zero one_ne_zero ?_
    simp [CharTwo.add_self_eq_zero]
  · exact isNMDSMatrix_rowCirculant4_zero_first one_ne_zero one_ne_zero one_ne_zero

/-! ### Counting `4 × 4` Hadamard, involutory Hadamard, and circulant NMDS matrices -/

private lemma card_sum_three_eq_one [Fintype F] {r : ℕ}
    (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {u : Fin 3 → {x : F // x ≠ 0} // (u 0).1 + (u 1).1 + (u 2).1 = 1} =
      (2 ^ r) ^ 2 + 3 - 3 * 2 ^ r := by
  have hq : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  have hnz : Fintype.card {x : F // x ≠ 0} = 2 ^ r - 1 := card_nonzero_of_card_eq hr
  let e : {u : Fin 3 → {x : F // x ≠ 0} // (u 0).1 + (u 1).1 + (u 2).1 = 1} ≃
      {p : {x : F // x ≠ 0} × {x : F // x ≠ 0} // 1 + p.1.1 + p.2.1 ≠ 0} :=
    { toFun := fun u ↦ ⟨(u.1 0, u.1 1), by
        have hsum := u.2
        have hu2 : 1 + (u.1 0).1 + (u.1 1).1 = (u.1 2).1 := by
          calc 1 + (u.1 0).1 + (u.1 1).1
              = ((u.1 0).1 + (u.1 1).1 + (u.1 2).1) + ((u.1 0).1 + (u.1 1).1) := by
                rw [hsum]; ring
            _ = (u.1 2).1 + (((u.1 0).1 + (u.1 1).1) + ((u.1 0).1 + (u.1 1).1)) := by ring
            _ = (u.1 2).1 := by rw [CharTwo.add_self_eq_zero, add_zero]
        rw [hu2]
        exact (u.1 2).2⟩
      invFun := fun p ↦ ⟨![p.1.1, p.1.2, ⟨1 + p.1.1.1 + p.1.2.1, p.2⟩], by
        change p.1.1.1 + p.1.2.1 + (1 + p.1.1.1 + p.1.2.1) = 1
        calc p.1.1.1 + p.1.2.1 + (1 + p.1.1.1 + p.1.2.1)
            = 1 + ((p.1.1.1 + p.1.2.1) + (p.1.1.1 + p.1.2.1)) := by ring
          _ = 1 := by rw [CharTwo.add_self_eq_zero, add_zero]⟩
      left_inv := fun u ↦ by
        ext i
        fin_cases i
        · rfl
        · rfl
        · change 1 + (u.1 0).1 + (u.1 1).1 = (u.1 2).1
          have hsum := u.2
          calc 1 + (u.1 0).1 + (u.1 1).1
              = ((u.1 0).1 + (u.1 1).1 + (u.1 2).1) + ((u.1 0).1 + (u.1 1).1) := by
                rw [hsum]; ring
            _ = (u.1 2).1 + (((u.1 0).1 + (u.1 1).1) + ((u.1 0).1 + (u.1 1).1)) := by ring
            _ = (u.1 2).1 := by rw [CharTwo.add_self_eq_zero, add_zero]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨x₁, x₂⟩, hp⟩
        rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun p : {x : F // x ≠ 0} × {x : F // x ≠ 0} ↦
      1 + p.1.1 + p.2.1 ≠ 0).card =
      ∑ x₁ : {x : F // x ≠ 0},
        (Finset.univ.filter fun x₂ : {x : F // x ≠ 0} ↦ 1 + x₁.1 + x₂.1 ≠ 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      cases h
      rfl
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
      exact ⟨(s.1, s.2), by simp [hs], rfl⟩
  rw [hsplit]
  let oneNz : {x : F // x ≠ 0} := ⟨1, one_ne_zero⟩
  have hterm : ∀ x₁ : {x : F // x ≠ 0},
      (Finset.univ.filter fun x₂ : {x : F // x ≠ 0} ↦ 1 + x₁.1 + x₂.1 ≠ 0).card =
        if x₁ = oneNz then 2 ^ r - 1 else 2 ^ r - 2 := by
    intro x₁
    by_cases hx₁ : x₁ = oneNz
    · subst hx₁
      have hif : (if oneNz = oneNz then 2 ^ r - 1 else 2 ^ r - 2) = 2 ^ r - 1 := by
        split_ifs <;> simp_all
      rw [hif]
      have hall : (Finset.univ.filter fun x₂ : {x : F // x ≠ 0} ↦ 1 + oneNz.1 + x₂.1 ≠ 0) =
          Finset.univ := by
        ext x₂
        simp [oneNz, CharTwo.add_self_eq_zero, x₂.2]
      rw [hall, Finset.card_univ, hnz]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx₁]
      have hne0 : 1 + x₁.1 ≠ 0 := by
        intro h0
        apply hx₁
        ext
        exact (charTwo_eq_of_add_eq_zero h0).symm
      let bad : {x : F // x ≠ 0} := ⟨1 + x₁.1, hne0⟩
      have hfilt : (Finset.univ.filter fun x₂ : {x : F // x ≠ 0} ↦ 1 + x₁.1 + x₂.1 ≠ 0) =
          Finset.univ.erase bad := by
        ext x₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Subtype.ext_iff, bad, and_true]
        constructor
        · intro hne heq
          apply hne
          rw [heq]
          exact CharTwo.add_self_eq_zero (1 + x₁.1)
        · intro hne heq
          apply hne
          exact (charTwo_eq_of_add_eq_zero heq).symm
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ bad), Finset.card_univ, hnz]
      omega
  simp_rw [hterm]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ oneNz)]
  symm
  have h1 : (if oneNz = oneNz then 2 ^ r - 1 else 2 ^ r - 2) = 2 ^ r - 1 := by
    split_ifs <;> simp_all
  have hrest : ∑ x ∈ Finset.univ.erase oneNz,
      (if x = oneNz then 2 ^ r - 1 else 2 ^ r - 2) =
      ∑ _x ∈ Finset.univ.erase oneNz, (2 ^ r - 2) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
  rw [h1, hrest]
  have hsum_rest : ∑ _x ∈ Finset.univ.erase oneNz, (2 ^ r - 2) =
      (2 ^ r - 2) * (2 ^ r - 2) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ oneNz), Finset.card_univ, hnz,
      smul_eq_mul]
    congr 1
  rw [hsum_rest]
  have hle : 3 * 2 ^ r ≤ (2 ^ r) ^ 2 + 3 := by nlinarith
  zify [hq, (by omega : 1 ≤ 2 ^ r), hle]
  ring

section Counting

/-- Classical decidability of subtype predicates for finite-field counting. -/
noncomputable local instance instDecidablePredCounting {α : Sort*} (P : α → Prop) :
    DecidablePred P :=
  Classical.decPred P

/-- **Corollary 4 (`\label{Coro_4INVHadamard_counting}`)**:
The number of `4 × 4` involutory Finite Field Hadamard NMDS matrices `ffHadamard a` over `𝔽_{2^r}`
(`r ≥ 1`) with exactly one zero entry in `a` is `4(2^{2r} - 3·2^r + 3)`. -/
theorem card_ffHadamard4_one_zero_isInvolutory_isNMDSMatrix [Fintype F] {r : ℕ}
    (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {a : Fin 4 → F //
      (Finset.univ.filter fun i ↦ a i = 0).card = 1 ∧
        IsInvolutory (ffHadamard (m := 2) a) ∧ IsNMDSMatrix (ffHadamard (m := 2) a)} =
      4 * ((2 ^ r) ^ 2 + 3 - 3 * 2 ^ r) := by
  let e : {a : Fin 4 → F //
      (Finset.univ.filter fun i ↦ a i = 0).card = 1 ∧
        IsInvolutory (ffHadamard (m := 2) a) ∧ IsNMDSMatrix (ffHadamard (m := 2) a)} ≃
      Fin 4 × {u : Fin 3 → {x : F // x ≠ 0} // (u 0).1 + (u 1).1 + (u 2).1 = 1} :=
    { toFun := fun a ↦
        let p := oneZeroEquiv ⟨a.1, a.2.1⟩
        ⟨p.1, ⟨p.2, by
          have ha_eq : insertZero4 p.1 p.2 = a.1 :=
            congrArg Subtype.val (oneZeroEquiv.left_inv ⟨a.1, a.2.1⟩)
          rw [← insertZero4_sum p.1 p.2, ha_eq]
          exact (ffHadamard_isInvolutory_iff (m := 2) a.1).mp a.2.2.1⟩⟩
      invFun := fun q ↦
        ⟨insertZero4 q.1 q.2.1, insertZero4_filter_card q.1 q.2.1, by
          have hsum1 : ∑ i : Fin 4, insertZero4 q.1 q.2.1 i = 1 := by
            rw [insertZero4_sum, q.2.2]
          refine ⟨(ffHadamard_isInvolutory_iff (m := 2) _).mpr hsum1, ?_⟩
          refine isNMDSMatrix_ffHadamard4_one_zero ?_ (insertZero4_filter_card q.1 q.2.1)
          have hsum4 : insertZero4 q.1 q.2.1 0 + insertZero4 q.1 q.2.1 1 +
              insertZero4 q.1 q.2.1 2 + insertZero4 q.1 q.2.1 3 = 1 := by
            rw [Fin.sum_univ_four] at hsum1
            simpa [add_assoc] using hsum1
          rw [hsum4]
          exact one_ne_zero⟩
      left_inv := fun a ↦ by
        ext i
        exact congrFun (congrArg Subtype.val (oneZeroEquiv.left_inv ⟨a.1, a.2.1⟩)) i
      right_inv := fun q ↦ by
        rcases q with ⟨k, ⟨u, hu⟩⟩
        dsimp only
        have hpair : oneZeroEquiv ⟨insertZero4 k u, insertZero4_filter_card k u⟩ = (k, u) :=
          oneZeroEquiv.right_inv (k, u)
        have h1 : (oneZeroEquiv ⟨insertZero4 k u, insertZero4_filter_card k u⟩).1 = k :=
          congrArg Prod.fst hpair
        have h2 : (oneZeroEquiv ⟨insertZero4 k u, insertZero4_filter_card k u⟩).2 = u :=
          congrArg Prod.snd hpair
        simp only [h1, h2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_sum_three_eq_one hr hr1]

/-- **Corollary 3 (`\label{Coro_4Hadamard_counting}`)**:
The number of `4 × 4` Finite Field Hadamard NMDS matrices `ffHadamard a` over `𝔽_{2^r}` (`r ≥ 1`)
with exactly one zero entry in `a` is `4(2^r - 1)(2^{2r} - 3·2^r + 3)`. -/
theorem card_ffHadamard4_one_zero_isNMDSMatrix [Fintype F] {r : ℕ}
    (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {a : Fin 4 → F //
      (Finset.univ.filter fun i ↦ a i = 0).card = 1 ∧ IsNMDSMatrix (ffHadamard (m := 2) a)} =
      4 * (2 ^ r - 1) * ((2 ^ r) ^ 2 + 3 - 3 * 2 ^ r) := by
  let scaleEquiv :
      {u : Fin 3 → {x : F // x ≠ 0} // (u 0).1 + (u 1).1 + (u 2).1 ≠ 0} ≃
        {c : F // c ≠ 0} ×
          {v : Fin 3 → {x : F // x ≠ 0} // (v 0).1 + (v 1).1 + (v 2).1 = 1} :=
    { toFun := fun u ↦
        let s := (u.1 0).1 + (u.1 1).1 + (u.1 2).1
        ⟨⟨s, u.2⟩, ⟨fun i ↦ ⟨s⁻¹ * (u.1 i).1, mul_ne_zero (inv_ne_zero u.2) (u.1 i).2⟩, by
          dsimp only
          calc s⁻¹ * (u.1 0).1 + s⁻¹ * (u.1 1).1 + s⁻¹ * (u.1 2).1
              = s⁻¹ * s := by dsimp only [s]; ring
            _ = 1 := inv_mul_cancel₀ u.2⟩⟩
      invFun := fun p ↦
        ⟨fun i ↦ ⟨p.1.1 * (p.2.1 i).1, mul_ne_zero p.1.2 (p.2.1 i).2⟩, by
          dsimp only
          have hcalc : p.1.1 * (p.2.1 0).1 + p.1.1 * (p.2.1 1).1 + p.1.1 * (p.2.1 2).1 =
              p.1.1 * ((p.2.1 0).1 + (p.2.1 1).1 + (p.2.1 2).1) := by ring
          rw [hcalc, p.2.2, mul_one]
          exact p.1.2⟩
      left_inv := fun u ↦ by
        ext i
        dsimp only
        rw [mul_inv_cancel_left₀ u.2]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
        ext i
        · dsimp only
          have hcalc : c * (v 0).1 + c * (v 1).1 + c * (v 2).1 =
              c * ((v 0).1 + (v 1).1 + (v 2).1) := by ring
          rw [hcalc, hv, mul_one]
        · dsimp only
          have hs : c * (v 0).1 + c * (v 1).1 + c * (v 2).1 = c := by
            have hcalc : c * (v 0).1 + c * (v 1).1 + c * (v 2).1 =
                c * ((v 0).1 + (v 1).1 + (v 2).1) := by ring
            rw [hcalc, hv, mul_one]
          rw [hs, inv_mul_cancel_left₀ hc] }
  let e : {a : Fin 4 → F //
      (Finset.univ.filter fun i ↦ a i = 0).card = 1 ∧ IsNMDSMatrix (ffHadamard (m := 2) a)} ≃
      Fin 4 × {u : Fin 3 → {x : F // x ≠ 0} // (u 0).1 + (u 1).1 + (u 2).1 ≠ 0} :=
    { toFun := fun a ↦
        let p := oneZeroEquiv ⟨a.1, a.2.1⟩
        ⟨p.1, ⟨p.2, by
          have ha_eq : insertZero4 p.1 p.2 = a.1 :=
            congrArg Subtype.val (oneZeroEquiv.left_inv ⟨a.1, a.2.1⟩)
          rw [← insertZero4_sum p.1 p.2, ha_eq]
          intro hsum0
          have hsum0' : (∑ j : Fin (2 ^ 2), a.1 j) = 0 := hsum0
          have hu : IsUnit (ffHadamard (m := 2) a.1) :=
            isUnit_of_ffHadamard_isNMDSMatrix (m := 2) le_rfl a.2.2
          have hsq : ffHadamard (m := 2) a.1 * ffHadamard (m := 2) a.1 = 0 := by
            rw [ffHadamard_sq (m := 2) a.1, hsum0']
            simp
          rcases hu with ⟨u, hu_eq⟩
          rw [← hu_eq] at hsq
          have h0 : (u : Matrix (Fin 4) (Fin 4) F) = 0 := by
            calc (u : Matrix (Fin 4) (Fin 4) F)
                = u.inv * (u * u) := by simp
              _ = u.inv * 0 := by rw [hsq]
              _ = 0 := Matrix.mul_zero _
          have h10 : (1 : Matrix (Fin 4) (Fin 4) F) = 0 := by
            rw [← u.inv_mul, h0, Matrix.mul_zero]
          exact zero_ne_one (congrFun (congrFun h10 0) 0).symm⟩⟩
      invFun := fun q ↦
        ⟨insertZero4 q.1 q.2.1, insertZero4_filter_card q.1 q.2.1, by
          refine isNMDSMatrix_ffHadamard4_one_zero ?_ (insertZero4_filter_card q.1 q.2.1)
          have hsum' : insertZero4 q.1 q.2.1 0 + insertZero4 q.1 q.2.1 1 +
              insertZero4 q.1 q.2.1 2 + insertZero4 q.1 q.2.1 3 =
              (q.2.1 0).1 + (q.2.1 1).1 + (q.2.1 2).1 := by
            calc insertZero4 q.1 q.2.1 0 + insertZero4 q.1 q.2.1 1 +
                  insertZero4 q.1 q.2.1 2 + insertZero4 q.1 q.2.1 3
                = ∑ i : Fin 4, insertZero4 q.1 q.2.1 i := by rw [Fin.sum_univ_four]
              _ = (q.2.1 0).1 + (q.2.1 1).1 + (q.2.1 2).1 := insertZero4_sum q.1 q.2.1
          rw [hsum']
          exact q.2.2⟩
      left_inv := fun a ↦ by
        ext i
        exact congrFun (congrArg Subtype.val (oneZeroEquiv.left_inv ⟨a.1, a.2.1⟩)) i
      right_inv := fun q ↦ by
        rcases q with ⟨k, ⟨u, hu⟩⟩
        dsimp only
        have hpair : oneZeroEquiv ⟨insertZero4 k u, insertZero4_filter_card k u⟩ = (k, u) :=
          oneZeroEquiv.right_inv (k, u)
        have h1 : (oneZeroEquiv ⟨insertZero4 k u, insertZero4_filter_card k u⟩).1 = k :=
          congrArg Prod.fst hpair
        have h2 : (oneZeroEquiv ⟨insertZero4 k u, insertZero4_filter_card k u⟩).2 = u :=
          congrArg Prod.snd hpair
        simp only [h1, h2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_congr scaleEquiv,
    Fintype.card_prod, card_nonzero_of_card_eq hr, card_sum_three_eq_one hr hr1, mul_assoc]

/-- **Corollary 5 (`\label{Coro_4circulant_counting}`)**:
The number of `4 × 4` circulant NMDS matrices `Matrix.rowCirculant a` over `𝔽_{2^r}` with
exactly one zero entry in `a` is `4(2^r - 1)^3`. -/
theorem card_rowCirculant4_one_zero_isNMDSMatrix [Fintype F] {r : ℕ}
    (hr : Fintype.card F = 2 ^ r) :
    Fintype.card {a : Fin 4 → F //
      (Finset.univ.filter fun i ↦ a i = 0).card = 1 ∧ IsNMDSMatrix (Matrix.rowCirculant a)} =
      4 * (2 ^ r - 1) ^ 3 := by
  let e : {a : Fin 4 → F //
      (Finset.univ.filter fun i ↦ a i = 0).card = 1 ∧ IsNMDSMatrix (Matrix.rowCirculant a)} ≃
      Fin 4 × (Fin 3 → {x : F // x ≠ 0}) :=
    { toFun := fun a ↦ oneZeroEquiv ⟨a.1, a.2.1⟩
      invFun := fun p ↦
        ⟨insertZero4 p.1 p.2, insertZero4_filter_card p.1 p.2,
          isNMDSMatrix_rowCirculant4_one_zero (insertZero4_filter_card p.1 p.2)⟩
      left_inv := fun a ↦ by
        ext i
        exact congrFun (congrArg Subtype.val (oneZeroEquiv.left_inv ⟨a.1, a.2.1⟩)) i
      right_inv := fun p ↦ oneZeroEquiv.right_inv p }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, card_nonzero_of_card_eq hr]

end Counting

/-! ### Type-I and Type-II circulant-like matrices (`Proposition 5`, `Theorem 5`) -/

omit [DecidableEq F] in
/-- **Lemma 10**:
Over a field of characteristic `2`, a Type-I circulant-like matrix `typeICirculantLike a v` of
order `n + 1` (`n ≥ 2`) with `a ∉ {0, 1}` is never involutory. -/
theorem not_isInvolutory_typeICirculantLike {n : ℕ} (hn : 2 ≤ n) (a : F) (v : Fin (n - 1) → F)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ¬ IsInvolutory (typeICirculantLike a v) := by
  intro hinv
  rw [isInvolutory_def] at hinv
  have h00 := congrFun (congrFun hinv 0) 0
  have hlen : (n - 1) + 1 = n := by omega
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_succ,
    typeICirculantLike_zero_zero, typeICirculantLike_zero_succ, typeICirculantLike_succ_zero,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen] at h00
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hchar : ((k + k : ℕ) : F) = 0 := by
      push_cast
      exact CharTwo.add_self_eq_zero (k : F)
    rw [hchar, add_zero] at h00
    have hsq : (a + 1) ^ 2 = 0 := by
      rw [add_pow_two, sq, h00, one_pow, CharTwo.two_eq_zero]
      simp [CharTwo.add_self_eq_zero]
    have ha1' : a + 1 = 0 := mul_self_eq_zero.mp (by rwa [sq] at hsq)
    exact ha1 (charTwo_eq_of_add_eq_zero ha1')
  · have hchar : ((2 * k + 1 : ℕ) : F) = 1 := by
      push_cast
      rw [CharTwo.two_eq_zero]
      simp
    rw [hchar] at h00
    have hsq : a * a = 0 := add_right_cancel (b := (1 : F)) (h00.trans (zero_add (1 : F)).symm)
    exact ha0 (mul_self_eq_zero.mp hsq)

/-- **Proposition 5**:
Over any field `F` of characteristic `2` (in particular every `𝔽_{2^r}`), there exist exactly two
`4 × 4` orthogonal Type-I circulant-like Near-MDS matrices, namely `typeICirculantLike 0 ![0, 1]`
and `typeICirculantLike 0 ![1, 0]`. -/
theorem existsUnique_two_orthogonal_typeICirculantLike4_isNMDSMatrix :
    let S := {M : Matrix (Fin 4) (Fin 4) F |
      (∃ a a₁ a₂ : F, M = typeICirculantLike a ![a₁, a₂]) ∧ M * Mᵀ = 1 ∧ IsNMDSMatrix M}
    S = {typeICirculantLike 0 ![0, 1], typeICirculantLike 0 ![1, 0]} ∧ S.ncard = 2 := by
  intro S
  let M₁ : Matrix (Fin 4) (Fin 4) F := typeICirculantLike 0 ![0, 1]
  let M₂ : Matrix (Fin 4) (Fin 4) F := typeICirculantLike 0 ![1, 0]
  have h1_orth : M₁ * M₁ᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      M₁, typeICirculantLike4_apply]
    fin_cases i <;> fin_cases j <;> simp [CharTwo.add_self_eq_zero]
  have h2_orth : M₂ * M₂ᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      M₂, typeICirculantLike4_apply]
    fin_cases i <;> fin_cases j <;> simp [CharTwo.add_self_eq_zero]
  let C : Matrix (Fin 4) (Fin 4) F := Matrix.rowCirculant (![0, 1, 1, 1] : Fin 4 → F)
  have hC_nmds : IsNMDSMatrix C := midori_skinny_nmds_witness.2
  let σ₁ : Equiv.Perm (Fin 4) :=
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let σ₂ : Equiv.Perm (Fin 4) :=
    { toFun := ![0, 3, 1, 2]
      invFun := ![0, 2, 3, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hM₁_perm : σ₁.permMatrix F * C * (1 : Equiv.Perm (Fin 4)).permMatrix F = M₁ := by
    ext i j
    rw [permMatrix_mul_permMatrix_apply]
    simp only [M₁, typeICirculantLike4_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hM₂_perm : σ₂.permMatrix F * C * (1 : Equiv.Perm (Fin 4)).permMatrix F = M₂ := by
    ext i j
    rw [permMatrix_mul_permMatrix_apply]
    simp only [M₂, typeICirculantLike4_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have h1_nmds : IsNMDSMatrix M₁ := by
    rw [← hM₁_perm, isNMDSMatrix_permMatrix_mul_permMatrix_iff]
    exact hC_nmds
  have h2_nmds : IsNMDSMatrix M₂ := by
    rw [← hM₂_perm, isNMDSMatrix_permMatrix_mul_permMatrix_iff]
    exact hC_nmds
  have hSet : S = {M₁, M₂} := by
    ext M
    simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, a₁, a₂, rfl⟩, horth, _⟩
      have h00 := congrFun (congrFun horth 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_succ, Fin.sum_univ_zero, typeICirculantLike4_apply] at h00
      change a * a + (1 * 1 + (1 * 1 + (1 * 1 + 0))) = 1 at h00
      have ha : a = 0 := by
        have hsq : a * a = 0 := by
          have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
          have hcalc : a * a + (1 * 1 + (1 * 1 + (1 * 1 + 0))) = a * a + 1 + (2 : F) := by ring
          rw [hcalc, h2, add_zero] at h00
          exact add_right_cancel (b := (1 : F)) (h00.trans (zero_add (1 : F)).symm)
        exact mul_self_eq_zero.mp hsq
      subst ha
      have h11 := congrFun (congrFun horth 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_succ, Fin.sum_univ_zero, typeICirculantLike4_apply] at h11
      change 1 * 1 + (1 * 1 + (a₁ * a₁ + (a₂ * a₂ + 0))) = 1 at h11
      have hsum1 : a₁ + a₂ = 1 := by
        have hsq : (a₁ + a₂ + 1) * (a₁ + a₂ + 1) = 0 := by
          have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
          calc (a₁ + a₂ + 1) * (a₁ + a₂ + 1)
              = (1 * 1 + (1 * 1 + (a₁ * a₁ + (a₂ * a₂ + 0)))) + 1 +
                  (2 : F) * (a₁ * a₂ + a₁ + a₂ - 1) := by ring
            _ = 1 + 1 + 0 * (a₁ * a₂ + a₁ + a₂ - 1) := by rw [h11, h2]
            _ = 0 := by rw [CharTwo.add_self_eq_zero, zero_mul, add_zero]
        exact charTwo_eq_of_add_eq_zero (mul_self_eq_zero.mp hsq)
      have h12 := congrFun (congrFun horth 1) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, typeICirculantLike4_apply,
        Fin.reduceEq, ↓reduceIte] at h12
      change 1 * 1 + (1 * a₂ + (a₁ * 1 + (a₂ * a₁ + 0))) = 0 at h12
      have hprod : (a₁ + 1) * (a₂ + 1) = 0 := by
        calc (a₁ + 1) * (a₂ + 1)
            = 1 * 1 + (1 * a₂ + (a₁ * 1 + (a₂ * a₁ + 0))) := by ring
          _ = 0 := h12
      rcases mul_eq_zero.mp hprod with ha₁ | ha₂
      · right
        have ha₁_eq : a₁ = 1 := charTwo_eq_of_add_eq_zero ha₁
        have ha₂_eq : a₂ = 0 := by
          rw [ha₁_eq] at hsum1
          exact (charTwo_add_cancel_left 1 a₂).symm.trans (by rw [hsum1, CharTwo.add_self_eq_zero])
        subst ha₁_eq ha₂_eq
        rfl
      · left
        have ha₂_eq : a₂ = 1 := charTwo_eq_of_add_eq_zero ha₂
        have ha₁_eq : a₁ = 0 := by
          rw [ha₂_eq] at hsum1
          exact (charTwo_add_cancel_right a₁ 1).symm.trans (by rw [hsum1, CharTwo.add_self_eq_zero])
        subst ha₁_eq ha₂_eq
        rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, 0, 1, rfl⟩, h1_orth, h1_nmds⟩
      · exact ⟨⟨0, 1, 0, rfl⟩, h2_orth, h2_nmds⟩
  have hne : M₁ ≠ M₂ := by
    intro h
    have h12 := congrFun (congrFun h 1) 2
    simp only [M₁, M₂, typeICirculantLike4_apply] at h12
    change (0 : F) = 1 at h12
    exact zero_ne_one h12
  refine ⟨hSet, ?_⟩
  rw [hSet, Set.ncard_pair hne]

/-! ### Non-NMDS property of even-block Type-II circulant-like matrices (`Th_TypeII_NMDS`) -/

omit [DecidableEq F] in
private lemma rowCirculant_sq_odd_zero {d : ℕ} (hd : 1 ≤ d) (a : Fin (2 * d) → F)
    (k₀ : Fin (2 * d)) (hk₀ : k₀.1 % 2 = 1) :
    ((Matrix.rowCirculant a) ^ 2) k₀ ⟨0, by omega⟩ = 0 := by
  have : NeZero (2 * d) := ⟨by omega⟩
  rw [sq, Matrix.mul_apply]
  simp only [Matrix.rowCirculant_apply]
  let inv : Fin (2 * d) → Fin (2 * d) := fun k ↦ k₀ - k
  have hinv_invol : ∀ k, inv (inv k) = k := fun k ↦ sub_sub_cancel k₀ k
  have hinv_ne : ∀ k, inv k ≠ k := by
    intro k hk
    have hsum : k + k = k₀ := (sub_eq_iff_eq_add.mp hk).symm
    have hval : (k.1 + k.1) % (2 * d) = k₀.1 := by
      have hv := congrArg Fin.val hsum
      simpa [Fin.val_add] using hv
    have heven : ((k.1 + k.1) % (2 * d)) % 2 = 0 := by
      have h2 : (k.1 + k.1) % 2 = 0 := by omega
      rw [Nat.mod_mod_of_dvd _ ⟨d, rfl⟩]
      exact h2
    omega
  have hterm : ∀ k, a (inv k - k₀) * a (0 - inv k) = a (k - k₀) * a (0 - k) := by
    intro k
    have h1 : inv k - k₀ = 0 - k := by
      rw [zero_sub]
      exact sub_sub_cancel_left k₀ k
    have h2 : 0 - inv k = k - k₀ := by
      rw [zero_sub]
      exact neg_sub k₀ k
    rw [h1, h2, mul_comm]
  exact Finset.sum_involution (fun k _ ↦ inv k)
    (fun k _ ↦ by
      change a (k - k₀) * a (0 - k) + a (inv k - k₀) * a (0 - inv k) = 0
      rw [hterm, CharTwo.add_self_eq_zero])
    (fun k _ _ ↦ hinv_ne k)
    (fun k _ ↦ Finset.mem_univ _)
    (fun k _ ↦ hinv_invol k)

omit [DecidableEq F] in
private lemma rowCirculant_cube_add_col_zero {d : ℕ} (hd : 1 ≤ d) (a : Fin (2 * d) → F) :
    let A := Matrix.rowCirculant a
    let w : Fin d → F := fun s ↦ (A ^ 2) ⟨2 * s.1, by omega⟩ ⟨0, by omega⟩ +
      if s.1 = 0 then 1 else 0
    ∀ x : Fin (2 * d), (A ^ 3 + A) x ⟨0, by omega⟩ =
      ∑ s : Fin d, w s * A x ⟨2 * s.1, by omega⟩ := by
  have : NeZero (2 * d) := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  intro A w x
  have hcube : (A ^ 3) x 0 = ∑ k : Fin (2 * d), A x k * (A ^ 2) k 0 := by
    have h3 : A ^ 3 = A * A ^ 2 := by rw [pow_succ']
    rw [h3, Matrix.mul_apply]
  let e : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
    { toFun := fun z ↦ match z with
        | Sum.inl s => ⟨2 * s.1, by omega⟩
        | Sum.inr s => ⟨2 * s.1 + 1, by omega⟩
      invFun := fun k ↦ if h : k.1 % 2 = 0
        then Sum.inl ⟨k.1 / 2, by omega⟩
        else Sum.inr ⟨k.1 / 2, by omega⟩
      left_inv := fun z ↦ by
        rcases z with s | s
        · dsimp only
          split_ifs with h
          · congr 1
            ext
            dsimp only
            omega
          · exfalso
            omega
        · dsimp only
          split_ifs with h
          · exfalso
            omega
          · congr 1
            ext
            dsimp only
            omega
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with h <;> (ext; dsimp only; omega) }
  have hsplit : ∑ k : Fin (2 * d), A x k * (A ^ 2) k 0 =
      (∑ s : Fin d, A x ⟨2 * s.1, by omega⟩ * (A ^ 2) ⟨2 * s.1, by omega⟩ 0) +
        (∑ s : Fin d, A x ⟨2 * s.1 + 1, by omega⟩ * (A ^ 2) ⟨2 * s.1 + 1, by omega⟩ 0) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  have hodd_zero :
      (∑ s : Fin d, A x ⟨2 * s.1 + 1, by omega⟩ * (A ^ 2) ⟨2 * s.1 + 1, by omega⟩ 0) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hsq0 : ((Matrix.rowCirculant a) ^ 2) ⟨2 * s.1 + 1, by omega⟩ ⟨0, by omega⟩ = 0 :=
      rowCirculant_sq_odd_zero hd a ⟨2 * s.1 + 1, by omega⟩ (by dsimp only; omega)
    change A x ⟨2 * s.1 + 1, by omega⟩ *
      ((Matrix.rowCirculant a) ^ 2) ⟨2 * s.1 + 1, by omega⟩ ⟨0, by omega⟩ = 0
    rw [hsq0, mul_zero]
  have hAx0 : A x 0 =
      ∑ s : Fin d, (if s.1 = 0 then (1 : F) else 0) * A x ⟨2 * s.1, by omega⟩ := by
    rw [Finset.sum_eq_single (0 : Fin d)]
    · simp
    · intro s _ hs
      have hs0 : s.1 ≠ 0 := fun h ↦ hs (Fin.ext h)
      simp [hs0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  calc (A ^ 3 + A) x ⟨0, by omega⟩ = (A ^ 3) x 0 + A x 0 := rfl
    _ = (∑ s : Fin d, A x ⟨2 * s.1, by omega⟩ * (A ^ 2) ⟨2 * s.1, by omega⟩ 0) +
          ∑ s : Fin d, (if s.1 = 0 then (1 : F) else 0) * A x ⟨2 * s.1, by omega⟩ := by
        rw [hcube, hsplit, hodd_zero, add_zero, hAx0]
    _ = ∑ s : Fin d, (A x ⟨2 * s.1, by omega⟩ * (A ^ 2) ⟨2 * s.1, by omega⟩ 0 +
          (if s.1 = 0 then (1 : F) else 0) * A x ⟨2 * s.1, by omega⟩) :=
        Finset.sum_add_distrib.symm
    _ = ∑ s : Fin d, w s * A x ⟨2 * s.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [w]
        calc A x ⟨2 * s.1, by omega⟩ * (A ^ 2) ⟨2 * s.1, by omega⟩ 0 +
              (if s.1 = 0 then (1 : F) else 0) * A x ⟨2 * s.1, by omega⟩
            = (A ^ 2) ⟨2 * s.1, by omega⟩ ⟨0, by omega⟩ * A x ⟨2 * s.1, by omega⟩ +
                (if s.1 = 0 then (1 : F) else 0) * A x ⟨2 * s.1, by omega⟩ := by
              rw [mul_comm (A x _)]
              rfl
          _ = ((A ^ 2) ⟨2 * s.1, by omega⟩ ⟨0, by omega⟩ + if s.1 = 0 then 1 else 0) *
                A x ⟨2 * s.1, by omega⟩ := (add_mul _ _ _).symm

/-- **Theorem 5 (`\label{Th_TypeII_NMDS}`, repaired for even `n = 2d ≥ 4`, `d ≥ 2`)**:
Over a field of characteristic `2`, no `2n × 2n` Type-II circulant-like matrix
`typeIICirculantLike a` with even `n = 2d ≥ 4` is an NMDS matrix. -/
theorem not_isNMDSMatrix_typeIICirculantLike_of_even {d : ℕ} (hd : 2 ≤ d)
    (a : Fin (2 * d) → F) :
    ¬ IsNMDSMatrix (typeIICirculantLike a) := by
  have : NeZero (2 * d) := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  intro hNMDS
  set A := Matrix.rowCirculant a
  set M := typeIICirculantLike a
  let r : Fin (d + 2) → Fin (2 * (2 * d)) :=
    fun i ↦ doubleEquiv (2 * d) (Sum.inr ⟨i.1, by omega⟩)
  let c : Fin (d + 1) → Fin (2 * (2 * d)) :=
    Fin.cases (doubleEquiv (2 * d) (Sum.inl 0))
      (fun s : Fin d ↦ doubleEquiv (2 * d) (Sum.inr ⟨2 * s.1, by omega⟩))
  have hr : Function.Injective r := fun _ _ hij ↦ Fin.ext <|
    congrArg (fun x : Fin (2 * d) ⊕ Fin (2 * d) ↦ match x with | Sum.inl _ => 0 | Sum.inr k => k.1)
      ((doubleEquiv (2 * d)).injective hij)
  have hc : Function.Injective c := by
    intro i j hij
    dsimp only [c] at hij
    revert hij
    refine Fin.cases ?_ (fun s₁ ↦ ?_) i <;> refine Fin.cases ?_ (fun s₂ ↦ ?_) j <;> intro hij
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ] at hij
      cases (doubleEquiv (2 * d)).injective hij
    · simp only [Fin.cases_zero, Fin.cases_succ] at hij
      cases (doubleEquiv (2 * d)).injective hij
    · simp only [Fin.cases_succ] at hij
      have h1 := congrArg (Sum.elim (fun _ : Fin (2 * d) ↦ (0 : Fin (2 * d))) id)
        ((doubleEquiv (2 * d)).injective hij)
      have h2 : 2 * s₁.1 = 2 * s₂.1 := congrArg Fin.val h1
      exact congrArg Fin.succ (Fin.ext (by omega))
  let w : Fin d → F := fun s ↦ (A ^ 2) ⟨2 * s.1, by omega⟩ ⟨0, by omega⟩ +
    if s.1 = 0 then 1 else 0
  have hcol_dep : (M.submatrix r c).col 0 = ∑ s : Fin d, w s • (M.submatrix r c).col s.succ := by
    ext i
    simp only [Matrix.col_apply, Matrix.submatrix_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, r, c, Fin.cases_zero, Fin.cases_succ, M]
    have hM0 : typeIICirculantLike a (doubleEquiv (2 * d) (Sum.inr ⟨i.1, by omega⟩))
        (doubleEquiv (2 * d) (Sum.inl 0)) = (A ^ 3 + A) ⟨i.1, by omega⟩ ⟨0, by omega⟩ := by
      have hsub := congrFun (congrFun (typeIICirculantLike_submatrix a)
        (Sum.inr ⟨i.1, by omega⟩)) (Sum.inl 0)
      simpa [Matrix.submatrix_apply, A] using hsub
    have hMs : ∀ s : Fin d,
        typeIICirculantLike a (doubleEquiv (2 * d) (Sum.inr ⟨i.1, by omega⟩))
          (doubleEquiv (2 * d) (Sum.inr ⟨2 * s.1, by omega⟩)) =
        A ⟨i.1, by omega⟩ ⟨2 * s.1, by omega⟩ := by
      intro s
      have hsub := congrFun (congrFun (typeIICirculantLike_submatrix a)
        (Sum.inr ⟨i.1, by omega⟩)) (Sum.inr ⟨2 * s.1, by omega⟩)
      simpa [Matrix.submatrix_apply, A] using hsub
    rw [hM0]
    simp_rw [hMs]
    exact rowCirculant_cube_add_col_zero (by omega) a ⟨i.1, by omega⟩
  obtain ⟨_, hsub⟩ :=
    (isNMDSMatrix_iff_forall_submatrix (by omega : 2 ≤ 2 * (2 * d)) M).mp hNMDS
  obtain ⟨r', _, hunit⟩ := hsub.1 (d + 1) (by omega) (by omega) r c hr hc
  have hli_sub : LinearIndependent F ((M.submatrix r c).submatrix r' id).col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr hunit
  have hcol_eq : ((M.submatrix r c).submatrix r' id).col =
      (LinearMap.funLeft F F r') ∘ (M.submatrix r c).col := by
    ext j i
    rfl
  rw [hcol_eq] at hli_sub
  have hli : LinearIndependent F (M.submatrix r c).col :=
    hli_sub.of_comp (LinearMap.funLeft F F r')
  rw [Fintype.linearIndependent_iff] at hli
  let coeff : Fin (d + 1) → F := Fin.cases 1 w
  have hsum0 : ∑ j : Fin (d + 1), coeff j • (M.submatrix r c).col j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [coeff, Fin.cases_zero, Fin.cases_succ, one_smul, hcol_dep]
    ext i
    exact CharTwo.add_self_eq_zero _
  have h0 := hli coeff hsum0 0
  simp [coeff] at h0

end NearMDS

end Papers.arxiv_2310_00090
