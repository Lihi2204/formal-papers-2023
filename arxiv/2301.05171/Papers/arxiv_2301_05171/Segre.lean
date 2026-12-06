module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick J. Browne, Steven T. Dougherty, and Padraig Ó Catháin,
"Segre's theorem on ovals in Desarguesian projective planes", arXiv:2301.05171,
https://arxiv.org/abs/2301.05171 (Irish Math. Soc. Bull. 91 (2023) 37-47,
DOI: 10.33232/bims.0091.37.47). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.Desargues
public import PaperLib.Combinatorics.Configuration.Oval
public import Papers.arxiv_2301_05171.Conics

import Mathlib.FieldTheory.Finite.Basic

/-!
# The Lemma of the Tangents and Segre's Theorem (`arXiv:2301.05171`, Section 3)

Formalization of Section 3 of Patrick J. Browne, Steven T. Dougherty, and Padraig Ó Catháin,
*Segre's theorem on ovals in Desarguesian projective planes* (`arXiv:2301.05171`,
`Segre.tex`, lines 335–457), under standard Lean axioms:
the standard-frame tangent pencils and Segre's tangent-product identity `k₁ k₂ k₃ = -1`, the
Lemma of the Tangents on perspective vertex and tangent triangles in odd order, Segre's theorem
that every `(q + 1)`-oval in `PG₂(𝔽_q)` of odd order is a smooth conic, and the projective
equivalence of all smooth conics in `PG₂(𝔽_q)` over any finite field.

## Main declarations

- **Standard-frame tangent pencils & linear substitution bridge** (`Papers.«arxiv-2301.05171»`):
  `tangentPencil₁`, `tangentPencil₂`, `tangentPencil₃` (with `*_def`, incidence, injectivity,
  and pencil characterization lemmas), `projectiveZeroSet_linearSubst`.
- **Segre's relation & the Lemma of the Tangents** (`Papers.«arxiv-2301.05171»`):
  `segre_tangent_product_eq_neg_one`, `lemma_of_tangents`, `lemma_of_tangents_exists`,
  `segre_tangents_zmodFive_counterexample`, `lemma_of_tangents_small_oval_zmodFive_counterexample`.
- **Segre's theorem & projective equivalence of conics** (`Papers.«arxiv-2301.05171»`):
  `segre_theorem_normalized`, `segre_theorem_projectively_equivalent`, `segre_theorem`,
  `segre_theorem_of_ringChar_ne_two`, `segre_theorem_degree_two_eq`,
  `segre_theorem_conics_equiv_segreConic`, `all_smooth_conics_projectively_equivalent`.
- **Concrete witnesses** (`Papers.«arxiv-2301.05171»`):
  `stdFrameOval_zmodThree_eq_segreConic`, `segreConic_zmodFive_witness`,
  `all_smooth_conics_zmodTwo_witness`.

## Source correspondence

- §3, standard-frame pencils & Eq. (2) (`Segre.tex`, lines 354–394):
  `tangentPencil₁`, `tangentPencil₂`, `tangentPencil₃`, `existsUnique_eq_tangentPencil₁`,
  `existsUnique_eq_tangentPencil₂`, `existsUnique_eq_tangentPencil₃`,
  `segre_tangent_product_eq_neg_one`.
- §3, Lemma 15 (`Segre.tex`, lines 346–397):
  `lemma_of_tangents`, `lemma_of_tangents_exists`, `segre_tangents_zmodFive_counterexample`,
  `lemma_of_tangents_small_oval_zmodFive_counterexample`.
- §3, Theorem 16 (`Segre.tex`, lines 401–449):
  `segre_theorem_normalized`, `segre_theorem_projectively_equivalent`, `segre_theorem`,
  `segre_theorem_of_ringChar_ne_two`, `segre_theorem_degree_two_eq`.
- §3, Remark 17 (`Segre.tex`, lines 451–456):
  `segre_theorem_conics_equiv_segreConic`, `all_smooth_conics_projectively_equivalent`.
-/

public section

namespace Papers.arxiv_2301_05171

open Configuration Configuration.ofField
open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Parity helpers, coordinate transforms, and standard tangent pencils -/

section TangentPencils

private lemma dotProduct_fin3 {K : Type*} [CommSemiring K] (u v : Fin 3 → K) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma det_rows_fin3 {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    Matrix.det (Matrix.of ![u, v, w]) = u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
      u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

private lemma mem_mk_iff_dot3 {K : Type*} [Field K] {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk K u hu ∈ Projectivization.mk K v hv ↔
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
  rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3]

private lemma odd_card_iff_ringChar_ne_two {K : Type*} [Field K] [Finite K] :
    Odd (Nat.card K) ↔ ringChar K ≠ 2 := by
  cases nonempty_fintype K
  rw [Nat.card_eq_fintype_card, Nat.odd_iff, ← Nat.mod_two_ne_zero]
  exact (not_congr FiniteField.even_card_iff_char_two).symm

private lemma two_ne_zero_of_odd_card {K : Type*} [Field K] [Finite K]
    (hodd : Odd (Nat.card K)) : (2 : K) ≠ 0 := by
  intro h2
  have hdvd : ringChar K ∣ 2 := ringChar.dvd (by simpa using h2)
  have hne0 : ringChar K ≠ 0 := fun h0 ↦ by simp [h0] at hdvd
  have hprime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hne0
  exact odd_card_iff_ringChar_ne_two.mp hodd
    (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hprime.ne_one)

private lemma three_le_card_of_odd_card {K : Type*} [Field K] [Finite K]
    (hodd : Odd (Nat.card K)) : 3 ≤ Nat.card K := by
  cases nonempty_fintype K
  have h1 : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma exists_collineation_stdBasis_eq {K : Type*} [Field K]
    {p₁ p₂ p₃ : ℙ K (Fin 3 → K)} (ht : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) K,
      (collineationOfMatrix A).pointEquiv
          (Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)) = p₁ ∧
      (collineationOfMatrix A).pointEquiv
          (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)) = p₂ ∧
      (collineationOfMatrix A).pointEquiv
          (Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)) = p₃ := by
  induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
  induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
  induction p₃ using Projectivization.ind with | h v₃ hv₃ =>
  have hdetT : Matrix.det (Matrix.of ![v₁, v₂, v₃])ᵀ ≠ 0 := by
    rw [Matrix.det_transpose]; exact (isTriangle_mk_iff_det_ne_zero hv₁ hv₂ hv₃).mp ht
  let A := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![v₁, v₂, v₃])ᵀ hdetT
  refine ⟨A, ?_, ?_, ?_⟩ <;>
    · rw [collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by ext i; simp [A, Matrix.mulVec]⟩

private lemma collineationOfMatrix_mul_pointEquiv {K : Type*} [Field K]
    (A B : Matrix.GeneralLinearGroup (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    (collineationOfMatrix (A * B)).pointEquiv p =
      (collineationOfMatrix A).pointEquiv ((collineationOfMatrix B).pointEquiv p) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [collineationOfMatrix_pointEquiv_mk, collineationOfMatrix_pointEquiv_mk,
    collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by simp [Matrix.mulVec_mulVec]⟩

private lemma collineationOfMatrix_inv_pointEquiv {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    (collineationOfMatrix A⁻¹).pointEquiv p = (collineationOfMatrix A).pointEquiv.symm p := by
  induction p using Projectivization.ind with | h _ _ => rfl

/-- Applying an invertible linear substitution `A⁻¹` to a homogeneous polynomial `F` transforms its
projective zero set by the image under `collineationOfMatrix A`. -/
theorem projectiveZeroSet_linearSubst {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 3) K) {F : MvPolynomial (Fin 3) K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    (MvPolynomial.linearSubst (A⁻¹).val F).projectiveZeroSet K =
      (collineationOfMatrix A).pointEquiv '' F.projectiveZeroSet K := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  have hmem : Projectivization.mk K v hv ∈
      (collineationOfMatrix A).pointEquiv '' F.projectiveZeroSet K ↔
      (collineationOfMatrix A).pointEquiv.symm (Projectivization.mk K v hv) ∈
        F.projectiveZeroSet K :=
    ⟨fun ⟨_, hq, hEq⟩ ↦ by rwa [← hEq, Equiv.symm_apply_apply],
      fun hq ↦ ⟨_, hq, Equiv.apply_symm_apply _ _⟩⟩
  rw [hmem, (hF.linearSubst (A⁻¹).val).mem_projectiveZeroSet_mk_iff hv,
    collineationOfMatrix_pointEquiv_symm_mk, hF.mem_projectiveZeroSet_mk_iff,
    MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_linearSubst]

/-- The line `x₁ = α x₂` (i.e. `![0, 1, -α]`) through `[1 : 0 : 0]` in `PG₂(K)`. -/
def tangentPencil₁ {K : Type*} [Field K] (α : K) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, -α] (by intro h; simpa using congr_fun h 1)
private lemma tangentPencil₁_def {K : Type*} [Field K] (α : K) :
    tangentPencil₁ α =
      Projectivization.mk K ![0, 1, -α] (by intro h; simpa using congr_fun h 1) := rfl

/-- The line `x₂ = α x₀` (i.e. `![-α, 0, 1]`) through `[0 : 1 : 0]` in `PG₂(K)`. -/
def tangentPencil₂ {K : Type*} [Field K] (α : K) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![-α, 0, 1] (by intro h; simpa using congr_fun h 2)
private lemma tangentPencil₂_def {K : Type*} [Field K] (α : K) :
    tangentPencil₂ α =
      Projectivization.mk K ![-α, 0, 1] (by intro h; simpa using congr_fun h 2) := rfl

/-- The line `x₀ = α x₁` (i.e. `![1, -α, 0]`) through `[0 : 0 : 1]` in `PG₂(K)`. -/
def tangentPencil₃ {K : Type*} [Field K] (α : K) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, -α, 0] (by intro h; simpa using congr_fun h 0)
private lemma tangentPencil₃_def {K : Type*} [Field K] (α : K) :
    tangentPencil₃ α =
      Projectivization.mk K ![1, -α, 0] (by intro h; simpa using congr_fun h 0) := rfl

@[simp, grind =] lemma mem_tangentPencil₁_iff {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0)
    (α : K) : Projectivization.mk K v hv ∈ tangentPencil₁ α ↔ v 1 = α * v 2 := by
  rw [tangentPencil₁_def, mem_mk_iff_dot3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_zero, mul_one, zero_add, mul_neg]
  rw [← sub_eq_add_neg, sub_eq_zero, mul_comm]

@[simp, grind =] lemma mem_tangentPencil₂_iff {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0)
    (α : K) : Projectivization.mk K v hv ∈ tangentPencil₂ α ↔ v 2 = α * v 0 := by
  rw [tangentPencil₂_def, mem_mk_iff_dot3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_zero, mul_one, add_zero, mul_neg]
  rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, mul_comm]

@[simp, grind =] lemma mem_tangentPencil₃_iff {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0)
    (α : K) : Projectivization.mk K v hv ∈ tangentPencil₃ α ↔ v 0 = α * v 1 := by
  rw [tangentPencil₃_def, mem_mk_iff_dot3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_zero, mul_one, add_zero, mul_neg]
  rw [← sub_eq_add_neg, sub_eq_zero, mul_comm]

@[simp, grind =] lemma tangentPencil₁_inj {K : Type*} [Field K] {α β : K} :
    tangentPencil₁ α = tangentPencil₁ β ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [tangentPencil₁_def, tangentPencil₁_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hc1 : c = 1 := by simpa using congr_fun hc 1
  have hc2 : c * -β = -α := by simpa using congr_fun hc 2
  rw [hc1, one_mul, neg_inj] at hc2; exact hc2.symm

@[simp, grind =] lemma tangentPencil₂_inj {K : Type*} [Field K] {α β : K} :
    tangentPencil₂ α = tangentPencil₂ β ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [tangentPencil₂_def, tangentPencil₂_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hc2 : c = 1 := by simpa using congr_fun hc 2
  have hc0 : c * -β = -α := by simpa using congr_fun hc 0
  rw [hc2, one_mul, neg_inj] at hc0; exact hc0.symm

@[simp, grind =] lemma tangentPencil₃_inj {K : Type*} [Field K] {α β : K} :
    tangentPencil₃ α = tangentPencil₃ β ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [tangentPencil₃_def, tangentPencil₃_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hc0 : c = 1 := by simpa using congr_fun hc 0
  have hc1 : c * -β = -α := by simpa using congr_fun hc 1
  rw [hc0, one_mul, neg_inj] at hc1; exact hc1.symm

/-- Every projective line through `[1 : 0 : 0]` not containing `[0 : 1 : 0]` equals
`tangentPencil₁ α` for a unique slope `α : K`. -/
theorem existsUnique_eq_tangentPencil₁ {K : Type*} [Field K] {l : ℙ K (Fin 3 → K)}
    (h₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ l)
    (h₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∉ l) :
    ∃! α : K, l = tangentPencil₁ α := by
  induction l using Projectivization.ind with | h w hw =>
  rw [mem_mk_iff_dot3] at h₀ h₁
  have hw0 : w 0 = 0 := by simpa using h₀
  have hw1 : w 1 ≠ 0 := by simpa using h₁
  have hEq : Projectivization.mk K w hw = tangentPencil₁ (-w 2 / w 1) := by
    rw [tangentPencil₁_def, Projectivization.mk_eq_mk_iff']
    refine ⟨w 1, ?_⟩
    ext i; fin_cases i
    · simp [hw0]
    · simp
    · simp only [Fin.reduceFinMk, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul, neg_div, neg_neg]
      exact mul_div_cancel₀ (w 2) hw1
  exact ⟨-w 2 / w 1, hEq, fun β hβ ↦ tangentPencil₁_inj.mp (hβ.symm.trans hEq)⟩

/-- Every projective line through `[0 : 1 : 0]` not containing `[0 : 0 : 1]` equals
`tangentPencil₂ α` for a unique slope `α : K`. -/
theorem existsUnique_eq_tangentPencil₂ {K : Type*} [Field K] {l : ℙ K (Fin 3 → K)}
    (h₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ l)
    (h₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∉ l) :
    ∃! α : K, l = tangentPencil₂ α := by
  induction l using Projectivization.ind with | h w hw =>
  rw [mem_mk_iff_dot3] at h₁ h₂
  have hw1 : w 1 = 0 := by simpa using h₁
  have hw2 : w 2 ≠ 0 := by simpa using h₂
  have hEq : Projectivization.mk K w hw = tangentPencil₂ (-w 0 / w 2) := by
    rw [tangentPencil₂_def, Projectivization.mk_eq_mk_iff']
    refine ⟨w 2, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        neg_div, neg_neg]
      exact mul_div_cancel₀ (w 0) hw2
    · simp [hw1]
    · simp
  exact ⟨-w 0 / w 2, hEq, fun β hβ ↦ tangentPencil₂_inj.mp (hβ.symm.trans hEq)⟩

/-- Every projective line through `[0 : 0 : 1]` not containing `[1 : 0 : 0]` equals
`tangentPencil₃ α` for a unique slope `α : K`. -/
theorem existsUnique_eq_tangentPencil₃ {K : Type*} [Field K] {l : ℙ K (Fin 3 → K)}
    (h₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ l)
    (h₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∉ l) :
    ∃! α : K, l = tangentPencil₃ α := by
  induction l using Projectivization.ind with | h w hw =>
  rw [mem_mk_iff_dot3] at h₂ h₀
  have hw2 : w 2 = 0 := by simpa using h₂
  have hw0 : w 0 ≠ 0 := by simpa using h₀
  have hEq : Projectivization.mk K w hw = tangentPencil₃ (-w 1 / w 0) := by
    rw [tangentPencil₃_def, Projectivization.mk_eq_mk_iff']
    refine ⟨w 0, ?_⟩
    ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul,
        neg_div, neg_neg]
      exact mul_div_cancel₀ (w 1) hw0
    · simp [hw2]
  exact ⟨-w 1 / w 0, hEq, fun β hβ ↦ tangentPencil₃_inj.mp (hβ.symm.trans hEq)⟩

end TangentPencils

/-! ### 2. Segre's tangent-product relation and the Lemma of the Tangents -/

section LemmaOfTangents

private lemma oval_coords_ne_zero {K : Type*} [Field K] {O : Set (ℙ K (Fin 3 → K))}
    (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (he₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ O)
    {v : Fin 3 → K} (hv : v ≠ 0) (hc : Projectivization.mk K v hv ∈ O)
    (h₀ : Projectivization.mk K v hv ≠ Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp))
    (h₁ : Projectivization.mk K v hv ≠ Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp))
    (h₂ : Projectivization.mk K v hv ≠ Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)) :
    v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 := by
  let _ := ofField.projectivePlane K
  have htri := isTriangle_stdBasis K
  refine ⟨fun hv0 ↦ ?_, fun hv1 ↦ ?_, fun hv2 ↦ ?_⟩
  · rcases hO (Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)) _ hc _ he₁ _ he₂
      ((mem_mk_iff_dot3 hv _).mpr (by simp [hv0])) ((mem_mk_iff_dot3 _ _).mpr (by simp))
      ((mem_mk_iff_dot3 _ _).mpr (by simp)) with h | h | h
    · exact h₁ h
    · exact h₂ h
    · exact htri.ne₂₃ h
  · rcases hO (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)) _ hc _ he₀ _ he₂
      ((mem_mk_iff_dot3 hv _).mpr (by simp [hv1])) ((mem_mk_iff_dot3 _ _).mpr (by simp))
      ((mem_mk_iff_dot3 _ _).mpr (by simp)) with h | h | h
    · exact h₀ h
    · exact h₂ h
    · exact htri.ne₁₃ h
  · rcases hO (Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)) _ hc _ he₀ _ he₁
      ((mem_mk_iff_dot3 hv _).mpr (by simp [hv2])) ((mem_mk_iff_dot3 _ _).mpr (by simp))
      ((mem_mk_iff_dot3 _ _).mpr (by simp)) with h | h | h
    · exact h₀ h
    · exact h₁ h
    · exact htri.ne₁₂ h

private lemma prod_pencil_eq_prod_erase {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1)
    {e eInf eZero : ℙ K (Fin 3 → K)} (he : e ∈ O) {s : Finset (ℙ K (Fin 3 → K))}
    (hs_iff : ∀ c, c ∈ s ↔ c ∈ O ∧ c ≠ e ∧ c ≠ eInf ∧ c ≠ eZero)
    (L : K → ℙ K (Fin 3 → K)) (hLinj : Function.Injective L)
    (hLe : ∀ α, e ∈ L α) (hLinf : ∀ α, eInf ∉ L α) (hLzero : ∀ α, eZero ∈ L α ↔ α = 0)
    {k : K} (hk : k ≠ 0) (ht : IsTangentLine O (L k))
    (g : (c : ℙ K (Fin 3 → K)) → c ∈ s → Kˣ)
    (hg : ∀ c (hc : c ∈ s), c ∈ L (g c hc : K)) :
    ∏ c ∈ s.attach, g c.1 c.2 = ∏ x ∈ Finset.univ.erase (Units.mk0 k hk), x := by
  classical
  let _ := ofField.projectivePlane K
  have hcard' : O.ncard = ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) + 1 :=
    ofField.order_eq_card K ▸ hcard
  refine Finset.prod_bij (fun c _ ↦ g c.1 c.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨c, hc⟩ _
    rw [Finset.mem_erase]
    refine ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
    have hcS := (hs_iff c).mp hc
    have hclk : c ∈ L k := by
      have hval : (g c hc : K) = k := congrArg Units.val hEq
      rw [← hval]; exact hg c hc
    exact hcS.2.1 ((isTangentLine_of_mem_iff he (hLe k)).mp ht c hcS.1 hclk)
  · intro ⟨c₁, hc₁⟩ _ ⟨c₂, hc₂⟩ _ hEq
    apply Subtype.ext
    have hc₁S := (hs_iff c₁).mp hc₁
    have hc₂S := (hs_iff c₂).mp hc₂
    have hc₂L : c₂ ∈ L (g c₁ hc₁ : K) := by rw [hEq]; exact hg c₂ hc₂
    rcases hO (L (g c₁ hc₁ : K)) e he c₁ hc₁S.1 c₂ hc₂S.1 (hLe _) (hg c₁ hc₁) hc₂L with
      h | h | h
    · exact absurd h.symm hc₁S.2.1
    · exact absurd h.symm hc₂S.2.1
    · exact h
  · intro u hu
    rw [Finset.mem_erase] at hu
    have huk : (u : K) ≠ k := fun h ↦ hu.1 (Units.ext h)
    have hntan : ¬ IsTangentLine O (L (u : K)) := fun htan ↦ huk <| hLinj <|
      (ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
        (L := ℙ K (Fin 3 → K)) hO hcard' he).unique ⟨hLe (u : K), htan⟩ ⟨hLe k, ht⟩
    obtain ⟨c, ⟨hcO, hce, hcl⟩, _⟩ :=
      ProjectivePlane.existsUnique_secant_point_of_ne_tangent hO he (hLe (u : K)) hntan
    have hcInf : c ≠ eInf := fun h ↦ hLinf (u : K) (h ▸ hcl)
    have hcZero : c ≠ eZero := fun h ↦ u.ne_zero ((hLzero (u : K)).mp (h ▸ hcl))
    have hcs : c ∈ s := (hs_iff c).mpr ⟨hcO, hce, hcInf, hcZero⟩
    refine ⟨⟨c, hcs⟩, Finset.mem_attach _ _, Units.ext (hLinj ?_)⟩
    exact PartialLinear.eq_of_ne_point hce.symm (hLe _) (hg c hcs) (hLe _) hcl

/-- **Segre's tangent-product identity**: if `O` is a `(q + 1)`-oval in `PG₂(K)` over a finite
field `K` passing through `[1 : 0 : 0]`, `[0 : 1 : 0]`, `[0 : 0 : 1]` with tangent lines
`tangentPencil₁ k₁`, `tangentPencil₂ k₂`, `tangentPencil₃ k₃`, then `k₁ * k₂ * k₃ = -1`. -/
theorem segre_tangent_product_eq_neg_one {K : Type*} [Field K] [Finite K]
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1)
    (he₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ O)
    {k₁ k₂ k₃ : K}
    (ht₁ : IsTangentLine O (tangentPencil₁ k₁))
    (ht₂ : IsTangentLine O (tangentPencil₂ k₂))
    (ht₃ : IsTangentLine O (tangentPencil₃ k₃)) :
    k₁ * k₂ * k₃ = -1 := by
  classical
  cases nonempty_fintype K
  cases nonempty_fintype (ℙ K (Fin 3 → K))
  let _ := ofField.projectivePlane K
  have htri := isTriangle_stdBasis K
  let e₀ := Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)
  let e₁ := Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)
  let e₂ := Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)
  have hk₁ : k₁ ≠ 0 := fun h0 ↦ htri.ne₁₃
    ((isTangentLine_of_mem_iff he₀ (by simp)).mp (h0 ▸ ht₁) e₂ he₂ (by simp [e₂])).symm
  have hk₂ : k₂ ≠ 0 := fun h0 ↦ htri.ne₁₂
    ((isTangentLine_of_mem_iff he₁ (by simp)).mp (h0 ▸ ht₂) e₀ he₀ (by simp [e₀]))
  have hk₃ : k₃ ≠ 0 := fun h0 ↦ htri.ne₂₃
    ((isTangentLine_of_mem_iff he₂ (by simp)).mp (h0 ▸ ht₃) e₁ he₁ (by simp [e₁]))
  let s : Finset (ℙ K (Fin 3 → K)) := (O \ {e₀, e₁, e₂}).toFinset
  have hs_iff : ∀ c, c ∈ s ↔ c ∈ O ∧ c ≠ e₀ ∧ c ≠ e₁ ∧ c ≠ e₂ := fun c ↦ by simp [s]
  have hcoords : ∀ c, c ∈ s → c.rep 0 ≠ 0 ∧ c.rep 1 ≠ 0 ∧ c.rep 2 ≠ 0 := fun c hc ↦ by
    have hcS := (hs_iff c).mp hc
    have hmk : Projectivization.mk K c.rep c.rep_ne_zero = c := Projectivization.mk_rep c
    exact oval_coords_ne_zero hO he₀ he₁ he₂ c.rep_ne_zero (hmk.symm ▸ hcS.1)
      (hmk.symm ▸ hcS.2.1) (hmk.symm ▸ hcS.2.2.1) (hmk.symm ▸ hcS.2.2.2)
  let g₁ (c : ℙ K (Fin 3 → K)) (hc : c ∈ s) : Kˣ :=
    Units.mk0 (c.rep 1 / c.rep 2) (div_ne_zero (hcoords c hc).2.1 (hcoords c hc).2.2)
  let g₂ (c : ℙ K (Fin 3 → K)) (hc : c ∈ s) : Kˣ :=
    Units.mk0 (c.rep 2 / c.rep 0) (div_ne_zero (hcoords c hc).2.2 (hcoords c hc).1)
  let g₃ (c : ℙ K (Fin 3 → K)) (hc : c ∈ s) : Kˣ :=
    Units.mk0 (c.rep 0 / c.rep 1) (div_ne_zero (hcoords c hc).1 (hcoords c hc).2.1)
  have hp₁ := prod_pencil_eq_prod_erase hO hcard (e := e₀) (eInf := e₁) (eZero := e₂) he₀
    hs_iff tangentPencil₁ (fun _ _ h ↦ tangentPencil₁_inj.mp h)
    (fun _ ↦ by dsimp [e₀]; rw [mem_tangentPencil₁_iff]; simp)
    (fun _ ↦ by dsimp [e₁]; rw [mem_tangentPencil₁_iff]; simp)
    (fun _ ↦ by dsimp [e₂]; rw [mem_tangentPencil₁_iff]; simp [eq_comm]) hk₁ ht₁ g₁
    (fun c hc ↦ by
      suffices Projectivization.mk K c.rep c.rep_ne_zero ∈ tangentPencil₁ (g₁ c hc : K) by
        rwa [Projectivization.mk_rep] at this
      rw [mem_tangentPencil₁_iff]
      exact (div_mul_cancel₀ (c.rep 1) (hcoords c hc).2.2).symm)
  have hp₂ := prod_pencil_eq_prod_erase hO hcard (e := e₁) (eInf := e₂) (eZero := e₀) he₁
    (fun c ↦ by rw [hs_iff]; tauto) tangentPencil₂ (fun _ _ h ↦ tangentPencil₂_inj.mp h)
    (fun _ ↦ by dsimp [e₁]; rw [mem_tangentPencil₂_iff]; simp)
    (fun _ ↦ by dsimp [e₂]; rw [mem_tangentPencil₂_iff]; simp)
    (fun _ ↦ by dsimp [e₀]; rw [mem_tangentPencil₂_iff]; simp [eq_comm]) hk₂ ht₂ g₂
    (fun c hc ↦ by
      suffices Projectivization.mk K c.rep c.rep_ne_zero ∈ tangentPencil₂ (g₂ c hc : K) by
        rwa [Projectivization.mk_rep] at this
      rw [mem_tangentPencil₂_iff]
      exact (div_mul_cancel₀ (c.rep 2) (hcoords c hc).1).symm)
  have hp₃ := prod_pencil_eq_prod_erase hO hcard (e := e₂) (eInf := e₀) (eZero := e₁) he₂
    (fun c ↦ by rw [hs_iff]; tauto) tangentPencil₃ (fun _ _ h ↦ tangentPencil₃_inj.mp h)
    (fun _ ↦ by dsimp [e₂]; rw [mem_tangentPencil₃_iff]; simp)
    (fun _ ↦ by dsimp [e₀]; rw [mem_tangentPencil₃_iff]; simp)
    (fun _ ↦ by dsimp [e₁]; rw [mem_tangentPencil₃_iff]; simp [eq_comm]) hk₃ ht₃ g₃
    (fun c hc ↦ by
      suffices Projectivization.mk K c.rep c.rep_ne_zero ∈ tangentPencil₃ (g₃ c hc : K) by
        rwa [Projectivization.mk_rep] at this
      rw [mem_tangentPencil₃_iff]
      exact (div_mul_cancel₀ (c.rep 0) (hcoords c hc).2.1).symm)
  have hprod1 : (∏ c ∈ s.attach, g₁ c.1 c.2) * (∏ c ∈ s.attach, g₂ c.1 c.2) *
      (∏ c ∈ s.attach, g₃ c.1 c.2) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun ⟨c, hc⟩ _ ↦ Units.ext ?_
    obtain ⟨h0, h1, h2⟩ := hcoords c hc
    change (c.rep 1 / c.rep 2) * (c.rep 2 / c.rep 0) * (c.rep 0 / c.rep 1) = 1
    field_simp [h0, h1, h2]
  let u₁ := Units.mk0 k₁ hk₁
  let u₂ := Units.mk0 k₂ hk₂
  let u₃ := Units.mk0 k₃ hk₃
  have hmul (u : Kˣ) : u * ∏ x ∈ Finset.univ.erase u, x = (-1 : Kˣ) := by
    rw [Finset.mul_prod_erase Finset.univ (fun x : Kˣ ↦ x) (Finset.mem_univ u),
      FiniteField.prod_univ_units_id_eq_neg_one]
  have hu : u₁ * u₂ * u₃ = (-1 : Kˣ) := by
    calc u₁ * u₂ * u₃ = (u₁ * u₂ * u₃) *
          ((∏ c ∈ s.attach, g₁ c.1 c.2) * (∏ c ∈ s.attach, g₂ c.1 c.2) *
            (∏ c ∈ s.attach, g₃ c.1 c.2)) := by rw [hprod1, mul_one]
      _ = (u₁ * ∏ x ∈ Finset.univ.erase u₁, x) * (u₂ * ∏ x ∈ Finset.univ.erase u₂, x) *
          (u₃ * ∏ x ∈ Finset.univ.erase u₃, x) := by
        rw [hp₁, hp₂, hp₃]; dsimp only [u₁, u₂, u₃]; ac_rfl
      _ = (-1 : Kˣ) * (-1 : Kˣ) * (-1 : Kˣ) := by rw [hmul u₁, hmul u₂, hmul u₃]
      _ = (-1 : Kˣ) := by simp
  simpa [u₁, u₂, u₃] using congrArg Units.val hu

private lemma lemma_of_tangents_std {K : Type*} [Field K] [Finite K] (h2 : (2 : K) ≠ 0)
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1)
    (he₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ O)
    {t₁ t₂ t₃ s₁ s₂ s₃ : ℙ K (Fin 3 → K)}
    (ht₁ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ t₁ ∧ IsTangentLine O t₁)
    (ht₂ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ t₂ ∧ IsTangentLine O t₂)
    (ht₃ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ t₃ ∧ IsTangentLine O t₃)
    (hs₁ : s₁ ∈ t₂ ∧ s₁ ∈ t₃) (hs₂ : s₂ ∈ t₁ ∧ s₂ ∈ t₃) (hs₃ : s₃ ∈ t₁ ∧ s₃ ∈ t₂) :
    t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃ ∧
      InPerspective (ℙ K (Fin 3 → K))
        (Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp))
        (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp))
        (Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)) s₁ s₂ s₃ := by
  let _ := ofField.projectivePlane K
  have htri := isTriangle_stdBasis K
  have he₁t₁ : _ ∉ t₁ := fun h ↦
    htri.ne₁₂ ((isTangentLine_of_mem_iff he₀ ht₁.1).mp ht₁.2 _ he₁ h).symm
  have he₂t₂ : _ ∉ t₂ := fun h ↦
    htri.ne₂₃ ((isTangentLine_of_mem_iff he₁ ht₂.1).mp ht₂.2 _ he₂ h).symm
  have he₀t₃ : _ ∉ t₃ := fun h ↦ htri.ne₁₃ ((isTangentLine_of_mem_iff he₂ ht₃.1).mp ht₃.2 _ he₀ h)
  have he₀t₂ : _ ∉ t₂ := fun h ↦ htri.ne₁₂ ((isTangentLine_of_mem_iff he₁ ht₂.1).mp ht₂.2 _ he₀ h)
  have he₁t₃ : _ ∉ t₃ := fun h ↦ htri.ne₂₃ ((isTangentLine_of_mem_iff he₂ ht₃.1).mp ht₃.2 _ he₁ h)
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ he₀t₂ (h ▸ ht₁.1)
  have ht₁₃ : t₁ ≠ t₃ := fun h ↦ he₀t₃ (h ▸ ht₁.1)
  have ht₂₃ : t₂ ≠ t₃ := fun h ↦ he₁t₃ (h ▸ ht₂.1)
  obtain ⟨k₁, rfl, -⟩ := existsUnique_eq_tangentPencil₁ ht₁.1 he₁t₁
  obtain ⟨k₂, rfl, -⟩ := existsUnique_eq_tangentPencil₂ ht₂.1 he₂t₂
  obtain ⟨k₃, rfl, -⟩ := existsUnique_eq_tangentPencil₃ ht₃.1 he₀t₃
  have hprod : k₁ * k₂ * k₃ = -1 :=
    segre_tangent_product_eq_neg_one hO hcard he₀ he₁ he₂ ht₁.2 ht₂.2 ht₃.2
  let s₁' := Projectivization.mk K ![k₃, 1, k₃ * k₂] (by intro h; simpa using congr_fun h 1)
  let s₂' := Projectivization.mk K ![k₁ * k₃, k₁, 1] (by intro h; simpa using congr_fun h 2)
  let s₃' := Projectivization.mk K ![1, k₁ * k₂, k₂] (by intro h; simpa using congr_fun h 0)
  have hs₁'₂ : s₁' ∈ tangentPencil₂ k₂ := by simp [s₁', mul_comm]
  have hs₁'₃ : s₁' ∈ tangentPencil₃ k₃ := by simp [s₁']
  have hs₂'₁ : s₂' ∈ tangentPencil₁ k₁ := by simp [s₂']
  have hs₂'₃ : s₂' ∈ tangentPencil₃ k₃ := by simp [s₂', mul_comm]
  have hs₃'₁ : s₃' ∈ tangentPencil₁ k₁ := by simp [s₃']
  have hs₃'₂ : s₃' ∈ tangentPencil₂ k₂ := by simp [s₃']
  rw [PartialLinear.eq_of_ne_line (p₂ := s₁') ht₂₃ hs₁.1 hs₁'₂ hs₁.2 hs₁'₃,
    PartialLinear.eq_of_ne_line (p₂ := s₂') ht₁₃ hs₂.1 hs₂'₁ hs₂.2 hs₂'₃,
    PartialLinear.eq_of_ne_line (p₂ := s₃') ht₁₂ hs₃.1 hs₃'₁ hs₃.2 hs₃'₂]
  refine ⟨ht₁₂, ht₁₃, ht₂₃, ?_, ?_⟩
  · change IsTriangle (ℙ K (Fin 3 → K))
      (Projectivization.mk K ![k₃, 1, k₃ * k₂] _)
      (Projectivization.mk K ![k₁ * k₃, k₁, 1] _)
      (Projectivization.mk K ![1, k₁ * k₂, k₂] _)
    rw [isTriangle_mk_iff_det_ne_zero, det_rows_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hdet : k₃ * k₁ * k₂ - k₃ * 1 * (k₁ * k₂) - 1 * (k₁ * k₃) * k₂ + 1 * 1 * 1 +
        k₃ * k₂ * (k₁ * k₃) * (k₁ * k₂) - k₃ * k₂ * k₁ * 1 = 2 * 2 := by
      have hsq : (k₁ * k₂ * k₃ - 1) ^ 2 = 2 * 2 := by rw [hprod]; ring
      linear_combination hsq
    rw [hdet]; exact mul_ne_zero h2 h2
  · have hcol1 : CollinearTriple (ℙ K (Fin 3 → K))
        (Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp))
        (Projectivization.mk K ![k₃, 1, k₃ * k₂] (by intro h; simpa using congr_fun h 1))
        (Projectivization.mk K ![1, k₁ * k₂, -k₂] (by intro h; simpa using congr_fun h 0)) := by
      rw [collinearTriple_mk_iff_det_eq_zero _ _ _, det_rows_fin3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      linear_combination -k₂ * hprod
    have hcol2 : CollinearTriple (ℙ K (Fin 3 → K))
        (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp))
        (Projectivization.mk K ![k₁ * k₃, k₁, 1] (by intro h; simpa using congr_fun h 2))
        (Projectivization.mk K ![1, k₁ * k₂, -k₂] (by intro h; simpa using congr_fun h 0)) := by
      rw [collinearTriple_mk_iff_det_eq_zero _ _ _, det_rows_fin3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      linear_combination hprod
    have hcol3 : CollinearTriple (ℙ K (Fin 3 → K))
        (Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp))
        (Projectivization.mk K ![1, k₁ * k₂, k₂] (by intro h; simpa using congr_fun h 0))
        (Projectivization.mk K ![1, k₁ * k₂, -k₂] (by intro h; simpa using congr_fun h 0)) := by
      rw [collinearTriple_mk_iff_det_eq_zero _ _ _, det_rows_fin3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      ring
    exact ⟨Projectivization.mk K ![1, k₁ * k₂, -k₂] (by intro h; simpa using congr_fun h 0),
      hcol1, hcol2, hcol3⟩

/-- **Lemma of the Tangents**: for any three distinct points `p₁, p₂, p₃` on a `(q + 1)`-oval `O`
in `PG₂(K)` over a finite field `K` of odd order, the tangents `t₁, t₂, t₃` to `O` at `p₁, p₂, p₃`
are pairwise distinct, their pairwise intersections `s₁ ∈ t₂ ∩ t₃`, `s₂ ∈ t₁ ∩ t₃`, `s₃ ∈ t₁ ∩ t₂`
form a triangle, and the triangles `(p₁, p₂, p₃)` and `(s₁, s₂, s₃)` are in perspective. -/
theorem lemma_of_tangents {K : Type*} [Field K] [Finite K] (hodd : Odd (Nat.card K))
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1)
    {p₁ p₂ p₃ t₁ t₂ t₃ s₁ s₂ s₃ : ℙ K (Fin 3 → K)}
    (hp₁ : p₁ ∈ O) (hp₂ : p₂ ∈ O) (hp₃ : p₃ ∈ O)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (ht₁ : p₁ ∈ t₁ ∧ IsTangentLine O t₁)
    (ht₂ : p₂ ∈ t₂ ∧ IsTangentLine O t₂)
    (ht₃ : p₃ ∈ t₃ ∧ IsTangentLine O t₃)
    (hs₁ : s₁ ∈ t₂ ∧ s₁ ∈ t₃) (hs₂ : s₂ ∈ t₁ ∧ s₂ ∈ t₃) (hs₃ : s₃ ∈ t₁ ∧ s₃ ∈ t₂) :
    IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ∧
      t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃ ∧
      InPerspective (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃ := by
  have htri : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ := fun ⟨l, hl₁, hl₂, hl₃⟩ ↦ by
    rcases hO l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃ with h | h | h
    · exact h₁₂ h
    · exact h₁₃ h
    · exact h₂₃ h
  obtain ⟨A, hA₁, hA₂, hA₃⟩ := exists_collineation_stdBasis_eq htri
  let e := (collineationOfMatrix A).toIso.symm
  have he₁ : e.pointEquiv p₁ = Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) := by
    rw [← hA₁]; exact e.pointEquiv.apply_symm_apply _
  have he₂ : e.pointEquiv p₂ = Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) := by
    rw [← hA₂]; exact e.pointEquiv.apply_symm_apply _
  have he₃ : e.pointEquiv p₃ = Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) := by
    rw [← hA₃]; exact e.pointEquiv.apply_symm_apply _
  obtain ⟨h12, h13, h23, hts, hpersp⟩ := lemma_of_tangents_std (two_ne_zero_of_odd_card hodd)
    (e.isOval_iff.mpr hO) (by rw [Set.ncard_image_of_injective _ e.pointEquiv.injective, hcard])
    ⟨p₁, hp₁, he₁⟩ ⟨p₂, hp₂, he₂⟩ ⟨p₃, hp₃, he₃⟩
    ⟨he₁ ▸ e.mem_iff.mpr ht₁.1, e.isTangentLine_iff.mpr ht₁.2⟩
    ⟨he₂ ▸ e.mem_iff.mpr ht₂.1, e.isTangentLine_iff.mpr ht₂.2⟩
    ⟨he₃ ▸ e.mem_iff.mpr ht₃.1, e.isTangentLine_iff.mpr ht₃.2⟩
    ⟨e.mem_iff.mpr hs₁.1, e.mem_iff.mpr hs₁.2⟩
    ⟨e.mem_iff.mpr hs₂.1, e.mem_iff.mpr hs₂.2⟩
    ⟨e.mem_iff.mpr hs₃.1, e.mem_iff.mpr hs₃.2⟩
  exact ⟨htri, fun h ↦ h12 (congrArg e.lineEquiv h), fun h ↦ h13 (congrArg e.lineEquiv h),
    fun h ↦ h23 (congrArg e.lineEquiv h), e.isTriangle_iff.mp hts,
    e.inPerspective_iff.mp (by simpa only [he₁, he₂, he₃] using hpersp)⟩

/-- **Existential Lemma of the Tangents**: for any three distinct points `p₁, p₂, p₃` on a
`(q + 1)`-oval `O` in `PG₂(K)` over a finite field `K` of odd order, there exist tangents
`t₁, t₂, t₃` at `p₁, p₂, p₃` (each unique by
`ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one`) and pairwise
intersections `s₁, s₂, s₃` forming a triangle in perspective with `(p₁, p₂, p₃)`. -/
theorem lemma_of_tangents_exists {K : Type*} [Field K] [Finite K] (hodd : Odd (Nat.card K))
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1)
    {p₁ p₂ p₃ : ℙ K (Fin 3 → K)}
    (hp₁ : p₁ ∈ O) (hp₂ : p₂ ∈ O) (hp₃ : p₃ ∈ O)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    ∃ t₁ t₂ t₃ s₁ s₂ s₃ : ℙ K (Fin 3 → K),
      (p₁ ∈ t₁ ∧ IsTangentLine O t₁) ∧
      (p₂ ∈ t₂ ∧ IsTangentLine O t₂) ∧
      (p₃ ∈ t₃ ∧ IsTangentLine O t₃) ∧
      t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      (s₁ ∈ t₂ ∧ s₁ ∈ t₃) ∧ (s₂ ∈ t₁ ∧ s₂ ∈ t₃) ∧ (s₃ ∈ t₁ ∧ s₃ ∈ t₂) ∧
      IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ∧
      IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃ ∧
      InPerspective (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃ := by
  let _ := ofField.projectivePlane K
  have hcard' : O.ncard = ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) + 1 :=
    ofField.order_eq_card K ▸ hcard
  obtain ⟨t₁, ht₁, -⟩ := ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
    (L := ℙ K (Fin 3 → K)) hO hcard' hp₁
  obtain ⟨t₂, ht₂, -⟩ := ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
    (L := ℙ K (Fin 3 → K)) hO hcard' hp₂
  obtain ⟨t₃, ht₃, -⟩ := ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
    (L := ℙ K (Fin 3 → K)) hO hcard' hp₃
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ h₁₂
    ((isTangentLine_of_mem_iff hp₂ ht₂.1).mp ht₂.2 p₁ hp₁ (h ▸ ht₁.1))
  have ht₁₃ : t₁ ≠ t₃ := fun h ↦ h₁₃
    ((isTangentLine_of_mem_iff hp₃ ht₃.1).mp ht₃.2 p₁ hp₁ (h ▸ ht₁.1))
  have ht₂₃ : t₂ ≠ t₃ := fun h ↦ h₂₃
    ((isTangentLine_of_mem_iff hp₃ ht₃.1).mp ht₃.2 p₂ hp₂ (h ▸ ht₂.1))
  have hs₁ := HasPoints.mkPoint_ax (P := ℙ K (Fin 3 → K)) ht₂₃
  have hs₂ := HasPoints.mkPoint_ax (P := ℙ K (Fin 3 → K)) ht₁₃
  have hs₃ := HasPoints.mkPoint_ax (P := ℙ K (Fin 3 → K)) ht₁₂
  obtain ⟨hp, _, _, _, hs, hpersp⟩ :=
    lemma_of_tangents hodd hO hcard hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ ht₁ ht₂ ht₃ hs₁ hs₂ hs₃
  exact ⟨t₁, t₂, t₃, HasPoints.mkPoint ht₂₃, HasPoints.mkPoint ht₁₃, HasPoints.mkPoint ht₁₂,
    ht₁, ht₂, ht₃, ht₁₂, ht₁₃, ht₂₃, hs₁, hs₂, hs₃, hp, hs, hpersp⟩

/-- Concrete `PG₂(ZMod 5)` witness demonstrating the reciprocal-slope discrepancy in the
intermediate perspectivity equations when `(k₂ k₃)² ≠ 1`: the smooth conic
`linearSubst (diag(1, 4, 2)) (segreConic (ZMod 5))` is a `6`-point oval through the coordinate
vertices with tangent slopes `(k₁, k₂, k₃) = (2, 2, 1)` (`k₁ k₂ k₃ = -1`), where `s₁ = [1 : 1 : 2]`
does not lie on `tangentPencil₁ (k₂ * k₃)` and `[1 : -k₃ : k₁ * k₃]` is not a center of
perspectivity, whereas `[1 : k₁ * k₂ : -k₂] = [1 : 4 : 3]` is. -/
theorem segre_tangents_zmodFive_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let D : Matrix (Fin 3) (Fin 3) (ZMod 5) := Matrix.diagonal ![1, 4, 2]
    let O : Set (ℙ (ZMod 5) (Fin 3 → ZMod 5)) :=
      (MvPolynomial.linearSubst D (segreConic (ZMod 5))).projectiveZeroSet (ZMod 5)
    let e₀ := Projectivization.mk (ZMod 5) (![1, 0, 0] : Fin 3 → ZMod 5) (by simp)
    let e₁ := Projectivization.mk (ZMod 5) (![0, 1, 0] : Fin 3 → ZMod 5) (by simp)
    let e₂ := Projectivization.mk (ZMod 5) (![0, 0, 1] : Fin 3 → ZMod 5) (by simp)
    let k₁ : ZMod 5 := 2
    let k₂ : ZMod 5 := 2
    let k₃ : ZMod 5 := 1
    let s₁ := Projectivization.mk (ZMod 5) (![k₃, 1, k₃ * k₂] : Fin 3 → ZMod 5) (by simp)
    let s₂ := Projectivization.mk (ZMod 5) (![k₁ * k₃, k₁, 1] : Fin 3 → ZMod 5) (by simp)
    let s₃ := Projectivization.mk (ZMod 5) (![1, k₁ * k₂, k₂] : Fin 3 → ZMod 5) (by simp)
    let cPaper := Projectivization.mk (ZMod 5) (![1, -k₃, k₁ * k₃] : Fin 3 → ZMod 5) (by simp)
    let cTrue := Projectivization.mk (ZMod 5) (![1, k₁ * k₂, -k₂] : Fin 3 → ZMod 5) (by simp)
    IsOval (ℙ (ZMod 5) (Fin 3 → ZMod 5)) O ∧
      O.ncard = Nat.card (ZMod 5) + 1 ∧
      e₀ ∈ O ∧ e₁ ∈ O ∧ e₂ ∈ O ∧
      IsTangentLine O (tangentPencil₁ k₁) ∧
      IsTangentLine O (tangentPencil₂ k₂) ∧
      IsTangentLine O (tangentPencil₃ k₃) ∧
      k₁ * k₂ * k₃ = -1 ∧
      (s₁ ∈ tangentPencil₂ k₂ ∧ s₁ ∈ tangentPencil₃ k₃) ∧
      (s₂ ∈ tangentPencil₁ k₁ ∧ s₂ ∈ tangentPencil₃ k₃) ∧
      (s₃ ∈ tangentPencil₁ k₁ ∧ s₃ ∈ tangentPencil₂ k₂) ∧
      s₁ ∉ tangentPencil₁ (k₂ * k₃) ∧
      ¬ InPerspectiveFromPoint (ℙ (ZMod 5) (Fin 3 → ZMod 5)) e₀ e₁ e₂ s₁ s₂ s₃ cPaper ∧
      InPerspectiveFromPoint (ℙ (ZMod 5) (Fin 3 → ZMod 5)) e₀ e₁ e₂ s₁ s₂ s₃ cTrue := by
  intro _ D O e₀ e₁ e₂ k₁ k₂ k₃ s₁ s₂ s₃ cPaper cTrue
  have hDdet : D.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; decide
  let F := MvPolynomial.linearSubst D (segreConic (ZMod 5))
  have hFsm : IsSmoothConic F := (isSmoothConic_segreConic (ZMod 5)).linearSubst hDdet
  have heval0 : MvPolynomial.eval ![1, 0, 0] F = 0 := by
    simp [F, D, MvPolynomial.eval_linearSubst, Matrix.mulVec_diagonal]
  have heval1 : MvPolynomial.eval ![0, 1, 0] F = 0 := by
    simp [F, D, MvPolynomial.eval_linearSubst, Matrix.mulVec_diagonal]
  have heval2 : MvPolynomial.eval ![0, 0, 1] F = 0 := by
    simp [F, D, MvPolynomial.eval_linearSubst, Matrix.mulVec_diagonal]
  have hgrad0 : Projectivization.mk (ZMod 5) (formalGrad F ![1, 0, 0])
      (hFsm.2 ![1, 0, 0] (by simp) heval0) = tangentPencil₁ k₁ := by
    rw [tangentPencil₁_def, Projectivization.mk_eq_mk_iff']
    refine ⟨4, ?_⟩
    dsimp only [F]
    rw [formalGrad_linearSubst]
    ext i; fin_cases i <;>
      simp only [D, k₁, Matrix.mulVec_diagonal, formalGrad_segreConic, Matrix.diagonal_transpose,
        Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_neg] <;>
      decide
  have hgrad1 : Projectivization.mk (ZMod 5) (formalGrad F ![0, 1, 0])
      (hFsm.2 ![0, 1, 0] (by simp) heval1) = tangentPencil₂ k₂ := by
    rw [tangentPencil₂_def, Projectivization.mk_eq_mk_iff']
    refine ⟨3, ?_⟩
    dsimp only [F]
    rw [formalGrad_linearSubst]
    ext i; fin_cases i <;>
      simp only [D, k₂, Matrix.mulVec_diagonal, formalGrad_segreConic, Matrix.diagonal_transpose,
        Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_neg] <;>
      decide
  have hgrad2 : Projectivization.mk (ZMod 5) (formalGrad F ![0, 0, 1])
      (hFsm.2 ![0, 0, 1] (by simp) heval2) = tangentPencil₃ k₃ := by
    rw [tangentPencil₃_def, Projectivization.mk_eq_mk_iff']
    refine ⟨2, ?_⟩
    dsimp only [F]
    rw [formalGrad_linearSubst]
    ext i; fin_cases i <;>
      simp only [D, k₃, Matrix.mulVec_diagonal, formalGrad_segreConic, Matrix.diagonal_transpose,
        Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_neg] <;>
      decide
  refine ⟨hFsm.isOval_projectiveZeroSet, hFsm.ncard_projectiveZeroSet_eq,
    (hFsm.1.mem_projectiveZeroSet_mk_iff _).mpr (by simpa using heval0),
    (hFsm.1.mem_projectiveZeroSet_mk_iff _).mpr (by simpa using heval1),
    (hFsm.1.mem_projectiveZeroSet_mk_iff _).mpr (by simpa using heval2),
    hgrad0 ▸ isTangentLine_formalGrad_of_isSmoothConic hFsm (by simp) heval0,
    hgrad1 ▸ isTangentLine_formalGrad_of_isSmoothConic hFsm (by simp) heval1,
    hgrad2 ▸ isTangentLine_formalGrad_of_isSmoothConic hFsm (by simp) heval2,
    by decide,
    ⟨by simp [s₁, k₂, k₃], by simp [s₁, k₃]⟩,
    ⟨by simp [s₂, k₁], by simp [s₂, k₁, k₃]⟩,
    ⟨by simp [s₃, k₁, k₂], by simp [s₃, k₂]⟩,
    by rw [mem_tangentPencil₁_iff]; decide,
    fun hpersp ↦ by
      have hcol := (collinearTriple_mk_iff_det_eq_zero _ _ _).mp hpersp.1
      rw [det_rows_fin3] at hcol
      exact absurd hcol (by decide),
    ⟨by rw [collinearTriple_mk_iff_det_eq_zero, det_rows_fin3]; decide,
     by rw [collinearTriple_mk_iff_det_eq_zero, det_rows_fin3]; decide,
     by rw [collinearTriple_mk_iff_det_eq_zero, det_rows_fin3]; decide⟩⟩

/-- Counterexample showing `hcard : O.ncard = Nat.card K + 1` cannot be omitted from
`lemma_of_tangents` (`Segre.tex`, Lemma 15, lines 346–351): in `PG₂(ZMod 5)`, the `3`-point oval
`O = {[1 : 0 : 0], [0 : 1 : 0], [0 : 0 : 1]}` admits distinct tangent lines at `[1 : 0 : 0]`
(`tangentPencil₁ 2 ≠ tangentPencil₁ 1`), and choosing `(t₁, t₂, t₃) = (tangentPencil₁ 2,
tangentPencil₂ 1, tangentPencil₃ 1)` produces a triangle `(s₁, s₂, s₃)` that is **not** in
perspective with `(e₀, e₁, e₂)`. -/
theorem lemma_of_tangents_small_oval_zmodFive_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let e₀ := Projectivization.mk (ZMod 5) (![1, 0, 0] : Fin 3 → ZMod 5) (by simp)
    let e₁ := Projectivization.mk (ZMod 5) (![0, 1, 0] : Fin 3 → ZMod 5) (by simp)
    let e₂ := Projectivization.mk (ZMod 5) (![0, 0, 1] : Fin 3 → ZMod 5) (by simp)
    let O : Set (ℙ (ZMod 5) (Fin 3 → ZMod 5)) := {e₀, e₁, e₂}
    let t₁ := tangentPencil₁ (2 : ZMod 5)
    let t₁' := tangentPencil₁ (1 : ZMod 5)
    let t₂ := tangentPencil₂ (1 : ZMod 5)
    let t₃ := tangentPencil₃ (1 : ZMod 5)
    let s₁ := Projectivization.mk (ZMod 5) (![1, 1, 1] : Fin 3 → ZMod 5) (by simp)
    let s₂ := Projectivization.mk (ZMod 5) (![2, 2, 1] : Fin 3 → ZMod 5) (by simp)
    let s₃ := Projectivization.mk (ZMod 5) (![1, 2, 1] : Fin 3 → ZMod 5) (by simp)
    Odd (Nat.card (ZMod 5)) ∧
      IsOval (ℙ (ZMod 5) (Fin 3 → ZMod 5)) O ∧
      O.ncard = 3 ∧
      O.ncard ≠ Nat.card (ZMod 5) + 1 ∧
      e₀ ∈ O ∧ e₁ ∈ O ∧ e₂ ∈ O ∧ e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ ∧
      (e₀ ∈ t₁ ∧ IsTangentLine O t₁) ∧
      (e₀ ∈ t₁' ∧ IsTangentLine O t₁') ∧ t₁ ≠ t₁' ∧
      (e₁ ∈ t₂ ∧ IsTangentLine O t₂) ∧
      (e₂ ∈ t₃ ∧ IsTangentLine O t₃) ∧
      (s₁ ∈ t₂ ∧ s₁ ∈ t₃) ∧ (s₂ ∈ t₁ ∧ s₂ ∈ t₃) ∧ (s₃ ∈ t₁ ∧ s₃ ∈ t₂) ∧
      IsTriangle (ℙ (ZMod 5) (Fin 3 → ZMod 5)) s₁ s₂ s₃ ∧
      ¬ InPerspective (ℙ (ZMod 5) (Fin 3 → ZMod 5)) e₀ e₁ e₂ s₁ s₂ s₃ := by
  intro _ e₀ e₁ e₂ O t₁ t₁' t₂ t₃ s₁ s₂ s₃
  have htri := isTriangle_stdBasis (ZMod 5)
  have hO : IsOval (ℙ (ZMod 5) (Fin 3 → ZMod 5)) O := by
    intro l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃
    by_contra hne; push Not at hne
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
      rcases hp₃ with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne.1 | exact absurd rfl hne.2.1 | exact absurd rfl hne.2.2
      | exact htri ⟨l, by assumption, by assumption, by assumption⟩
  have hcard3 : O.ncard = 3 := by
    have h0 : e₀ ∉ ({e₁, e₂} : Set _) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨htri.ne₁₂, htri.ne₁₃⟩
    rw [show O = insert e₀ {e₁, e₂} from rfl, Set.ncard_insert_of_notMem h0,
      Set.ncard_insert_of_notMem (Set.mem_singleton_iff.not.mpr htri.ne₂₃), Set.ncard_singleton]
  have ht1 : e₀ ∈ t₁ ∧ IsTangentLine O t₁ := by
    refine ⟨by simp [e₀, t₁], (isTangentLine_of_mem_iff (p := e₀)
      (by simp [O]) (by simp [e₀, t₁])).mpr fun r hr hrl ↦ ?_⟩
    rcases hr with rfl | rfl | rfl
    · rfl
    · simp only [e₁, t₁, mem_tangentPencil₁_iff] at hrl; exact absurd hrl (by decide)
    · simp only [e₂, t₁, mem_tangentPencil₁_iff] at hrl; exact absurd hrl (by decide)
  have ht1' : e₀ ∈ t₁' ∧ IsTangentLine O t₁' := by
    refine ⟨by simp [e₀, t₁'], (isTangentLine_of_mem_iff (p := e₀)
      (by simp [O]) (by simp [e₀, t₁'])).mpr fun r hr hrl ↦ ?_⟩
    rcases hr with rfl | rfl | rfl
    · rfl
    · simp only [e₁, t₁', mem_tangentPencil₁_iff] at hrl; exact absurd hrl (by decide)
    · simp only [e₂, t₁', mem_tangentPencil₁_iff] at hrl; exact absurd hrl (by decide)
  have ht2 : e₁ ∈ t₂ ∧ IsTangentLine O t₂ := by
    refine ⟨by simp [e₁, t₂], (isTangentLine_of_mem_iff (p := e₁)
      (by simp [O]) (by simp [e₁, t₂])).mpr fun r hr hrl ↦ ?_⟩
    rcases hr with rfl | rfl | rfl
    · simp only [e₀, t₂, mem_tangentPencil₂_iff] at hrl; exact absurd hrl (by decide)
    · rfl
    · simp only [e₂, t₂, mem_tangentPencil₂_iff] at hrl; exact absurd hrl (by decide)
  have ht3 : e₂ ∈ t₃ ∧ IsTangentLine O t₃ := by
    refine ⟨by simp [e₂, t₃], (isTangentLine_of_mem_iff (p := e₂)
      (by simp [O]) (by simp [e₂, t₃])).mpr fun r hr hrl ↦ ?_⟩
    rcases hr with rfl | rfl | rfl
    · simp only [e₀, t₃, mem_tangentPencil₃_iff] at hrl; exact absurd hrl (by decide)
    · simp only [e₁, t₃, mem_tangentPencil₃_iff] at hrl; exact absurd hrl (by decide)
    · rfl
  refine ⟨by rw [Nat.card_zmod]; exact ⟨2, rfl⟩, hO, hcard3,
    by rw [hcard3, Nat.card_zmod]; decide, by simp [O], by simp [O], by simp [O],
    htri.ne₁₂, htri.ne₁₃, htri.ne₂₃, ht1, ht1',
    fun h ↦ absurd (tangentPencil₁_inj.mp h) (by decide), ht2, ht3,
    ⟨by simp [s₁, t₂], by simp [s₁, t₃]⟩, ⟨by simp [s₂, t₁], by simp [s₂, t₃]⟩,
    ⟨by simp [s₃, t₁], by simp [s₃, t₂]⟩,
    by rw [isTriangle_mk_iff_det_ne_zero, det_rows_fin3]; decide, ?_⟩
  rintro ⟨c, hc0, hc1, hc2⟩
  induction c using Projectivization.ind with | h v hv =>
  rw [collinearTriple_mk_iff_det_eq_zero, det_rows_fin3] at hc0 hc1 hc2
  have hv0 : v 0 = 2 * v 2 := by
    have h' : -(2 * v 2) + v 0 = 0 := by simpa using hc1
    linear_combination h'
  have hv1 : v 1 = v 2 := by
    have h' : v 2 - v 1 = 0 := by simpa using hc0
    linear_combination -h'
  have hv1' : v 1 = 2 * v 0 := by
    have h' : v 1 - 2 * v 0 = 0 := by simpa using hc2
    linear_combination h'
  have hv20 : v 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination -(2 * hv0 + hv1' - hv1) :
      (3 : ZMod 5) * v 2 = 0)).resolve_left (by decide)
  exact hv (by ext i; fin_cases i <;> simp [hv0, hv1, hv20])

end LemmaOfTangents

/-! ### 3. Segre's theorem and projective equivalence of smooth conics -/

section SegreTheorem

private def cyclicShiftGL (K : Type*) [Field K] : Matrix.GeneralLinearGroup (Fin 3) K where
  val := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  inv := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma cyclicShiftGL_mulVec {K : Type*} [Field K] (v : Fin 3 → K) :
    (cyclicShiftGL K).val.mulVec v = ![v 1, v 2, v 0] := by
  ext i; fin_cases i <;>
    simp only [cyclicShiftGL, Matrix.mulVec, dotProduct_fin3, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> ring

private lemma cyclicShiftGL_inv_transpose {K : Type*} [Field K] :
    ((cyclicShiftGL K)⁻¹).valᵀ = (cyclicShiftGL K).val := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma cyclic_vec_ne_zero {K : Type*} [Field K] {w : Fin 3 → K} (hw : w ≠ 0) :
    (![w 1, w 2, w 0] : Fin 3 → K) ≠ 0 := fun h0 ↦ hw <| by
  ext i; fin_cases i
  · exact congr_fun h0 2
  · exact congr_fun h0 0
  · exact congr_fun h0 1

private lemma cyclicShift_pointEquiv_mk {K : Type*} [Field K] {w : Fin 3 → K} (hw : w ≠ 0) :
    (collineationOfMatrix (cyclicShiftGL K)).pointEquiv (Projectivization.mk K w hw) =
      Projectivization.mk K ![w 1, w 2, w 0] (cyclic_vec_ne_zero hw) := by
  rw [collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by simp [cyclicShiftGL_mulVec]⟩

private lemma cyclicShift_lineEquiv_mk {K : Type*} [Field K] {w : Fin 3 → K} (hw : w ≠ 0) :
    (collineationOfMatrix (cyclicShiftGL K)).lineEquiv (Projectivization.mk K w hw) =
      Projectivization.mk K ![w 1, w 2, w 0] (cyclic_vec_ne_zero hw) := by
  rw [collineationOfMatrix_lineEquiv_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, cyclicShiftGL_inv_transpose, cyclicShiftGL_mulVec]⟩

private lemma desargues_tangent_rel_std {K : Type*} [Field K] [Finite K]
    (hodd : Odd (Nat.card K)) {O : Set (ℙ K (Fin 3 → K))}
    (hO : IsOval (ℙ K (Fin 3 → K)) O) (hcard : O.ncard = Nat.card K + 1)
    (he₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ O)
    (ht₂ : IsTangentLine O (tangentPencil₂ (-1)))
    (ht₃ : IsTangentLine O (tangentPencil₃ (-1)))
    {v b : Fin 3 → K} (hv : v ≠ 0) (hb : b ≠ 0)
    (hc : Projectivization.mk K v hv ∈ O)
    (hc₀ : Projectivization.mk K v hv ≠ Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp))
    (hc₁ : Projectivization.mk K v hv ≠ Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp))
    (hc₂ : Projectivization.mk K v hv ≠ Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp))
    (hct : Projectivization.mk K v hv ∈ Projectivization.mk K b hb)
    (htc : IsTangentLine O (Projectivization.mk K b hb)) :
    b 2 * (v 0 + v 2) = b 1 * (v 0 + v 1) := by
  let _ := ofField.projectivePlane K
  have hcard' : O.ncard = ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) + 1 :=
    ofField.order_eq_card K ▸ hcard
  have htri := isTriangle_stdBasis K
  obtain ⟨hv0, hv1, hv2⟩ := oval_coords_ne_zero hO he₀ he₁ he₂ hv hc hc₀ hc₁ hc₂
  have hb1 : b 1 ≠ 0 := fun h0 ↦ hc₁.symm <| (isTangentLine_of_mem_iff hc hct).mp htc _ he₁ <|
    (mem_mk_iff_dot3 _ hb).mpr (by simp [h0])
  have hb2 : b 2 ≠ 0 := fun h0 ↦ hc₂.symm <| (isTangentLine_of_mem_iff hc hct).mp htc _ he₂ <|
    (mem_mk_iff_dot3 _ hb).mpr (by simp [h0])
  obtain ⟨t₁', t₂', t₃', s₁, s₂, s₃, ht₁', ht₂', ht₃', _, _, _, hs₁, hs₂, hs₃,
      hTc, hTs, hpersp⟩ :=
    lemma_of_tangents_exists hodd hO hcard hc he₁ he₂ hc₁ hc₂ htri.ne₂₃
  have ht₁'_eq : t₁' = Projectivization.mk K b hb :=
    (ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
      (L := ℙ K (Fin 3 → K)) hO hcard' hc).unique ht₁' ⟨hct, htc⟩
  have ht₂'_eq : t₂' = tangentPencil₂ (-1) :=
    (ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
      (L := ℙ K (Fin 3 → K)) hO hcard' he₁).unique ht₂' ⟨by simp, ht₂⟩
  have ht₃'_eq : t₃' = tangentPencil₃ (-1) :=
    (ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
      (L := ℙ K (Fin 3 → K)) hO hcard' he₂).unique ht₃' ⟨by simp, ht₃⟩
  subst ht₁'_eq ht₂'_eq ht₃'_eq
  let lp₁₂ := Projectivization.mk K ![v 2, 0, -v 0]
    (by intro h; exact hv2 (by simpa using congr_fun h 0))
  let lp₁₃ := Projectivization.mk K ![v 1, -v 0, 0]
    (by intro h; exact hv1 (by simpa using congr_fun h 0))
  let lp₂₃ := Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)
  let x₁₂ := Projectivization.mk K ![v 0, -v 0, v 2]
    (by intro h; exact hv0 (by simpa using congr_fun h 0))
  let x₁₃ := Projectivization.mk K ![v 0, v 1, -v 0]
    (by intro h; exact hv0 (by simpa using congr_fun h 0))
  let x₂₃ := Projectivization.mk K ![0, b 2, -b 1]
    (by intro h; exact hb2 (by simpa using congr_fun h 1))
  have hcol : CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
    refine desargues (lp₁₂ := lp₁₂) (lp₁₃ := lp₁₃) (lp₂₃ := lp₂₃)
      (ls₁₂ := tangentPencil₃ (-1)) (ls₁₃ := tangentPencil₂ (-1))
      (ls₂₃ := Projectivization.mk K b hb) hTc hTs hpersp
      ((mem_mk_iff_dot3 hv _).mpr (by simp; ring))
      ((mem_mk_iff_dot3 _ _).mpr (by simp))
      ((mem_mk_iff_dot3 hv _).mpr (by simp; ring))
      ((mem_mk_iff_dot3 _ _).mpr (by simp))
      ((mem_mk_iff_dot3 _ _).mpr (by simp))
      ((mem_mk_iff_dot3 _ _).mpr (by simp))
      hs₁.2 hs₂.2 hs₁.1 hs₃.2 hs₂.1 hs₃.1 ?_ ?_ ?_
      ⟨(mem_mk_iff_dot3 _ _).mpr (by simp; ring), by simp [x₁₂]⟩
      ⟨(mem_mk_iff_dot3 _ _).mpr (by simp; ring), by simp [x₁₃]⟩
      ⟨(mem_mk_iff_dot3 _ _).mpr (by simp), (mem_mk_iff_dot3 _ hb).mpr (by simp; ring)⟩
    · intro hEq
      have hmem : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈
          tangentPencil₃ (-1 : K) := hEq ▸ ((mem_mk_iff_dot3 _ _).mpr (by simp))
      simp at hmem
    · intro hEq
      have hmem : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈
          tangentPencil₂ (-1 : K) := hEq ▸ ((mem_mk_iff_dot3 _ _).mpr (by simp))
      simp at hmem
    · intro hEq
      have hmem : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈
          Projectivization.mk K b hb := hEq ▸ ((mem_mk_iff_dot3 _ _).mpr (by simp))
      exact hb1 (by simpa [mem_mk_iff_dot3] using hmem)
  have hdet := (collinearTriple_mk_iff_det_eq_zero _ _ _).mp hcol
  rw [det_rows_fin3] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hdet
  have hfac : v 0 * (b 2 * (v 0 + v 2) - b 1 * (v 0 + v 1)) = 0 := by linear_combination hdet
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hv0)

/-- **Normalized Segre's theorem**: over a finite field `K` of odd order, any `(q + 1)`-oval `O`
in `PG₂(K)` passing through `[1 : 0 : 0]`, `[0 : 1 : 0]`, `[0 : 0 : 1]` with tangents
`tangentPencil₁ (-1)`, `tangentPencil₂ (-1)`, `tangentPencil₃ (-1)` coincides with the canonical
Segre conic `(segreConic K).projectiveZeroSet K`. -/
theorem segre_theorem_normalized {K : Type*} [Field K] [Finite K] (hodd : Odd (Nat.card K))
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1)
    (he₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ O)
    (he₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ O)
    (ht₁ : IsTangentLine O (tangentPencil₁ (-1)))
    (ht₂ : IsTangentLine O (tangentPencil₂ (-1)))
    (ht₃ : IsTangentLine O (tangentPencil₃ (-1))) :
    O = (segreConic K).projectiveZeroSet K := by
  let _ := ofField.projectivePlane K
  have hcard' : O.ncard = ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) + 1 :=
    ofField.order_eq_card K ▸ hcard
  have h2 := two_ne_zero_of_odd_card hodd
  have hsub : O ⊆ (segreConic K).projectiveZeroSet K := by
    intro c hc
    by_cases hc₀ : c = Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)
    · subst hc₀; rw [(isHomogeneous_segreConic K).mem_projectiveZeroSet_mk_iff]; simp
    by_cases hc₁ : c = Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)
    · subst hc₁; rw [(isHomogeneous_segreConic K).mem_projectiveZeroSet_mk_iff]; simp
    by_cases hc₂ : c = Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)
    · subst hc₂; rw [(isHomogeneous_segreConic K).mem_projectiveZeroSet_mk_iff]; simp
    induction c using Projectivization.ind with | h v hv =>
    obtain ⟨t, ⟨hct, htc⟩, -⟩ :=
      ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
        (L := ℙ K (Fin 3 → K)) hO hcard' hc
    induction t using Projectivization.ind with | h b hb =>
    have hb2 : b 2 ≠ 0 := fun h0 ↦ hc₂ <| ((isTangentLine_of_mem_iff hc hct).mp htc _ he₂ <|
      (mem_mk_iff_dot3 _ hb).mpr (by simp [h0])).symm
    have hrel1 : b 2 * (v 0 + v 2) = b 1 * (v 0 + v 1) :=
      desargues_tangent_rel_std hodd hO hcard he₀ he₁ he₂ ht₂ ht₃ hv hb hc hc₀ hc₁ hc₂ hct htc
    let e := (collineationOfMatrix (cyclicShiftGL K)).toIso
    have hePt1 : e.pointEquiv (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)) =
        Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) := by
      change (collineationOfMatrix (cyclicShiftGL K)).pointEquiv _ = _
      rw [cyclicShift_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by ext i; fin_cases i <;> simp⟩
    have hePt2 : e.pointEquiv (Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)) =
        Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) := by
      change (collineationOfMatrix (cyclicShiftGL K)).pointEquiv _ = _
      rw [cyclicShift_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by ext i; fin_cases i <;> simp⟩
    have hePt0 : e.pointEquiv (Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)) =
        Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) := by
      change (collineationOfMatrix (cyclicShiftGL K)).pointEquiv _ = _
      rw [cyclicShift_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by ext i; fin_cases i <;> simp⟩
    have ht₂' : IsTangentLine (e.pointEquiv '' O) (tangentPencil₂ (-1)) := by
      have hEq : e.lineEquiv (tangentPencil₃ (-1)) = tangentPencil₂ (-1) := by
        change (collineationOfMatrix (cyclicShiftGL K)).lineEquiv _ = _
        rw [tangentPencil₃_def, tangentPencil₂_def, cyclicShift_lineEquiv_mk,
          Projectivization.mk_eq_mk_iff']
        exact ⟨1, by ext i; fin_cases i <;> simp⟩
      exact hEq ▸ e.isTangentLine_iff.mpr ht₃
    have ht₃' : IsTangentLine (e.pointEquiv '' O) (tangentPencil₃ (-1)) := by
      have hEq : e.lineEquiv (tangentPencil₁ (-1)) = tangentPencil₃ (-1) := by
        change (collineationOfMatrix (cyclicShiftGL K)).lineEquiv _ = _
        rw [tangentPencil₁_def, tangentPencil₃_def, cyclicShift_lineEquiv_mk,
          Projectivization.mk_eq_mk_iff']
        exact ⟨1, by ext i; fin_cases i <;> simp⟩
      exact hEq ▸ e.isTangentLine_iff.mpr ht₁
    have hrel2_raw := desargues_tangent_rel_std hodd (e.isOval_iff.mpr hO)
      (by rw [Set.ncard_image_of_injective _ e.pointEquiv.injective, hcard])
      ⟨_, he₁, hePt1⟩ ⟨_, he₂, hePt2⟩ ⟨_, he₀, hePt0⟩ ht₂' ht₃'
      (cyclic_vec_ne_zero hv) (cyclic_vec_ne_zero hb)
      ⟨_, hc, cyclicShift_pointEquiv_mk hv⟩
      (fun h ↦ hc₁ (e.pointEquiv.injective
        ((cyclicShift_pointEquiv_mk hv).trans (h.trans hePt1.symm))))
      (fun h ↦ hc₂ (e.pointEquiv.injective
        ((cyclicShift_pointEquiv_mk hv).trans (h.trans hePt2.symm))))
      (fun h ↦ hc₀ (e.pointEquiv.injective
        ((cyclicShift_pointEquiv_mk hv).trans (h.trans hePt0.symm))))
      (by
        rw [← cyclicShift_pointEquiv_mk hv, ← cyclicShift_lineEquiv_mk hb]
        exact e.mem_iff.mpr hct)
      (by rw [← cyclicShift_lineEquiv_mk hb]; exact e.isTangentLine_iff.mpr htc)
    have hrel2 : b 0 * (v 0 + v 1) = b 2 * (v 1 + v 2) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at hrel2_raw
      linear_combination hrel2_raw
    have hbv : v 0 * b 0 + v 1 * b 1 + v 2 * b 2 = 0 := (mem_mk_iff_dot3 hv hb).mp hct
    have h2b2 : (2 * b 2) * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) = 0 := by
      linear_combination (v 0 + v 1) * hbv - v 0 * hrel2 + v 1 * hrel1
    rw [(isHomogeneous_segreConic K).mem_projectiveZeroSet_mk_iff hv, MvPolynomial.aeval_eq_eval,
      eval_segreConic_eq]
    exact (mul_eq_zero.mp h2b2).resolve_left (mul_ne_zero h2 hb2)
  have hconic_card := (isSmoothConic_segreConic K).ncard_projectiveZeroSet_eq
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)

private lemma exists_three_distinct_mem {α : Type*} [Finite α] {s : Set α} (h3 : 3 ≤ s.ncard) :
    ∃ p₁ p₂ p₃ : α, p₁ ∈ s ∧ p₂ ∈ s ∧ p₃ ∈ s ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  obtain ⟨p₁, hp₁⟩ : s.Nonempty := (Set.ncard_pos (Set.toFinite s)).mp (by omega)
  have hc1 : (s \ {p₁}).ncard = s.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hp₁
  obtain ⟨p₂, hp₂, h₂₁⟩ : (s \ {p₁}).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hc2 : ((s \ {p₁}) \ {p₂}).ncard = (s \ {p₁}).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem ⟨hp₂, h₂₁⟩
  obtain ⟨p₃, ⟨hp₃, h₃₁⟩, h₃₂⟩ : ((s \ {p₁}) \ {p₂}).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, fun h ↦ h₂₁ (h ▸ Set.mem_singleton p₁),
    fun h ↦ h₃₁ (h ▸ Set.mem_singleton p₁), fun h ↦ h₃₂ (h ▸ Set.mem_singleton p₂)⟩

/-- Every `(q + 1)`-oval in `PG₂(K)` over a finite field `K` of odd order is projectively
equivalent to the canonical Segre conic `(segreConic K).projectiveZeroSet K`. -/
theorem segre_theorem_projectively_equivalent {K : Type*} [Field K] [Finite K]
    (hodd : Odd (Nat.card K)) {O : Set (ℙ K (Fin 3 → K))}
    (hO : IsOval (ℙ K (Fin 3 → K)) O) (hcard : O.ncard = Nat.card K + 1) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) K,
      O = (collineationOfMatrix A).pointEquiv '' (segreConic K).projectiveZeroSet K := by
  let _ := ofField.projectivePlane K
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
    exists_three_distinct_mem (s := O) (by have := three_le_card_of_odd_card hodd; omega)
  have htri : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ := fun ⟨l, hl₁, hl₂, hl₃⟩ ↦ by
    rcases hO l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃ with h | h | h
    · exact h₁₂ h
    · exact h₁₃ h
    · exact h₂₃ h
  obtain ⟨A₁, hA₁1, hA₁2, hA₁3⟩ := exists_collineation_stdBasis_eq htri
  let e₁ := (collineationOfMatrix A₁).toIso.symm
  let O₁ : Set (ℙ K (Fin 3 → K)) := e₁.pointEquiv '' O
  have hO₁ : IsOval (ℙ K (Fin 3 → K)) O₁ := e₁.isOval_iff.mpr hO
  have hcard₁ : O₁.ncard = Nat.card K + 1 := by
    rw [Set.ncard_image_of_injective _ e₁.pointEquiv.injective, hcard]
  have hcard₁' : O₁.ncard = ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) + 1 :=
    ofField.order_eq_card K ▸ hcard₁
  have he₀ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ O₁ :=
    ⟨p₁, hp₁, by rw [← hA₁1]; exact e₁.pointEquiv.apply_symm_apply _⟩
  have he₁ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ O₁ :=
    ⟨p₂, hp₂, by rw [← hA₁2]; exact e₁.pointEquiv.apply_symm_apply _⟩
  have he₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ O₁ :=
    ⟨p₃, hp₃, by rw [← hA₁3]; exact e₁.pointEquiv.apply_symm_apply _⟩
  obtain ⟨t₁, ht₁, -⟩ := ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
    (L := ℙ K (Fin 3 → K)) hO₁ hcard₁' he₀
  obtain ⟨t₂, ht₂, -⟩ := ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
    (L := ℙ K (Fin 3 → K)) hO₁ hcard₁' he₁
  obtain ⟨t₃, ht₃, -⟩ := ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one
    (L := ℙ K (Fin 3 → K)) hO₁ hcard₁' he₂
  have htriStd := isTriangle_stdBasis K
  obtain ⟨k₁, rfl, -⟩ := existsUnique_eq_tangentPencil₁ ht₁.1
    (fun h ↦ htriStd.ne₁₂ ((isTangentLine_of_mem_iff he₀ ht₁.1).mp ht₁.2 _ he₁ h).symm)
  obtain ⟨k₂, rfl, -⟩ := existsUnique_eq_tangentPencil₂ ht₂.1
    (fun h ↦ htriStd.ne₂₃ ((isTangentLine_of_mem_iff he₁ ht₂.1).mp ht₂.2 _ he₂ h).symm)
  obtain ⟨k₃, rfl, -⟩ := existsUnique_eq_tangentPencil₃ ht₃.1
    (fun h ↦ htriStd.ne₁₃ ((isTangentLine_of_mem_iff he₂ ht₃.1).mp ht₃.2 _ he₀ h))
  have hprod : k₁ * k₂ * k₃ = -1 :=
    segre_tangent_product_eq_neg_one hO₁ hcard₁ he₀ he₁ he₂ ht₁.2 ht₂.2 ht₃.2
  have hk₁ : k₁ ≠ 0 := fun h ↦ by simp [h] at hprod
  have hk₂ : k₂ ≠ 0 := fun h ↦ by simp [h] at hprod
  have hDdet : (Matrix.diagonal ![1, k₁ * k₂, -k₂]).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero hk₁ hk₂)) (neg_ne_zero.mpr hk₂)
  let D := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, k₁ * k₂, -k₂]) hDdet
  let eD := (collineationOfMatrix D).toIso.symm
  let O₂ : Set (ℙ K (Fin 3 → K)) := eD.pointEquiv '' O₁
  have hDfix (v : Fin 3 → K) (hv : v ≠ 0) (c : K) (hDv : D.val.mulVec v = c • v) :
      eD.pointEquiv (Projectivization.mk K v hv) = Projectivization.mk K v hv := by
    have hfw : (collineationOfMatrix D).pointEquiv (Projectivization.mk K v hv) =
        Projectivization.mk K v hv := by
      rw [collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']; exact ⟨c, hDv.symm⟩
    conv_lhs => rw [← hfw]
    exact Equiv.symm_apply_apply (collineationOfMatrix D).pointEquiv _
  have he₀₂ : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ O₂ :=
    ⟨_, he₀, hDfix _ (by simp) 1 (by ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal])⟩
  have he₁₂ : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ O₂ :=
    ⟨_, he₁, hDfix _ (by simp) (k₁ * k₂)
      (by ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal])⟩
  have he₂₂ : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ O₂ :=
    ⟨_, he₂, hDfix _ (by simp) (-k₂) (by ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal])⟩
  have hDt₁ : eD.lineEquiv (tangentPencil₁ k₁) = tangentPencil₁ (-1) := by
    rw [tangentPencil₁_def, tangentPencil₁_def]
    change (collineationOfMatrix D).lineEquiv.symm _ = _
    rw [collineationOfMatrix_lineEquiv_symm_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨k₁ * k₂, ?_⟩; ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal]; ring
  have hDt₂ : eD.lineEquiv (tangentPencil₂ k₂) = tangentPencil₂ (-1) := by
    rw [tangentPencil₂_def, tangentPencil₂_def]
    change (collineationOfMatrix D).lineEquiv.symm _ = _
    rw [collineationOfMatrix_lineEquiv_symm_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨-k₂, ?_⟩; ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal]
  have hDt₃ : eD.lineEquiv (tangentPencil₃ k₃) = tangentPencil₃ (-1) := by
    rw [tangentPencil₃_def, tangentPencil₃_def]
    change (collineationOfMatrix D).lineEquiv.symm _ = _
    rw [collineationOfMatrix_lineEquiv_symm_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal]
    linear_combination hprod
  have hO₂_eq : O₂ = (segreConic K).projectiveZeroSet K :=
    segre_theorem_normalized hodd (eD.isOval_iff.mpr hO₁)
      (by rw [Set.ncard_image_of_injective _ eD.pointEquiv.injective, hcard₁])
      he₀₂ he₁₂ he₂₂ (hDt₁ ▸ eD.isTangentLine_iff.mpr ht₁.2)
      (hDt₂ ▸ eD.isTangentLine_iff.mpr ht₂.2) (hDt₃ ▸ eD.isTangentLine_iff.mpr ht₃.2)
  refine ⟨A₁ * D, ?_⟩
  ext p
  constructor
  · intro hp
    refine ⟨eD.pointEquiv (e₁.pointEquiv p), hO₂_eq ▸ ⟨e₁.pointEquiv p, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
    rw [collineationOfMatrix_mul_pointEquiv]
    change (collineationOfMatrix A₁).pointEquiv ((collineationOfMatrix D).pointEquiv
      ((collineationOfMatrix D).pointEquiv.symm ((collineationOfMatrix A₁).pointEquiv.symm p))) = p
    simp
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hO₂_eq.symm ▸ hq
    rw [collineationOfMatrix_mul_pointEquiv]
    change (collineationOfMatrix A₁).pointEquiv ((collineationOfMatrix D).pointEquiv
      ((collineationOfMatrix D).pointEquiv.symm ((collineationOfMatrix A₁).pointEquiv.symm p))) ∈ O
    simpa using hp

/-- **Segre's theorem**: every `(q + 1)`-oval `O` in `PG₂(K)` over a finite field `K` of odd order
is the projective zero set of a smooth conic `F ∈ K[X₀, X₁, X₂]`. -/
theorem segre_theorem {K : Type*} [Field K] [Finite K] (hodd : Odd (Nat.card K))
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1) :
    ∃ F : MvPolynomial (Fin 3) K, IsSmoothConic F ∧ O = F.projectiveZeroSet K := by
  obtain ⟨A, hA⟩ := segre_theorem_projectively_equivalent hodd hO hcard
  refine ⟨MvPolynomial.linearSubst (A⁻¹).val (segreConic K),
    (isSmoothConic_segreConic K).linearSubst (Matrix.GeneralLinearGroup.det_ne_zero A⁻¹), ?_⟩
  rw [projectiveZeroSet_linearSubst A (isHomogeneous_segreConic K), hA]

/-- **Segre's theorem (characteristic form)**: over a finite field `K` with `ringChar K ≠ 2`, every
`(q + 1)`-oval `O` in `PG₂(K)` is the projective zero set of a smooth conic `F ∈ K[X₀, X₁, X₂]`. -/
theorem segre_theorem_of_ringChar_ne_two {K : Type*} [Field K] [Finite K]
    (hchar : ringChar K ≠ 2) {O : Set (ℙ K (Fin 3 → K))}
    (hO : IsOval (ℙ K (Fin 3 → K)) O) (hcard : O.ncard = Nat.card K + 1) :
    ∃ F : MvPolynomial (Fin 3) K, IsSmoothConic F ∧ O = F.projectiveZeroSet K :=
  segre_theorem (odd_card_iff_ringChar_ne_two.mpr hchar) hO hcard

/-- **Segre's theorem (homogeneous degree-2 polynomial form)**: every `(q + 1)`-oval `O` in
`PG₂(K)` over a finite field `K` of odd order is the projective zero set of a nonzero homogeneous
polynomial `F ∈ K[X₀, X₁, X₂]` of degree `2`. -/
theorem segre_theorem_degree_two_eq {K : Type*} [Field K] [Finite K] (hodd : Odd (Nat.card K))
    {O : Set (ℙ K (Fin 3 → K))} (hO : IsOval (ℙ K (Fin 3 → K)) O)
    (hcard : O.ncard = Nat.card K + 1) :
    ∃ F : MvPolynomial (Fin 3) K, F.IsHomogeneous 2 ∧ F ≠ 0 ∧ O = F.projectiveZeroSet K := by
  obtain ⟨F, hF, hEq⟩ := segre_theorem hodd hO hcard
  exact ⟨F, hF.1, fun h0 ↦ hF.2 ![1, 0, 0] (by simp) (by simp [h0]) (by ext i; simp [h0]), hEq⟩

private lemma eq_three_mixed_of_isHomogeneous_two {K : Type*} [CommRing K]
    {G : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous 2)
    (he0 : MvPolynomial.eval ![1, 0, 0] G = 0)
    (he1 : MvPolynomial.eval ![0, 1, 0] G = 0)
    (he2 : MvPolynomial.eval ![0, 0, 1] G = 0) :
    ∃ c₀₁ c₁₂ c₂₀ : K, ∀ v : Fin 3 → K,
      MvPolynomial.eval v G = c₀₁ * (v 0 * v 1) + c₁₂ * (v 1 * v 2) + c₂₀ * (v 2 * v 0) := by
  let d₀₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let d₁₂ : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  let d₂₀ : Fin 3 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 0 1
  have h200 : G.coeff (Finsupp.single 0 2) = 0 := by
    rw [hG.coeff_single_eq_eval 0, show Pi.single (0 : Fin 3) (1 : K) = ![1, 0, 0] by
      ext j; fin_cases j <;> rfl, he0]
  have h020 : G.coeff (Finsupp.single 1 2) = 0 := by
    rw [hG.coeff_single_eq_eval 1, show Pi.single (1 : Fin 3) (1 : K) = ![0, 1, 0] by
      ext j; fin_cases j <;> rfl, he1]
  have h002 : G.coeff (Finsupp.single 2 2) = 0 := by
    rw [hG.coeff_single_eq_eval 2, show Pi.single (2 : Fin 3) (1 : K) = ![0, 0, 1] by
      ext j; fin_cases j <;> rfl, he2]
  let c₀₁ := G.coeff d₀₁
  let c₁₂ := G.coeff d₁₂
  let c₂₀ := G.coeff d₂₀
  let R : MvPolynomial (Fin 3) K :=
    MvPolynomial.monomial d₀₁ c₀₁ + MvPolynomial.monomial d₁₂ c₁₂ +
      MvPolynomial.monomial d₂₀ c₂₀
  have h12' : d₀₁ ≠ d₁₂ := fun h ↦ by have := DFunLike.congr_fun h 0; simp [d₀₁, d₁₂] at this
  have h20' : d₀₁ ≠ d₂₀ := fun h ↦ by have := DFunLike.congr_fun h 1; simp [d₀₁, d₂₀] at this
  have h21' : d₁₂ ≠ d₂₀ := fun h ↦ by have := DFunLike.congr_fun h 1; simp [d₁₂, d₂₀] at this
  have hGR : G = R := by
    ext d
    by_cases h01 : d = d₀₁
    · subst h01; simp [R, c₀₁, MvPolynomial.coeff_monomial, h12'.symm, h20'.symm]
    by_cases h12 : d = d₁₂
    · subst h12; simp [R, c₁₂, MvPolynomial.coeff_monomial, h12', h21'.symm]
    by_cases h20 : d = d₂₀
    · subst h20; simp [R, c₂₀, MvPolynomial.coeff_monomial, h20', h21']
    rw [show R.coeff d = 0 by
      simp [R, MvPolynomial.coeff_monomial, Ne.symm h01, Ne.symm h12, Ne.symm h20]]
    by_contra hc
    have hdeg := hG hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fin.sum_univ_three] at hdeg
    rcases hd0 : d 0 with _ | _ | _ | _ <;> rcases hd1 : d 1 with _ | _ | _ | _
    · exact hc (by convert h002; ext j; fin_cases j <;> simp [hd0, hd1, show d 2 = 2 by omega])
    · exact h12 (by ext j; fin_cases j <;> simp [d₁₂, hd0, hd1, show d 2 = 1 by omega])
    · exact hc (by convert h020; ext j; fin_cases j <;> simp [hd0, hd1, show d 2 = 0 by omega])
    · omega
    · exact h20 (by ext j; fin_cases j <;> simp [d₂₀, hd0, hd1, show d 2 = 1 by omega])
    · exact h01 (by ext j; fin_cases j <;> simp [d₀₁, hd0, hd1, show d 2 = 0 by omega])
    all_goals first | omega |
      exact hc (by convert h200; ext j; fin_cases j <;> simp [hd0, hd1, show d 2 = 0 by omega])
  refine ⟨c₀₁, c₁₂, c₂₀, fun v ↦ ?_⟩
  rw [hGR]
  simp [R, MvPolynomial.eval_monomial, Fin.prod_univ_three, d₀₁, d₁₂, d₂₀]
  ring

/-- Over any finite field `K` (of even or odd order), every smooth conic in `PG₂(K)` is
projectively equivalent to the canonical Segre conic `X₀ X₁ + X₁ X₂ + X₂ X₀` (`Segre.tex`,
Remark 17, lines 451–456). -/
theorem segre_theorem_conics_equiv_segreConic {K : Type*} [Field K] [Finite K]
    {F : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) K,
      F.projectiveZeroSet K =
        (collineationOfMatrix A).pointEquiv '' (segreConic K).projectiveZeroSet K := by
  have h2card : 2 ≤ Nat.card K := Finite.one_lt_card
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := exists_three_distinct_mem
    (s := F.projectiveZeroSet K) (by rw [hF.ncard_projectiveZeroSet_eq]; omega)
  have htri : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ := fun ⟨l, hl₁, hl₂, hl₃⟩ ↦ by
    rcases hF.isOval_projectiveZeroSet l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃ with h | h | h
    · exact h₁₂ h
    · exact h₁₃ h
    · exact h₂₃ h
  obtain ⟨A₁, hA₁1, hA₁2, hA₁3⟩ := exists_collineation_stdBasis_eq htri
  let G := MvPolynomial.linearSubst A₁.val F
  have hG : IsSmoothConic G := hF.linearSubst A₁.det_ne_zero
  have hG_img : G.projectiveZeroSet K =
      (collineationOfMatrix A₁).pointEquiv.symm '' F.projectiveZeroSet K := by
    have hsub := projectiveZeroSet_linearSubst A₁⁻¹ hF.1
    rw [inv_inv] at hsub
    change G.projectiveZeroSet K = _ at hsub
    rw [hsub]
    ext p; simp only [Set.mem_image, collineationOfMatrix_inv_pointEquiv]
  have he₀G : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈ G.projectiveZeroSet K := by
    rw [hG_img]; exact ⟨p₁, hp₁, by rw [← hA₁1, Equiv.symm_apply_apply]⟩
  have he₁G : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈ G.projectiveZeroSet K := by
    rw [hG_img]; exact ⟨p₂, hp₂, by rw [← hA₁2, Equiv.symm_apply_apply]⟩
  have he₂G : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈ G.projectiveZeroSet K := by
    rw [hG_img]; exact ⟨p₃, hp₃, by rw [← hA₁3, Equiv.symm_apply_apply]⟩
  obtain ⟨c₀₁, c₁₂, c₂₀, hGeval⟩ := eq_three_mixed_of_isHomogeneous_two hG.1
    (by simpa using (hG.1.mem_projectiveZeroSet_mk_iff _).mp he₀G)
    (by simpa using (hG.1.mem_projectiveZeroSet_mk_iff _).mp he₁G)
    (by simpa using (hG.1.mem_projectiveZeroSet_mk_iff _).mp he₂G)
  have hc₀₁ : c₀₁ ≠ 0 := fun h0 ↦
    not_line_subset_of_isSmoothConic hG (Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp))
      fun p hp ↦ by
        induction p using Projectivization.ind with | h v hv =>
        have hv2 : v 2 = 0 := by simpa using (mem_mk_iff_dot3 hv _).mp hp
        rw [hG.1.mem_projectiveZeroSet_mk_iff hv, MvPolynomial.aeval_eq_eval, hGeval]
        simp [h0, hv2]
  have hc₁₂ : c₁₂ ≠ 0 := fun h0 ↦
    not_line_subset_of_isSmoothConic hG (Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp))
      fun p hp ↦ by
        induction p using Projectivization.ind with | h v hv =>
        have hv0 : v 0 = 0 := by simpa using (mem_mk_iff_dot3 hv _).mp hp
        rw [hG.1.mem_projectiveZeroSet_mk_iff hv, MvPolynomial.aeval_eq_eval, hGeval]
        simp [h0, hv0]
  have hc₂₀ : c₂₀ ≠ 0 := fun h0 ↦
    not_line_subset_of_isSmoothConic hG (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp))
      fun p hp ↦ by
        induction p using Projectivization.ind with | h v hv =>
        have hv1 : v 1 = 0 := by simpa using (mem_mk_iff_dot3 hv _).mp hp
        rw [hG.1.mem_projectiveZeroSet_mk_iff hv, MvPolynomial.aeval_eq_eval, hGeval]
        simp [h0, hv1]
  have hDdet : (Matrix.diagonal ![c₁₂, c₂₀, c₀₁]).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero hc₁₂ hc₂₀) hc₀₁
  let D := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![c₁₂, c₂₀, c₀₁]) hDdet
  have hH_eq : (MvPolynomial.linearSubst D.val G).projectiveZeroSet K =
      (segreConic K).projectiveZeroSet K := by
    ext p; induction p using Projectivization.ind with | h v hv =>
    have hH2 : (MvPolynomial.linearSubst D.val G).IsHomogeneous 2 :=
      (hG.linearSubst D.det_ne_zero).1
    rw [hH2.mem_projectiveZeroSet_mk_iff hv,
      (isHomogeneous_segreConic K).mem_projectiveZeroSet_mk_iff hv,
      MvPolynomial.aeval_eq_eval, MvPolynomial.eval_linearSubst, hGeval, eval_segreConic_eq]
    have hDv0 : (D.val *ᵥ v) 0 = c₁₂ * v 0 := by simp [D, Matrix.mulVec_diagonal]
    have hDv1 : (D.val *ᵥ v) 1 = c₂₀ * v 1 := by simp [D, Matrix.mulVec_diagonal]
    have hDv2 : (D.val *ᵥ v) 2 = c₀₁ * v 2 := by simp [D, Matrix.mulVec_diagonal]
    rw [hDv0, hDv1, hDv2]
    have hprod_ne : c₀₁ * c₁₂ * c₂₀ ≠ 0 := mul_ne_zero (mul_ne_zero hc₀₁ hc₁₂) hc₂₀
    have hfac : c₀₁ * (c₁₂ * v 0 * (c₂₀ * v 1)) + c₁₂ * (c₂₀ * v 1 * (c₀₁ * v 2)) +
        c₂₀ * (c₀₁ * v 2 * (c₁₂ * v 0)) =
        (c₀₁ * c₁₂ * c₂₀) * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by ring
    rw [hfac, mul_eq_zero, or_iff_right_iff_imp]
    exact fun h ↦ absurd h hprod_ne
  have hH_img : (MvPolynomial.linearSubst D.val G).projectiveZeroSet K =
      (collineationOfMatrix D).pointEquiv.symm '' G.projectiveZeroSet K := by
    have hsub := projectiveZeroSet_linearSubst D⁻¹ hG.1
    rw [inv_inv] at hsub; rw [hsub]
    ext p; simp only [Set.mem_image, collineationOfMatrix_inv_pointEquiv]
  refine ⟨A₁ * D, ?_⟩
  ext p; constructor
  · intro hp
    have hpG : (collineationOfMatrix A₁).pointEquiv.symm p ∈ G.projectiveZeroSet K :=
      hG_img ▸ ⟨p, hp, rfl⟩
    have hpH : (collineationOfMatrix D).pointEquiv.symm
        ((collineationOfMatrix A₁).pointEquiv.symm p) ∈
        (segreConic K).projectiveZeroSet K :=
      hH_eq ▸ hH_img ▸ ⟨_, hpG, rfl⟩
    refine ⟨_, hpH, ?_⟩
    rw [collineationOfMatrix_mul_pointEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨r, hrG, hr⟩ := hH_img ▸ (hH_eq.symm ▸ hq)
    obtain ⟨s, hsF, hs⟩ := hG_img ▸ hrG
    rw [collineationOfMatrix_mul_pointEquiv, ← hr, Equiv.apply_symm_apply, ← hs,
      Equiv.apply_symm_apply]
    exact hsF

/-- Over any finite field `K` (of even or odd order), any two smooth conics in `PG₂(K)` are
projectively equivalent via a matrix collineation `collineationOfMatrix A` (`Segre.tex`, Remark 17,
lines 451–456). -/
theorem all_smooth_conics_projectively_equivalent {K : Type*} [Field K] [Finite K]
    {F G : MvPolynomial (Fin 3) K} (hF : IsSmoothConic F) (hG : IsSmoothConic G) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) K,
      G.projectiveZeroSet K = (collineationOfMatrix A).pointEquiv '' F.projectiveZeroSet K := by
  obtain ⟨AF, hAF⟩ := segre_theorem_conics_equiv_segreConic hF
  obtain ⟨AG, hAG⟩ := segre_theorem_conics_equiv_segreConic hG
  refine ⟨AG * AF⁻¹, ?_⟩
  rw [hAG, hAF]; ext p; simp only [Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(collineationOfMatrix AF).pointEquiv q, ⟨q, hq, rfl⟩, ?_⟩
    rw [collineationOfMatrix_mul_pointEquiv, collineationOfMatrix_inv_pointEquiv,
      Equiv.symm_apply_apply]
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [collineationOfMatrix_mul_pointEquiv, collineationOfMatrix_inv_pointEquiv,
      Equiv.symm_apply_apply]

end SegreTheorem

/-! ### 4. Concrete intended-domain witnesses in `PG₂(ZMod 2)`, `PG₂(ZMod 3)`, and `PG₂(ZMod 5)` -/

section ConcreteWitnesses

/-- In `PG₂(ZMod 3)`, the standard frame `stdFrameOval (ZMod 3)` coincides with the canonical Segre
conic `(segreConic (ZMod 3)).projectiveZeroSet (ZMod 3)` and satisfies the hypotheses of Segre's
theorem and the Lemma of the Tangents. -/
theorem stdFrameOval_zmodThree_eq_segreConic :
    stdFrameOval (ZMod 3) = (segreConic (ZMod 3)).projectiveZeroSet (ZMod 3) ∧
      (∃ F : MvPolynomial (Fin 3) (ZMod 3),
        IsSmoothConic F ∧ stdFrameOval (ZMod 3) = F.projectiveZeroSet (ZMod 3)) ∧
      (∃ t₁ t₂ t₃ s₁ s₂ s₃ : ℙ (ZMod 3) (Fin 3 → ZMod 3),
        IsTangentLine (stdFrameOval (ZMod 3)) t₁ ∧
        IsTangentLine (stdFrameOval (ZMod 3)) t₂ ∧
        IsTangentLine (stdFrameOval (ZMod 3)) t₃ ∧
        (s₁ ∈ t₂ ∧ s₁ ∈ t₃) ∧ (s₂ ∈ t₁ ∧ s₂ ∈ t₃) ∧ (s₃ ∈ t₁ ∧ s₃ ∈ t₂) ∧
        IsTriangle (ℙ (ZMod 3) (Fin 3 → ZMod 3)) s₁ s₂ s₃ ∧
        InPerspective (ℙ (ZMod 3) (Fin 3 → ZMod 3))
          (Projectivization.mk (ZMod 3) (![1, 0, 0] : Fin 3 → ZMod 3) (by simp))
          (Projectivization.mk (ZMod 3) (![0, 1, 0] : Fin 3 → ZMod 3) (by simp))
          (Projectivization.mk (ZMod 3) (![0, 0, 1] : Fin 3 → ZMod 3) (by simp)) s₁ s₂ s₃) := by
  have hO := isOval_stdFrameOval (ZMod 3)
  have hodd : Odd (Nat.card (ZMod 3)) := by rw [Nat.card_zmod]; exact ⟨1, rfl⟩
  have hcard : (stdFrameOval (ZMod 3)).ncard = Nat.card (ZMod 3) + 1 := by
    rw [ncard_stdFrameOval, Nat.card_zmod]
  have hsub : stdFrameOval (ZMod 3) ⊆ (segreConic (ZMod 3)).projectiveZeroSet (ZMod 3) := by
    intro p hp; rw [stdFrameOval_def] at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      rw [(isHomogeneous_segreConic (ZMod 3)).mem_projectiveZeroSet_mk_iff] <;>
      simp only [MvPolynomial.aeval_eq_eval, eval_segreConic_eq, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Matrix.cons_val] <;>
      decide
  have hEq : stdFrameOval (ZMod 3) = (segreConic (ZMod 3)).projectiveZeroSet (ZMod 3) :=
    Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard, (isSmoothConic_segreConic (ZMod 3)).ncard_projectiveZeroSet_eq])
      (Set.toFinite _)
  have htri := isTriangle_stdBasis (ZMod 3)
  obtain ⟨t₁, t₂, t₃, s₁, s₂, s₃, ht₁, ht₂, ht₃, _, _, _, hs₁, hs₂, hs₃, _, hTs, hpersp⟩ :=
    lemma_of_tangents_exists hodd hO hcard
      (by simp [stdFrameOval_def]) (by simp [stdFrameOval_def]) (by simp [stdFrameOval_def])
      htri.ne₁₂ htri.ne₁₃ htri.ne₂₃
  exact ⟨hEq, segre_theorem hodd hO hcard,
    ⟨t₁, t₂, t₃, s₁, s₂, s₃, ht₁.2, ht₂.2, ht₃.2, hs₁, hs₂, hs₃, hTs, hpersp⟩⟩

/-- In `PG₂(ZMod 5)`, the canonical Segre conic `(segreConic (ZMod 5)).projectiveZeroSet (ZMod 5)`
is a `6`-point maximal oval satisfying the hypotheses of Segre's theorem and the Lemma of the
Tangents on its coordinate vertices `[1 : 0 : 0]`, `[0 : 1 : 0]`, `[0 : 0 : 1]`. -/
theorem segreConic_zmodFive_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let O := (segreConic (ZMod 5)).projectiveZeroSet (ZMod 5)
    IsOval (ℙ (ZMod 5) (Fin 3 → ZMod 5)) O ∧
      O.ncard = 6 ∧
      (∃ F : MvPolynomial (Fin 3) (ZMod 5), IsSmoothConic F ∧ O = F.projectiveZeroSet (ZMod 5)) ∧
      (∃ t₁ t₂ t₃ s₁ s₂ s₃ : ℙ (ZMod 5) (Fin 3 → ZMod 5),
        IsTangentLine O t₁ ∧ IsTangentLine O t₂ ∧ IsTangentLine O t₃ ∧
        (s₁ ∈ t₂ ∧ s₁ ∈ t₃) ∧ (s₂ ∈ t₁ ∧ s₂ ∈ t₃) ∧ (s₃ ∈ t₁ ∧ s₃ ∈ t₂) ∧
        IsTriangle (ℙ (ZMod 5) (Fin 3 → ZMod 5)) s₁ s₂ s₃ ∧
        InPerspective (ℙ (ZMod 5) (Fin 3 → ZMod 5))
          (Projectivization.mk (ZMod 5) (![1, 0, 0] : Fin 3 → ZMod 5) (by simp))
          (Projectivization.mk (ZMod 5) (![0, 1, 0] : Fin 3 → ZMod 5) (by simp))
          (Projectivization.mk (ZMod 5) (![0, 0, 1] : Fin 3 → ZMod 5) (by simp)) s₁ s₂ s₃) := by
  intro _ O
  have hsm := isSmoothConic_segreConic (ZMod 5)
  have hO := hsm.isOval_projectiveZeroSet
  have hodd : Odd (Nat.card (ZMod 5)) := by rw [Nat.card_zmod]; exact ⟨2, rfl⟩
  have hcard : O.ncard = Nat.card (ZMod 5) + 1 := hsm.ncard_projectiveZeroSet_eq
  have htri := isTriangle_stdBasis (ZMod 5)
  obtain ⟨t₁, t₂, t₃, s₁, s₂, s₃, ht₁, ht₂, ht₃, _, _, _, hs₁, hs₂, hs₃, _, hTs, hpersp⟩ :=
    lemma_of_tangents_exists hodd hO hcard
      ((isHomogeneous_segreConic (ZMod 5)).mem_projectiveZeroSet_mk_iff _ |>.mpr (by simp))
      ((isHomogeneous_segreConic (ZMod 5)).mem_projectiveZeroSet_mk_iff _ |>.mpr (by simp))
      ((isHomogeneous_segreConic (ZMod 5)).mem_projectiveZeroSet_mk_iff _ |>.mpr (by simp))
      htri.ne₁₂ htri.ne₁₃ htri.ne₂₃
  exact ⟨hO, by rw [hcard, Nat.card_zmod], segre_theorem hodd hO hcard,
    ⟨t₁, t₂, t₃, s₁, s₂, s₃, ht₁.2, ht₂.2, ht₃.2, hs₁, hs₂, hs₃, hTs, hpersp⟩⟩

/-- In even order `PG₂(ZMod 2)`, `parabolaConic (ZMod 2)` and `segreConic (ZMod 2)` are distinct
`3`-point smooth conics that are projectively equivalent by
`all_smooth_conics_projectively_equivalent`. -/
theorem all_smooth_conics_zmodTwo_witness :
    Even (Nat.card (ZMod 2)) ∧
      IsSmoothConic (parabolaConic (ZMod 2)) ∧
      IsSmoothConic (segreConic (ZMod 2)) ∧
      ((parabolaConic (ZMod 2)).projectiveZeroSet (ZMod 2)).ncard = 3 ∧
      ∃ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
        (segreConic (ZMod 2)).projectiveZeroSet (ZMod 2) =
          (collineationOfMatrix A).pointEquiv ''
            (parabolaConic (ZMod 2)).projectiveZeroSet (ZMod 2) := by
  have hP := isSmoothConic_parabolaConic (ZMod 2)
  have hS := isSmoothConic_segreConic (ZMod 2)
  refine ⟨by rw [Nat.card_zmod]; exact ⟨1, rfl⟩, hP, hS,
    by rw [hP.ncard_projectiveZeroSet_eq, Nat.card_zmod],
    all_smooth_conics_projectively_equivalent hP hS⟩

end ConcreteWitnesses

end Papers.arxiv_2301_05171

end
