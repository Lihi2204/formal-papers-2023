module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2308_05246.AssocClassification
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs
public import Papers.arxiv_2308_05246.FrobeniusSolve
public import Papers.arxiv_2308_05246.FrobeniusTFAE
public import Papers.arxiv_2308_05246.MatrixForms

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete Classification of Two-Dimensional Frobenius Algebras over Any Base Field

Complete isomorphism classification of nontrivial two-dimensional associative Frobenius pairs
`(A, σ)` over an arbitrary base field `F`, covering `Char(F) ≠ 2` (in particular `Char(F) ≠ 2, 3`),
`Char(F) = 2`, and `Char(F) = 3`, together with exact within-family `FrobeniusPairEquiv` criteria,
cross-family pairwise disjointness, the zero-multiplication boundary case, and compiling
counterexamples for the Section 4 errata of `arXiv:2308.05246`, proved under standard Lean axioms.

## Main declarations

- Classification theorems: `frobenius_classification_charNe2`, `frobenius_classification_char2`,
  `frobenius_classification_char3`, and `frobenius_classification_any_field`.
- `FrobeniusPairEquiv` within-family criteria and cross-family disjointness:
  `pairEquiv_algA3_100_iff`, `pairEquiv_algA3_half_0_half_iff`,
  `pairEquiv_algA3_half_a4_half_iff`, `pairEquiv_algA3_3_2a42_iff`, `pairEquiv_algA13_iff`,
  `pairEquiv_algA4_2_diag_iff`, `pairEquiv_algA4_2_antidiag_iff`,
  `pairEquiv_algA11_2_diag_iff`, `pairEquiv_algA11_2_antidiag_iff`, `pairEquiv_algA12_2_iff`,
  `pairwise_disjoint_pairEquiv_charNe2`, `pairwise_disjoint_pairEquiv_char2`,
  `pairwise_disjoint_pairEquiv_char3`.
- Trivial zero-multiplication boundary remark: `isFrobeniusPair_zero_iff`.
- Section 4 errata counterexamples over `ℚ`, `ZMod 2`, `GF4`, and `ZMod 3`:
  `frob_charNe2_cross_param_rat`, `frob_char2_a42_erratum_gf4`,
  `frob_char2_a11_2_item6_erratum_gf4`, `frob_char2_a11_2_item7_overlap_zmod2`,
  `frob_char2_a12_2_missed_zmod2`, `frob_char3_a3_3_202_overlap_zmod3`,
  `frob_char3_a3_3_2a42_erratum_zmod3`.

## Source correspondence and errata

- `main.tex` Section 4 (`theor`, lines 928–1249): repaired complete
  classification over all characteristics and concrete counterexamples documenting missed orbits,
  duplicate representatives, and non-Frobenius claimed equivalences in the source theorem.
-/

public section

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Private transport helpers -/

section Helpers

variable {F : Type*} [Field F]

private theorem isNonZeroMul_of_pairEquiv {A B : Type*} [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] {σ : LinearMap.BilinForm F A}
    {τ : LinearMap.BilinForm F B} (e : σ ≃ₚ[F] τ) (h : NonAssocAlgebra.IsNonZeroMul A) :
    NonAssocAlgebra.IsNonZeroMul B := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨e x, e y, fun h0 ↦ hxy (e.injective ?_)⟩
  rw [e.map_mul, e.map_zero]; exact h0

private theorem pairEquiv_trans_changeBasis {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    {σ : LinearMap.BilinForm F A} {M N : StructMatrix F} {S : Matrix (Fin 2) (Fin 2) F}
    {g : GL (Fin 2) F} (e : σ ≃ₚ[F] bilinOfMatrix M S) (hcb : M.changeBasis g = N) :
    ∃ T : Matrix (Fin 2) (Fin 2) F, Nonempty (σ ≃ₚ[F] bilinOfMatrix N T) := by
  refine ⟨congMat g.1 S, ⟨e.trans ?_⟩⟩
  rw [← hcb]; exact changeBasisPairEquiv M S g

private theorem pairEquiv_trans_algPairCong {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    {σ : LinearMap.BilinForm F A} {M N : StructMatrix F} {S T : Matrix (Fin 2) (Fin 2) F}
    (e : σ ≃ₚ[F] bilinOfMatrix M S) (h : AlgPairCong M S N T) :
    Nonempty (σ ≃ₚ[F] bilinOfMatrix N T) := by
  obtain ⟨e'⟩ := (algPairCong_iff_nonempty_pairEquiv M N S T).mp h
  exact ⟨e.trans e'⟩

private theorem pairEquiv_trans_algPairOrbit {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    {σ : LinearMap.BilinForm F A} {M : StructMatrix F} {S T : Matrix (Fin 2) (Fin 2) F}
    (e : σ ≃ₚ[F] bilinOfMatrix M S) (h : AlgPairOrbit M S T) :
    Nonempty (σ ≃ₚ[F] bilinOfMatrix M T) :=
  pairEquiv_trans_algPairCong e ((algPairOrbit_def M S T).mp h)

end Helpers

/-! ### Main classification theorems across all characteristics -/

section Classification

variable {F : Type*} [Field F]

/-- **Classification of nontrivial 2D Frobenius algebras (`Char(F) ≠ 2`).**
Every nontrivial two-dimensional associative Frobenius pair `(A, σ)` over a field `F` with
`(2 : F) ≠ 0` (in particular, whenever `Char(F) ≠ 2, 3`) is Frobenius-pair isomorphic to one of
the four canonical families `A_3(1, 0, 0)`, `A_3(1/2, 0, 1/2)`, `A_3(1/2, α₄, 1/2)` (`α₄ ≠ 0`),
or `A_{13}`. -/
theorem frobenius_classification_charNe2 {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hFrob : IsFrobeniusPair σ) :
    (∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) (mat2 a 0 0 d))) ∨
    (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0))) ∨
    (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
      Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a)))) ∨
    (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) (mat2 0 b b 0))) := by
  obtain ⟨M, S, ⟨e₀⟩⟩ := exists_pairEquiv_structMatrix hdim σ
  have hFrobM : IsFrobeniusPair (bilinOfMatrix M S) :=
    (FrobeniusPairEquiv.isFrobeniusPair_congr e₀).mp hFrob
  have hassM : IsAssocStruct M := (isAssocStruct_iff M).mpr hFrobM.mul_assoc
  have hnzM : NonAssocAlgebra.IsNonZeroMul M.Alg := isNonZeroMul_of_pairEquiv e₀ hnz
  rcases structMatrix_charNe2 M hassM hnzM h2 with
    ⟨g, hcb⟩ | ⟨g, hcb⟩ | ⟨g, hcb⟩ | ⟨α₄, g, hcb⟩ | ⟨g, hcb⟩
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    have hFT := (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob
    obtain ⟨_, hdet, hf⟩ := (isFrobeniusPair_structMatrix_iff _ T).mp hFT
    have hT := form2Cond_algA3_100_eq_mat2 hf
    have had : T 0 0 * T 1 1 ≠ 0 := by rw [hT, mat2_det, mul_zero, sub_zero] at hdet; exact hdet
    exact Or.inl ⟨T 0 0, T 1 1, had, ⟨hT ▸ e⟩⟩
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    exact absurd ⟨T, (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob⟩
      not_exists_isFrobeniusPair_algA3_101
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    exact absurd ⟨T, (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob⟩
      (not_exists_isFrobeniusPair_algA3_half00 h2)
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    have hFT := (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob
    obtain ⟨_, hdet, hf⟩ := (isFrobeniusPair_structMatrix_iff _ T).mp hFT
    obtain ⟨hT, hdetEq⟩ := form2Cond_algA3_half_a4_half_eq_mat2 h2 hf
    by_cases hα : α₄ = 0
    · subst hα
      simp only [mul_zero, zero_mul, zero_sub] at hT hdetEq
      have hb : T 0 1 ≠ 0 := fun hb0 ↦
        hdet (by rw [hdetEq, hb0, zero_pow (by decide : 2 ≠ 0), neg_zero])
      refine Or.inr (Or.inl ⟨T 0 0, pairEquiv_trans_algPairOrbit (hT ▸ e)
        (algPairOrbit_algA3_half_0_half_reduce h2 (T 0 0) hb)⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨α₄, T 0 0, T 0 1, hα, hdetEq ▸ hdet, ⟨hT ▸ e⟩⟩))
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    have hFT := (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob
    obtain ⟨_, hdet, hf⟩ := (isFrobeniusPair_structMatrix_iff _ T).mp hFT
    obtain ⟨hT, hdetEq⟩ := form2Cond_algA13_eq_mat2 hf
    have hb : T 0 1 ≠ 0 := fun hb0 ↦
      hdet (by rw [hdetEq, hb0, zero_pow (by decide : 2 ≠ 0), neg_zero])
    exact Or.inr (Or.inr (Or.inr ⟨T 0 1, hb,
      pairEquiv_trans_algPairOrbit (hT ▸ e) (algPairOrbit_algA13_kill_diag h2 (T 0 0) hb)⟩))

/-- **Classification of nontrivial 2D Frobenius algebras (`Char(F) = 2`).**
Every nontrivial two-dimensional associative Frobenius pair `(A, σ)` over a field `F` with
`(2 : F) = 0` is Frobenius-pair isomorphic to one of the six canonical families:
`A_{3,2}(1, 0, 0)`, diagonal or antidiagonal `A_{4,2}(1, β₁, 0)`, diagonal or antidiagonal
`A_{11,2}(β₁)`, or `A_{12,2}` with `mat2 a b b 0` (`b ≠ 0`, arbitrary `a ∈ F`). -/
theorem frobenius_classification_char2 {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hFrob : IsFrobeniusPair σ) :
    (∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) (mat2 a 0 0 d))) ∨
    (∃ β₁ d : F, β₁ * d ≠ 0 ∧
      Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
    (∃ β₁ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0))) ∨
    (∃ β₁ d : F, β₁ ≠ 0 ∧ d ≠ 0 ∧
      Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
    (∃ β₁ : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0))) ∨
    (∃ a b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) (mat2 a b b 0))) := by
  obtain ⟨M, S, ⟨e₀⟩⟩ := exists_pairEquiv_structMatrix hdim σ
  have hFrobM : IsFrobeniusPair (bilinOfMatrix M S) :=
    (FrobeniusPairEquiv.isFrobeniusPair_congr e₀).mp hFrob
  have hassM : IsAssocStruct M := (isAssocStruct_iff M).mpr hFrobM.mul_assoc
  have hnzM : NonAssocAlgebra.IsNonZeroMul M.Alg := isNonZeroMul_of_pairEquiv e₀ hnz
  rcases structMatrix_char2 M hassM hnzM with
    ⟨g, hcb⟩ | ⟨g, hcb⟩ | ⟨β₁, g, hcb⟩ | ⟨g, hcb⟩ | ⟨β₁, g, hcb⟩ | ⟨g, hcb⟩
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    have hFT := (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob
    obtain ⟨_, hdet, hf⟩ := (isFrobeniusPair_structMatrix_iff _ T).mp hFT
    have hT := form2Cond_algA3_100_eq_mat2 hf
    have had : T 0 0 * T 1 1 ≠ 0 := by rw [hT, mat2_det, mul_zero, sub_zero] at hdet; exact hdet
    exact Or.inl ⟨T 0 0, T 1 1, had, ⟨hT ▸ e⟩⟩
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    exact absurd ⟨T, (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob⟩
      not_exists_isFrobeniusPair_algA3_101
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    have hFT := (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob
    obtain ⟨_, hdet, hf⟩ := (isFrobeniusPair_structMatrix_iff _ T).mp hFT
    rcases algPairCong_algA4_2_frob_cases h2 β₁ hf hdet with
      ⟨β'₁, d, hβd, hcong⟩ | ⟨b, hb, hT⟩
    · exact Or.inr (Or.inl ⟨β'₁, d, hβd, pairEquiv_trans_algPairCong e hcong⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨β₁, b, hb, ⟨hT ▸ e⟩⟩))
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    exact absurd ⟨T, (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob⟩
      not_exists_isFrobeniusPair_algA6_2
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    have hFT := (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob
    obtain ⟨_, hdet, hf⟩ := (isFrobeniusPair_structMatrix_iff _ T).mp hFT
    rcases algPairCong_algA11_2_frob_cases h2 β₁ hf hdet with
      ⟨β'₁, d, hβ, hd, hcong⟩ | ⟨β'₁, hcong⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨β'₁, d, hβ, hd, pairEquiv_trans_algPairCong e hcong⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β'₁, pairEquiv_trans_algPairCong e hcong⟩))))
  · obtain ⟨T, ⟨e⟩⟩ := pairEquiv_trans_changeBasis e₀ hcb
    have hFT := (FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hFrob
    obtain ⟨_, hdet, hf⟩ := (isFrobeniusPair_structMatrix_iff _ T).mp hFT
    obtain ⟨hT, hdetEq⟩ := form2Cond_algA13_eq_mat2 hf
    have hb : T 0 1 ≠ 0 := fun hb0 ↦
      hdet (by rw [hdetEq, hb0, zero_pow (by decide : 2 ≠ 0), neg_zero])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨T 0 0, T 0 1, hb, ⟨hT ▸ e⟩⟩))))

/-- **Classification of nontrivial 2D Frobenius algebras (`Char(F) = 3`).**
Every nontrivial two-dimensional associative Frobenius pair `(A, σ)` over a field `F` with
`(3 : F) = 0` is Frobenius-pair isomorphic to one of the four canonical families `A_{3,3}(1, 0, 0)`,
`A_{3,3}(2, 0, 2)`, `A_{3,3}(2, α₄, 2)` (`α₄ ≠ 0`), or `A_{13,3}`. -/
theorem frobenius_classification_char3 {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hFrob : IsFrobeniusPair σ) :
    (∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) (mat2 a 0 0 d))) ∨
    (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a 1 1 0))) ∨
    (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
      Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a)))) ∨
    (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) (mat2 0 b b 0))) := by
  rcases frobenius_classification_charNe2 (two_ne_zero_of_three_eq_zero h3) hdim hnz hFrob with
    ⟨a, d, had, h⟩ | ⟨a, h⟩ | ⟨α₄, a, b, hα, hdet, h⟩ | ⟨b, hb, h⟩
  · exact Or.inl ⟨a, d, had, h⟩
  · exact Or.inr (Or.inl ⟨a, algA3_3_2a42_eq_algA3_half_a4_half h3 0 ▸ h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨α₄, a, b, hα, hdet,
      algA3_3_2a42_eq_algA3_half_a4_half h3 α₄ ▸ h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b, hb, h⟩))

/-- **Complete classification over an arbitrary base field `F`.**
Splits any field `F` into `Char(F) = 2`, `Char(F) = 3`, or `Char(F) ≠ 2, 3` and returns the
corresponding canonical Frobenius pair classification. -/
theorem frobenius_classification_any_field {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hdim : Module.finrank F A = 2)
    (hnz : NonAssocAlgebra.IsNonZeroMul A) {σ : LinearMap.BilinForm F A}
    (hFrob : IsFrobeniusPair σ) :
    ((2 : F) = 0 ∧
      ((∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) (mat2 a 0 0 d))) ∨
       (∃ β₁ d : F, β₁ * d ≠ 0 ∧
         Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
       (∃ β₁ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0))) ∨
       (∃ β₁ d : F, β₁ ≠ 0 ∧ d ≠ 0 ∧
         Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
       (∃ β₁ : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0))) ∨
       (∃ a b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) (mat2 a b b 0))))) ∨
    ((3 : F) = 0 ∧
      ((∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) (mat2 a 0 0 d))) ∨
       (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a 1 1 0))) ∨
       (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
         Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a)))) ∨
       (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) (mat2 0 b b 0))))) ∨
    (((2 : F) ≠ 0 ∧ (3 : F) ≠ 0) ∧
      ((∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) (mat2 a 0 0 d))) ∨
       (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0))) ∨
       (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
         Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a)))) ∨
       (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) (mat2 0 b b 0))))) := by
  by_cases h2 : (2 : F) = 0
  · exact Or.inl ⟨h2, frobenius_classification_char2 h2 hdim hnz hFrob⟩
  · by_cases h3 : (3 : F) = 0
    · exact Or.inr (Or.inl ⟨h3, frobenius_classification_char3 h3 hdim hnz hFrob⟩)
    · exact Or.inr (Or.inr ⟨⟨h2, h3⟩, frobenius_classification_charNe2 h2 hdim hnz hFrob⟩)

end Classification

/-! ### Exact `FrobeniusPairEquiv` criteria and cross-family disjointness -/

section EquivalenceAndDisjointness

variable {F : Type*} [Field F]

/-- Exact `FrobeniusPairEquiv` criterion on `(A_3(1, 0, 0), mat2 a 0 0 d)`. -/
theorem pairEquiv_algA3_100_iff (a d a' d' : F) :
    Nonempty (bilinOfMatrix (algA3_100 F) (mat2 a 0 0 d) ≃ₚ[F]
      bilinOfMatrix (algA3_100 F) (mat2 a' 0 0 d')) ↔
      a' = a ∧ ∃ t : F, t ≠ 0 ∧ d' = t ^ 2 * d := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA3_100_iff a d a' d'

/-- Exact `FrobeniusPairEquiv` criterion on `(A_3(1/2, 0, 1/2), mat2 a 1 1 0)` (`Char ≠ 2`). -/
theorem pairEquiv_algA3_half_0_half_iff (h2 : (2 : F) ≠ 0) (a a' : F) :
    Nonempty (bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0) ≃ₚ[F]
      bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a' 1 1 0)) ↔ a' = a := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA3_half_0_half_iff h2 a a'

/-- Exact `FrobeniusPairEquiv` criterion on `(A_3(1/2, α₄, 1/2), mat2 a b b (2 * α₄ * a))`
allowing `α₄` to vary (`Char ≠ 2`). For fixed `α₄ ≠ 0`, `r ^ 2 = 1` reduces to `b' = ±b`. -/
theorem pairEquiv_algA3_half_a4_half_iff (h2 : (2 : F) ≠ 0) (α₄ α'₄ a b a' b' : F) :
    Nonempty (bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a)) ≃ₚ[F]
      bilinOfMatrix (algA3_half_a4_half α'₄) (mat2 a' b' b' (2 * α'₄ * a'))) ↔
      a' = a ∧ ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄ ∧ b' = r * b := by
  rw [← algPairCong_iff_nonempty_pairEquiv]
  exact algPairCong_algA3_half_a4_half_iff h2 α₄ α'₄ a b a' b'

/-- Exact `FrobeniusPairEquiv` criterion on `(A_{3,3}(2, α₄, 2), mat2 a b b (2 * α₄ * a))`
in characteristic `3`. -/
theorem pairEquiv_algA3_3_2a42_iff (h3 : (3 : F) = 0) (α₄ α'₄ a b a' b' : F) :
    Nonempty (bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a)) ≃ₚ[F]
      bilinOfMatrix (algA3_3_2a42 α'₄) (mat2 a' b' b' (2 * α'₄ * a'))) ↔
      a' = a ∧ ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄ ∧ b' = r * b := by
  rw [← algPairCong_iff_nonempty_pairEquiv]
  exact algPairCong_algA3_3_2a42_iff h3 α₄ α'₄ a b a' b'

/-- Exact `FrobeniusPairEquiv` criterion on `(A_{13}, mat2 0 b b 0)` (also `A_{13,3}`). -/
theorem pairEquiv_algA13_iff (b b' : F) :
    Nonempty (bilinOfMatrix (algA13 F) (mat2 0 b b 0) ≃ₚ[F]
      bilinOfMatrix (algA13 F) (mat2 0 b' b' 0)) ↔
      ∃ p : F, p ≠ 0 ∧ b' = p ^ 3 * b := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA13_iff b b'

/-- Exact `FrobeniusPairEquiv` criterion on diagonal `(A_{4,2}(1, β₁, 0), mat2 (β₁ * d) 0 0 d)`
pairs in characteristic `2` (`d ≠ 0`). -/
theorem pairEquiv_algA4_2_diag_iff (h2 : (2 : F) = 0) {β₁ β'₁ d d' : F} (hd : d ≠ 0) :
    Nonempty (bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d) ≃ₚ[F]
      bilinOfMatrix (algA4_2 β'₁) (mat2 (β'₁ * d') 0 0 d')) ↔ β'₁ = β₁ ∧ d' = d := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA4_2_diag_iff h2 hd

/-- Exact `FrobeniusPairEquiv` criterion on antidiagonal `(A_{4,2}(1, β₁, 0), mat2 b b b 0)`
pairs in characteristic `2`. -/
theorem pairEquiv_algA4_2_antidiag_iff (h2 : (2 : F) = 0) (β₁ β'₁ b b' : F) :
    Nonempty (bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0) ≃ₚ[F]
      bilinOfMatrix (algA4_2 β'₁) (mat2 b' b' b' 0)) ↔
      b' = b ∧ ∃ r : F, β'₁ = β₁ + r + r ^ 2 := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA4_2_antidiag_iff h2 β₁ β'₁ b b'

/-- Exact `FrobeniusPairEquiv` criterion on diagonal `(A_{11,2}(β₁), mat2 (β₁ * d) 0 0 d)`
pairs in characteristic `2` (`d ≠ 0`). -/
theorem pairEquiv_algA11_2_diag_iff (h2 : (2 : F) = 0) {β₁ β'₁ d d' : F} (hd : d ≠ 0) :
    Nonempty (bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d) ≃ₚ[F]
      bilinOfMatrix (algA11_2 β'₁) (mat2 (β'₁ * d') 0 0 d')) ↔
      d' = d ∧ ∃ q : F, q ≠ 0 ∧ β'₁ = q ^ 2 * β₁ := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA11_2_diag_iff h2 hd

/-- Exact `FrobeniusPairEquiv` criterion on antidiagonal `(A_{11,2}(β₁), mat2 0 1 1 0)`
pairs in characteristic `2`. -/
theorem pairEquiv_algA11_2_antidiag_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) :
    Nonempty (bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0) ≃ₚ[F]
      bilinOfMatrix (algA11_2 β'₁) (mat2 0 1 1 0)) ↔ ∃ r : F, β'₁ = β₁ + r ^ 2 := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA11_2_antidiag_iff h2 β₁ β'₁

/-- Exact `FrobeniusPairEquiv` criterion on `(A_{12,2}, mat2 a b b 0)` in characteristic `2`. -/
theorem pairEquiv_algA12_2_iff (h2 : (2 : F) = 0) (a b a' b' : F) :
    Nonempty (bilinOfMatrix (algA12_2 F) (mat2 a b b 0) ≃ₚ[F]
      bilinOfMatrix (algA12_2 F) (mat2 a' b' b' 0)) ↔
      ∃ p : F, p ≠ 0 ∧ a' = p ^ 2 * a ∧ b' = p ^ 3 * b := by
  rw [← algPairCong_iff_nonempty_pairEquiv]; exact algPairCong_algA12_2_iff h2 a b a' b'

/-- Pairwise non-isomorphism across the four canonical Frobenius families (`Char(F) ≠ 2`). -/
theorem pairwise_disjoint_pairEquiv_charNe2 (h2 : (2 : F) ≠ 0) {α₄ : F} (hα : α₄ ≠ 0)
    (S₁ S₂ S₃ S₄ : Matrix (Fin 2) (Fin 2) F) :
    ¬ Nonempty (bilinOfMatrix (algA3_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half 0) S₂) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) S₃) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA13 F) S₄) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_half_a4_half 0) S₂ ≃ₚ[F]
        bilinOfMatrix (algA3_half_a4_half α₄) S₃) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_half_a4_half 0) S₂ ≃ₚ[F] bilinOfMatrix (algA13 F) S₄) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_half_a4_half α₄) S₃ ≃ₚ[F] bilinOfMatrix (algA13 F) S₄) := by
  simp_rw [← algPairCong_iff_nonempty_pairEquiv]
  exact pairwise_disjoint_frob_charNe2 h2 hα S₁ S₂ S₃ S₄

/-- Pairwise non-isomorphism across the four canonical Frobenius families (`Char(F) = 3`). -/
theorem pairwise_disjoint_pairEquiv_char3 (h3 : (3 : F) = 0) {α₄ : F} (hα : α₄ ≠ 0)
    (S₁ S₂ S₃ S₄ : Matrix (Fin 2) (Fin 2) F) :
    ¬ Nonempty (bilinOfMatrix (algA3_3_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 0) S₂) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_3_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) S₃) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_3_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA13_3 F) S₄) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 0) S₂ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) S₃) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 0) S₂ ≃ₚ[F] bilinOfMatrix (algA13_3 F) S₄) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 α₄) S₃ ≃ₚ[F] bilinOfMatrix (algA13_3 F) S₄) := by
  simp_rw [← algPairCong_iff_nonempty_pairEquiv]
  exact pairwise_disjoint_frob_char3 h3 hα S₁ S₂ S₃ S₄

/-- Pairwise non-isomorphism across the six canonical Frobenius families (`Char(F) = 2`). -/
theorem pairwise_disjoint_pairEquiv_char2 (h2 : (2 : F) = 0) (β₁ β'₁ γ₁ γ'₁ b d₁ : F)
    {d : F} (hd : d ≠ 0) (hd₁ : d₁ ≠ 0) (S₁ S₆ : Matrix (Fin 2) (Fin 2) F) :
    let S₂ := mat2 (β₁ * d) 0 0 d; let S₃ := mat2 b b b 0
    let S₄ := mat2 (γ₁ * d₁) 0 0 d₁; let S₅ := mat2 (0 : F) 1 1 0
    ¬ Nonempty (bilinOfMatrix (algA3_2_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) S₂) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_2_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA4_2 β'₁) S₃) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_2_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA11_2 γ₁) S₄) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_2_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA11_2 γ'₁) S₅) ∧
    ¬ Nonempty (bilinOfMatrix (algA3_2_100 F) S₁ ≃ₚ[F] bilinOfMatrix (algA12_2 F) S₆) ∧
    ¬ Nonempty (bilinOfMatrix (algA4_2 β₁) S₂ ≃ₚ[F] bilinOfMatrix (algA4_2 β'₁) S₃) ∧
    ¬ Nonempty (bilinOfMatrix (algA4_2 β₁) S₂ ≃ₚ[F] bilinOfMatrix (algA11_2 γ₁) S₄) ∧
    ¬ Nonempty (bilinOfMatrix (algA4_2 β₁) S₂ ≃ₚ[F] bilinOfMatrix (algA11_2 γ'₁) S₅) ∧
    ¬ Nonempty (bilinOfMatrix (algA4_2 β₁) S₂ ≃ₚ[F] bilinOfMatrix (algA12_2 F) S₆) ∧
    ¬ Nonempty (bilinOfMatrix (algA4_2 β'₁) S₃ ≃ₚ[F] bilinOfMatrix (algA11_2 γ₁) S₄) ∧
    ¬ Nonempty (bilinOfMatrix (algA4_2 β'₁) S₃ ≃ₚ[F] bilinOfMatrix (algA11_2 γ'₁) S₅) ∧
    ¬ Nonempty (bilinOfMatrix (algA4_2 β'₁) S₃ ≃ₚ[F] bilinOfMatrix (algA12_2 F) S₆) ∧
    ¬ Nonempty (bilinOfMatrix (algA11_2 γ₁) S₄ ≃ₚ[F] bilinOfMatrix (algA11_2 γ'₁) S₅) ∧
    ¬ Nonempty (bilinOfMatrix (algA11_2 γ₁) S₄ ≃ₚ[F] bilinOfMatrix (algA12_2 F) S₆) ∧
    ¬ Nonempty (bilinOfMatrix (algA11_2 γ'₁) S₅ ≃ₚ[F] bilinOfMatrix (algA12_2 F) S₆) := by
  dsimp only; simp_rw [← algPairCong_iff_nonempty_pairEquiv]
  exact pairwise_disjoint_frob_char2 h2 β₁ β'₁ γ₁ γ'₁ b d₁ hd hd₁ S₁ S₆

private theorem zero_entries {R : Type*} [Zero R] :
    (StructMatrix.zero R).α₁ = 0 ∧ (StructMatrix.zero R).α₂ = 0 ∧
      (StructMatrix.zero R).α₃ = 0 ∧ (StructMatrix.zero R).α₄ = 0 ∧
      (StructMatrix.zero R).β₁ = 0 ∧ (StructMatrix.zero R).β₂ = 0 ∧
      (StructMatrix.zero R).β₃ = 0 ∧ (StructMatrix.zero R).β₄ = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Trivial (zero-multiplication) boundary case: every nondegenerate `2 × 2` matrix equips the
zero-multiplication algebra `StructMatrix.zero F` with a Frobenius pair structure, explaining why
the classification requires the standing nontriviality hypothesis `IsNonZeroMul A`. -/
theorem isFrobeniusPair_zero_iff (S : Matrix (Fin 2) (Fin 2) F) :
    IsFrobeniusPair (bilinOfMatrix (StructMatrix.zero F) S) ↔ S.det ≠ 0 := by
  rw [isFrobeniusPair_structMatrix_iff, form2Cond_iff]
  refine ⟨fun ⟨_, hdet, _⟩ ↦ hdet, fun hdet ↦ ⟨?_, hdet, by simp [zero_entries]⟩⟩
  exact (isAssocStruct_iff _).mp ((isAssocStruct_iff_eqs _).mpr (by simp [zero_entries]))

end EquivalenceAndDisjointness

/-! ### Section 4 errata counterexamples over `ℚ`, `ZMod 2`, `GF4`, and `ZMod 3` -/

section Section4ErrataCounterexamples

/-- Over `ℚ`, `(A_3(1/2, 1, 1/2), mat2 1 1 1 2)` and `(A_3(1/2, 4, 1/2), mat2 1 2 2 8)` are both
Frobenius pairs with `1 ≠ 4` and `2 ≠ ±1`, yet they are Frobenius-pair isomorphic via `diag(1, 2)`
(documenting the cross-parameter `α₄ ↦ r^2 α₄, b ↦ r b` equivalence beyond `b ↦ -b`). -/
theorem frob_charNe2_cross_param_rat :
    IsFrobeniusPair (bilinOfMatrix (algA3_half_a4_half (1 : ℚ)) (mat2 1 1 1 2)) ∧
    IsFrobeniusPair (bilinOfMatrix (algA3_half_a4_half (4 : ℚ)) (mat2 1 2 2 8)) ∧
    Nonempty (bilinOfMatrix (algA3_half_a4_half (1 : ℚ)) (mat2 1 1 1 2) ≃ₚ[ℚ]
      bilinOfMatrix (algA3_half_a4_half (4 : ℚ)) (mat2 1 2 2 8)) := by
  have hS1 : mat2 (1 : ℚ) 1 1 (2 * 1 * 1) = mat2 1 1 1 2 := by rw [mat2_eq_iff]; norm_num
  have hS2 : mat2 (1 : ℚ) 2 2 (2 * 4 * 1) = mat2 1 2 2 8 := by rw [mat2_eq_iff]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS1]
    exact isFrobeniusPair_algA3_half_a4_half (F := ℚ) (by norm_num) (α₄ := 1) (a := 1)
      (b := 1) (by norm_num)
  · rw [← hS2]
    exact isFrobeniusPair_algA3_half_a4_half (F := ℚ) (by norm_num) (α₄ := 4) (a := 1)
      (b := 2) (by norm_num)
  · rw [← hS1, ← hS2]
    exact (pairEquiv_algA3_half_a4_half_iff (F := ℚ) (by norm_num) 1 4 1 1 1 2).mpr
      ⟨rfl, 2, by norm_num, by norm_num, by norm_num⟩

/-- Over `GF(4)` (`t = gf4Root`), Section 4 (`Char = 2`) `A_{4,2}` errata:
(1) `(A_{4,2}(1, 0, 0), mat2 1 1 1 0)` (item 2) and `(A_{4,2}(1, 1, 0), mat2 1 1 1 0)` (item 4)
are both Frobenius pairs and are pair-isomorphic;
(2) `(A_{4,2}(1, t, 0), mat2 1 1 1 0)` and `(A_{4,2}(1, t + 1, 0), mat2 1 1 1 0)` are distinct
item-4 pairs (`t ≠ t + 1`, both nonzero) that are pair-isomorphic;
(3) `(A_{4,2}(1, 0, 0), mat2 t t t 0)` is a Frobenius pair outside the fixed-`A_{4,2}(1, 0, 0)`
congruence orbit of `mat2 1 1 1 0`. -/
theorem frob_char2_a42_erratum_gf4 :
    let t := gf4Root
    (IsFrobeniusPair (bilinOfMatrix (algA4_2 (0 : GF4)) (mat2 1 1 1 0)) ∧
      IsFrobeniusPair (bilinOfMatrix (algA4_2 (1 : GF4)) (mat2 1 1 1 0)) ∧
      Nonempty (bilinOfMatrix (algA4_2 (0 : GF4)) (mat2 1 1 1 0) ≃ₚ[GF4]
        bilinOfMatrix (algA4_2 (1 : GF4)) (mat2 1 1 1 0))) ∧
    (t ≠ 0 ∧ t + 1 ≠ 0 ∧ t ≠ t + 1 ∧
      Nonempty (bilinOfMatrix (algA4_2 t) (mat2 1 1 1 0) ≃ₚ[GF4]
        bilinOfMatrix (algA4_2 (t + 1)) (mat2 1 1 1 0))) ∧
    (IsFrobeniusPair (bilinOfMatrix (algA4_2 (0 : GF4)) (mat2 t t t 0)) ∧
      ¬ AlgPairOrbit (algA4_2 (0 : GF4)) (mat2 t t t 0) (mat2 1 1 1 0)) := by
  have ht1 : gf4Root + gf4Root ^ 2 = 1 := by
    linear_combination gf4Root_sq - gf4_two_eq_zero
  have ht1_ne : gf4Root + 1 ≠ 0 := fun h ↦
    gf4Root_ne_one (by linear_combination h - gf4_two_eq_zero)
  refine ⟨⟨isFrobeniusPair_algA4_2_antidiag 0 one_ne_zero,
      isFrobeniusPair_algA4_2_antidiag 1 one_ne_zero,
      (pairEquiv_algA4_2_antidiag_iff gf4_two_eq_zero 0 1 1 1).mpr
        ⟨rfl, gf4Root, by linear_combination -ht1⟩⟩,
    ⟨gf4Root_ne_zero, ht1_ne, fun h ↦ one_ne_zero (by linear_combination -h),
      (pairEquiv_algA4_2_antidiag_iff gf4_two_eq_zero gf4Root (gf4Root + 1) 1 1).mpr
        ⟨rfl, gf4Root, by linear_combination -ht1⟩⟩,
    ⟨isFrobeniusPair_algA4_2_antidiag 0 gf4Root_ne_zero, fun h ↦ ?_⟩⟩
  rw [algPairOrbit_def, algPairCong_algA4_2_antidiag_iff gf4_two_eq_zero] at h
  exact gf4Root_ne_one h.1.symm

/-- Over `GF(4)` (`t = gf4Root`), Section 4 (`Char = 2`) `A_{11,2}` item 5 & item 6 errata:
(1) for `β₁ = t, d = 1, p = t` (`β₁ d^2 (1 - β₁) ≠ 0`, `p ≠ 0`), the LHS of item 6 is a Frobenius
pair while its claimed isomorphic RHS fails `IsFrobeniusPair` and is not pair-isomorphic to LHS;
(2) the LHS of item 6 is pair-isomorphic to item 5 `(A_{11,2}(1), mat2 1 0 0 1)`;
(3) item 5 `(A_{11,2}(1), mat2 1 0 0 1)` and `(A_{11,2}(t^2), mat2 (t^2) 0 0 1)` are distinct
(`1 ≠ t^2`) yet pair-isomorphic. -/
theorem frob_char2_a11_2_item6_erratum_gf4 :
    let t := gf4Root
    let lhs := mat2 t (-t) (-t) 1
    let rhs := mat2 (t * t ^ 2 - t ^ 2 * (t - 1) ^ 2) (-t) (-t) 1
    (t * (1 : GF4) ^ 2 * (1 - t) ≠ 0 ∧
      IsFrobeniusPair (bilinOfMatrix (algA11_2 t) lhs) ∧
      ¬ IsFrobeniusPair (bilinOfMatrix (algA11_2 t) rhs) ∧
      ¬ Nonempty (bilinOfMatrix (algA11_2 t) lhs ≃ₚ[GF4] bilinOfMatrix (algA11_2 t) rhs)) ∧
    Nonempty (bilinOfMatrix (algA11_2 t) lhs ≃ₚ[GF4]
      bilinOfMatrix (algA11_2 (1 : GF4)) (mat2 1 0 0 1)) ∧
    ((1 : GF4) ≠ t ^ 2 ∧
      Nonempty (bilinOfMatrix (algA11_2 (1 : GF4)) (mat2 1 0 0 1) ≃ₚ[GF4]
        bilinOfMatrix (algA11_2 (t ^ 2)) (mat2 (t ^ 2) 0 0 1))) := by
  have hneg : -gf4Root = gf4Root := by linear_combination -gf4Root * gf4_two_eq_zero
  have ht2 : gf4Root * (1 : GF4) ^ 2 * (1 - gf4Root) = 1 := by
    linear_combination -gf4Root_sq + gf4Root * gf4_two_eq_zero
  have hrhs00 : gf4Root * gf4Root ^ 2 - gf4Root ^ 2 * (gf4Root - 1) ^ 2 = 0 := by
    linear_combination -gf4Root ^ 2 * gf4Root_sq + (2 * gf4Root ^ 3) * gf4_two_eq_zero
  have hlhsFrob : IsFrobeniusPair (bilinOfMatrix (algA11_2 gf4Root)
      (mat2 gf4Root (-gf4Root) (-gf4Root) 1)) := by
    rw [isFrobeniusPair_structMatrix_iff_of_assoc _
      ((isAssocStruct_iff _).mp (isAssocStruct_algA11_2 gf4Root)), mat2_det,
      form2Cond_algA11_2_iff]
    refine ⟨?_, by simp, by simp⟩
    have hdet : gf4Root * 1 - -gf4Root * -gf4Root = 1 := by
      linear_combination -gf4Root_sq + gf4Root * gf4_two_eq_zero
    rw [hdet]; exact one_ne_zero
  have hrhsNotFrob : ¬ IsFrobeniusPair (bilinOfMatrix (algA11_2 gf4Root)
      (mat2 (gf4Root * gf4Root ^ 2 - gf4Root ^ 2 * (gf4Root - 1) ^ 2)
        (-gf4Root) (-gf4Root) 1)) := by
    intro hF; rw [isFrobeniusPair_structMatrix_iff] at hF
    have h00 := ((form2Cond_algA11_2_iff gf4Root _).mp hF.2.2).2
    simp only [mat2_0_0, mat2_1_1, mul_one, hrhs00] at h00
    exact gf4Root_ne_zero h00.symm
  refine ⟨⟨by rw [ht2]; exact one_ne_zero, hlhsFrob, hrhsNotFrob, fun ⟨e⟩ ↦
      hrhsNotFrob ((FrobeniusPairEquiv.isFrobeniusPair_congr e).mp hlhsFrob)⟩, ?_,
    ⟨fun h ↦ gf4Root_ne_zero (by linear_combination gf4Root_sq + h - gf4_two_eq_zero), ?_⟩⟩
  · have hkill := algPairCong_algA11_2_kill_offdiag gf4_two_eq_zero gf4Root gf4Root one_ne_zero
    have hβ' : gf4Root + (gf4Root * (1 : GF4)⁻¹) ^ 2 = 1 := by
      simp only [inv_one, mul_one]; linear_combination gf4Root_sq - gf4_two_eq_zero
    dsimp only at hkill; rw [algPairCong_iff_nonempty_pairEquiv, hβ', mul_one, mul_one] at hkill
    simpa only [hneg] using hkill
  · have h := (pairEquiv_algA11_2_diag_iff gf4_two_eq_zero (β₁ := (1 : GF4)) (β'₁ := gf4Root ^ 2)
      (d := 1) (d' := 1) one_ne_zero).mpr ⟨rfl, gf4Root, gf4Root_ne_zero, by ring⟩
    simpa using h

/-- Over `ZMod 2`, Section 4 (`Char = 2`) `A_{11,2}` item 7 overlap:
`(A_{11,2}(0), mat2 0 1 1 0)` and `(A_{11,2}(1), mat2 0 1 1 0)` are distinct Frobenius pairs
(`0 ≠ 1`) that are pair-isomorphic (`1 = 0 + 1 ^ 2`). -/
theorem frob_char2_a11_2_item7_overlap_zmod2 :
    IsFrobeniusPair (bilinOfMatrix (algA11_2 (0 : ZMod 2)) (mat2 0 1 1 0)) ∧
    IsFrobeniusPair (bilinOfMatrix (algA11_2 (1 : ZMod 2)) (mat2 0 1 1 0)) ∧
    Nonempty (bilinOfMatrix (algA11_2 (0 : ZMod 2)) (mat2 0 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA11_2 (1 : ZMod 2)) (mat2 0 1 1 0)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  exact ⟨isFrobeniusPair_algA11_2_antidiag 0, isFrobeniusPair_algA11_2_antidiag 1,
    (pairEquiv_algA11_2_antidiag_iff h2 0 1).mpr ⟨1, by decide⟩⟩

/-- Over `ZMod 2`, Section 4 (`Char = 2`) `A_{12,2}` item 8 omission:
`(A_{12,2}, mat2 1 1 1 0)` is a Frobenius pair, yet for every `b : ZMod 2` it is not
pair-isomorphic to `(A_{12,2}, mat2 0 b b 0)`. -/
theorem frob_char2_a12_2_missed_zmod2 :
    IsFrobeniusPair (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0)) ∧
    ∀ b : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 0 b b 0)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨isFrobeniusPair_algA12_2 1 one_ne_zero, fun b h ↦ ?_⟩
  rcases (pairEquiv_algA12_2_iff h2 1 1 0 b).mp h with ⟨p, hp, h0, _⟩
  exact pow_ne_zero 2 hp (by simpa using h0.symm)

/-- Over `ZMod 3`, Section 4 (`Char = 3`) `A_{3,3}(2, 0, 2)` item 2 overlap:
`(A_{3,3}(2, 0, 2), mat2 0 1 1 0)` and `(A_{3,3}(2, 0, 2), mat2 0 2 2 0)` are distinct Frobenius
pairs (`1 ≠ 2`) that are pair-isomorphic via `diag(1, 2)`. -/
theorem frob_char3_a3_3_202_overlap_zmod3 :
    IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 (0 : ZMod 3)) (mat2 0 1 1 0)) ∧
    IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 (0 : ZMod 3)) (mat2 0 2 2 0)) ∧
    Nonempty (bilinOfMatrix (algA3_3_2a42 (0 : ZMod 3)) (mat2 0 1 1 0) ≃ₚ[ZMod 3]
      bilinOfMatrix (algA3_3_2a42 (0 : ZMod 3)) (mat2 0 2 2 0)) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨isFrobeniusPair_algA3_3_2_0_2 h3 0 one_ne_zero,
    isFrobeniusPair_algA3_3_2_0_2 h3 0 (by decide), ?_⟩
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3, ← algPairCong_iff_nonempty_pairEquiv]
  exact (algPairCong_algA3_half_0_half_antidiag_iff (two_ne_zero_of_three_eq_zero h3) 0 0
    one_ne_zero (by decide)).mpr rfl

/-- Over `ZMod 3`, Section 4 (`Char = 3`) `A_{3,3}(2, α₄, 2)` item 3 & item 4 errata:
(1) `(A_{3,3}(2, 1, 2), mat2 1 1 1 2)` is a Frobenius pair, yet it is not pair-isomorphic to any
diagonal item-3 pair `(A_{3,3}(2, α'₄, 2), mat2 a' 0 0 (2 * α'₄ * a'))` or any antidiagonal item-4
pair `(A_{3,3}(2, α'₄, 2), mat2 0 b' b' 0)`;
(2) `(A_{3,3}(2, 1, 2), mat2 0 1 1 0)` and `(A_{3,3}(2, 1, 2), mat2 0 2 2 0)` are distinct item-4
Frobenius pairs (`1 ≠ 2`) that are pair-isomorphic. -/
theorem frob_char3_a3_3_2a42_erratum_zmod3 :
    (IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2)) ∧
      (∀ α'₄ a' : ZMod 3,
        ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2) ≃ₚ[ZMod 3]
          bilinOfMatrix (algA3_3_2a42 α'₄) (mat2 a' 0 0 (2 * α'₄ * a')))) ∧
      (∀ α'₄ b' : ZMod 3,
        ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2) ≃ₚ[ZMod 3]
          bilinOfMatrix (algA3_3_2a42 α'₄) (mat2 0 b' b' 0)))) ∧
    (IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 0 1 1 0)) ∧
      IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 0 2 2 0)) ∧
      Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 0 1 1 0) ≃ₚ[ZMod 3]
        bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 0 2 2 0))) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨⟨?_, fun α'₄ a' h ↦ ?_, fun α'₄ b' h ↦ ?_⟩, ?_, ?_, ?_⟩
  · simpa using isFrobeniusPair_algA3_3_2a42 (F := ZMod 3) h3 (α₄ := 1) (a := 1) (b := 1)
      (by decide)
  · have h' := (pairEquiv_algA3_3_2a42_iff h3 1 α'₄ 1 1 a' 0).mp (by simpa using h)
    rcases h' with ⟨_, r, hr, _, hr0⟩; exact hr (by simpa using hr0.symm)
  · have h' := (pairEquiv_algA3_3_2a42_iff h3 1 α'₄ 1 1 0 b').mp (by simpa using h)
    exact one_ne_zero h'.1.symm
  · simpa using isFrobeniusPair_algA3_3_2a42 (F := ZMod 3) h3 (α₄ := 1) (a := 0) (b := 1)
      (by decide)
  · simpa using isFrobeniusPair_algA3_3_2a42 (F := ZMod 3) h3 (α₄ := 1) (a := 0) (b := 2)
      (by decide)
  · have h := (pairEquiv_algA3_3_2a42_iff h3 (1 : ZMod 3) 1 0 1 0 2).mpr
      ⟨rfl, 2, by decide, by decide, by decide⟩
    simpa using h

end Section4ErrataCounterexamples

end Papers.arxiv_2308_05246
