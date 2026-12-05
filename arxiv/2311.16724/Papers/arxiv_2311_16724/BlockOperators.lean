module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, "On commutators of
   idempotents", arXiv:2311.16724v1, https://arxiv.org/abs/2311.16724v1, DOI:
   https://doi.org/10.1080/03081087.2024.2368734. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16724.RingCommutator
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Involution
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Block operators and commutators of idempotents on normed spaces

This module formalizes the involution eigenspace block decomposition and the operator-theoretic
characterization of commutators of idempotents from Section 2 of Drnovšek, *On commutators of
idempotents*.

## Main declarations

* `Papers.arxiv_2311_16724.blockIdempotent`,
  `Papers.arxiv_2311_16724.blockInvolution`,
  `Papers.arxiv_2311_16724.diagOperator`,
  `Papers.arxiv_2311_16724.offDiagOperator`, and
  `Papers.arxiv_2311_16724.blockOperator`: `2 × 2` block continuous linear operators on
  `X₁ × X₂`.
* `Papers.arxiv_2311_16724.conj_involution_eq_blockInvolution` and
  `Papers.arxiv_2311_16724.anticommute_involution_decomposition`: splitting `X` via the `±1`
  eigenspaces of an involution `U` conjugates `U` to `blockInvolution` and any operator `T`
  satisfying `T * U + U * T = 0` to `offDiagOperator B C` (with diagonal blocks vanishing).
* `Papers.arxiv_2311_16724.offDiagOperator_eq_commutator_blockIdempotent_iff`: an off-diagonal
  block operator `offDiagOperator B C` is a commutator of `blockIdempotent X₁ X₂` and an
  idempotent `Q` if and only if `B.comp C + (1 / 4 : ℂ) • 1` and `C.comp B + (1 / 4 : ℂ) • 1`
  admit intertwining square roots `S₁` and `S₂`.

## Source correspondence

* `main.tex`, Section 2, lines 158–188 (Theorem 2.2).
-/

public section

namespace Papers.arxiv_2311_16724

section BlockDefinitions

variable (X₁ X₂ : Type*) [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]

/-- The canonical block idempotent `P = diag(I₁, 0)` on `X₁ × X₂`, mapping `(x₁, x₂)` to
`(x₁, 0)`. -/
@[expose]
def blockIdempotent : (X₁ × X₂) →L[ℂ] (X₁ × X₂) :=
  (ContinuousLinearMap.inl ℂ X₁ X₂).comp (ContinuousLinearMap.fst ℂ X₁ X₂)

/-- The canonical block involution `U = diag(I₁, -I₂)` on `X₁ × X₂`, mapping `(x₁, x₂)` to
`(x₁, -x₂)`. -/
@[expose]
def blockInvolution : (X₁ × X₂) →L[ℂ] (X₁ × X₂) :=
  (ContinuousLinearMap.id ℂ X₁).prodMap (-ContinuousLinearMap.id ℂ X₂)

variable {X₁ X₂}

/-- The block-diagonal operator `diag(S₁, S₂)` on `X₁ × X₂`. -/
@[expose]
def diagOperator (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂) : (X₁ × X₂) →L[ℂ] (X₁ × X₂) :=
  S₁.prodMap S₂

/-- The off-diagonal block operator mapping `(x₁, x₂)` to `(B x₂, C x₁)`. -/
@[expose]
def offDiagOperator (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) : (X₁ × X₂) →L[ℂ] (X₁ × X₂) :=
  (B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
    (C.comp (ContinuousLinearMap.fst ℂ X₁ X₂))

/-- The general `2 × 2` block operator `(x₁, x₂) ↦ (A x₁ + B x₂, C x₁ + D x₂)` on `X₁ × X₂`. -/
@[expose]
def blockOperator (A : X₁ →L[ℂ] X₁) (B : X₂ →L[ℂ] X₁)
    (C : X₁ →L[ℂ] X₂) (D : X₂ →L[ℂ] X₂) : (X₁ × X₂) →L[ℂ] (X₁ × X₂) :=
  (A.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
      B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
    (C.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
      D.comp (ContinuousLinearMap.snd ℂ X₁ X₂))

lemma blockIdempotent_def :
    blockIdempotent X₁ X₂ =
      (ContinuousLinearMap.inl ℂ X₁ X₂).comp (ContinuousLinearMap.fst ℂ X₁ X₂) :=
  rfl

lemma blockInvolution_def :
    blockInvolution X₁ X₂ =
      (ContinuousLinearMap.id ℂ X₁).prodMap (-ContinuousLinearMap.id ℂ X₂) :=
  rfl

lemma diagOperator_def (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂) :
    diagOperator S₁ S₂ = S₁.prodMap S₂ :=
  rfl

lemma offDiagOperator_def (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    offDiagOperator B C =
      (B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
        (C.comp (ContinuousLinearMap.fst ℂ X₁ X₂)) :=
  rfl

lemma blockOperator_def (A : X₁ →L[ℂ] X₁) (B : X₂ →L[ℂ] X₁)
    (C : X₁ →L[ℂ] X₂) (D : X₂ →L[ℂ] X₂) :
    blockOperator A B C D =
      (A.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
          B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
        (C.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
          D.comp (ContinuousLinearMap.snd ℂ X₁ X₂)) :=
  rfl

@[simp, grind =]
lemma blockIdempotent_apply (x : X₁ × X₂) : blockIdempotent X₁ X₂ x = (x.1, 0) :=
  rfl

@[simp, grind =]
lemma blockInvolution_apply (x : X₁ × X₂) : blockInvolution X₁ X₂ x = (x.1, -x.2) :=
  rfl

@[simp, grind =]
lemma diagOperator_apply (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂) (x : X₁ × X₂) :
    diagOperator S₁ S₂ x = (S₁ x.1, S₂ x.2) :=
  rfl

@[simp, grind =]
lemma offDiagOperator_apply (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) (x : X₁ × X₂) :
    offDiagOperator B C x = (B x.2, C x.1) :=
  rfl

@[simp, grind =]
lemma blockOperator_apply (A : X₁ →L[ℂ] X₁) (B : X₂ →L[ℂ] X₁)
    (C : X₁ →L[ℂ] X₂) (D : X₂ →L[ℂ] X₂) (x : X₁ × X₂) :
    blockOperator A B C D x = (A x.1 + B x.2, C x.1 + D x.2) :=
  rfl

end BlockDefinitions

section BlockAlgebra

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]

/-- `blockIdempotent X₁ X₂` is an idempotent operator. -/
lemma isIdempotentElem_blockIdempotent : IsIdempotentElem (blockIdempotent X₁ X₂) := by
  ext x <;> simp

/-- `blockInvolution X₁ X₂` is an involution (`U ^ 2 = 1`). -/
@[simp]
lemma blockInvolution_sq : blockInvolution X₁ X₂ ^ 2 = 1 := by
  rw [sq]
  ext x <;> simp [ContinuousLinearMap.mul_def]

/-- `blockInvolution X₁ X₂` is involutive as a function. -/
lemma involutive_blockInvolution : Function.Involutive (blockInvolution X₁ X₂) := by
  intro x
  simp

/-- `2 * P - 1 = U` for `P = blockIdempotent X₁ X₂` and `U = blockInvolution X₁ X₂`. -/
lemma two_mul_blockIdempotent_sub_one :
    (2 : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) * blockIdempotent X₁ X₂ - 1 = blockInvolution X₁ X₂ := by
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext ?_ ?_ <;> simp [two_mul]

@[simp]
lemma diagOperator_one :
    diagOperator (1 : X₁ →L[ℂ] X₁) (1 : X₂ →L[ℂ] X₂) = 1 := by
  ext x <;> simp

@[simp]
lemma diagOperator_add (A₁ B₁ : X₁ →L[ℂ] X₁) (A₂ B₂ : X₂ →L[ℂ] X₂) :
    diagOperator A₁ A₂ + diagOperator B₁ B₂ = diagOperator (A₁ + B₁) (A₂ + B₂) := by
  ext x <;> simp

@[simp]
lemma diagOperator_smul (c : ℂ) (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂) :
    c • diagOperator S₁ S₂ = diagOperator (c • S₁) (c • S₂) := by
  ext x <;> simp

@[simp]
lemma diagOperator_mul (A₁ B₁ : X₁ →L[ℂ] X₁) (A₂ B₂ : X₂ →L[ℂ] X₂) :
    diagOperator A₁ A₂ * diagOperator B₁ B₂ = diagOperator (A₁ * B₁) (A₂ * B₂) := by
  ext x <;> simp [ContinuousLinearMap.mul_def]

@[simp]
lemma diagOperator_sq (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂) :
    diagOperator S₁ S₂ ^ 2 = diagOperator (S₁ ^ 2) (S₂ ^ 2) := by
  rw [sq, sq, sq, diagOperator_mul]

@[simp]
lemma diagOperator_inj {A₁ B₁ : X₁ →L[ℂ] X₁} {A₂ B₂ : X₂ →L[ℂ] X₂} :
    diagOperator A₁ A₂ = diagOperator B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := by
  constructor
  · intro h
    constructor
    · ext x₁
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (x₁, 0)).1) h
      simpa using hx
    · ext x₂
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (0, x₂)).2) h
      simpa using hx
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
lemma offDiagOperator_inj {B₁ B₂ : X₂ →L[ℂ] X₁} {C₁ C₂ : X₁ →L[ℂ] X₂} :
    offDiagOperator B₁ C₁ = offDiagOperator B₂ C₂ ↔ B₁ = B₂ ∧ C₁ = C₂ := by
  constructor
  · intro h
    constructor
    · ext x₂
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (0, x₂)).1) h
      simpa using hx
    · ext x₁
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (x₁, 0)).2) h
      simpa using hx
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
lemma offDiagOperator_sq (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    offDiagOperator B C ^ 2 = diagOperator (B.comp C) (C.comp B) := by
  rw [sq]
  ext x <;> simp [ContinuousLinearMap.mul_def]

lemma offDiagOperator_mul_blockInvolution_add (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    offDiagOperator B C * blockInvolution X₁ X₂ +
      blockInvolution X₁ X₂ * offDiagOperator B C = 0 := by
  ext x <;> simp [ContinuousLinearMap.mul_def]

@[simp]
lemma diagOperator_mul_offDiagOperator (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂)
    (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    diagOperator S₁ S₂ * offDiagOperator B C = offDiagOperator (S₁.comp B) (S₂.comp C) := by
  ext x <;> simp [ContinuousLinearMap.mul_def]

@[simp]
lemma offDiagOperator_mul_diagOperator (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂)
    (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂) :
    offDiagOperator B C * diagOperator S₁ S₂ = offDiagOperator (B.comp S₂) (C.comp S₁) := by
  ext x <;> simp [ContinuousLinearMap.mul_def]

@[simp]
lemma blockOperator_zero_offDiag (A : X₁ →L[ℂ] X₁) (D : X₂ →L[ℂ] X₂) :
    blockOperator A 0 0 D = diagOperator A D := by
  ext x <;> simp

@[simp]
lemma blockOperator_zero_diag (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    blockOperator 0 B C 0 = offDiagOperator B C := by
  ext x <;> simp

@[simp]
lemma blockOperator_inj {A₁ A₂ : X₁ →L[ℂ] X₁} {B₁ B₂ : X₂ →L[ℂ] X₁}
    {C₁ C₂ : X₁ →L[ℂ] X₂} {D₁ D₂ : X₂ →L[ℂ] X₂} :
    blockOperator A₁ B₁ C₁ D₁ = blockOperator A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x₁
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (x₁, 0)).1) h
      simpa using hx
    · ext x₂
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (0, x₂)).1) h
      simpa using hx
    · ext x₁
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (x₁, 0)).2) h
      simpa using hx
    · ext x₂
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (0, x₂)).2) h
      simpa using hx
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Every operator `M` on `X₁ × X₂` decomposes uniquely into its four corner blocks. -/
lemma eq_blockOperator (M : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) :
    M = blockOperator
      ((ContinuousLinearMap.fst ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inl ℂ X₁ X₂)))
      ((ContinuousLinearMap.fst ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inr ℂ X₁ X₂)))
      ((ContinuousLinearMap.snd ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inl ℂ X₁ X₂)))
      ((ContinuousLinearMap.snd ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inr ℂ X₁ X₂))) := by
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext ?_ ?_
  · have hsum : (x₁, x₂) = (x₁, (0 : X₂)) + ((0 : X₁), x₂) := by ext <;> simp
    have hM := congrArg (fun p : X₁ × X₂ => (M p).1) hsum
    rw [map_add] at hM
    exact hM
  · have hsum : (x₁, x₂) = (x₁, (0 : X₂)) + ((0 : X₁), x₂) := by ext <;> simp
    have hM := congrArg (fun p : X₁ × X₂ => (M p).2) hsum
    rw [map_add] at hM
    exact hM

private lemma eq_zero_of_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    calc
      (2 : ℂ) • x = x + x := two_smul ℂ x
      _ = x + (-x) := by rw [← h]
      _ = 0 := add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- An operator on `X₁ × X₂` commutes with `blockInvolution X₁ X₂` if and only if it is
block diagonal. -/
theorem commute_blockInvolution_iff (M : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) :
    M * blockInvolution X₁ X₂ = blockInvolution X₁ X₂ * M ↔
      ∃ (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂), M = diagOperator S₁ S₂ := by
  constructor
  · intro h
    let S₁ : X₁ →L[ℂ] X₁ :=
      (ContinuousLinearMap.fst ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inl ℂ X₁ X₂))
    let S₂ : X₂ →L[ℂ] X₂ :=
      (ContinuousLinearMap.snd ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inr ℂ X₁ X₂))
    refine ⟨S₁, S₂, ?_⟩
    rw [eq_blockOperator M]
    have hB :
        (ContinuousLinearMap.fst ℂ X₁ X₂).comp
          (M.comp (ContinuousLinearMap.inr ℂ X₁ X₂)) = 0 := by
      ext x₂
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (0, x₂)).1) h
      have h0 : ((0 : X₁), -x₂) = -((0 : X₁), x₂) := by ext <;> simp
      have hx' : (M (0, -x₂)).1 = (M (0, x₂)).1 := by
        simpa [ContinuousLinearMap.mul_def] using hx
      rw [h0, map_neg, Prod.fst_neg] at hx'
      exact eq_zero_of_eq_neg hx'.symm
    have hC :
        (ContinuousLinearMap.snd ℂ X₁ X₂).comp
          (M.comp (ContinuousLinearMap.inl ℂ X₁ X₂)) = 0 := by
      ext x₁
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (x₁, 0)).2) h
      have hneg : (M (x₁, 0)).2 = -(M (x₁, 0)).2 := by
        simpa [ContinuousLinearMap.mul_def] using hx
      exact eq_zero_of_eq_neg hneg
    rw [hB, hC, blockOperator_zero_offDiag]
  · rintro ⟨S₁, S₂, rfl⟩
    ext x <;> simp [ContinuousLinearMap.mul_def]

/-- An operator on `X₁ × X₂` anticommutes with `blockInvolution X₁ X₂` if and only if it is
off-diagonal. -/
theorem anticommute_blockInvolution_iff (M : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) :
    M * blockInvolution X₁ X₂ + blockInvolution X₁ X₂ * M = 0 ↔
      ∃ (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂), M = offDiagOperator B C := by
  constructor
  · intro h
    let B : X₂ →L[ℂ] X₁ :=
      (ContinuousLinearMap.fst ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inr ℂ X₁ X₂))
    let C : X₁ →L[ℂ] X₂ :=
      (ContinuousLinearMap.snd ℂ X₁ X₂).comp (M.comp (ContinuousLinearMap.inl ℂ X₁ X₂))
    refine ⟨B, C, ?_⟩
    rw [eq_blockOperator M]
    have hA :
        (ContinuousLinearMap.fst ℂ X₁ X₂).comp
          (M.comp (ContinuousLinearMap.inl ℂ X₁ X₂)) = 0 := by
      ext x₁
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (x₁, 0)).1) h
      have heq : (M (x₁, 0)).1 = -(M (x₁, 0)).1 := by
        apply eq_neg_of_add_eq_zero_left
        simpa [ContinuousLinearMap.mul_def] using hx
      exact eq_zero_of_eq_neg heq
    have hD :
        (ContinuousLinearMap.snd ℂ X₁ X₂).comp
          (M.comp (ContinuousLinearMap.inr ℂ X₁ X₂)) = 0 := by
      ext x₂
      have hx := congrArg (fun f : (X₁ × X₂) →L[ℂ] (X₁ × X₂) => (f (0, x₂)).2) h
      have h0 : ((0 : X₁), -x₂) = -((0 : X₁), x₂) := by ext <;> simp
      have hx' : (M (0, -x₂)).2 + -(M (0, x₂)).2 = 0 := by
        simpa [ContinuousLinearMap.mul_def] using hx
      rw [h0, map_neg, Prod.snd_neg] at hx'
      have hpos : (M (0, x₂)).2 + (M (0, x₂)).2 = 0 := by
        have := congrArg Neg.neg hx'
        simpa using this
      exact eq_zero_of_eq_neg (eq_neg_of_add_eq_zero_left hpos)
    rw [hA, hD, blockOperator_zero_diag]
  · rintro ⟨B, C, rfl⟩
    exact offDiagOperator_mul_blockInvolution_add B C

end BlockAlgebra

section EigenspaceDecomposition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- An operator satisfying `U ^ 2 = 1` is involutive as a function on `X`. -/
lemma involutive_of_sq_eq_one {U : X →L[ℂ] X} (hU : U ^ 2 = 1) : Function.Involutive U := by
  intro x
  have hx := congrArg (fun f : X →L[ℂ] X => f x) hU
  simpa [sq, ContinuousLinearMap.mul_def] using hx

/-- Conjugating an involution `U` by its `±1`-eigenspace splitting gives
`blockInvolution (eigenspace U 1) (eigenspace U (-1))`. -/
theorem conj_involution_eq_blockInvolution {U : X →L[ℂ] X} (hU : U ^ 2 = 1) :
    (ContinuousLinearMap.equivEigenspaceProd U (involutive_of_sq_eq_one hU) :
      X →L[ℂ] _).comp
      (U.comp ((ContinuousLinearMap.equivEigenspaceProd U
        (involutive_of_sq_eq_one hU)).symm : _ →L[ℂ] X)) =
      blockInvolution (Module.End.eigenspace (U : Module.End ℂ X) 1)
        (Module.End.eigenspace (U : Module.End ℂ X) (-1)) := by
  set hUinv : Function.Involutive U := involutive_of_sq_eq_one hU
  set e := ContinuousLinearMap.equivEigenspaceProd U hUinv
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ => ?_
  have hx1 : U (x₁ : X) = (x₁ : X) := by
    have hmem := x₁.property
    rw [Module.End.mem_eigenspace_iff] at hmem
    simpa using hmem
  have hx2 : U (x₂ : X) = -(x₂ : X) := by
    have hmem := x₂.property
    rw [Module.End.mem_eigenspace_iff] at hmem
    simpa using hmem
  have hstep : U (e.symm (x₁, x₂)) = e.symm (x₁, -x₂) := by
    simp [e, map_add, hx1, hx2]
  calc
    ((e : X →L[ℂ] _).comp (U.comp (e.symm : _ →L[ℂ] X))) (x₁, x₂)
        = e (U (e.symm (x₁, x₂))) := rfl
    _ = e (e.symm (x₁, -x₂)) := by rw [hstep]
    _ = blockInvolution _ _ (x₁, x₂) := by
          rw [e.apply_symm_apply]; rfl

/-- Conjugating `(1 / 2 : ℂ) • (1 + U)` by the `±1`-eigenspace splitting gives
`blockIdempotent (eigenspace U 1) (eigenspace U (-1))`. -/
theorem conj_half_one_add_eq_blockIdempotent {U : X →L[ℂ] X} (hU : U ^ 2 = 1) :
    (ContinuousLinearMap.equivEigenspaceProd U (involutive_of_sq_eq_one hU) :
      X →L[ℂ] _).comp
      (((1 / 2 : ℂ) • (1 + U)).comp ((ContinuousLinearMap.equivEigenspaceProd U
        (involutive_of_sq_eq_one hU)).symm : _ →L[ℂ] X)) =
      blockIdempotent (Module.End.eigenspace (U : Module.End ℂ X) 1)
        (Module.End.eigenspace (U : Module.End ℂ X) (-1)) := by
  set hUinv : Function.Involutive U := involutive_of_sq_eq_one hU
  set e := ContinuousLinearMap.equivEigenspaceProd U hUinv
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ => ?_
  have hx1 : U (x₁ : X) = (x₁ : X) := by
    have hmem := x₁.property
    rw [Module.End.mem_eigenspace_iff] at hmem
    simpa using hmem
  have hx2 : U (x₂ : X) = -(x₂ : X) := by
    have hmem := x₂.property
    rw [Module.End.mem_eigenspace_iff] at hmem
    simpa using hmem
  have hstep :
      ((1 / 2 : ℂ) • (1 + U)) (e.symm (x₁, x₂)) = e.symm (x₁, 0) := by
    rw [ContinuousLinearMap.equivEigenspaceProd_symm_apply,
      ContinuousLinearMap.equivEigenspaceProd_symm_apply]
    have h1 : ((1 / 2 : ℂ) • (1 + U)) ((x₁ : X) + x₂) =
        (1 / 2 : ℂ) • (((x₁ : X) + x₂) + U ((x₁ : X) + x₂)) := rfl
    have hsum : ((x₁ : X) + x₂) + ((x₁ : X) + -x₂) = (2 : ℂ) • (x₁ : X) := by
      rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (x₁ : X)]
    rw [h1, map_add, hx1, hx2, hsum, smul_smul, ZeroMemClass.coe_zero, add_zero]
    norm_num
  calc
    ((e : X →L[ℂ] _).comp (((1 / 2 : ℂ) • (1 + U)).comp (e.symm : _ →L[ℂ] X))) (x₁, x₂)
        = e (((1 / 2 : ℂ) • (1 + U)) (e.symm (x₁, x₂))) := rfl
    _ = e (e.symm (x₁, 0)) := by rw [hstep]
    _ = blockIdempotent _ _ (x₁, x₂) := by
          rw [e.apply_symm_apply]; rfl

/-- Involution block decomposition: if `U` is an involution (`U ^ 2 = 1`) and `T` satisfies
`T * U + U * T = 0` on `X`, then the `±1`-eigenspaces `X₁` and `X₂` of `U` are closed subspaces
providing a topological splitting `e : X ≃L[ℂ] X₁ × X₂` under which `U` conjugates to
`blockInvolution X₁ X₂` and `T` conjugates to `offDiagOperator B C` for the restricted maps
`B : X₂ →L[ℂ] X₁` and `C : X₁ →L[ℂ] X₂` given by `T`. -/
theorem anticommute_involution_decomposition {U T : X →L[ℂ] X} (hU : U ^ 2 = 1)
    (hTU : T * U + U * T = 0) :
    IsClosed (Module.End.eigenspace (U : Module.End ℂ X) 1 : Set X) ∧
    IsClosed (Module.End.eigenspace (U : Module.End ℂ X) (-1) : Set X) ∧
    ∃ (B : Module.End.eigenspace (U : Module.End ℂ X) (-1) →L[ℂ]
        Module.End.eigenspace (U : Module.End ℂ X) 1)
      (C : Module.End.eigenspace (U : Module.End ℂ X) 1 →L[ℂ]
        Module.End.eigenspace (U : Module.End ℂ X) (-1)),
      (∀ x₂, (B x₂ : X) = T x₂) ∧
      (∀ x₁, (C x₁ : X) = T x₁) ∧
      (ContinuousLinearMap.equivEigenspaceProd U (involutive_of_sq_eq_one hU) :
        X →L[ℂ] _).comp
        (U.comp ((ContinuousLinearMap.equivEigenspaceProd U
          (involutive_of_sq_eq_one hU)).symm : _ →L[ℂ] X)) =
        blockInvolution (Module.End.eigenspace (U : Module.End ℂ X) 1)
          (Module.End.eigenspace (U : Module.End ℂ X) (-1)) ∧
      (ContinuousLinearMap.equivEigenspaceProd U (involutive_of_sq_eq_one hU) :
        X →L[ℂ] _).comp
        (T.comp ((ContinuousLinearMap.equivEigenspaceProd U
          (involutive_of_sq_eq_one hU)).symm : _ →L[ℂ] X)) =
        offDiagOperator B C := by
  refine ⟨ContinuousLinearMap.isClosed_eigenspace U 1,
    ContinuousLinearMap.isClosed_eigenspace U (-1), ?_⟩
  have hTUx (x : X) : U (T x) = -(T (U x)) := by
    have h := congrArg (fun f : X →L[ℂ] X => f x) hTU
    have h' : T (U x) + U (T x) = 0 := by simpa [ContinuousLinearMap.mul_def] using h
    exact eq_neg_of_add_eq_zero_right h'
  let X₁ := Module.End.eigenspace (U : Module.End ℂ X) 1
  let X₂ := Module.End.eigenspace (U : Module.End ℂ X) (-1)
  let B : X₂ →L[ℂ] X₁ :=
    (T.comp (Submodule.subtypeL X₂)).codRestrict X₁ fun x₂ => by
      have hx₂ : U (x₂ : X) = -(x₂ : X) := by
        have hmem := x₂.property
        rw [Module.End.mem_eigenspace_iff] at hmem
        simpa using hmem
      rw [Module.End.mem_eigenspace_iff]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, one_smul]
      rw [hTUx, hx₂, map_neg, neg_neg]
  let C : X₁ →L[ℂ] X₂ :=
    (T.comp (Submodule.subtypeL X₁)).codRestrict X₂ fun x₁ => by
      have hx₁ : U (x₁ : X) = (x₁ : X) := by
        have hmem := x₁.property
        rw [Module.End.mem_eigenspace_iff] at hmem
        simpa using hmem
      rw [Module.End.mem_eigenspace_iff]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, neg_smul, one_smul]
      rw [hTUx, hx₁]
  refine ⟨B, C, fun _ => rfl, fun _ => rfl, conj_involution_eq_blockInvolution hU, ?_⟩
  set hUinv : Function.Involutive U := involutive_of_sq_eq_one hU
  set e := ContinuousLinearMap.equivEigenspaceProd U hUinv
  refine ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ => ?_
  have hstep : T (e.symm (x₁, x₂)) = e.symm (B x₂, C x₁) := by
    simp only [e, ContinuousLinearMap.equivEigenspaceProd_symm_apply, map_add,
      ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, B, C]
    exact add_comm (T (x₁ : X)) (T (x₂ : X))
  calc
    ((e : X →L[ℂ] _).comp (T.comp (e.symm : _ →L[ℂ] X))) (x₁, x₂)
        = e (T (e.symm (x₁, x₂))) := rfl
    _ = e (e.symm (B x₂, C x₁)) := by rw [hstep]
    _ = offDiagOperator B C (x₁, x₂) := by rw [e.apply_symm_apply]; rfl

end EigenspaceDecomposition

section MainTheorem

/-- Operator-theoretic characterization of commutators of idempotents: an off-diagonal block
operator `offDiagOperator B C` on `X₁ × X₂` is a commutator of `blockIdempotent X₁ X₂` and
some idempotent `Q` if and only if `B.comp C + (1 / 4 : ℂ) • 1` has a square root `S₁` on `X₁`
and `C.comp B + (1 / 4 : ℂ) • 1` has a square root `S₂` on `X₂` satisfying
`S₁.comp B = B.comp S₂` and `S₂.comp C = C.comp S₁`. -/
theorem offDiagOperator_eq_commutator_blockIdempotent_iff
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (B : X₂ →L[ℂ] X₁) (C : X₁ →L[ℂ] X₂) :
    (∃ Q : (X₁ × X₂) →L[ℂ] (X₁ × X₂), IsIdempotentElem Q ∧
      offDiagOperator B C =
        blockIdempotent X₁ X₂ * Q - Q * blockIdempotent X₁ X₂) ↔
    (∃ (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂),
      S₁ ^ 2 = B.comp C + (1 / 4 : ℂ) • 1 ∧
      S₂ ^ 2 = C.comp B + (1 / 4 : ℂ) • 1 ∧
      S₁.comp B = B.comp S₂ ∧
      S₂.comp C = C.comp S₁) := by
  let R := (X₁ × X₂) →L[ℂ] (X₁ × X₂)
  let P : R := blockIdempotent X₁ X₂
  let U : R := blockInvolution X₁ X₂
  let T : R := offDiagOperator B C
  have h2 : IsUnit (2 : R) := isUnit_two_of_algebra (𝕜 := ℂ)
  have hqtr : ((h2.unit⁻¹ : Rˣ) : R) ^ 2 = (1 / 4 : ℂ) • (1 : R) :=
    inv_two_sq_eq_quarter_smul (𝕜 := ℂ) h2
  have hP : IsIdempotentElem P := isIdempotentElem_blockIdempotent
  have hUeq : 2 * P - 1 = U := two_mul_blockIdempotent_sub_one
  constructor
  · rintro ⟨Q, hQ, hT⟩
    obtain ⟨S, hUS, hST, hS2⟩ := exists_commute_of_eq_commutator_idempotent h2 hP hQ hT
    rw [hUeq] at hUS
    rw [hqtr] at hS2
    obtain ⟨S₁, S₂, rfl⟩ := (commute_blockInvolution_iff S).mp hUS.symm
    have hS2' :
        S₁ ^ 2 = B.comp C + (1 / 4 : ℂ) • 1 ∧
        S₂ ^ 2 = C.comp B + (1 / 4 : ℂ) • 1 := by
      change diagOperator S₁ S₂ ^ 2 = T ^ 2 + (1 / 4 : ℂ) • 1 at hS2
      rwa [diagOperator_sq, offDiagOperator_sq, ← diagOperator_one, diagOperator_smul,
        diagOperator_add, diagOperator_inj] at hS2
    have hST' : S₁.comp B = B.comp S₂ ∧ S₂.comp C = C.comp S₁ := by
      change diagOperator S₁ S₂ * offDiagOperator B C =
        offDiagOperator B C * diagOperator S₁ S₂ at hST
      rwa [diagOperator_mul_offDiagOperator, offDiagOperator_mul_diagOperator,
        offDiagOperator_inj] at hST
    exact ⟨S₁, S₂, hS2'.1, hS2'.2, hST'.1, hST'.2⟩
  · rintro ⟨S₁, S₂, hS₁, hS₂, hSB, hSC⟩
    let S : R := diagOperator S₁ S₂
    have hUT : (2 * P - 1) * T + T * (2 * P - 1) = 0 := by
      rw [hUeq, add_comm]
      exact offDiagOperator_mul_blockInvolution_add B C
    have hUS : (2 * P - 1) * S = S * (2 * P - 1) := by
      rw [hUeq]
      exact ((commute_blockInvolution_iff S).mpr ⟨S₁, S₂, rfl⟩).symm
    have hST : S * T = T * S := by
      change diagOperator S₁ S₂ * offDiagOperator B C =
        offDiagOperator B C * diagOperator S₁ S₂
      rw [diagOperator_mul_offDiagOperator, offDiagOperator_mul_diagOperator, hSB, hSC]
    have hS2 : S ^ 2 = T ^ 2 + ((h2.unit⁻¹ : Rˣ) : R) ^ 2 := by
      rw [hqtr]
      change diagOperator S₁ S₂ ^ 2 = offDiagOperator B C ^ 2 + (1 / 4 : ℂ) • 1
      rw [diagOperator_sq, offDiagOperator_sq, ← diagOperator_one, diagOperator_smul,
        diagOperator_add, hS₁, hS₂]
    exact eq_commutator_idempotent_of_commute h2 hP hUT hUS hST hS2

end MainTheorem

end Papers.arxiv_2311_16724
