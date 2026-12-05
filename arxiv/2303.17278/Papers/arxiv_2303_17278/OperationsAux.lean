module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna A. Taranenko, "Products of
   multidimensional matrices, stochastic matrices, and permanents", arXiv:2303.17278,
   https://arxiv.org/abs/2303.17278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Permanent.Polystochastic

/-!
# Basic Operations on Multidimensional Matrices (Part 1)

Auxiliary definitions and Propositions 1–5 for Section 1 and Section 2 of A. A. Taranenko,
*Products of multidimensional matrices, stochastic matrices, and permanents* (`arXiv:2303.17278`):
multi-index concatenation, coordinate transposes, hyperplane permutations, outer product,
Kronecker product, `S`-contraction, `S`-projection, and the uniform matrix `J_n^d`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix (allOnesTensor allOnesTensor_apply unitTensor unitTensor_apply_of_pos)

/-! ### Section 1: Multi-index concatenation, transposes, and equivalence -/

section BasicDefs

/-- Concatenate multi-indices `α : Fin d₁ → V` and `β : Fin d₂ → V` into `Fin (d₁ + d₂) → V`. -/
def concatIdx {d₁ d₂ : ℕ} {V : Type*} (α : Fin d₁ → V) (β : Fin d₂ → V) :
    Fin (d₁ + d₂) → V :=
  Fin.append α β

theorem concatIdx_def {d₁ d₂ : ℕ} {V : Type*} (α : Fin d₁ → V) (β : Fin d₂ → V) :
    concatIdx α β = Fin.append α β := rfl

@[simp, grind =]
theorem concatIdx_apply_castAdd {d₁ d₂ : ℕ} {V : Type*}
    (α : Fin d₁ → V) (β : Fin d₂ → V) (i : Fin d₁) :
    concatIdx α β (Fin.castAdd d₂ i) = α i :=
  Fin.append_left α β i

@[simp, grind =]
theorem concatIdx_apply_natAdd {d₁ d₂ : ℕ} {V : Type*}
    (α : Fin d₁ → V) (β : Fin d₂ → V) (j : Fin d₂) :
    concatIdx α β (Fin.natAdd d₁ j) = β j :=
  Fin.append_right α β j

/-- Equivalence `(Fin d₁ → V) × (Fin d₂ → V) ≃ (Fin (d₁ + d₂) → V)` induced by `concatIdx`. -/
def equivAppend {d₁ d₂ : ℕ} {V : Type*} :
    (Fin d₁ → V) × (Fin d₂ → V) ≃ (Fin (d₁ + d₂) → V) where
  toFun p := concatIdx p.1 p.2
  invFun γ := (fun i ↦ γ (Fin.castAdd d₂ i), fun j ↦ γ (Fin.natAdd d₁ j))
  left_inv p := Prod.ext (funext fun i ↦ Fin.append_left p.1 p.2 i)
    (funext fun j ↦ Fin.append_right p.1 p.2 j)
  right_inv _ := funext fun k ↦
    Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _ j) k

theorem equivAppend_def {d₁ d₂ : ℕ} {V : Type*} :
    (equivAppend : (Fin d₁ → V) × (Fin d₂ → V) → Fin (d₁ + d₂) → V) =
      fun p ↦ concatIdx p.1 p.2 := rfl

@[simp, grind =]
theorem equivAppend_apply {d₁ d₂ : ℕ} {V : Type*} (p : (Fin d₁ → V) × (Fin d₂ → V)) :
    equivAppend p = concatIdx p.1 p.2 := rfl

@[simp, grind =]
theorem equivAppend_symm_apply {d₁ d₂ : ℕ} {V : Type*} (γ : Fin (d₁ + d₂) → V) :
    equivAppend.symm γ = (fun i ↦ γ (Fin.castAdd d₂ i), fun j ↦ γ (Fin.natAdd d₁ j)) := rfl

/-- Coordinate transpose of a multidimensional matrix `A` by `σ : Equiv.Perm (Fin d)`. -/
def transpose {d n : ℕ} {R : Type*}
    (σ : Equiv.Perm (Fin d)) (A : Hypermatrix d (Fin n) R) : Hypermatrix d (Fin n) R :=
  fun α ↦ A (α ∘ σ)

theorem transpose_def {d n : ℕ} {R : Type*}
    (σ : Equiv.Perm (Fin d)) (A : Hypermatrix d (Fin n) R) :
    transpose σ A = fun α ↦ A (α ∘ σ) := rfl

@[simp, grind =]
theorem transpose_apply {d n : ℕ} {R : Type*}
    (σ : Equiv.Perm (Fin d)) (A : Hypermatrix d (Fin n) R) (α : Fin d → Fin n) :
    transpose σ A α = A (α ∘ σ) := rfl

/-- Permuting parallel hyperplanes along each direction via `τ : Fin d → Equiv.Perm (Fin n)`. -/
def permHyperplanes {d n : ℕ} {R : Type*}
    (τ : Fin d → Equiv.Perm (Fin n)) (A : Hypermatrix d (Fin n) R) : Hypermatrix d (Fin n) R :=
  fun α ↦ A (fun k ↦ τ k (α k))

theorem permHyperplanes_def {d n : ℕ} {R : Type*}
    (τ : Fin d → Equiv.Perm (Fin n)) (A : Hypermatrix d (Fin n) R) :
    permHyperplanes τ A = fun α ↦ A (fun k ↦ τ k (α k)) := rfl

@[simp, grind =]
theorem permHyperplanes_apply {d n : ℕ} {R : Type*}
    (τ : Fin d → Equiv.Perm (Fin n)) (A : Hypermatrix d (Fin n) R) (α : Fin d → Fin n) :
    permHyperplanes τ A α = A (fun k ↦ τ k (α k)) := rfl

/-- Two multidimensional matrices `A` and `B` of the same order and dimension are *equivalent*
if one is obtained from the other by a coordinate transpose and modewise hyperplane permutations. -/
def IsEquiv {d n : ℕ} {R : Type*} (A B : Hypermatrix d (Fin n) R) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (τ : Fin d → Equiv.Perm (Fin n)),
    B = permHyperplanes τ (transpose σ A)

theorem isEquiv_def {d n : ℕ} {R : Type*} (A B : Hypermatrix d (Fin n) R) :
    IsEquiv A B = ∃ (σ : Equiv.Perm (Fin d)) (τ : Fin d → Equiv.Perm (Fin n)),
      B = permHyperplanes τ (transpose σ A) := rfl

@[simp, grind =]
theorem isEquiv_iff {d n : ℕ} {R : Type*} (A B : Hypermatrix d (Fin n) R) :
    IsEquiv A B ↔ ∃ (σ : Equiv.Perm (Fin d)) (τ : Fin d → Equiv.Perm (Fin n)),
      B = permHyperplanes τ (transpose σ A) := Iff.rfl

theorem IsEquiv.refl {d n : ℕ} {R : Type*} (A : Hypermatrix d (Fin n) R) : IsEquiv A A :=
  ⟨1, fun _ ↦ 1, funext fun _ ↦ rfl⟩

theorem IsEquiv.symm {d n : ℕ} {R : Type*} {A B : Hypermatrix d (Fin n) R}
    (h : IsEquiv A B) : IsEquiv B A := by
  rcases h with ⟨σ, τ, rfl⟩
  refine ⟨σ.symm, fun k ↦ (τ (σ k)).symm, funext fun α ↦ ?_⟩
  simp only [permHyperplanes_apply, transpose_apply]
  congr 1; funext k
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem IsEquiv.trans {d n : ℕ} {R : Type*} {A B C : Hypermatrix d (Fin n) R}
    (h₁ : IsEquiv A B) (h₂ : IsEquiv B C) : IsEquiv A C := by
  rcases h₁ with ⟨σ₁, τ₁, rfl⟩
  rcases h₂ with ⟨σ₂, τ₂, rfl⟩
  refine ⟨σ₂ * σ₁, fun k ↦ τ₁ (σ₂.symm k) * τ₂ k, funext fun α ↦ ?_⟩
  simp only [permHyperplanes_apply, transpose_apply]
  congr 1; funext k
  simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

end BasicDefs

/-! ### Section 2.1: Outer product and Proposition 1 -/

section OuterProduct

/-- Outer product `A × B` of a `d₁`-dimensional matrix `A` and a `d₂`-dimensional matrix `B` of
the same order `n`, with entries `(A × B)_{αβ} = A_α B_β`. -/
def outerProd {d₁ d₂ n : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    Hypermatrix (d₁ + d₂) (Fin n) R :=
  fun γ ↦ A (fun i ↦ γ (Fin.castAdd d₂ i)) * B (fun j ↦ γ (Fin.natAdd d₁ j))

theorem outerProd_def {d₁ d₂ n : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    outerProd A B =
      fun γ ↦ A (fun i ↦ γ (Fin.castAdd d₂ i)) * B (fun j ↦ γ (Fin.natAdd d₁ j)) := rfl

@[simp, grind =]
theorem outerProd_apply {d₁ d₂ n : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (γ : Fin (d₁ + d₂) → Fin n) :
    outerProd A B γ =
      A (fun i ↦ γ (Fin.castAdd d₂ i)) * B (fun j ↦ γ (Fin.natAdd d₁ j)) := rfl

@[grind =]
theorem outerProd_apply_concatIdx {d₁ d₂ n : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (α : Fin d₁ → Fin n) (β : Fin d₂ → Fin n) :
    outerProd A B (concatIdx α β) = A α * B β := by
  simp only [outerProd_apply, concatIdx_apply_castAdd, concatIdx_apply_natAdd]

/-- Block-swap equivalence `Fin (d₁ + d₂) ≃ Fin (d₂ + d₁)` exchanging the first `d₁` and last
`d₂` coordinate blocks. -/
def blockSwapEquiv (d₁ d₂ : ℕ) : Fin (d₁ + d₂) ≃ Fin (d₂ + d₁) where
  toFun k := Fin.addCases (fun i ↦ Fin.natAdd d₂ i) (fun j ↦ Fin.castAdd d₁ j) k
  invFun k := Fin.addCases (fun j ↦ Fin.natAdd d₁ j) (fun i ↦ Fin.castAdd d₂ i) k
  left_inv k := Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  right_inv k := Fin.addCases (fun j ↦ by simp) (fun i ↦ by simp) k

@[simp, grind =]
theorem blockSwapEquiv_castAdd (d₁ d₂ : ℕ) (i : Fin d₁) :
    blockSwapEquiv d₁ d₂ (Fin.castAdd d₂ i) = Fin.natAdd d₂ i := by
  simp [blockSwapEquiv]

@[simp, grind =]
theorem blockSwapEquiv_natAdd (d₁ d₂ : ℕ) (j : Fin d₂) :
    blockSwapEquiv d₁ d₂ (Fin.natAdd d₁ j) = Fin.castAdd d₁ j := by
  simp [blockSwapEquiv]

/-- **Proposition 1(1)**: Associativity of the outer product up to
`finCongr (Nat.add_assoc ...)`. -/
theorem outerProd_assoc {d₁ d₂ d₃ n : ℕ} {R : Type*} [Semigroup R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (C : Hypermatrix d₃ (Fin n) R) (γ : Fin (d₁ + (d₂ + d₃)) → Fin n) :
    outerProd (outerProd A B) C (γ ∘ finCongr (Nat.add_assoc d₁ d₂ d₃)) =
      outerProd A (outerProd B C) γ := by
  simp only [outerProd_apply, Function.comp_apply, mul_assoc]
  congr 1
  congr 1
  apply congr_arg C; funext k; apply congr_arg γ; ext; simp; omega

/-- **Proposition 1(2)**: `A × B` is obtained from `B × A` by swapping the first and last
coordinate blocks. -/
theorem outerProd_comm_transpose {d₁ d₂ n : ℕ} {R : Type*} [CommSemigroup R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (γ : Fin (d₁ + d₂) → Fin n) :
    outerProd A B γ = outerProd B A (γ ∘ blockSwapEquiv d₂ d₁) := by
  simp only [outerProd_apply, Function.comp_apply, blockSwapEquiv_castAdd, blockSwapEquiv_natAdd,
    mul_comm]

/-- **Proposition 1(3), left**: Left distributivity of the outer product over addition. -/
theorem add_outerProd {d₁ d₂ n : ℕ} {R : Type*} [Distrib R]
    (A₁ A₂ : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    outerProd (A₁ + A₂) B = outerProd A₁ B + outerProd A₂ B :=
  funext fun _ ↦ add_mul _ _ _

/-- **Proposition 1(3), right**: Right distributivity of the outer product over addition. -/
theorem outerProd_add {d₁ d₂ n : ℕ} {R : Type*} [Distrib R]
    (A : Hypermatrix d₁ (Fin n) R) (B₁ B₂ : Hypermatrix d₂ (Fin n) R) :
    outerProd A (B₁ + B₂) = outerProd A B₁ + outerProd A B₂ :=
  funext fun _ ↦ mul_add _ _ _

/-- **Proposition 1(4), left**: Left scalar homogeneity `(λ A) × B = λ (A × B)`. -/
theorem smul_outerProd {d₁ d₂ n : ℕ} {S R : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    outerProd (c • A) B = c • outerProd A B :=
  funext fun _ ↦ smul_mul_assoc _ _ _

/-- **Proposition 1(4), right**: Right scalar homogeneity `A × (λ B) = λ (A × B)`. -/
theorem outerProd_smul {d₁ d₂ n : ℕ} {S R : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    outerProd A (c • B) = c • outerProd A B :=
  funext fun _ ↦ mul_smul_comm _ _ _

end OuterProduct

/-! ### Section 2.2: Kronecker product and Proposition 2 -/

section KroneckerProduct

/-- Kronecker product `A ⊗ B` of `d`-dimensional matrices `A` (order `n₁`) and `B` (order `n₂`),
producing a `d`-dimensional matrix of order `n₁ * n₂` via `finProdFinEquiv.symm`. -/
def kroneckerProd {d n₁ n₂ : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R) :
    Hypermatrix d (Fin (n₁ * n₂)) R :=
  fun γ ↦ A (fun k ↦ (finProdFinEquiv.symm (γ k)).1) *
    B (fun k ↦ (finProdFinEquiv.symm (γ k)).2)

theorem kroneckerProd_def {d n₁ n₂ : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R) :
    kroneckerProd A B =
      fun γ ↦ A (fun k ↦ (finProdFinEquiv.symm (γ k)).1) *
        B (fun k ↦ (finProdFinEquiv.symm (γ k)).2) := rfl

@[simp, grind =]
theorem kroneckerProd_apply {d n₁ n₂ : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R)
    (γ : Fin d → Fin (n₁ * n₂)) :
    kroneckerProd A B γ =
      A (fun k ↦ (finProdFinEquiv.symm (γ k)).1) *
        B (fun k ↦ (finProdFinEquiv.symm (γ k)).2) := rfl

theorem kroneckerProd_apply_finProdFinEquiv {d n₁ n₂ : ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R)
    (α : Fin d → Fin n₁) (β : Fin d → Fin n₂) :
    kroneckerProd A B (fun k ↦ finProdFinEquiv (α k, β k)) = A α * B β := by
  simp only [kroneckerProd_apply, Equiv.symm_apply_apply]

/-- Canonical index bijection `Fin (n₁ * n₂) ≃ Fin (n₂ * n₁)` swapping Kronecker factors. -/
def kroneckerCommEquiv (n₁ n₂ : ℕ) : Fin (n₁ * n₂) ≃ Fin (n₂ * n₁) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n₁) (Fin n₂)).trans finProdFinEquiv)

@[simp, grind =]
theorem kroneckerCommEquiv_apply (n₁ n₂ : ℕ) (x : Fin (n₁ * n₂)) :
    kroneckerCommEquiv n₁ n₂ x =
      finProdFinEquiv ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm x).1) := rfl

private lemma finProdFinEquiv_symm_mulAssoc (n₁ n₂ n₃ : ℕ) (x : Fin (n₁ * (n₂ * n₃))) :
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm p.2
    finProdFinEquiv.symm (finCongr (Nat.mul_assoc n₁ n₂ n₃).symm x) =
      (finProdFinEquiv (p.1, q.1), q.2) := by
  obtain ⟨⟨i, y⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [Equiv.symm_apply_apply]
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext
  simp [finProdFinEquiv]
  ring

/-- **Proposition 2(1)**: Associativity of the Kronecker product via
`finCongr (Nat.mul_assoc ...)`. -/
theorem kroneckerProd_assoc {d n₁ n₂ n₃ : ℕ} {R : Type*} [Semigroup R]
    (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R)
    (C : Hypermatrix d (Fin n₃) R) (γ : Fin d → Fin (n₁ * (n₂ * n₃))) :
    kroneckerProd (kroneckerProd A B) C
      (fun k ↦ finCongr (Nat.mul_assoc n₁ n₂ n₃).symm (γ k)) =
      kroneckerProd A (kroneckerProd B C) γ := by
  simp only [kroneckerProd_apply, finProdFinEquiv_symm_mulAssoc,
    Equiv.symm_apply_apply, mul_assoc]

/-- **Proposition 2(2)**: `A ⊗ B` is obtained from `B ⊗ A` by permuting parallel hyperplanes
along every direction via `kroneckerCommEquiv n₁ n₂`. -/
theorem kroneckerProd_comm_perm_hyperplanes {d n₁ n₂ : ℕ} {R : Type*} [CommSemigroup R]
    (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R)
    (γ : Fin d → Fin (n₁ * n₂)) :
    kroneckerProd A B γ = kroneckerProd B A (fun k ↦ kroneckerCommEquiv n₁ n₂ (γ k)) := by
  simp only [kroneckerProd_apply, kroneckerCommEquiv_apply, Equiv.symm_apply_apply, mul_comm]

/-- **Proposition 2(3), left**: Left distributivity of the Kronecker product over addition. -/
theorem add_kroneckerProd {d n₁ n₂ : ℕ} {R : Type*} [Distrib R]
    (A₁ A₂ : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R) :
    kroneckerProd (A₁ + A₂) B = kroneckerProd A₁ B + kroneckerProd A₂ B :=
  funext fun _ ↦ add_mul _ _ _

/-- **Proposition 2(3), right**: Right distributivity of the Kronecker product over addition. -/
theorem kroneckerProd_add {d n₁ n₂ : ℕ} {R : Type*} [Distrib R]
    (A : Hypermatrix d (Fin n₁) R) (B₁ B₂ : Hypermatrix d (Fin n₂) R) :
    kroneckerProd A (B₁ + B₂) = kroneckerProd A B₁ + kroneckerProd A B₂ :=
  funext fun _ ↦ mul_add _ _ _

/-- **Proposition 2(4), left**: Left scalar homogeneity `(λ A) ⊗ B = λ (A ⊗ B)`. -/
theorem smul_kroneckerProd {d n₁ n₂ : ℕ} {S R : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R) :
    kroneckerProd (c • A) B = c • kroneckerProd A B :=
  funext fun _ ↦ smul_mul_assoc _ _ _

/-- **Proposition 2(4), right**: Right scalar homogeneity `A ⊗ (λ B) = λ (A ⊗ B)`. -/
theorem kroneckerProd_smul {d n₁ n₂ : ℕ} {S R : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R) :
    kroneckerProd A (c • B) = c • kroneckerProd A B :=
  funext fun _ ↦ mul_smul_comm _ _ _

end KroneckerProduct

/-! ### Section 2.3–2.4: Contraction, projection, and Propositions 3–5 -/

section ContractionAndProjection

/-- Complement finset `Finset.univ \ S` in `Fin d`. -/
def complFinset {d : ℕ} (S : Finset (Fin d)) : Finset (Fin d) :=
  Finset.univ \ S

@[simp, grind =]
theorem mem_complFinset_iff {d : ℕ} {S : Finset (Fin d)} {k : Fin d} :
    k ∈ complFinset S ↔ k ∉ S := by
  simp [complFinset]

@[simp, grind =]
theorem card_complFinset {d : ℕ} (S : Finset (Fin d)) :
    (complFinset S).card = d - S.card := by
  rw [complFinset, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin]

/-- Canonical order isomorphism `Fin (d - S.card) ≃o complFinset S` via `Finset.orderIsoOfFin`. -/
def complOrderIso {d : ℕ} (S : Finset (Fin d)) : Fin (d - S.card) ≃o complFinset S :=
  (complFinset S).orderIsoOfFin (card_complFinset S)

lemma complOrderIso_symm_val {d : ℕ} (S : Finset (Fin d)) {k : Fin d} (hk : k ∉ S) :
    (complOrderIso S ((complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hk⟩)).1 = k :=
  congrArg Subtype.val ((complOrderIso S).apply_symm_apply _)

/-- Assemble a full multi-index `Fin d → Fin n` by placing `x : S → Fin n` on `S` and
`β : Fin (d - S.card) → Fin n` on `Sᶜ` in increasing order. -/
def splitInsert {d n : ℕ} (S : Finset (Fin d)) (x : S → Fin n)
    (β : Fin (d - S.card) → Fin n) : Fin d → Fin n :=
  fun k ↦ if hk : k ∈ S then x ⟨k, hk⟩
    else β ((complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hk⟩)

theorem splitInsert_def {d n : ℕ} (S : Finset (Fin d)) (x : S → Fin n)
    (β : Fin (d - S.card) → Fin n) :
    splitInsert S x β =
      fun k ↦ if hk : k ∈ S then x ⟨k, hk⟩
        else β ((complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hk⟩) := rfl

@[simp, grind =]
theorem splitInsert_apply_of_mem {d n : ℕ} (S : Finset (Fin d)) (x : S → Fin n)
    (β : Fin (d - S.card) → Fin n) {k : Fin d} (hk : k ∈ S) :
    splitInsert S x β k = x ⟨k, hk⟩ := by
  simp [splitInsert_def, hk]

@[simp, grind =]
theorem splitInsert_apply_of_notMem {d n : ℕ} (S : Finset (Fin d)) (x : S → Fin n)
    (β : Fin (d - S.card) → Fin n) {k : Fin d} (hk : k ∉ S) :
    splitInsert S x β k = β ((complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hk⟩) := by
  simp [splitInsert_def, hk]

@[simp, grind =]
theorem splitInsert_apply_complOrderIso {d n : ℕ} (S : Finset (Fin d)) (x : S → Fin n)
    (β : Fin (d - S.card) → Fin n) (m : Fin (d - S.card)) :
    splitInsert S x β (complOrderIso S m).1 = β m := by
  have hk : (complOrderIso S m).1 ∉ S := mem_complFinset_iff.mp (complOrderIso S m).2
  rw [splitInsert_apply_of_notMem S x β hk]
  have hsub : (⟨(complOrderIso S m).1, mem_complFinset_iff.mpr hk⟩ : complFinset S) =
      complOrderIso S m := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply]

lemma orderIso_complFinset_eq {d k : ℕ} (U : Finset (Fin d)) (hk : k = d - U.card)
    (f : Fin k → Fin d) (hf_mono : StrictMono f) (hf_mem : ∀ m : Fin k, f m ∈ complFinset U)
    (m : Fin k) :
    f m = (complOrderIso U (finCongr hk m)).1 := by
  let fn : Fin k → complFinset U := fun r ↦ ⟨f r, hf_mem r⟩
  have hbij : Function.Bijective fn := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h ↦ hf_mono.injective (Subtype.mk.inj h), ?_⟩
    simp [Fintype.card_coe, hk]
  let g : Fin k ≃o complFinset U :=
    RelIso.ofSurjective ⟨⟨fn, hbij.1⟩, fun {a b} ↦ hf_mono.le_iff_le⟩ hbij.2
  let e : Fin k ≃o Fin k := g.trans ((complOrderIso U).symm.trans (Fin.castOrderIso hk.symm))
  have he : e = OrderIso.refl (Fin k) := Subsingleton.elim e _
  have hval := congrArg (fun iso : Fin k ≃o Fin k ↦ iso m) he
  dsimp [e, g, fn] at hval
  have h2 : (complOrderIso U).symm ⟨f m, hf_mem m⟩ = finCongr hk m :=
    (Fin.castOrderIso hk.symm).injective (by simpa using hval)
  exact congrArg Subtype.val ((complOrderIso U).symm.injective
    (h2.trans ((complOrderIso U).symm_apply_apply _).symm))

lemma splitInsert_apply_of_orderIso {d k n : ℕ} (U : Finset (Fin d)) (hk : k = d - U.card)
    (f : Fin k → Fin d) (hf_mono : StrictMono f) (hf_mem : ∀ m : Fin k, f m ∈ complFinset U)
    (x : U → Fin n) (β : Fin (d - U.card) → Fin n) (m : Fin k) :
    splitInsert U x β (f m) = β (finCongr hk m) := by
  rw [orderIso_complFinset_eq U hk f hf_mono hf_mem m, splitInsert_apply_complOrderIso]

/-- Transport a coordinate finset `T : Finset (Fin d)` along `complOrderIso S` to
`Fin (d - S.card)`. -/
def transportFinset {d : ℕ} (S T : Finset (Fin d)) : Finset (Fin (d - S.card)) :=
  Finset.univ.filter fun m ↦ (complOrderIso S m).1 ∈ T

@[simp, grind =]
theorem mem_transportFinset_iff {d : ℕ} {S T : Finset (Fin d)} {m : Fin (d - S.card)} :
    m ∈ transportFinset S T ↔ (complOrderIso S m).1 ∈ T := by
  simp [transportFinset]

theorem card_transportFinset_of_disjoint {d : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T) :
    (transportFinset S T).card = T.card := by
  refine Finset.card_bij (fun m _ ↦ (complOrderIso S m).1)
    (fun _ hm ↦ mem_transportFinset_iff.mp hm)
    (fun _ _ _ _ h ↦ (complOrderIso S).injective (Subtype.ext h))
    (fun t ht ↦ ?_)
  have htS : t ∉ S := Finset.disjoint_right.mp hST ht
  refine ⟨(complOrderIso S).symm ⟨t, mem_complFinset_iff.mpr htS⟩, ?_,
    complOrderIso_symm_val S htS⟩
  rw [mem_transportFinset_iff, complOrderIso_symm_val S htS]; exact ht

private lemma doubleCompl_orderIso {d : ℕ} {S T : Finset (Fin d)}
    (hdim : d - S.card - (transportFinset S T).card = d - (S ∪ T).card)
    (m : Fin (d - S.card - (transportFinset S T).card)) :
    (complOrderIso S (complOrderIso (transportFinset S T) m).1).1 =
      (complOrderIso (S ∪ T) (finCongr hdim m)).1 := by
  refine orderIso_complFinset_eq (S ∪ T) hdim
    (fun r ↦ (complOrderIso S (complOrderIso (transportFinset S T) r).1).1) ?_ ?_ m
  · intro a b hab
    exact (complOrderIso S).lt_iff_lt.mpr ((complOrderIso (transportFinset S T)).lt_iff_lt.mpr hab)
  · intro r
    rw [mem_complFinset_iff, Finset.mem_union, not_or]
    refine ⟨mem_complFinset_iff.mp (complOrderIso S _).2, ?_⟩
    have hm := mem_complFinset_iff.mp (complOrderIso (transportFinset S T) r).2
    rwa [mem_transportFinset_iff] at hm

/-- `S`-contraction `A_S` summing entries along the main diagonal of all `S`-planes. -/
def contract {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    Hypermatrix (d - S.card) (Fin n) R :=
  fun β ↦ ∑ i : Fin n, A (splitInsert S (fun _ ↦ i) β)

theorem contract_def {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    contract S A = fun β ↦ ∑ i : Fin n, A (splitInsert S (fun _ ↦ i) β) := rfl

@[simp, grind =]
theorem contract_apply {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) (β : Fin (d - S.card) → Fin n) :
    contract S A β = ∑ i : Fin n, A (splitInsert S (fun _ ↦ i) β) := rfl

/-- Consecutive contraction `A_{S; T} = (A_S)_{T'}` for disjoint coordinate sets `S, T`. -/
def contract₂ {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S T : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    Hypermatrix (d - S.card - (transportFinset S T).card) (Fin n) R :=
  contract (transportFinset S T) (contract S A)

theorem contract₂_def {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S T : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    contract₂ S T A = contract (transportFinset S T) (contract S A) := rfl

/-- Bijection between `transportFinset S T` and `T` when `S` and `T` are disjoint. -/
noncomputable def transportBij {d : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T) :
    transportFinset S T ≃ T :=
  Equiv.ofBijective
    (fun m : transportFinset S T ↦
      (⟨(complOrderIso S m.1).1, mem_transportFinset_iff.mp m.2⟩ : T))
    ⟨fun _ _ h ↦ Subtype.ext ((complOrderIso S).injective (Subtype.ext (Subtype.mk.inj h))),
     fun t ↦ by
       have htS : t.1 ∉ S := Finset.disjoint_right.mp hST t.2
       let m := (complOrderIso S).symm ⟨t.1, mem_complFinset_iff.mpr htS⟩
       have hm : m ∈ transportFinset S T := by
         rw [mem_transportFinset_iff, complOrderIso_symm_val S htS]; exact t.2
       exact ⟨⟨m, hm⟩, Subtype.ext (complOrderIso_symm_val S htS)⟩⟩

/-- Function equivalence `(transportFinset S T → Fin n) ≃ (T → Fin n)` induced by `transportBij`. -/
noncomputable def transportFunEquiv {d n : ℕ} {S T : Finset (Fin d)}
    (hST : Disjoint S T) : (transportFinset S T → Fin n) ≃ (T → Fin n) :=
  Equiv.arrowCongr (transportBij hST) (Equiv.refl (Fin n))

lemma splitInsert_disjoint_eq {d n : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T)
    (x : S → Fin n) (y : T → Fin n)
    (γ : Fin (d - T.card - (transportFinset T S).card) → Fin n)
    (hdim : d - S.card - (transportFinset S T).card = d - T.card - (transportFinset T S).card) :
    splitInsert S x (splitInsert (transportFinset S T) ((transportFunEquiv hST).symm y)
      (γ ∘ finCongr hdim)) =
    splitInsert T y
      (splitInsert (transportFinset T S) ((transportFunEquiv hST.symm).symm x) γ) := by
  have hd1 : d - S.card - (transportFinset S T).card = d - (S ∪ T).card := by
    rw [card_transportFinset_of_disjoint hST, Finset.card_union_of_disjoint hST]; omega
  have hd2 : d - T.card - (transportFinset T S).card = d - (T ∪ S).card := by
    rw [card_transportFinset_of_disjoint hST.symm, Finset.card_union_of_disjoint hST.symm]; omega
  funext k
  by_cases hkS : k ∈ S
  · have hkT : k ∉ T := Finset.disjoint_left.mp hST hkS
    rw [splitInsert_apply_of_mem S _ _ hkS, splitInsert_apply_of_notMem T _ _ hkT]
    have hm : (complOrderIso T).symm ⟨k, mem_complFinset_iff.mpr hkT⟩ ∈ transportFinset T S := by
      rw [mem_transportFinset_iff, complOrderIso_symm_val T hkT]; exact hkS
    rw [splitInsert_apply_of_mem (transportFinset T S) _ _ hm]
    congr 1; exact Subtype.ext (complOrderIso_symm_val T hkT).symm
  · by_cases hkT : k ∈ T
    · rw [splitInsert_apply_of_mem T _ _ hkT, splitInsert_apply_of_notMem S _ _ hkS]
      have hm : (complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hkS⟩ ∈ transportFinset S T := by
        rw [mem_transportFinset_iff, complOrderIso_symm_val S hkS]; exact hkT
      rw [splitInsert_apply_of_mem (transportFinset S T) _ _ hm]
      simp only [transportFunEquiv, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
        Equiv.symm_symm, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply]
      congr 1; apply Subtype.ext; exact complOrderIso_symm_val S hkS
    · have hmS : (complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hkS⟩ ∉ transportFinset S T := by
        rw [mem_transportFinset_iff, complOrderIso_symm_val S hkS]; exact hkT
      have hmT : (complOrderIso T).symm ⟨k, mem_complFinset_iff.mpr hkT⟩ ∉ transportFinset T S := by
        rw [mem_transportFinset_iff, complOrderIso_symm_val T hkT]; exact hkS
      rw [splitInsert_apply_of_notMem S _ _ hkS, splitInsert_apply_of_notMem T _ _ hkT,
        splitInsert_apply_of_notMem (transportFinset S T) _ _ hmS,
        splitInsert_apply_of_notMem (transportFinset T S) _ _ hmT]
      simp only [Function.comp_apply]
      congr 1
      have hSU : S ∪ T = T ∪ S := Finset.union_comm S T
      have h1 := doubleCompl_orderIso hd1 ((complOrderIso (transportFinset S T)).symm
        ⟨(complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hkS⟩, mem_complFinset_iff.mpr hmS⟩)
      have h2 := doubleCompl_orderIso hd2 ((complOrderIso (transportFinset T S)).symm
        ⟨(complOrderIso T).symm ⟨k, mem_complFinset_iff.mpr hkT⟩, mem_complFinset_iff.mpr hmT⟩)
      simp only [OrderIso.apply_symm_apply] at h1 h2
      have hord := orderIso_complFinset_eq (S ∪ T) (by simp [hSU])
        (fun r : Fin (d - (T ∪ S).card) ↦ (complOrderIso (T ∪ S) r).1)
        (fun _ _ hab ↦ (complOrderIso (T ∪ S)).lt_iff_lt.mpr hab)
        (fun r ↦ by simp [hSU])
        (finCongr hd2 ((complOrderIso (transportFinset T S)).symm
          ⟨(complOrderIso T).symm ⟨k, mem_complFinset_iff.mpr hkT⟩, mem_complFinset_iff.mpr hmT⟩))
      have hsame := h1.symm.trans (h2.trans hord)
      have hinj := (complOrderIso (S ∪ T)).injective (Subtype.ext hsame)
      simp only [finCongr_apply, Fin.ext_iff] at hinj ⊢
      exact hinj

@[simp]
theorem transportFunEquiv_symm_const {d n : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T)
    (i : Fin n) :
    (transportFunEquiv hST).symm (fun _ : T ↦ i) = fun _ ↦ i := by
  funext _; dsimp [transportFunEquiv]; simp

/-- **Proposition 3(1)**: Disjoint contractions commute (`A_{S; T} = A_{T; S}`). -/
theorem contract₂_comm {d n : ℕ} {R : Type*} [AddCommMonoid R]
    {S T : Finset (Fin d)} (hST : Disjoint S T) (A : Hypermatrix d (Fin n) R)
    (γ : Fin (d - T.card - (transportFinset T S).card) → Fin n) :
    contract₂ S T A (γ ∘ finCongr (by
      rw [card_transportFinset_of_disjoint hST,
        card_transportFinset_of_disjoint hST.symm]; omega)) =
      contract₂ T S A γ := by
  simp only [contract₂_def, contract_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrArg A (splitInsert_disjoint_eq hST (fun _ ↦ j) (fun _ ↦ i) γ (by
    rw [card_transportFinset_of_disjoint hST,
      card_transportFinset_of_disjoint hST.symm]; omega))
  have h1 : (transportFunEquiv hST).symm (fun _ : T ↦ i) = fun _ ↦ i := by
    funext _; dsimp [transportFunEquiv]; simp
  have h2 : (transportFunEquiv hST.symm).symm (fun _ : S ↦ j) = fun _ ↦ j := by
    funext _; dsimp [transportFunEquiv]; simp
  rwa [h1, h2] at h

/-- **Proposition 3(2)**: Additivity of `S`-contraction `(A + B)_S = A_S + B_S`. -/
theorem contract_add {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A B : Hypermatrix d (Fin n) R) :
    contract S (A + B) = contract S A + contract S B :=
  funext fun _ ↦ Finset.sum_add_distrib

/-- **Proposition 3(3)**: Scalar homogeneity of `S`-contraction `(λ A)_S = λ A_S`. -/
theorem contract_smul {d n : ℕ} {S' R : Type*} [AddCommMonoid R] [DistribSMul S' R]
    (c : S') (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    contract S (c • A) = c • contract S A :=
  funext fun _ ↦ (Finset.smul_sum).symm

/-- `S`-projection `P_S(A)` summing all entries in each `S`-plane. -/
def project {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    Hypermatrix (d - S.card) (Fin n) R :=
  fun β ↦ ∑ x : S → Fin n, A (splitInsert S x β)

theorem project_def {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    project S A = fun β ↦ ∑ x : S → Fin n, A (splitInsert S x β) := rfl

@[simp, grind =]
theorem project_apply {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) (β : Fin (d - S.card) → Fin n) :
    project S A β = ∑ x : S → Fin n, A (splitInsert S x β) := rfl

/-- Singleton contraction and singleton projection coincide (`A_{i} = P_{i}(A)`). -/
theorem contract_singleton_eq_project_singleton {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (i₀ : Fin d) (A : Hypermatrix d (Fin n) R) :
    contract {i₀} A = project {i₀} A := by
  funext β
  simp only [contract_apply, project_apply]
  exact Fintype.sum_equiv (Equiv.funUnique ({i₀} : Finset (Fin d)) (Fin n)).symm _ _ fun _ ↦ rfl

/-- Consecutive projection `P_{S; T}(A) = P_{T'}(P_S(A))` for disjoint coordinate sets `S, T`. -/
def project₂ {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S T : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    Hypermatrix (d - S.card - (transportFinset S T).card) (Fin n) R :=
  project (transportFinset S T) (project S A)

theorem project₂_def {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S T : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    project₂ S T A = project (transportFinset S T) (project S A) := rfl

/-- **Proposition 4(1)**: Disjoint projections commute (`P_{S; T}(A) = P_{T; S}(A)`). -/
theorem project₂_comm {d n : ℕ} {R : Type*} [AddCommMonoid R]
    {S T : Finset (Fin d)} (hST : Disjoint S T) (A : Hypermatrix d (Fin n) R)
    (γ : Fin (d - T.card - (transportFinset T S).card) → Fin n) :
    project₂ S T A (γ ∘ finCongr (by
      rw [card_transportFinset_of_disjoint hST,
        card_transportFinset_of_disjoint hST.symm]; omega)) =
      project₂ T S A γ := by
  simp only [project₂_def, project_apply]
  rw [← Equiv.sum_comp (transportFunEquiv hST).symm,
    ← Equiv.sum_comp (transportFunEquiv hST.symm).symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [splitInsert_disjoint_eq hST]

/-- **Proposition 4(2)**: Additivity of `S`-projection `P_S(A + B) = P_S(A) + P_S(B)`. -/
theorem project_add {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (S : Finset (Fin d)) (A B : Hypermatrix d (Fin n) R) :
    project S (A + B) = project S A + project S B :=
  funext fun _ ↦ Finset.sum_add_distrib

/-- **Proposition 4(3)**: Scalar homogeneity of `S`-projection `P_S(λ A) = λ P_S(A)`. -/
theorem project_smul {d n : ℕ} {S' R : Type*} [AddCommMonoid R] [DistribSMul S' R]
    (c : S') (S : Finset (Fin d)) (A : Hypermatrix d (Fin n) R) :
    project S (c • A) = c • project S A :=
  funext fun _ ↦ (Finset.smul_sum).symm

/-- The `d`-dimensional uniform polystochastic matrix `J_n^d` with all entries equal to `1 / n`. -/
noncomputable def uniformMatrix (d n : ℕ) : Hypermatrix d (Fin n) ℝ :=
  (n : ℝ)⁻¹ • allOnesTensor d (Fin n)

theorem uniformMatrix_def (d n : ℕ) :
    uniformMatrix d n = (n : ℝ)⁻¹ • allOnesTensor d (Fin n) := rfl

@[simp, grind =]
theorem uniformMatrix_apply (d n : ℕ) (α : Fin d → Fin n) :
    uniformMatrix d n α = (n : ℝ)⁻¹ := by
  simp [uniformMatrix_def]

/-- The first `l` coordinates `{0, ..., l - 1}` inside `Fin (l + d)`. -/
def firstCoords (l d : ℕ) : Finset (Fin (l + d)) :=
  Finset.univ.image (Fin.castAdd d)

@[simp, grind =]
theorem card_firstCoords (l d : ℕ) : (firstCoords l d).card = l := by
  rw [firstCoords, Finset.card_image_of_injective _ (Fin.castAdd_injective l d),
    Finset.card_univ, Fintype.card_fin]

private lemma splitInsert_firstCoords_eq {l d n : ℕ} (x : firstCoords l d → Fin n)
    (β : Fin (l + d - (firstCoords l d).card) → Fin n) :
    splitInsert (firstCoords l d) x β =
      concatIdx (fun i : Fin l ↦ x ⟨Fin.castAdd d i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        (β ∘ finCongr (by rw [card_firstCoords, Nat.add_sub_cancel_left])) := by
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hi : Fin.castAdd d i ∈ firstCoords l d := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [splitInsert_apply_of_mem _ _ _ hi, concatIdx_apply_castAdd]
  · rw [concatIdx_apply_natAdd]
    exact splitInsert_apply_of_orderIso (firstCoords l d)
      (by rw [card_firstCoords, Nat.add_sub_cancel_left])
      (Fin.natAdd l) (fun _ _ hab ↦ Nat.add_lt_add_left hab l)
      (fun r ↦ by
        rw [mem_complFinset_iff, firstCoords, Finset.mem_image]
        rintro ⟨i, -, hi⟩
        have hval := congrArg Fin.val hi
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega)
      x β j

/-- **Proposition 5(1)**: Contracting the first `l` coordinates of `J_n^l × A` recovers `A`. -/
theorem contract_firstCoords_outerProd_uniformMatrix {l d n : ℕ} (hn : 1 ≤ n)
    (A : Hypermatrix d (Fin n) ℝ)
    (β : Fin (l + d - (firstCoords l d).card) → Fin n) :
    contract (firstCoords l d) (outerProd (uniformMatrix l n) A) β =
      A (β ∘ finCongr (by rw [card_firstCoords, Nat.add_sub_cancel_left])) := by
  simp only [contract_apply, splitInsert_firstCoords_eq, outerProd_apply_concatIdx,
    uniformMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- **Proposition 5(2)**: Projecting out the first `l` coordinates of `J_n^l × A` gives
`n^{l - 1} A`. -/
theorem project_firstCoords_outerProd_uniformMatrix {l d n : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n)
    (A : Hypermatrix d (Fin n) ℝ)
    (β : Fin (l + d - (firstCoords l d).card) → Fin n) :
    project (firstCoords l d) (outerProd (uniformMatrix l n) A) β =
      (n : ℝ) ^ (l - 1) * A (β ∘ finCongr (by rw [card_firstCoords, Nat.add_sub_cancel_left])) := by
  have hcard : (firstCoords l d).card = l := card_firstCoords l d
  rw [project_apply]
  simp_rw [splitInsert_firstCoords_eq, outerProd_apply_concatIdx, uniformMatrix_apply]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin]
  simp only [hcard, nsmul_eq_mul, Nat.cast_pow]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp [hn0]

end ContractionAndProjection

end Papers.arxiv_2303_17278
