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

public import Papers.arxiv_2303_17278.Operations
public import Papers.arxiv_2303_17278.Designs

/-!
# Eigenvalues, Coverings, and Multiary Quasigroup Products

Formalization of Section 2.1 (`Applications to eigenvalues, coverings and multiary quasigroups`)
of A. A. Taranenko, *Products of multidimensional matrices, stochastic matrices, and permanents*
(`arXiv:2303.17278v1`), covering:

* Eigenpairs and eigenvalues defined via the circle product (`IsTensorEigenpair`,
  `IsTensorEigenvalue`), equivalence with Qi–Lim H-eigenpairs and H-eigenvalues
  (`isTensorEigenpair_iff_isEigenvector`, `isTensorEigenvalue_iff_isEigenvalue`), Proposition 9
  (`IsKStochastic.isTensorEigenpair_one`, `IsKStochastic.isTensorEigenvalue_one`,
  `IsKStochastic.isEigenvalue_one`), and non-triviality/non-vacuity witnesses
  (`not_isTensorEigenvalue_zero_one`, `isTensorEigenpair_uniformMatrix_one`).
* Matrix coverings (`IsRowChoiceMatrix`, `RectHypermatrix`, `rectCircleProdLeft`,
  `rectCircleProdRight`, `IsCovering`) and Proposition 10, including the repaired scaling
  (`isCovering_uniformMatrix_kroneckerProd`, `isCovering_uniformMatrix_kroneckerProd_nat`,
  `isCovering_unitTensor_kroneckerProd`) and non-degenerate `2 × 2` counterexamples to the
  paper's unadjusted prefactors (`prop10_uniform_paper_prefactor_counterexample`,
  `prop10_unit_paper_prefactor_counterexample`).
* Correspondence between products of multidimensional graph permutations and operations on
  multiary quasigroups: Proposition 11 (`dotProd_quasigroupPerm_eq`) for composition and
  Proposition 13 (`kroneckerProd_quasigroupPerm_eq`) for direct products.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix (unitTensor unitTensor_apply_of_pos vecToTensor vecToTensor_apply
  planeFinset mem_planeFinset_iff isKStochastic_iff)

/-! ### Eigenvalues and Proposition 9 -/

section Eigenvalues

/-- A scalar `λ ∈ ℂ` and nonzero vector `v : Fin n → ℂ` form a tensor eigenpair of `A` in the
sense of the circle product if `v ≠ 0` and `A ∘ v = λ (𝕀 ∘ v)`. -/
def IsTensorEigenpair {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) : Prop :=
  v ≠ 0 ∧ circleProd A (vecToTensor v) = lam • circleProd (unitTensor d (Fin n)) (vecToTensor v)

theorem isTensorEigenpair_def {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    IsTensorEigenpair A lam v =
      (v ≠ 0 ∧ circleProd A (vecToTensor v) =
        lam • circleProd (unitTensor d (Fin n)) (vecToTensor v)) := rfl

@[simp, grind =]
theorem isTensorEigenpair_iff {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    IsTensorEigenpair A lam v ↔
      v ≠ 0 ∧ circleProd A (vecToTensor v) =
        lam • circleProd (unitTensor d (Fin n)) (vecToTensor v) := Iff.rfl

/-- `λ ∈ ℂ` is a tensor eigenvalue of `A` if there exists `v` with `IsTensorEigenpair A lam v`. -/
def IsTensorEigenvalue {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, IsTensorEigenpair A lam v

theorem isTensorEigenvalue_def {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) :
    IsTensorEigenvalue A lam = ∃ v : Fin n → ℂ, IsTensorEigenpair A lam v := rfl

@[simp, grind =]
theorem isTensorEigenvalue_iff {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) :
    IsTensorEigenvalue A lam ↔ ∃ v : Fin n → ℂ, IsTensorEigenpair A lam v := Iff.rfl

/-- For `1 ≤ d`, the circle product `A ∘ vecToTensor v` evaluates to the `(d - 1)`-fold vector
contraction `Hypermatrix.contract A v`. -/
theorem circleProd_vecToTensor_apply {d n : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n) R) (v : Fin n → R)
    (γ : Fin ((d - 1) * (1 - 1) + 1) → Fin n) :
    circleProd A (vecToTensor v) γ = Hypermatrix.contract A v (γ 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact Hypermatrix.generalMul_vecToTensor A v (γ 0) _

/-- For `1 ≤ d`, `IsTensorEigenpair A lam v` coincides with Qi–Lim H-eigenvector
`A.IsEigenvector lam v`. -/
theorem isTensorEigenpair_iff_isEigenvector {d n : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    IsTensorEigenpair A lam v ↔ A.IsEigenvector lam v := by
  rw [isTensorEigenpair_iff, Hypermatrix.isEigenvector_iff]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, funext fun i ↦ ?_⟩
    have hγ := congrFun h (fun _ : Fin ((d - 1) * (1 - 1) + 1) ↦ i)
    rw [circleProd_vecToTensor_apply hd, Pi.smul_apply, smul_eq_mul,
      circleProd_vecToTensor_apply hd, Hypermatrix.contract_unitTensor_apply hd] at hγ
    exact hγ
  · rintro ⟨hv, h⟩
    refine ⟨hv, funext fun γ ↦ ?_⟩
    rw [circleProd_vecToTensor_apply hd, Pi.smul_apply, smul_eq_mul,
      circleProd_vecToTensor_apply hd, Hypermatrix.contract_unitTensor_apply hd]
    exact congrFun h (γ 0)

/-- For `1 ≤ d`, `IsTensorEigenvalue A lam` coincides with Qi–Lim H-eigenvalue
`A.IsEigenvalue lam`. -/
theorem isTensorEigenvalue_iff_isEigenvalue {d n : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n) ℂ) (lam : ℂ) :
    IsTensorEigenvalue A lam ↔ A.IsEigenvalue lam := by
  rw [isTensorEigenvalue_iff, Hypermatrix.isEigenvalue_iff]
  exact exists_congr fun v ↦ isTensorEigenpair_iff_isEigenvector hd A lam v

/-- **Proposition 9 (eigenpair form)**: If `A : Hypermatrix d (Fin n) ℝ` (`1 ≤ d`, `1 ≤ n`) is
`(d - 1)`-stochastic, then `(1, (1, …, 1))` is a tensor eigenpair of `A.toComplex`. -/
theorem IsKStochastic.isTensorEigenpair_one {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {A : Hypermatrix d (Fin n) ℝ} (hA : A.IsKStochastic (d - 1)) :
    IsTensorEigenpair A.toComplex 1 (fun _ ↦ 1) := by
  rw [isTensorEigenpair_iff]
  refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hn⟩), ?_⟩
  funext γ
  simp only [circleProd_vecToTensor_apply hd, Pi.smul_apply, smul_eq_mul, one_mul]
  have hunit : Hypermatrix.contract (unitTensor d (Fin n)) (fun _ : Fin n ↦ (1 : ℂ)) (γ 0) = 1 :=
    congrFun (Hypermatrix.contract_unitTensor_one hd) (γ 0)
  rw [hunit]
  have hreal : Hypermatrix.contract A.toComplex (fun _ : Fin n ↦ (1 : ℂ)) (γ 0) =
      ((Hypermatrix.contract A (fun _ : Fin n ↦ (1 : ℝ)) (γ 0) : ℝ) : ℂ) :=
    Hypermatrix.contract_toComplex A (fun _ ↦ 1) (γ 0)
  rw [hreal]
  suffices hsum1 : Hypermatrix.contract A (fun _ : Fin n ↦ (1 : ℝ)) (γ 0) = 1 by
    simp [hsum1]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hplane :=
    ((isKStochastic_iff _ A).mp hA).2.2 {(0 : Fin (r + 1))} (by simp) (fun _ ↦ γ 0)
  rw [Hypermatrix.contract_apply_succ]
  simp only [Finset.prod_const_one, mul_one]
  rw [← hplane]
  refine Finset.sum_bij (fun m _ ↦ (Fin.cons (γ 0) m : Fin (r + 1) → Fin n))
    (fun m _ ↦ mem_planeFinset_iff.mpr fun p ↦ by
      have hp0 : p.1 = 0 := Finset.mem_singleton.mp p.2
      simp [hp0])
    (fun _ _ _ _ h ↦ funext fun k ↦ by simpa using congrFun h k.succ)
    (fun α hα ↦ ⟨Fin.tail α, Finset.mem_univ _, funext fun l ↦ by
      refine Fin.cases ?_ (fun k ↦ rfl) l
      exact ((mem_planeFinset_iff.mp hα) ⟨0, Finset.mem_singleton_self 0⟩).symm⟩)
    (fun _ _ ↦ rfl)

/-- **Proposition 9 (tensor eigenvalue form)**: For `1 ≤ d` and `1 ≤ n`, every `(d - 1)`-stochastic
real hypermatrix has `1` as a tensor eigenvalue of `A.toComplex`. -/
theorem IsKStochastic.isTensorEigenvalue_one {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {A : Hypermatrix d (Fin n) ℝ} (hA : A.IsKStochastic (d - 1)) :
    IsTensorEigenvalue A.toComplex 1 :=
  ⟨fun _ ↦ 1, IsKStochastic.isTensorEigenpair_one hd hn hA⟩

/-- **Proposition 9 (Qi–Lim eigenvalue form)**: For `1 ≤ d` and `1 ≤ n`, every `(d - 1)`-stochastic
real hypermatrix has `1` as an H-eigenvalue of `A.toComplex`. -/
theorem IsKStochastic.isEigenvalue_one {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {A : Hypermatrix d (Fin n) ℝ} (hA : A.IsKStochastic (d - 1)) :
    A.toComplex.IsEigenvalue 1 :=
  (isTensorEigenvalue_iff_isEigenvalue hd A.toComplex 1).mp
    (IsKStochastic.isTensorEigenvalue_one hd hn hA)

/-- Non-triviality witness: `1` is not a tensor eigenvalue of the zero `2 × 2` matrix. -/
theorem not_isTensorEigenvalue_zero_one :
    ¬ IsTensorEigenvalue (0 : Hypermatrix 2 (Fin 2) ℂ) 1 := by
  rw [isTensorEigenvalue_iff_isEigenvalue (by decide : 1 ≤ 2), Hypermatrix.isEigenvalue_iff]
  rintro ⟨v, hv⟩
  rw [Hypermatrix.isEigenvector_iff] at hv
  rcases hv with ⟨hv0, heq⟩
  apply hv0
  funext i
  have hi := congrFun heq i
  simp only [Hypermatrix.contract_apply_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Pi.smul_apply, smul_eq_mul, one_mul, Hypermatrix.powVec_apply, Nat.reduceSub, pow_one] at hi
  exact hi.symm

/-- Non-vacuity witness: `(1, (1, 1))` is a tensor eigenpair of the uniform `2 × 2` matrix. -/
theorem isTensorEigenpair_uniformMatrix_one :
    IsTensorEigenpair (uniformMatrix 2 2).toComplex 1 (fun _ ↦ 1) := by
  rw [isTensorEigenpair_iff_isEigenvector (by decide : 1 ≤ 2), Hypermatrix.isEigenvector_iff]
  refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 0), funext fun i ↦ ?_⟩
  have hreal :
      Hypermatrix.contract (uniformMatrix 2 2).toComplex (fun _ : Fin 2 ↦ (1 : ℂ)) i =
        ((Hypermatrix.contract (uniformMatrix 2 2) (fun _ : Fin 2 ↦ (1 : ℝ)) i : ℝ) : ℂ) :=
    Hypermatrix.contract_toComplex (uniformMatrix 2 2) (fun _ ↦ 1) i
  rw [hreal]
  simp only [Hypermatrix.contract_apply_succ, uniformMatrix_apply, Finset.prod_const_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, one_pow]
  norm_num

end Eigenvalues

/-! ### Coverings and Proposition 10 -/

section Coverings

/-- A rectangular `(0, 1)`-matrix `P` of size `n₁ × n₂` whose rows each contain a unique `1`
(equivalently, each row has sum `1`). -/
def IsRowChoiceMatrix {n₁ n₂ : ℕ} (P : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  (∀ i j, P i j = 0 ∨ P i j = 1) ∧ ∀ i, ∑ j, P i j = 1

theorem isRowChoiceMatrix_def {n₁ n₂ : ℕ} (P : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsRowChoiceMatrix P = ((∀ i j, P i j = 0 ∨ P i j = 1) ∧ ∀ i, ∑ j, P i j = 1) := rfl

@[simp, grind =]
theorem isRowChoiceMatrix_iff {n₁ n₂ : ℕ} (P : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsRowChoiceMatrix P ↔ (∀ i j, P i j = 0 ∨ P i j = 1) ∧ ∀ i, ∑ j, P i j = 1 := Iff.rfl

/-- A rectangular `(0, 1)`-matrix has unit row sums if and only if it is the indicator matrix of a
unique choice function `f : Fin n₁ → Fin n₂`. -/
theorem isRowChoiceMatrix_iff_exists_fun {n₁ n₂ : ℕ} (P : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsRowChoiceMatrix P ↔ ∃ f : Fin n₁ → Fin n₂, ∀ i j, P i j = if f i = j then 1 else 0 := by
  classical
  constructor
  · rintro ⟨h01, hsum⟩
    have hex : ∀ i : Fin n₁, ∃ j : Fin n₂, P i j = 1 := by
      intro i
      by_contra hnone
      push Not at hnone
      have hzero : ∀ j : Fin n₂, P i j = 0 := fun j ↦ (h01 i j).resolve_right (hnone j)
      have hs := hsum i
      simp [hzero] at hs
    let f : Fin n₁ → Fin n₂ := fun i ↦ Classical.choose (hex i)
    have hf : ∀ i : Fin n₁, P i (f i) = 1 := fun i ↦ Classical.choose_spec (hex i)
    refine ⟨f, fun i j ↦ ?_⟩
    split_ifs with hij
    · subst hij; exact hf i
    · refine (h01 i j).resolve_right fun h1 ↦ ?_
      have hnn : ∀ l : Fin n₂, 0 ≤ P i l := fun l ↦
        (h01 i l).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have hle : ∑ l ∈ ({f i, j} : Finset (Fin n₂)), P i l ≤ ∑ l : Fin n₂, P i l :=
        Finset.sum_le_univ_sum_of_nonneg hnn
      rw [Finset.sum_pair hij, hf i, h1, hsum i] at hle
      linarith
  · rintro ⟨f, hP⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [hP]; split_ifs <;> simp
    · simp [hP]

/-- Rectangular `d`-dimensional array (`1 ≤ d`) with head index in `Fin n₁` and remaining `d - 1`
indices in `Fin n₂`, serving as the common codomain of `A ∘ P` and `P ∘ B`. -/
abbrev RectHypermatrix (d n₁ n₂ : ℕ) (R : Type*) : Type _ :=
  Fin n₁ → (Fin (d - 1) → Fin n₂) → R

/-- Left rectangular circle product `A ∘ P` for `1 ≤ d`, `A : Hypermatrix d (Fin n₁) R`, and
`P : Matrix (Fin n₁) (Fin n₂) R`. -/
def rectCircleProdLeft {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) R) (P : Matrix (Fin n₁) (Fin n₂) R) :
    RectHypermatrix d n₁ n₂ R :=
  fun i β ↦
    ∑ m : Fin (d - 1) → Fin n₁,
      A (Fin.cons i m ∘ finCongr (by omega)) * ∏ k : Fin (d - 1), P (m k) (β k)

theorem rectCircleProdLeft_def {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) R) (P : Matrix (Fin n₁) (Fin n₂) R) :
    rectCircleProdLeft hd A P =
      fun i β ↦
        ∑ m : Fin (d - 1) → Fin n₁,
          A (Fin.cons i m ∘ finCongr (by omega)) * ∏ k : Fin (d - 1), P (m k) (β k) := rfl

@[simp, grind =]
theorem rectCircleProdLeft_apply {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) R) (P : Matrix (Fin n₁) (Fin n₂) R)
    (i : Fin n₁) (β : Fin (d - 1) → Fin n₂) :
    rectCircleProdLeft hd A P i β =
      ∑ m : Fin (d - 1) → Fin n₁,
        A (Fin.cons i m ∘ finCongr (by omega)) * ∏ k : Fin (d - 1), P (m k) (β k) := rfl

/-- Right rectangular circle product `P ∘ B` for `1 ≤ d`, `P : Matrix (Fin n₁) (Fin n₂) R`, and
`B : Hypermatrix d (Fin n₂) R`. -/
def rectCircleProdRight {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (P : Matrix (Fin n₁) (Fin n₂) R) (B : Hypermatrix d (Fin n₂) R) :
    RectHypermatrix d n₁ n₂ R :=
  fun i β ↦
    ∑ j : Fin n₂, P i j * B (Fin.cons j β ∘ finCongr (by omega))

theorem rectCircleProdRight_def {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (P : Matrix (Fin n₁) (Fin n₂) R) (B : Hypermatrix d (Fin n₂) R) :
    rectCircleProdRight hd P B =
      fun i β ↦
        ∑ j : Fin n₂, P i j * B (Fin.cons j β ∘ finCongr (by omega)) := rfl

@[simp, grind =]
theorem rectCircleProdRight_apply {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (P : Matrix (Fin n₁) (Fin n₂) R) (B : Hypermatrix d (Fin n₂) R)
    (i : Fin n₁) (β : Fin (d - 1) → Fin n₂) :
    rectCircleProdRight hd P B i β =
      ∑ j : Fin n₂, P i j * B (Fin.cons j β ∘ finCongr (by omega)) := rfl

/-- A `d`-dimensional real matrix `A` of order `n₁` *covers* a `d`-dimensional real matrix `B` of
order `n₂` (`1 ≤ d`) if `n₂ ≤ n₁` and there exists an `n₁ × n₂` row-choice matrix `P` such that
`A ∘ P = P ∘ B`. -/
def IsCovering {d n₁ n₂ : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) ℝ) (B : Hypermatrix d (Fin n₂) ℝ) : Prop :=
  n₂ ≤ n₁ ∧ ∃ P : Matrix (Fin n₁) (Fin n₂) ℝ,
    IsRowChoiceMatrix P ∧ rectCircleProdLeft hd A P = rectCircleProdRight hd P B

theorem isCovering_def {d n₁ n₂ : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) ℝ) (B : Hypermatrix d (Fin n₂) ℝ) :
    IsCovering hd A B =
      (n₂ ≤ n₁ ∧ ∃ P : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsRowChoiceMatrix P ∧ rectCircleProdLeft hd A P = rectCircleProdRight hd P B) := rfl

@[simp, grind =]
theorem isCovering_iff {d n₁ n₂ : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) ℝ) (B : Hypermatrix d (Fin n₂) ℝ) :
    IsCovering hd A B ↔
      n₂ ≤ n₁ ∧ ∃ P : Matrix (Fin n₁) (Fin n₂) ℝ,
        IsRowChoiceMatrix P ∧ rectCircleProdLeft hd A P = rectCircleProdRight hd P B := Iff.rfl

private def blockRowChoiceMatrix (n₁ n₂ : ℕ) : Matrix (Fin (n₁ * n₂)) (Fin n₁) ℝ :=
  fun x j ↦ if (finProdFinEquiv.symm x).1 = j then 1 else 0

private lemma isRowChoiceMatrix_blockRowChoiceMatrix (n₁ n₂ : ℕ) :
    IsRowChoiceMatrix (blockRowChoiceMatrix n₁ n₂) :=
  (isRowChoiceMatrix_iff_exists_fun _).mpr ⟨fun x ↦ (finProdFinEquiv.symm x).1, fun _ _ ↦ rfl⟩

private lemma rectCircleProdRight_blockRowChoiceMatrix {d n₁ n₂ : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) ℝ) (i : Fin n₁) (r : Fin n₂) (β : Fin (d - 1) → Fin n₁) :
    rectCircleProdRight hd (blockRowChoiceMatrix n₁ n₂) A (finProdFinEquiv (i, r)) β =
      A (Fin.cons i β ∘ finCongr (by omega)) := by
  simp only [rectCircleProdRight_apply, blockRowChoiceMatrix, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma rectCircleProdLeft_kroneckerProd_blockRowChoiceMatrix {d n₁ n₂ : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) ℝ) (B : Hypermatrix d (Fin n₂) ℝ)
    (i : Fin n₁) (r : Fin n₂) (β : Fin (d - 1) → Fin n₁) :
    rectCircleProdLeft hd (kroneckerProd A B) (blockRowChoiceMatrix n₁ n₂)
        (finProdFinEquiv (i, r)) β =
      A (Fin.cons i β ∘ finCongr (by omega)) *
        ∑ s : Fin (d - 1) → Fin n₂, B (Fin.cons r s ∘ finCongr (by omega)) := by
  let lift : (Fin (d - 1) → Fin n₂) → (Fin (d - 1) → Fin (n₁ * n₂)) :=
    fun s k ↦ finProdFinEquiv (β k, s k)
  have hlift_inj : Function.Injective lift := fun s₁ s₂ h ↦ funext fun k ↦ by
    have hk := Prod.ext_iff.mp (finProdFinEquiv.injective (congrFun h k))
    exact hk.2
  rw [rectCircleProdLeft_apply, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod1 : (∏ k : Fin (d - 1), blockRowChoiceMatrix n₁ n₂ (lift s k) (β k)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp [lift, blockRowChoiceMatrix]
    have hfst : (fun l : Fin d ↦
        (finProdFinEquiv.symm ((Fin.cons (finProdFinEquiv (i, r)) (lift s) ∘
          finCongr (by omega)) l)).1) = Fin.cons i β ∘ finCongr (by omega) := by
      funext l
      simp only [Function.comp_apply, finCongr_apply]
      obtain ⟨l', hl⟩ : ∃ l' : Fin ((d - 1) + 1), Fin.cast (by omega) l = l' := ⟨_, rfl⟩
      rw [hl]
      refine Fin.cases ?_ (fun k ↦ ?_) l' <;> simp [lift]
    have hsnd : (fun l : Fin d ↦
        (finProdFinEquiv.symm ((Fin.cons (finProdFinEquiv (i, r)) (lift s) ∘
          finCongr (by omega)) l)).2) = Fin.cons r s ∘ finCongr (by omega) := by
      funext l
      simp only [Function.comp_apply, finCongr_apply]
      obtain ⟨l', hl⟩ : ∃ l' : Fin ((d - 1) + 1), Fin.cast (by omega) l = l' := ⟨_, rfl⟩
      rw [hl]
      refine Fin.cases ?_ (fun k ↦ ?_) l' <;> simp [lift]
    rw [kroneckerProd_apply, hfst, hsnd, hprod1, mul_one]
  · intro m _ hm_not_mem
    have hnot_all : ¬ ∀ k : Fin (d - 1), (finProdFinEquiv.symm (m k)).1 = β k := by
      intro hall
      apply hm_not_mem
      refine Finset.mem_image.mpr ⟨fun k ↦ (finProdFinEquiv.symm (m k)).2, Finset.mem_univ _, ?_⟩
      funext k
      simp only [lift, ← hall k, Prod.mk.eta, Equiv.apply_symm_apply]
    push Not at hnot_all
    obtain ⟨k₀, hk₀⟩ := hnot_all
    have hprod0 : (∏ k : Fin (d - 1), blockRowChoiceMatrix n₁ n₂ (m k) (β k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀)
        (by simp only [blockRowChoiceMatrix, hk₀, ↓reduceIte])
    rw [hprod0, mul_zero]

/-- **Proposition 10(1) (repaired scaling)**: For `1 ≤ d`, `1 ≤ n₂`, and any
`d`-dimensional real matrix `A` of order `n₁`, the matrix
`((n₂ : ℝ) ^ ((2 : ℤ) - d)) • (A ⊗ J_{n₂}^d)` covers `A`. -/
theorem isCovering_uniformMatrix_kroneckerProd {d n₁ n₂ : ℕ}
    (hd : 1 ≤ d) (hn₂ : 1 ≤ n₂) (A : Hypermatrix d (Fin n₁) ℝ) :
    IsCovering hd
      (((n₂ : ℝ) ^ ((2 : ℤ) - d)) • kroneckerProd A (uniformMatrix d n₂)) A := by
  refine (isCovering_iff hd _ _).mpr ⟨Nat.le_mul_of_pos_right n₁ (by omega),
    blockRowChoiceMatrix n₁ n₂, isRowChoiceMatrix_blockRowChoiceMatrix n₁ n₂, ?_⟩
  funext x β
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [rectCircleProdRight_blockRowChoiceMatrix hd]
  have hsmul : rectCircleProdLeft hd
      (((n₂ : ℝ) ^ ((2 : ℤ) - d)) • kroneckerProd A (uniformMatrix d n₂))
      (blockRowChoiceMatrix n₁ n₂) (finProdFinEquiv (i, r)) β =
      ((n₂ : ℝ) ^ ((2 : ℤ) - d)) *
        rectCircleProdLeft hd (kroneckerProd A (uniformMatrix d n₂))
          (blockRowChoiceMatrix n₁ n₂) (finProdFinEquiv (i, r)) β := by
    simp only [rectCircleProdLeft_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hsmul, rectCircleProdLeft_kroneckerProd_blockRowChoiceMatrix hd]
  simp only [uniformMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcancel :
      (n₂ : ℝ) ^ ((2 : ℤ) - d) * ((n₂ : ℝ) ^ (d - 1) * (n₂ : ℝ)⁻¹) = 1 := by
    rw [← zpow_natCast (n₂ : ℝ) (d - 1), ← zpow_neg_one (n₂ : ℝ),
      ← zpow_add₀ hn₂0, ← zpow_add₀ hn₂0]
    have hexp : ((2 : ℤ) - d) + (((d - 1 : ℕ) : ℤ) + (-1 : ℤ)) = 0 := by omega
    rw [hexp, zpow_zero]
  calc
    (n₂ : ℝ) ^ ((2 : ℤ) - d) *
        (A (Fin.cons i β ∘ finCongr (by omega)) * ((n₂ : ℝ) ^ (d - 1) * (n₂ : ℝ)⁻¹))
      = A (Fin.cons i β ∘ finCongr (by omega)) *
          ((n₂ : ℝ) ^ ((2 : ℤ) - d) * ((n₂ : ℝ) ^ (d - 1) * (n₂ : ℝ)⁻¹)) := by ring
    _ = A (Fin.cons i β ∘ finCongr (by omega)) := by rw [hcancel, mul_one]

/-- **Proposition 10(1) (natural-exponent form for `2 ≤ d`)**: For `2 ≤ d`, `1 ≤ n₂`, and any
`d`-dimensional real matrix `A` of order `n₁`, the matrix
`((n₂ : ℝ) ^ (d - 2))⁻¹ • (A ⊗ J_{n₂}^d)` covers `A`. -/
theorem isCovering_uniformMatrix_kroneckerProd_nat {d n₁ n₂ : ℕ}
    (hd : 2 ≤ d) (hn₂ : 1 ≤ n₂) (A : Hypermatrix d (Fin n₁) ℝ) :
    IsCovering (by omega)
      (((n₂ : ℝ) ^ (d - 2))⁻¹ • kroneckerProd A (uniformMatrix d n₂)) A := by
  have hpow : ((n₂ : ℝ) ^ (d - 2))⁻¹ = (n₂ : ℝ) ^ ((2 : ℤ) - d) := by
    have hexp : ((2 : ℤ) - d) = -((d - 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hpow]
  exact isCovering_uniformMatrix_kroneckerProd (by omega) hn₂ A

/-- **Proposition 10(2) (repaired scaling)**: For `1 ≤ d`, `1 ≤ n₂`, and any
`d`-dimensional real matrix `A` of order `n₁`, the Kronecker product `A ⊗ 𝕀` covers `A` (with
unit prefactor rather than `n₂⁻¹`). -/
theorem isCovering_unitTensor_kroneckerProd {d n₁ n₂ : ℕ}
    (hd : 1 ≤ d) (hn₂ : 1 ≤ n₂) (A : Hypermatrix d (Fin n₁) ℝ) :
    IsCovering hd (kroneckerProd A (unitTensor d (Fin n₂))) A := by
  refine (isCovering_iff hd _ _).mpr ⟨Nat.le_mul_of_pos_right n₁ (by omega),
    blockRowChoiceMatrix n₁ n₂, isRowChoiceMatrix_blockRowChoiceMatrix n₁ n₂, ?_⟩
  funext x β
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [rectCircleProdRight_blockRowChoiceMatrix hd,
    rectCircleProdLeft_kroneckerProd_blockRowChoiceMatrix hd]
  have hsum_unit :
      (∑ s : Fin (d - 1) → Fin n₂,
        (unitTensor d (Fin n₂) : Hypermatrix d (Fin n₂) ℝ)
          (Fin.cons r s ∘ finCongr (by omega))) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin (d - 1) ↦ r)]
    · rw [unitTensor_apply_of_pos (by omega)]
      split_ifs with hall
      · rfl
      · exfalso; apply hall; intro l
        simp only [Function.comp_apply, finCongr_apply]
        obtain ⟨l', hl⟩ : ∃ l' : Fin ((d - 1) + 1), Fin.cast (by omega) l = l' := ⟨_, rfl⟩
        rw [hl]
        refine Fin.cases rfl (fun _ ↦ rfl) l'
    · intro s _ hs
      rw [unitTensor_apply_of_pos (by omega)]
      split_ifs with hall
      · exfalso; apply hs; funext k
        have hk := hall ⟨k.1 + 1, by omega⟩
        simp only [Function.comp_apply, finCongr_apply] at hk
        have hsucc : (Fin.cast (by omega) (⟨k.1 + 1, by omega⟩ : Fin d) :
            Fin ((d - 1) + 1)) = k.succ := Fin.ext rfl
        have hzero : (Fin.cast (by omega) (⟨0, by omega⟩ : Fin d) :
            Fin ((d - 1) + 1)) = 0 := Fin.ext rfl
        rw [hsucc, hzero] at hk
        exact hk
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_unit, mul_one]

/-- **Counterexample to the unadjusted prefactor in Proposition 10(1)**: for `d = 2, n₁ = 2,
n₂ = 2` and `A = allOnesTensor 2 (Fin 2)`, `((2 : ℝ) ^ (2 - 1))⁻¹ • (A ⊗ J_2^2)` does not
cover `A`. -/
theorem prop10_uniform_paper_prefactor_counterexample :
    ¬ IsCovering (by decide : 1 ≤ 2)
      (((2 : ℝ) ^ (2 - 1))⁻¹ •
        kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (uniformMatrix 2 2))
      (Hypermatrix.allOnesTensor 2 (Fin 2)) := by
  rintro ⟨-, P, hP, heq⟩
  have hrow : ∀ r : Fin (2 * 2), ∑ c : Fin 2, P r c = 1 := ((isRowChoiceMatrix_iff P).mp hP).2
  have hsum :
      (∑ c : Fin 2,
        rectCircleProdLeft (by decide : 1 ≤ 2)
          (((2 : ℝ) ^ (2 - 1))⁻¹ •
            kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (uniformMatrix 2 2))
          P (0 : Fin (2 * 2)) (fun _ : Fin 1 ↦ c)) =
      (∑ c : Fin 2,
        rectCircleProdRight (by decide : 1 ≤ 2) P
          (Hypermatrix.allOnesTensor 2 (Fin 2)) (0 : Fin (2 * 2)) (fun _ : Fin 1 ↦ c)) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact congrFun (congrFun heq (0 : Fin (2 * 2))) (fun _ : Fin 1 ↦ c)
  have hrhs :
      (∑ c : Fin 2,
        rectCircleProdRight (by decide : 1 ≤ 2) P
          (Hypermatrix.allOnesTensor 2 (Fin 2)) (0 : Fin (2 * 2)) (fun _ : Fin 1 ↦ c)) = 2 := by
    simp only [rectCircleProdRight_apply, Hypermatrix.allOnesTensor_apply, mul_one, hrow]
    norm_num
  have hlhs :
      (∑ c : Fin 2,
        rectCircleProdLeft (by decide : 1 ≤ 2)
          (((2 : ℝ) ^ (2 - 1))⁻¹ •
            kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (uniformMatrix 2 2))
          P (0 : Fin (2 * 2)) (fun _ : Fin 1 ↦ c)) = 1 := by
    have hinner : ∀ c : Fin 2,
        rectCircleProdLeft (by decide : 1 ≤ 2)
          (((2 : ℝ) ^ (2 - 1))⁻¹ •
            kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (uniformMatrix 2 2))
          P (0 : Fin (2 * 2)) (fun _ : Fin 1 ↦ c) =
        ∑ r : Fin (2 * 2), (((2 : ℝ) ^ (2 - 1))⁻¹ * (2 : ℝ)⁻¹) * P r c := by
      intro c
      rw [rectCircleProdLeft_apply,
        ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (2 * 2))).symm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, kroneckerProd_apply, Hypermatrix.allOnesTensor_apply,
        uniformMatrix_apply, one_mul, Nat.cast_ofNat]
      congr 1
      exact Fin.prod_univ_one (fun k : Fin 1 ↦
        P ((Equiv.funUnique (Fin 1) (Fin (2 * 2))).symm r k) c)
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow]
    norm_num
  linarith

/-- **Counterexample to the unadjusted prefactor in Proposition 10(2)**: for `d = 2, n₁ = 2,
n₂ = 2` and `A = allOnesTensor 2 (Fin 2)`, `(2 : ℝ)⁻¹ • (A ⊗ 𝕀)` does not cover `A`. -/
theorem prop10_unit_paper_prefactor_counterexample :
    ¬ IsCovering (by decide : 1 ≤ 2)
      (((2 : ℝ))⁻¹ •
        kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (unitTensor 2 (Fin 2)))
      (Hypermatrix.allOnesTensor 2 (Fin 2)) := by
  rintro ⟨-, P, hP, heq⟩
  have hrow : ∀ r : Fin (2 * 2), ∑ c : Fin 2, P r c = 1 := ((isRowChoiceMatrix_iff P).mp hP).2
  let i₀ : Fin (2 * 2) := finProdFinEquiv (0, 0)
  have hsum :
      (∑ c : Fin 2,
        rectCircleProdLeft (by decide : 1 ≤ 2)
          (((2 : ℝ))⁻¹ •
            kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (unitTensor 2 (Fin 2)))
          P i₀ (fun _ : Fin 1 ↦ c)) =
      (∑ c : Fin 2,
        rectCircleProdRight (by decide : 1 ≤ 2) P
          (Hypermatrix.allOnesTensor 2 (Fin 2)) i₀ (fun _ : Fin 1 ↦ c)) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact congrFun (congrFun heq i₀) (fun _ : Fin 1 ↦ c)
  have hrhs :
      (∑ c : Fin 2,
        rectCircleProdRight (by decide : 1 ≤ 2) P
          (Hypermatrix.allOnesTensor 2 (Fin 2)) i₀ (fun _ : Fin 1 ↦ c)) = 2 := by
    simp only [rectCircleProdRight_apply, Hypermatrix.allOnesTensor_apply, mul_one, hrow]
    norm_num
  have hlhs :
      (∑ c : Fin 2,
        rectCircleProdLeft (by decide : 1 ≤ 2)
          (((2 : ℝ))⁻¹ •
            kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (unitTensor 2 (Fin 2)))
          P i₀ (fun _ : Fin 1 ↦ c)) = 1 := by
    have hinner : ∀ c : Fin 2,
        rectCircleProdLeft (by decide : 1 ≤ 2)
          (((2 : ℝ))⁻¹ •
            kroneckerProd (Hypermatrix.allOnesTensor 2 (Fin 2)) (unitTensor 2 (Fin 2)))
          P i₀ (fun _ : Fin 1 ↦ c) =
        ∑ a : Fin 2, (2 : ℝ)⁻¹ * P (finProdFinEquiv (a, 0)) c := by
      intro c
      rw [rectCircleProdLeft_apply,
        ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (2 * 2))).symm,
        ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_two]
      have h0 :
          (unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ)
            (fun l ↦ (finProdFinEquiv.symm
              ((Fin.cons i₀ ((Equiv.funUnique (Fin 1) (Fin (2 * 2))).symm
                (finProdFinEquiv (a, 0))) ∘ finCongr (by decide)) l)).2) = 1 := by
        rw [unitTensor_apply_of_pos (by decide : 0 < 2)]
        split_ifs with hall
        · rfl
        · exfalso; apply hall; intro l
          fin_cases l <;> simp [i₀]
      have h1 :
          (unitTensor 2 (Fin 2) : Hypermatrix 2 (Fin 2) ℝ)
            (fun l ↦ (finProdFinEquiv.symm
              ((Fin.cons i₀ ((Equiv.funUnique (Fin 1) (Fin (2 * 2))).symm
                (finProdFinEquiv (a, 1))) ∘ finCongr (by decide)) l)).2) = 0 := by
        rw [unitTensor_apply_of_pos (by decide : 0 < 2)]
        split_ifs with hall
        · exfalso
          have hne := hall 1
          simp [i₀] at hne
        · rfl
      simp only [Pi.smul_apply, smul_eq_mul, kroneckerProd_apply, Hypermatrix.allOnesTensor_apply,
        one_mul]
      rw [h0, h1, mul_one, mul_zero, zero_mul, add_zero]
      congr 1
      exact Fin.prod_univ_one (fun k : Fin 1 ↦
        P ((Equiv.funUnique (Fin 1) (Fin (2 * 2))).symm (finProdFinEquiv (a, 0)) k) c)
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow]
    norm_num
  linarith

end Coverings

/-! ### Multiary Quasigroup Product Correspondences (Propositions 11 and 13) -/

section QuasigroupProducts

/-- **Proposition 11**: For `1 ≤ d₁` and operations `f : (Fin d₁ → Fin n) → Fin n` and
`g : (Fin d₂ → Fin n) → Fin n` (in particular, multiary quasigroups), the dot product `M^f · M^g`
of their graph indicator hypermatrices coincides with `M^{f · g}` of their composition `f · g`. -/
theorem dotProd_quasigroupPerm_eq {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (f : (Fin d₁ → Fin n) → Fin n) (g : (Fin d₂ → Fin n) → Fin n)
    (γ : Fin ((d₁ - 1 + d₂) + 1) → Fin n) :
    dotProd (quasigroupPerm (R := R) f) (quasigroupPerm (R := R) g)
      (γ ∘ finCongr (by omega)) =
      quasigroupPerm (R := R) (quasigroupComp hd₁ f g) γ := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  let x₀ : Fin n := γ 0
  let x : Fin (m₁ + d₂) → Fin n := Fin.tail γ
  let α : Fin (m₁ + 1) → Fin n :=
    Fin.cons (α := fun _ ↦ Fin n) x₀ (fun i : Fin m₁ ↦ x (Fin.castAdd d₂ i))
  let β : Fin d₂ → Fin n := fun j : Fin d₂ ↦ x (Fin.natAdd m₁ j)
  have harg :
      γ ∘ finCongr (by omega : (m₁ + 1 + 1) + (d₂ + 1) - 2 = (m₁ + d₂) + 1) =
        Fin.append α β ∘ finCongr (by omega : (m₁ + 1 + 1) + (d₂ + 1) - 2 = (m₁ + 1) + d₂) := by
    funext l
    simp only [Function.comp_apply, finCongr_apply]
    by_cases hlt : l.1 < m₁ + 1
    · have hl : (Fin.cast (by omega : (m₁ + 1 + 1) + (d₂ + 1) - 2 = (m₁ + 1) + d₂) l) =
          Fin.castAdd d₂ ⟨l.1, hlt⟩ := Fin.ext rfl
      rw [hl, Fin.append_left]
      dsimp only [α]
      by_cases hl0 : l.1 = 0
      · have hm0 : (⟨l.1, hlt⟩ : Fin (m₁ + 1)) = 0 := Fin.ext hl0
        have hγ0 :
            (Fin.cast (by omega : (m₁ + 1 + 1) + (d₂ + 1) - 2 = (m₁ + d₂) + 1) l) =
              (0 : Fin ((m₁ + d₂) + 1)) := Fin.ext hl0
        rw [hm0, hγ0]; rfl
      · have hm_succ :
            (⟨l.1, hlt⟩ : Fin (m₁ + 1)) = (⟨l.1 - 1, by omega⟩ : Fin m₁).succ :=
          Fin.ext (by simp; omega)
        have hγi :
            (Fin.cast (by omega : (m₁ + 1 + 1) + (d₂ + 1) - 2 = (m₁ + d₂) + 1) l) =
              (Fin.castAdd d₂ ⟨l.1 - 1, by omega⟩).succ := Fin.ext (by simp; omega)
        rw [hm_succ, hγi]; rfl
    · have hl : (Fin.cast (by omega : (m₁ + 1 + 1) + (d₂ + 1) - 2 = (m₁ + 1) + d₂) l) =
          Fin.natAdd (m₁ + 1) ⟨l.1 - (m₁ + 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hl, Fin.append_right]
      simp only [β, x, Fin.tail]
      congr 1; ext; simp; omega
  rw [harg, dotProd_apply]
  let k₀ : Fin n := g β
  rw [Finset.sum_eq_single k₀]
  · have hg1 : (quasigroupPerm (R := R) g) (Fin.cons k₀ β) = 1 := by simp [k₀]
    rw [hg1, mul_one, quasigroupPerm_apply, quasigroupPerm_apply, quasigroupComp_apply]
    have hhead : (Fin.snoc (α := fun _ ↦ Fin n) α k₀) 0 = γ 0 := by
      have h0 : (0 : Fin ((m₁ + 1) + 1)) = (0 : Fin (m₁ + 1)).castSucc := Fin.ext rfl
      rw [h0, Fin.snoc_castSucc]; rfl
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Fin n) α k₀) = compArg hd₁ g x := by
      funext r
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · have hlast : (Fin.last m₁).succ = Fin.last (m₁ + 1) := Fin.ext rfl
        calc
          Fin.tail (Fin.snoc (α := fun _ ↦ Fin n) α k₀) (Fin.last m₁)
            = Fin.snoc (α := fun _ ↦ Fin n) α k₀ (Fin.last (m₁ + 1)) := by
                simp only [Fin.tail, hlast]
          _ = k₀ := by simp only [Fin.snoc_last]
          _ = compArg hd₁ g x (Fin.last m₁) := by
                change k₀ =
                  Fin.snoc (α := fun _ ↦ Fin n) (fun i ↦ x (Fin.castAdd d₂ i)) k₀ (Fin.last m₁)
                simp only [Fin.snoc_last]
      · have hsucc : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        calc
          Fin.tail (Fin.snoc (α := fun _ ↦ Fin n) α k₀) i.castSucc
            = Fin.snoc (α := fun _ ↦ Fin n) α k₀ i.succ.castSucc := by
                simp only [Fin.tail, hsucc]
          _ = α i.succ := by simp only [Fin.snoc_castSucc]
          _ = x (Fin.castAdd d₂ i) := Fin.cons_succ _ _ i
          _ = compArg hd₁ g x i.castSucc := by
                change x (Fin.castAdd d₂ i) =
                  Fin.snoc (α := fun _ ↦ Fin n) (fun j ↦ x (Fin.castAdd d₂ j)) k₀ i.castSucc
                simp only [Fin.snoc_castSucc]
    rw [hhead, htail]
  · intro k _ hne
    have hgk : (quasigroupPerm (R := R) g) (Fin.cons k β) = 0 := by simp [k₀, Ne.symm hne]
    rw [hgk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- **Proposition 11 (permutation preservation)**: For `1 ≤ d₁`, `1 ≤ n`, and multiary quasigroups
`f` (`d₁`-ary) and `g` (`d₂`-ary) of order `n`, `M^f · M^g` is a `(d₁ + d₂)`-dimensional
permutation. -/
theorem IsMultiQuasigroup.isMultidimPerm_dotProd {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁) (hn : 1 ≤ n)
    {f : (Fin d₁ → Fin n) → Fin n} {g : (Fin d₂ → Fin n) → Fin n}
    (hf : IsMultiQuasigroup f) (hg : IsMultiQuasigroup g) :
    IsMultidimPerm (fun γ : Fin ((d₁ - 1 + d₂) + 1) → Fin n ↦
      dotProd (quasigroupPerm (R := ℝ) f) (quasigroupPerm (R := ℝ) g)
        (γ ∘ finCongr (by omega))) := by
  have heq : (fun γ : Fin ((d₁ - 1 + d₂) + 1) → Fin n ↦
      dotProd (quasigroupPerm (R := ℝ) f) (quasigroupPerm (R := ℝ) g)
        (γ ∘ finCongr (by omega))) =
      quasigroupPerm (R := ℝ) (quasigroupComp hd₁ f g) :=
    funext (dotProd_quasigroupPerm_eq hd₁ f g)
  rw [heq]
  exact (hf.comp hg).isMultidimPerm hn

/-- **Proposition 13**: For `d`-ary operations `f` of order `n₁` and `g` of order `n₂` (in
particular, multiary quasigroups), the Kronecker product `M^f ⊗ M^g` of their graph indicator
hypermatrices coincides with `M^{f × g}` of their direct product `f × g`. -/
theorem kroneckerProd_quasigroupPerm_eq {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (f : (Fin d → Fin n₁) → Fin n₁) (g : (Fin d → Fin n₂) → Fin n₂) :
    kroneckerProd (quasigroupPerm (R := R) f) (quasigroupPerm (R := R) g) =
      quasigroupPerm (R := R) (quasigroupDirectProd f g) := by
  funext γ
  rw [kroneckerProd_apply, quasigroupPerm_apply, quasigroupPerm_apply, quasigroupPerm_apply]
  have hiff : quasigroupDirectProd f g (Fin.tail γ) = γ 0 ↔
      f (Fin.tail fun k ↦ (finProdFinEquiv.symm (γ k)).1) = (finProdFinEquiv.symm (γ 0)).1 ∧
      g (Fin.tail fun k ↦ (finProdFinEquiv.symm (γ k)).2) = (finProdFinEquiv.symm (γ 0)).2 :=
    quasigroupDirectProd_eq_iff f g (Fin.tail γ) (γ 0)
  split_ifs with h1 h2 h12 h12' h2' h12'' h12'''
  · exact mul_one 1
  · exact absurd (hiff.mpr ⟨h1, h2⟩) h12
  · exact absurd (hiff.mp h12').2 h2
  · exact mul_zero 1
  · exact absurd (hiff.mp h12'').1 h1
  · exact zero_mul 1
  · exact absurd (hiff.mp h12''').1 h1
  · exact zero_mul 0

/-- **Proposition 13 (permutation preservation)**: For `1 ≤ n₁`, `1 ≤ n₂`, and `d`-ary quasigroups
`f` of order `n₁` and `g` of order `n₂`, `M^f ⊗ M^g` is a `(d + 1)`-dimensional permutation of
order `n₁ * n₂`. -/
theorem IsMultiQuasigroup.isMultidimPerm_kroneckerProd {d n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {f : (Fin d → Fin n₁) → Fin n₁} {g : (Fin d → Fin n₂) → Fin n₂}
    (hf : IsMultiQuasigroup f) (hg : IsMultiQuasigroup g) :
    IsMultidimPerm (kroneckerProd (quasigroupPerm (R := ℝ) f) (quasigroupPerm (R := ℝ) g)) := by
  rw [kroneckerProd_quasigroupPerm_eq f g]
  exact (hf.directProd hg).isMultidimPerm (Nat.mul_pos hn₁ hn₂)

end QuasigroupProducts

end Papers.arxiv_2303_17278
