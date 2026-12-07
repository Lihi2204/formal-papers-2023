module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v4, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03875.TensorKroneckerAlgebra

/-!
# Tensor Kronecker Structures and Spectral Properties

Formalization of Sections 2.1.2, 2.4, and 2.5 (`main.tex`,
lines 272–305 and 455–507) of Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v4`).

## Main declarations

- **Section 2.4 (Property 2.9 & prose, `main.tex:455–471`)**: `IsDiagonalTensor`,
  `IsBandedTensor`, `IsBlockBandedTensor`, `IsSymmetric_finTensorKronecker`,
  `IsUpperTriangularTensor`, `IsLowerTriangularTensor`, `IsModeStochastic`,
  `IsSubgroupSymmetric`, `IsCentrosymmetricTensor`, `finProdFinEquiv_rev`,
  `IsPersymmetricTensor`, and their Kronecker preservation theorems.
- **Hankel and Toeplitz structure (`main.tex:461–463`)**: `IsHankelTensor`, `IsToeplitzTensor`,
  counterexamples `not_hankel_preserved_finTensorKronecker` and
  `not_toeplitz_preserved_finTensorKronecker`, and Batselier–Wong block repairs
  `IsBlockHankelWithHankelBlocks` and `IsBlockToeplitzWithToeplitzBlocks`.
- **Sections 2.1.2 & 2.5 (`main.tex:272–305, 472–507`)**: `IsHEigenpair`,
  `IsHEigenpair.kronecker`, `IsHEigenpair.finTensorKronecker`, `IsZEigenpair.finTensorKronecker`,
  `interleaveCubicalIdx`, `mContractLeft`, `mContractRight`, `IsMEigentriple`,
  `IsMEigentriple.kronecker`, `IsUEigenpair`, `tensorKronecker_ne_zero`, `IsUEigenpair.kronecker`,
  `entangledBellVec`, `not_converse_eigenpair_kronecker_fin_two`.
-/

public section

universe u v

open Matrix Hypermatrix
open scoped Finset Kronecker

namespace Papers.arxiv_2305_03875

/-! ### Section 1: Tensor Kronecker Structure (Section 2.4, Property 2.9 & prose) -/

section TensorKroneckerStructure

/-- An order-`k` tensor `T` is *diagonal* if `T m = 0` whenever two mode indices differ
(`main.tex:456`). -/
def IsDiagonalTensor {k : ℕ} {V R : Type*} [Zero R] (T : Hypermatrix k V R) : Prop :=
  ∀ m : Fin k → V, (∃ p q : Fin k, m p ≠ m q) → T m = 0
@[simp, grind =] theorem isDiagonalTensor_iff {k : ℕ} {V R : Type*} [Zero R]
    (T : Hypermatrix k V R) : IsDiagonalTensor T ↔ ∀ m, (∃ p q, m p ≠ m q) → T m = 0 := by rfl
/-- Every `Hypermatrix.diagonalTensor k d` satisfies `IsDiagonalTensor`. -/
theorem isDiagonalTensor_diagonalTensor {k : ℕ} {V R : Type*} [DecidableEq V] [Zero R]
    (d : V → R) : IsDiagonalTensor (Hypermatrix.diagonalTensor k d) :=
  fun _ ⟨_, _, hpq⟩ ↦ Hypermatrix.diagonalTensor_apply_of_ne d hpq

/-- **Property 2.9 (Diagonal preservation on `Hypermatrix.kronecker`)** (`main.tex:458–468`). -/
theorem IsDiagonalTensor.kronecker {k : ℕ} {V W R : Type*} [MulZeroClass R]
    {B : Hypermatrix k V R} {C : Hypermatrix k W R}
    (hB : IsDiagonalTensor B) (hC : IsDiagonalTensor C) :
    IsDiagonalTensor (Hypermatrix.kronecker B C) := by
  rintro m ⟨p, q, hpq⟩; simp only [Hypermatrix.kronecker_apply]
  by_cases h1 : (m p).1 = (m q).1
  · rw [hC (Prod.snd ∘ m) ⟨p, q, fun h2 ↦ hpq (Prod.ext h1 h2)⟩, mul_zero]
  · rw [hB (Prod.fst ∘ m) ⟨p, q, h1⟩, zero_mul]

/-- **Property 2.9 (Diagonal preservation on `finTensorKronecker`)** (`main.tex:458–468`). -/
theorem IsDiagonalTensor.finTensorKronecker {k n l : ℕ} {R : Type*} [MulZeroClass R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin l) R}
    (hB : IsDiagonalTensor B) (hC : IsDiagonalTensor C) :
    IsDiagonalTensor (finTensorKronecker B C) := by
  rintro m ⟨p, q, hpq⟩; simp only [finTensorKronecker_apply]
  have hne : finProdFinEquiv.symm (m p) ≠ finProdFinEquiv.symm (m q) :=
    fun h ↦ hpq (finProdFinEquiv.symm.injective h)
  by_cases h1 : (finProdFinEquiv.symm (m p)).1 = (finProdFinEquiv.symm (m q)).1
  · rw [hC _ ⟨p, q, fun h2 ↦ hne (Prod.ext h1 h2)⟩, mul_zero]
  · rw [hB _ ⟨p, q, h1⟩, zero_mul]

/-- Support characterization of `finTensorKronecker B C` over a domain (`main.tex:466–468`). -/
theorem finTensorKronecker_ne_zero_iff_const {k n l : ℕ} {R : Type*}
    [MulZeroClass R] [NoZeroDivisors R] {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin l) R}
    (hB : ∀ i : Fin k → Fin n, B i ≠ 0 ↔ ∀ p q : Fin k, i p = i q)
    (hC : ∀ j : Fin k → Fin l, C j ≠ 0 ↔ ∀ p q : Fin k, j p = j q) (m : Fin k → Fin (n * l)) :
    finTensorKronecker B C m ≠ 0 ↔ ∀ p q : Fin k, m p = m q := by
  rw [finTensorKronecker_apply, mul_ne_zero_iff, hB, hC]
  exact ⟨fun ⟨h1, h2⟩ p q ↦ finProdFinEquiv.symm.injective (Prod.ext (h1 p q) (h2 p q)),
    fun hall ↦ ⟨fun p q ↦ congr_arg (fun x ↦ (finProdFinEquiv.symm x).1) (hall p q),
      fun p q ↦ congr_arg (fun x ↦ (finProdFinEquiv.symm x).2) (hall p q)⟩⟩

/-- An order-`k` tensor on `Fin n` has bandwidth `bw` (`main.tex:456, 461`). -/
def IsBandedTensor {k n : ℕ} {R : Type*} [Zero R] (bw : ℕ) (T : Hypermatrix k (Fin n) R) : Prop :=
  ∀ m : Fin k → Fin n, (∃ p q : Fin k, bw < Int.natAbs ((m p : ℤ) - (m q : ℤ))) → T m = 0
@[simp, grind =] theorem isBandedTensor_iff {k n : ℕ} {R : Type*} [Zero R] (bw : ℕ)
    (T : Hypermatrix k (Fin n) R) : IsBandedTensor bw T ↔
      ∀ m, (∃ p q, bw < Int.natAbs ((m p : ℤ) - (m q : ℤ))) → T m = 0 := by rfl
/-- An order-`k` block tensor on `Fin (n * l)` is *block-banded* (`main.tex:461–463`). -/
def IsBlockBandedTensor {k n l : ℕ} {R : Type*} [Zero R] (bw₁ bw₂ : ℕ)
    (T : Hypermatrix k (Fin (n * l)) R) : Prop :=
  (∀ i : Fin k → Fin n,
    (∃ p q : Fin k, bw₁ < Int.natAbs ((i p : ℤ) - (i q : ℤ))) → finTensorBlock T i = 0) ∧
    (∀ i : Fin k → Fin n, IsBandedTensor bw₂ (finTensorBlock T i))
@[simp, grind =] theorem isBlockBandedTensor_iff {k n l : ℕ} {R : Type*} [Zero R] (bw₁ bw₂ : ℕ)
    (T : Hypermatrix k (Fin (n * l)) R) : IsBlockBandedTensor bw₁ bw₂ T ↔
      (∀ i, (∃ p q, bw₁ < Int.natAbs ((i p : ℤ) - (i q : ℤ))) → finTensorBlock T i = 0) ∧
        (∀ i, IsBandedTensor bw₂ (finTensorBlock T i)) := by rfl
/-- **Property 2.9 (Banded tensors map to block-banded tensors)** (`main.tex:461–463`). -/
theorem IsBandedTensor.finTensorKronecker {k n l : ℕ} {R : Type*} [Semiring R] {bw₁ bw₂ : ℕ}
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin l) R}
    (hB : IsBandedTensor bw₁ B) (hC : IsBandedTensor bw₂ C) :
    IsBlockBandedTensor bw₁ bw₂ (finTensorKronecker B C) :=
  ⟨fun i hi ↦ by rw [finTensorBlock_finTensorKronecker, hB i hi, zero_smul],
   fun i j hj ↦ by simp [finTensorBlock_finTensorKronecker, hC j hj]⟩

/-- **Property 2.9 (Supersymmetry preservation on `finTensorKronecker`)** (`main.tex:461–463`). -/
theorem IsSymmetric_finTensorKronecker {k n m : ℕ} {R : Type*} [Mul R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin m) R}
    (hB : B.IsSymmetric) (hC : C.IsSymmetric) :
    Hypermatrix.IsSymmetric (finTensorKronecker B C) := fun σ idx ↦ by
  simp only [finTensorKronecker_apply, Function.comp_apply]
  exact congrArg₂ (· * ·) (hB σ fun p ↦ (finProdFinEquiv.symm (idx p)).1)
    (hC σ fun p ↦ (finProdFinEquiv.symm (idx p)).2)

/-- An order-`k` tensor on `Fin n` is *upper triangular* (`main.tex:461`). -/
def IsUpperTriangularTensor {k n : ℕ} {R : Type*} [Zero R] (T : Hypermatrix k (Fin n) R) : Prop :=
  ∀ m : Fin k → Fin n, ¬ Monotone m → T m = 0
@[simp, grind =] theorem isUpperTriangularTensor_iff {k n : ℕ} {R : Type*} [Zero R]
    (T : Hypermatrix k (Fin n) R) : IsUpperTriangularTensor T ↔ ∀ m, ¬ Monotone m → T m = 0 := by
  rfl
/-- An order-`k` tensor on `Fin n` is *lower triangular* (`main.tex:461`). -/
def IsLowerTriangularTensor {k n : ℕ} {R : Type*} [Zero R] (T : Hypermatrix k (Fin n) R) : Prop :=
  ∀ m : Fin k → Fin n, ¬ Antitone m → T m = 0
@[simp, grind =] theorem isLowerTriangularTensor_iff {k n : ℕ} {R : Type*} [Zero R]
    (T : Hypermatrix k (Fin n) R) : IsLowerTriangularTensor T ↔ ∀ m, ¬ Antitone m → T m = 0 := by
  rfl
private theorem finProdFinEquiv_le_of_le {n m : ℕ} {i₁ i₂ : Fin n} {j₁ j₂ : Fin m}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) : finProdFinEquiv (i₁, j₁) ≤ finProdFinEquiv (i₂, j₂) := by
  rw [Fin.le_iff_val_le_val, val_finProdFinEquiv_eq_mul_add, val_finProdFinEquiv_eq_mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right m hi) hj
/-- **Property 2.9 (Upper triangular preservation)** (`main.tex:461–463`). -/
theorem IsUpperTriangularTensor.finTensorKronecker {k n m : ℕ} {R : Type*} [MulZeroClass R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin m) R}
    (hB : IsUpperTriangularTensor B) (hC : IsUpperTriangularTensor C) :
    IsUpperTriangularTensor (finTensorKronecker B C) := fun idx hidx ↦ by
  simp only [finTensorKronecker_apply]
  by_cases hi : Monotone (fun p ↦ (finProdFinEquiv.symm (idx p)).1)
  · have hj : ¬ Monotone (fun p ↦ (finProdFinEquiv.symm (idx p)).2) :=
      fun hj ↦ hidx fun p q hpq ↦ by
        simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using
          finProdFinEquiv_le_of_le (hi hpq) (hj hpq)
    rw [hC _ hj, mul_zero]
  · rw [hB _ hi, zero_mul]
/-- **Property 2.9 (Lower triangular preservation)** (`main.tex:461–463`). -/
theorem IsLowerTriangularTensor.finTensorKronecker {k n m : ℕ} {R : Type*} [MulZeroClass R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin m) R}
    (hB : IsLowerTriangularTensor B) (hC : IsLowerTriangularTensor C) :
    IsLowerTriangularTensor (finTensorKronecker B C) := fun idx hidx ↦ by
  simp only [finTensorKronecker_apply]
  by_cases hi : Antitone (fun p ↦ (finProdFinEquiv.symm (idx p)).1)
  · have hj : ¬ Antitone (fun p ↦ (finProdFinEquiv.symm (idx p)).2) :=
      fun hj ↦ hidx fun p q hpq ↦ by
        simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using
          finProdFinEquiv_le_of_le (hi hpq) (hj hpq)
    rw [hC _ hj, mul_zero]
  · rw [hB _ hi, zero_mul]
/-- Mode-`p` stochasticity (`\cite{benson2017spacey}`, `main.tex:456, 461`). -/
def IsModeStochastic {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} (p : ι) [Fintype (Θ p)]
    (T : ((q : ι) → Θ q) → ℝ) : Prop :=
  (∀ idx, 0 ≤ T idx) ∧ (∀ idx, ∑ a : Θ p, tensorFiber T p idx a = 1)
@[simp, grind =] theorem isModeStochastic_iff {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} (p : ι)
    [Fintype (Θ p)] (T : ((q : ι) → Θ q) → ℝ) :
    IsModeStochastic p T ↔ (∀ idx, 0 ≤ T idx) ∧ (∀ idx, ∑ a : Θ p, tensorFiber T p idx a = 1) := by
  rfl

/-- **Property 2.9 (Stochastic preservation on `tensorKronecker`)** (`main.tex:461–463`). -/
theorem IsModeStochastic.tensorKronecker {ι : Type*} [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} (p : ι) [Fintype (Θ₁ p)] [Fintype (Θ₂ p)]
    {B : ((q : ι) → Θ₁ q) → ℝ} {C : ((q : ι) → Θ₂ q) → ℝ}
    (hB : IsModeStochastic p B) (hC : IsModeStochastic p C) :
    IsModeStochastic p (tensorKronecker B C) := by
  refine ⟨fun idx ↦ by rw [tensorKronecker_apply]; exact mul_nonneg (hB.1 _) (hC.1 _), fun idx ↦ ?_⟩
  have hidx : idx = fun q ↦ ((idx q).1, (idx q).2) := funext fun _ ↦ (Prod.mk.eta).symm
  rw [hidx, tensorFiber_tensorKronecker, Fintype.sum_prod_type]
  simp only [Hypermatrix.kroneckerVec_apply, ← Finset.sum_mul_sum, hB.2, hC.2, mul_one]

/-- **Property 2.9 (Stochastic preservation on `finTensorKronecker`)** (`main.tex:461–463`). -/
theorem IsModeStochastic.finTensorKronecker {ι : Type*} [DecidableEq ι] {n m : ι → ℕ} (p : ι)
    {B : ((q : ι) → Fin (n q)) → ℝ} {C : ((q : ι) → Fin (m q)) → ℝ}
    (hB : IsModeStochastic p B) (hC : IsModeStochastic p C) :
    IsModeStochastic p (finTensorKronecker B C) := by
  refine ⟨fun idx ↦ by rw [finTensorKronecker_apply]; exact mul_nonneg (hB.1 _) (hC.1 _),
    fun idx ↦ ?_⟩
  have hidx : idx = fun q ↦ finProdFinEquiv
      ((finProdFinEquiv.symm (idx q)).1, (finProdFinEquiv.symm (idx q)).2) :=
    funext fun q ↦ (finProdFinEquiv.apply_symm_apply (idx q)).symm
  rw [hidx, tensorFiber_finTensorKronecker, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Matrix.vecKronecker_apply, Equiv.symm_apply_apply, ← Finset.sum_mul_sum,
    hB.2, hC.2, mul_one]

/-- General `G`-symmetry under `G ≤ Perm (Fin k)` (`\cite{batselier2017constructive}`,
`main.tex:470`). -/
def IsSubgroupSymmetric {k : ℕ} {Θ R : Type*} (G : Subgroup (Equiv.Perm (Fin k)))
    (T : Hypermatrix k Θ R) : Prop := ∀ σ ∈ G, ∀ m : Fin k → Θ, T (m ∘ σ) = T m
@[simp, grind =] theorem isSubgroupSymmetric_iff {k : ℕ} {Θ R : Type*}
    (G : Subgroup (Equiv.Perm (Fin k))) (T : Hypermatrix k Θ R) :
    IsSubgroupSymmetric G T ↔ ∀ σ ∈ G, ∀ m, T (m ∘ σ) = T m := by rfl
/-- Preservation of general subgroup symmetry under `Hypermatrix.kronecker` (`main.tex:470`). -/
theorem IsSubgroupSymmetric.kronecker {k : ℕ} {V W R : Type*} [Mul R]
    {G : Subgroup (Equiv.Perm (Fin k))} {B : Hypermatrix k V R} {C : Hypermatrix k W R}
    (hB : IsSubgroupSymmetric G B) (hC : IsSubgroupSymmetric G C) :
    IsSubgroupSymmetric G (Hypermatrix.kronecker B C) :=
  fun σ hσ m ↦ congrArg₂ (· * ·) (hB σ hσ (Prod.fst ∘ m)) (hC σ hσ (Prod.snd ∘ m))
/-- Preservation of general subgroup symmetry under `finTensorKronecker` (`main.tex:470`). -/
theorem IsSubgroupSymmetric.finTensorKronecker {k n m : ℕ} {R : Type*} [Mul R]
    {G : Subgroup (Equiv.Perm (Fin k))} {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin m) R}
    (hB : IsSubgroupSymmetric G B) (hC : IsSubgroupSymmetric G C) :
    IsSubgroupSymmetric G (finTensorKronecker B C) := fun σ hσ idx ↦ by
  simp only [finTensorKronecker_apply, Function.comp_apply]
  exact congrArg₂ (· * ·) (hB σ hσ fun p ↦ (finProdFinEquiv.symm (idx p)).1)
    (hC σ hσ fun p ↦ (finProdFinEquiv.symm (idx p)).2)
/-- Centrosymmetry (`\cite{batselier2017constructive}`, `main.tex:470`). -/
def IsCentrosymmetricTensor {ι : Type*} {n : ι → ℕ} {R : Type*}
    (T : ((p : ι) → Fin (n p)) → R) : Prop := ∀ idx, T (fun p ↦ Fin.rev (idx p)) = T idx
@[simp, grind =] theorem isCentrosymmetricTensor_iff {ι : Type*} {n : ι → ℕ} {R : Type*}
    (T : ((p : ι) → Fin (n p)) → R) :
    IsCentrosymmetricTensor T ↔ ∀ idx, T (fun p ↦ Fin.rev (idx p)) = T idx := by rfl
/-- Row-major index pairing `finProdFinEquiv` commutes with `Fin.rev`. -/
theorem finProdFinEquiv_rev {n m : ℕ} (i : Fin n) (j : Fin m) :
    finProdFinEquiv (Fin.rev i, Fin.rev j) = Fin.rev (finProdFinEquiv (i, j)) := by
  ext; simp only [Fin.val_rev, val_finProdFinEquiv_eq_mul_add]
  have hi : i.1 + 1 ≤ n := i.isLt; have hj : j.1 + 1 ≤ m := j.isLt
  have hij_lt := (finProdFinEquiv (i, j)).isLt
  rw [val_finProdFinEquiv_eq_mul_add] at hij_lt
  have hij : i.1 * m + j.1 + 1 ≤ n * m := hij_lt
  zify [hi, hj, hij]; ring
private theorem finProdFinEquiv_symm_rev {n m : ℕ} (ab : Fin (n * m)) :
    finProdFinEquiv.symm (Fin.rev ab) =
      (Fin.rev (finProdFinEquiv.symm ab).1, Fin.rev (finProdFinEquiv.symm ab).2) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ab
  rw [← finProdFinEquiv_rev, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
/-- Preservation of centrosymmetry under `finTensorKronecker` (`main.tex:470`). -/
theorem IsCentrosymmetricTensor.finTensorKronecker {ι : Type*} {n m : ι → ℕ} {R : Type*} [Mul R]
    {B : ((p : ι) → Fin (n p)) → R} {C : ((p : ι) → Fin (m p)) → R}
    (hB : IsCentrosymmetricTensor B) (hC : IsCentrosymmetricTensor C) :
    IsCentrosymmetricTensor (finTensorKronecker B C) := fun idx ↦ by
  simp only [finTensorKronecker_apply, finProdFinEquiv_symm_rev]
  exact congrArg₂ (· * ·) (hB _) (hC _)
/-- Persymmetry (`\cite{batselier2017constructive}`, `main.tex:470`). -/
def IsPersymmetricTensor {k n : ℕ} {R : Type*} (T : Hypermatrix k (Fin n) R) : Prop :=
  ∀ m : Fin k → Fin n, T (fun p ↦ Fin.rev (m (Fin.rev p))) = T m
@[simp, grind =] theorem isPersymmetricTensor_iff {k n : ℕ} {R : Type*}
    (T : Hypermatrix k (Fin n) R) :
    IsPersymmetricTensor T ↔ ∀ m, T (fun p ↦ Fin.rev (m (Fin.rev p))) = T m := by rfl

/-- Preservation of persymmetry under `finTensorKronecker` (`main.tex:470`). -/
theorem IsPersymmetricTensor.finTensorKronecker {k n l : ℕ} {R : Type*} [Mul R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin l) R}
    (hB : IsPersymmetricTensor B) (hC : IsPersymmetricTensor C) :
    IsPersymmetricTensor (finTensorKronecker B C) := fun m ↦ by
  simp only [finTensorKronecker_apply, finProdFinEquiv_symm_rev]
  exact congrArg₂ (· * ·) (hB fun p ↦ (finProdFinEquiv.symm (m p)).1)
    (hC fun p ↦ (finProdFinEquiv.symm (m p)).2)

/-! #### Erratum 1: Hankel and Toeplitz single-level counterexamples & block repairs -/

/-- Single-level Hankel tensor (`main.tex:461–463`). -/
def IsHankelTensor {k n : ℕ} {R : Type*} (T : Hypermatrix k (Fin n) R) : Prop :=
  ∀ m₁ m₂ : Fin k → Fin n, (∑ p : Fin k, (m₁ p : ℕ)) = (∑ p : Fin k, (m₂ p : ℕ)) → T m₁ = T m₂
@[simp, grind =] theorem isHankelTensor_iff {k n : ℕ} {R : Type*} (T : Hypermatrix k (Fin n) R) :
    IsHankelTensor T ↔ ∀ m₁ m₂, (∑ p, (m₁ p : ℕ)) = (∑ p, (m₂ p : ℕ)) → T m₁ = T m₂ := by rfl
/-- Single-level Toeplitz tensor (`main.tex:461–463`). -/
def IsToeplitzTensor {k n : ℕ} {R : Type*} (T : Hypermatrix k (Fin n) R) : Prop :=
  ∀ m₁ m₂ : Fin k → Fin n, ∀ s : ℤ, (∀ p : Fin k, (m₂ p : ℤ) = (m₁ p : ℤ) + s) → T m₁ = T m₂
@[simp, grind =] theorem isToeplitzTensor_iff {k n : ℕ} {R : Type*} (T : Hypermatrix k (Fin n) R) :
    IsToeplitzTensor T ↔
      ∀ m₁ m₂ (s : ℤ), (∀ p, (m₂ p : ℤ) = (m₁ p : ℤ) + s) → T m₁ = T m₂ := by rfl

/-- **Erratum 1a (Hankel counterexample)**: for every order `k ≥ 2`, there exist supersymmetric
nonnegative Hankel tensors `B, C : Hypermatrix k (Fin 2) ℝ` whose Kronecker product
`finTensorKronecker B C` on `Fin (2 * 2)` is NOT single-level Hankel (`main.tex:461–463`). -/
theorem not_hankel_preserved_finTensorKronecker {k : ℕ} (hk : 2 ≤ k) :
    ∃ B C : Hypermatrix k (Fin 2) ℝ,
      B.IsSymmetric ∧ B.IsNonneg ∧ IsHankelTensor B ∧
      C.IsSymmetric ∧ C.IsNonneg ∧ IsHankelTensor C ∧
      ¬ IsHankelTensor (finTensorKronecker B C) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let B : Hypermatrix (d + 2) (Fin 2) ℝ := fun m ↦ if ∀ p, m p = 0 then 1 else 0
  let C : Hypermatrix (d + 2) (Fin 2) ℝ := fun m ↦ if ∀ p, m p = 1 then 1 else 0
  have hB_iff (m : Fin (d + 2) → Fin 2) : (∀ p, m p = 0) ↔ (∑ p, (m p : ℕ)) = 0 := by
    rw [Finset.sum_eq_zero_iff]
    exact ⟨fun h p _ ↦ by simp [h p], fun h p ↦ Fin.ext (h p (Finset.mem_univ p))⟩
  have hC_iff (m : Fin (d + 2) → Fin 2) : (∀ p, m p = 1) ↔ (∑ p, (m p : ℕ)) = d + 2 := by
    have hle : ∀ p ∈ (Finset.univ : Finset (Fin (d + 2))), (m p : ℕ) ≤ 1 :=
      fun p _ ↦ Nat.lt_succ_iff.mp (m p).isLt
    calc (∀ p, m p = 1)
      _ ↔ ∀ p ∈ (Finset.univ : Finset (Fin (d + 2))), (m p : ℕ) = 1 :=
          ⟨fun h p _ ↦ by simp [h p], fun h p ↦ Fin.ext (h p (Finset.mem_univ p))⟩
      _ ↔ (∑ p, (m p : ℕ)) = ∑ _ : Fin (d + 2), 1 := (Finset.sum_eq_sum_iff_of_le hle).symm
      _ ↔ (∑ p, (m p : ℕ)) = d + 2 := by simp
  refine ⟨B, C,
    fun σ m ↦ by simp [B, show (∀ p, m (σ p) = 0) ↔ ∀ p, m p = 0 from
      ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩],
    fun m ↦ by dsimp [B]; split_ifs <;> norm_num,
    fun m₁ m₂ hsum ↦ by simp only [B, hB_iff, hsum],
    fun σ m ↦ by simp [C, show (∀ p, m (σ p) = 1) ↔ ∀ p, m p = 1 from
      ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩],
    fun m ↦ by dsimp [C]; split_ifs <;> norm_num,
    fun m₁ m₂ hsum ↦ by simp only [C, hC_iff, hsum], fun hBC ↦ ?_⟩
  let m₁ : Fin (d + 2) → Fin (2 * 2) := fun _ ↦ 1
  let m₂ : Fin (d + 2) → Fin (2 * 2) := Fin.cons 2 (Fin.cons 0 (fun _ : Fin d ↦ 1))
  have hsum : (∑ p, (m₁ p : ℕ)) = ∑ p, (m₂ p : ℕ) := by
    simp only [m₁, m₂, Fin.sum_univ_succ]
    change (1 : ℕ) + (1 + ∑ _ : Fin d, 1) = 2 + (0 + ∑ _ : Fin d, 1); omega
  have hp1 : (finProdFinEquiv.symm (1 : Fin (2 * 2))) = (0, 1) := by decide
  have hp2 : (finProdFinEquiv.symm (2 : Fin (2 * 2))).1 = 1 := by decide
  have hm₁ : finTensorKronecker B C m₁ = 1 := by simp [finTensorKronecker_apply, B, C, m₁, hp1]
  have hm₂ : finTensorKronecker B C m₂ = 0 := by
    have hnot : ¬ ∀ p : Fin (d + 2), (finProdFinEquiv.symm (m₂ p)).1 = 0 := fun h ↦ by
      have h0 := h 0; simp only [m₂, Fin.cons_zero, hp2] at h0; exact one_ne_zero h0
    simp [finTensorKronecker_apply, B, hnot]
  linarith [hm₁, hm₂, hBC m₁ m₂ hsum]

/-- **Erratum 1b (Toeplitz counterexample)**: for every order `k ≥ 2`, there exist nonnegative
Toeplitz tensors `B, C : Hypermatrix k (Fin 2) ℝ` (`B` also supersymmetric) whose Kronecker
product `finTensorKronecker B C` on `Fin (2 * 2)` is NOT single-level Toeplitz (`main.tex:461–463`).
-/
theorem not_toeplitz_preserved_finTensorKronecker {k : ℕ} (hk : 2 ≤ k) :
    ∃ B C : Hypermatrix k (Fin 2) ℝ,
      B.IsSymmetric ∧ B.IsNonneg ∧ IsToeplitzTensor B ∧
      C.IsNonneg ∧ IsToeplitzTensor C ∧ ¬ IsToeplitzTensor (finTensorKronecker B C) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let B : Hypermatrix (d + 2) (Fin 2) ℝ := fun m ↦ if ∀ p q, m p = m q then 1 else 0
  let C : Hypermatrix (d + 2) (Fin 2) ℝ :=
    fun m ↦ if m 0 = 0 ∧ ∀ q : Fin (d + 1), m q.succ = 1 then 1 else 0
  have hshift_eq {m₁ m₂ : Fin (d + 2) → Fin 2} {s : ℤ}
      (hs : ∀ p, (m₂ p : ℤ) = (m₁ p : ℤ) + s)
      (hm : m₁ 0 = 0 ∧ ∀ q : Fin (d + 1), m₁ q.succ = 1) : m₂ = m₁ := by
    have hs0 : s = 0 := by
      have h0 := hs 0; have h1 := hs 1; have := (m₂ 0).isLt; have := (m₂ 1).isLt
      have hm1 : m₁ 1 = 1 := hm.2 0
      rw [hm.1] at h0; rw [hm1] at h1; simp at h0 h1; omega
    exact funext fun p ↦ Fin.ext (Nat.cast_injective (R := ℤ) (by linarith [hs p, hs0]))
  refine ⟨B, C,
    fun σ m ↦ by simp [B, show (∀ p q, m (σ p) = m (σ q)) ↔ ∀ p q, m p = m q from
      ⟨fun h p q ↦ by simpa using h (σ.symm p) (σ.symm q), fun h p q ↦ h (σ p) (σ q)⟩],
    fun m ↦ by dsimp [B]; split_ifs <;> norm_num, fun m₁ m₂ s hs ↦ ?_,
    fun m ↦ by dsimp [C]; split_ifs <;> norm_num, fun m₁ m₂ s hs ↦ ?_, fun hBC ↦ ?_⟩
  · have heq : (∀ p q, m₁ p = m₁ q) ↔ ∀ p q, m₂ p = m₂ q :=
      ⟨fun h p q ↦ Fin.ext (Nat.cast_injective (R := ℤ)
        (by linarith [hs p, hs q, congr_arg (fun x : Fin 2 ↦ (x : ℤ)) (h p q)])),
       fun h p q ↦ Fin.ext (Nat.cast_injective (R := ℤ)
        (by linarith [hs p, hs q, congr_arg (fun x : Fin 2 ↦ (x : ℤ)) (h p q)]))⟩
    simp [B, heq]
  · by_cases h1 : m₁ 0 = 0 ∧ ∀ q : Fin (d + 1), m₁ q.succ = 1
    · rw [hshift_eq hs h1]
    · by_cases h2 : m₂ 0 = 0 ∧ ∀ q : Fin (d + 1), m₂ q.succ = 1
      · rw [← hshift_eq (m₁ := m₂) (m₂ := m₁) (s := -s) (fun p ↦ by linarith [hs p]) h2]
      · simp [C, h1, h2]
  · let m₁ : Fin (d + 2) → Fin (2 * 2) := Fin.cons 0 (fun _ : Fin (d + 1) ↦ 1)
    let m₂ : Fin (d + 2) → Fin (2 * 2) := Fin.cons 1 (fun _ : Fin (d + 1) ↦ 2)
    have hshift : ∀ p : Fin (d + 2), (m₂ p : ℤ) = (m₁ p : ℤ) + 1 :=
      Fin.cases (by simp [m₁, m₂]) (fun _ ↦ by simp [m₁, m₂])
    have hp0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := by decide
    have hp1 : finProdFinEquiv.symm (1 : Fin (2 * 2)) = (0, 1) := by decide
    have hp2 : finProdFinEquiv.symm (2 : Fin (2 * 2)) = (1, 0) := by decide
    have h0 : ∀ p : Fin (d + 2), (finProdFinEquiv.symm (m₁ p)).1 = 0 :=
      Fin.cases (by simp [m₁, hp0]) (fun _ ↦ by simp [m₁, hp1])
    have hm₁ : finTensorKronecker B C m₁ = 1 := by
      rw [finTensorKronecker_apply]; simp [B, C, h0, m₁, hp0, hp1]
    have hm₂ : finTensorKronecker B C m₂ = 0 := by
      have hnot : ¬ ∀ p q, (finProdFinEquiv.symm (m₂ p)).1 = (finProdFinEquiv.symm (m₂ q)).1 :=
        fun hall ↦ (by decide : (0 : Fin 2) ≠ 1) (by
          simpa [m₂, hp1, hp2] using hall (0 : Fin (d + 2)) (1 : Fin (d + 2)))
      rw [finTensorKronecker_apply]; simp [B, hnot]
    linarith [hm₁, hm₂, hBC m₁ m₂ 1 hshift]

/-- Sharp two-level block-Hankel structure with Hankel blocks (Batselier–Wong 2017, Lemma 3.3). -/
def IsBlockHankelWithHankelBlocks {k n l : ℕ} {R : Type*}
    (T : Hypermatrix k (Fin (n * l)) R) : Prop :=
  (∀ i₁ i₂ : Fin k → Fin n, (∑ p, (i₁ p : ℕ)) = (∑ p, (i₂ p : ℕ)) →
    finTensorBlock T i₁ = finTensorBlock T i₂) ∧ (∀ i, IsHankelTensor (finTensorBlock T i))
@[simp, grind =] theorem isBlockHankelWithHankelBlocks_iff {k n l : ℕ} {R : Type*}
    (T : Hypermatrix k (Fin (n * l)) R) : IsBlockHankelWithHankelBlocks T ↔
      (∀ i₁ i₂, (∑ p, (i₁ p : ℕ)) = (∑ p, (i₂ p : ℕ)) → finTensorBlock T i₁ = finTensorBlock T i₂) ∧
        (∀ i, IsHankelTensor (finTensorBlock T i)) := by rfl
/-- **Property 2.9 repaired (Hankel tensors map to block-Hankel with Hankel blocks)**. -/
theorem IsHankelTensor.finTensorKronecker {k n l : ℕ} {R : Type*} [Semiring R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin l) R}
    (hB : IsHankelTensor B) (hC : IsHankelTensor C) :
    IsBlockHankelWithHankelBlocks (finTensorKronecker B C) :=
  ⟨fun i₁ i₂ hi ↦ by
    rw [finTensorBlock_finTensorKronecker, finTensorBlock_finTensorKronecker, hB i₁ i₂ hi],
   fun i j₁ j₂ hj ↦ by simp [finTensorBlock_finTensorKronecker, hC j₁ j₂ hj]⟩

/-- Sharp two-level block-Toeplitz structure with Toeplitz blocks (Batselier–Wong 2017, Lemma 3.3).
-/
def IsBlockToeplitzWithToeplitzBlocks {k n l : ℕ} {R : Type*}
    (T : Hypermatrix k (Fin (n * l)) R) : Prop :=
  (∀ i₁ i₂ : Fin k → Fin n, ∀ s : ℤ, (∀ p, (i₂ p : ℤ) = (i₁ p : ℤ) + s) →
    finTensorBlock T i₁ = finTensorBlock T i₂) ∧ (∀ i, IsToeplitzTensor (finTensorBlock T i))
@[simp, grind =] theorem isBlockToeplitzWithToeplitzBlocks_iff {k n l : ℕ} {R : Type*}
    (T : Hypermatrix k (Fin (n * l)) R) : IsBlockToeplitzWithToeplitzBlocks T ↔
      (∀ i₁ i₂ (s : ℤ), (∀ p, (i₂ p : ℤ) = (i₁ p : ℤ) + s) →
        finTensorBlock T i₁ = finTensorBlock T i₂) ∧
        (∀ i, IsToeplitzTensor (finTensorBlock T i)) := by rfl
/-- **Property 2.9 repaired (Toeplitz tensors map to block-Toeplitz with Toeplitz blocks)**. -/
theorem IsToeplitzTensor.finTensorKronecker {k n l : ℕ} {R : Type*} [Semiring R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin l) R}
    (hB : IsToeplitzTensor B) (hC : IsToeplitzTensor C) :
    IsBlockToeplitzWithToeplitzBlocks (finTensorKronecker B C) :=
  ⟨fun i₁ i₂ s hi ↦ by
    rw [finTensorBlock_finTensorKronecker, finTensorBlock_finTensorKronecker, hB i₁ i₂ s hi],
   fun i j₁ j₂ s hj ↦ by simp [finTensorBlock_finTensorKronecker, hC j₁ j₂ s hj]⟩

end TensorKroneckerStructure

/-! ### Section 2: Spectral Definitions and Kronecker Spectral Properties (Secs 2.1.2 & 2.5) -/

section SpectralProperties

/-- **Definition 2.7 (H-eigenpair)** (`main.tex:275–281`, `\label{def: Heigen}`). -/
def IsHEigenpair {k : ℕ} {V : Type*} [Fintype V] (T : Hypermatrix k V ℝ) (lam : ℝ) (x : V → ℝ) :
    Prop := T.IsSymmetric ∧ T.IsEigenvector lam x
@[simp, grind =] theorem isHEigenpair_iff {k : ℕ} {V : Type*} [Fintype V]
    (T : Hypermatrix k V ℝ) (lam : ℝ) (x : V → ℝ) :
    IsHEigenpair T lam x ↔ T.IsSymmetric ∧ T.IsEigenvector lam x := by rfl

/-- **Property 2.10 (H-eigenpairs of Kronecker products)** (`main.tex:475–488`,
`\label{prop: H-eigenpair}`). -/
theorem IsHEigenpair.kronecker {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {B : Hypermatrix k V ℝ} {C : Hypermatrix k W ℝ} {α β : ℝ} {x : V → ℝ} {y : W → ℝ}
    (hx : IsHEigenpair B α x) (hy : IsHEigenpair C β y) :
    IsHEigenpair (Hypermatrix.kronecker B C) (α * β) (Hypermatrix.kroneckerVec x y) :=
  ⟨hx.1.kronecker hy.1, hx.2.kronecker hy.2⟩

/-- Contraction of `finTensorKronecker B C` against `Matrix.vecKronecker x y`. -/
theorem contract_finTensorKronecker {k n m : ℕ} {R : Type*} [CommSemiring R]
    (B : Hypermatrix k (Fin n) R) (C : Hypermatrix k (Fin m) R) (x : Fin n → R) (y : Fin m → R) :
    Hypermatrix.contract (finTensorKronecker B C) (Matrix.vecKronecker x y) =
      Matrix.vecKronecker (Hypermatrix.contract B x) (Hypermatrix.contract C y) := by
  cases k with
  | zero => funext ab; simp [Matrix.vecKronecker_apply]
  | succ r =>
    funext ab
    let e : ((Fin r → Fin n) × (Fin r → Fin m)) ≃ (Fin r → Fin (n * m)) :=
      (piProdEquiv (fun _ : Fin r ↦ Fin n) (fun _ : Fin r ↦ Fin m)).symm.trans
        (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
    simp only [Hypermatrix.contract_apply_succ, Matrix.vecKronecker_apply,
      finTensorKronecker_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have h1 : (fun p : Fin (r + 1) ↦
        (finProdFinEquiv.symm (@Fin.cons r (fun _ ↦ Fin (n * m)) ab (e (m₁, m₂)) p)).1) =
        Fin.cons (finProdFinEquiv.symm ab).1 m₁ :=
      funext fun p ↦ Fin.cases rfl (fun _ ↦ by simp [e]) p
    have h2 : (fun p : Fin (r + 1) ↦
        (finProdFinEquiv.symm (@Fin.cons r (fun _ ↦ Fin (n * m)) ab (e (m₁, m₂)) p)).2) =
        Fin.cons (finProdFinEquiv.symm ab).2 m₂ :=
      funext fun p ↦ Fin.cases rfl (fun _ ↦ by simp [e]) p
    have hprod : (∏ j : Fin r,
        x (finProdFinEquiv.symm (e (m₁, m₂) j)).1 * y (finProdFinEquiv.symm (e (m₁, m₂) j)).2) =
        (∏ j : Fin r, x (m₁ j)) * (∏ j : Fin r, y (m₂ j)) := by
      rw [Finset.prod_mul_distrib]; congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by simp [e]
    rw [h1, h2, hprod]; ring

/-- `Fin`-dimensioned H-eigenpair Kronecker product theorem (`main.tex:475–488`). -/
theorem IsHEigenpair.finTensorKronecker {k n m : ℕ}
    {B : Hypermatrix k (Fin n) ℝ} {C : Hypermatrix k (Fin m) ℝ}
    {α β : ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : IsHEigenpair B α x) (hy : IsHEigenpair C β y) :
    IsHEigenpair (finTensorKronecker B C) (α * β) (Matrix.vecKronecker x y) := by
  refine ⟨IsSymmetric_finTensorKronecker hx.1 hy.1, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2.1; obtain ⟨j, hj⟩ := Function.ne_iff.mp hy.2.1
    refine fun h0 ↦ mul_ne_zero hi hj ?_
    simpa [Matrix.vecKronecker_apply] using congr_fun h0 (finProdFinEquiv (i, j))
  · rw [contract_finTensorKronecker, hx.2.2, hy.2.2]; funext ab
    simp only [Matrix.vecKronecker_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply,
      mul_pow]; ring

/-- `Fin`-dimensioned Z-eigenpair Kronecker product theorem (`main.tex:492–495`). -/
theorem IsZEigenpair.finTensorKronecker {k n m : ℕ}
    {B : Hypermatrix k (Fin n) ℝ} {C : Hypermatrix k (Fin m) ℝ}
    {α β : ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : IsZEigenpair B α x) (hy : IsZEigenpair C β y) :
    IsZEigenpair (finTensorKronecker B C) (α * β) (Matrix.vecKronecker x y) := by
  rw [isZEigenpair_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Matrix.vecKronecker_apply, Equiv.symm_apply_apply]
    simp_rw [mul_pow, ← Finset.sum_mul_sum, hx.1, hy.1, mul_one]
  · rw [contract_finTensorKronecker, hx.2, hy.2]; funext ab
    simp only [Matrix.vecKronecker_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Interleaving two order-`k` cubical multi-indices `j, i : Fin k → V` into `Fin (2 * k) → V`. -/
def interleaveCubicalIdx {k : ℕ} {V : Type*} (j i : Fin k → V) (r : Fin (2 * k)) : V :=
  if r.1 % 2 = 0 then j ⟨r.1 / 2, by omega⟩ else i ⟨r.1 / 2, by omega⟩
private def swapMode {k : ℕ} (r : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if r.1 % 2 = 0 then r.1 + 1 else r.1 - 1, by have := r.2; split_ifs <;> omega⟩
private theorem interleaveCubicalIdx_comp_swapMode {k : ℕ} {V : Type*} (j i : Fin k → V) :
    interleaveCubicalIdx j i ∘ swapMode = interleaveCubicalIdx i j := by
  funext r; dsimp [interleaveCubicalIdx, swapMode]
  split_ifs with h1 h2 h3 <;> try omega
  · congr 1; ext; dsimp; omega
  · congr 1; ext; dsimp; omega
private theorem fst_comp_interleaveCubicalIdx {k : ℕ} {V W : Type*} (j i : Fin k → V × W) :
    Prod.fst ∘ interleaveCubicalIdx j i = interleaveCubicalIdx (Prod.fst ∘ j) (Prod.fst ∘ i) := by
  funext r; dsimp [interleaveCubicalIdx]; split_ifs <;> rfl
private theorem snd_comp_interleaveCubicalIdx {k : ℕ} {V W : Type*} (j i : Fin k → V × W) :
    Prod.snd ∘ interleaveCubicalIdx j i = interleaveCubicalIdx (Prod.snd ∘ j) (Prod.snd ∘ i) := by
  funext r; dsimp [interleaveCubicalIdx]; split_ifs <;> rfl

/-- Left M-eigentriple contraction $\mathsf{T}\mathbf{x}^k\mathbf{y}^{k-1} \in \mathbb{R}^V$
(`0` when `k = 0`; `main.tex:290–295`, Qi 2009 Eq. `(3)`). -/
def mContractLeft {V : Type*} [Fintype V] :
    {k : ℕ} → Hypermatrix (2 * k) V ℝ → (V → ℝ) → (V → ℝ) → V → ℝ
  | 0, _, _, _ => 0
  | m + 1, T, x, y => fun j₀ ↦ ∑ j_rem : Fin m → V, ∑ i : Fin (m + 1) → V,
      T (interleaveCubicalIdx (Fin.cons j₀ j_rem) i) * (∏ q, x (i q)) * (∏ r, y (j_rem r))
/-- Right M-eigentriple contraction $\mathsf{T}\mathbf{y}^k\mathbf{x}^{k-1} \in \mathbb{R}^V$
(`0` when `k = 0`; `main.tex:290–295`, Qi 2009 Eq. `(3)`). -/
def mContractRight {V : Type*} [Fintype V] :
    {k : ℕ} → Hypermatrix (2 * k) V ℝ → (V → ℝ) → (V → ℝ) → V → ℝ
  | 0, _, _, _ => 0
  | m + 1, T, y, x => fun i₀ ↦ ∑ j : Fin (m + 1) → V, ∑ i_rem : Fin m → V,
      T (interleaveCubicalIdx j (Fin.cons i₀ i_rem)) * (∏ q, y (j q)) * (∏ r, x (i_rem r))
private theorem mContractRight_eq_mContractLeft {k : ℕ} {V : Type*} [Fintype V]
    (T : Hypermatrix (2 * k) V ℝ) (y x : V → ℝ) :
    mContractRight T y x = mContractLeft (fun m ↦ T (m ∘ swapMode)) y x := by
  cases k with
  | zero => rfl
  | succ m =>
    funext i₀; dsimp only [mContractRight, mContractLeft]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i_rem _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [interleaveCubicalIdx_comp_swapMode]

/-- **Definition 2.9 (Generalized M-eigentriple)** (`\cite{qi2009conditions}`, `main.tex:290–295`).
-/
def IsMEigentriple {k : ℕ} {V : Type*} [Fintype V]
    (T : Hypermatrix (2 * k) V ℝ) (lam : ℝ) (x y : V → ℝ) : Prop :=
  (∑ v : V, (x v) ^ 2 = 1) ∧ (∑ v : V, (y v) ^ 2 = 1) ∧
    mContractLeft T x y = lam • y ∧ mContractRight T y x = lam • x
@[simp, grind =] theorem isMEigentriple_iff {k : ℕ} {V : Type*} [Fintype V]
    (T : Hypermatrix (2 * k) V ℝ) (lam : ℝ) (x y : V → ℝ) :
    IsMEigentriple T lam x y ↔ (∑ v, (x v) ^ 2 = 1) ∧ (∑ v, (y v) ^ 2 = 1) ∧
      mContractLeft T x y = lam • y ∧ mContractRight T y x = lam • x := by rfl

/-- Mixed-product factorization of `mContractLeft` under `Hypermatrix.kronecker`. -/
theorem mContractLeft_kronecker {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (B : Hypermatrix (2 * k) V ℝ) (C : Hypermatrix (2 * k) W ℝ) (w x : V → ℝ) (y z : W → ℝ) :
    mContractLeft (Hypermatrix.kronecker B C) (Hypermatrix.kroneckerVec w y)
        (Hypermatrix.kroneckerVec x z) =
      Hypermatrix.kroneckerVec (mContractLeft B w x) (mContractLeft C y z) := by
  cases k with
  | zero => funext ⟨_, _⟩; simp [mContractLeft]
  | succ m =>
    funext ⟨j₀_B, j₀_C⟩
    let ej := piProdEquiv (fun _ : Fin m ↦ V) (fun _ : Fin m ↦ W)
    let ei := piProdEquiv (fun _ : Fin (m + 1) ↦ V) (fun _ : Fin (m + 1) ↦ W)
    rw [Hypermatrix.kroneckerVec_apply]; dsimp only [mContractLeft]
    rw [← Equiv.sum_comp ej.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp ei.symm, Fintype.sum_prod_type]; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    have hj1 : Prod.fst ∘ @Fin.cons m (fun _ ↦ V × W) (j₀_B, j₀_C) (ej.symm (j₁, j₂)) =
        Fin.cons j₀_B j₁ := funext fun p ↦ Fin.cases rfl (fun _ ↦ by simp [ej]) p
    have hj2 : Prod.snd ∘ @Fin.cons m (fun _ ↦ V × W) (j₀_B, j₀_C) (ej.symm (j₁, j₂)) =
        Fin.cons j₀_C j₂ := funext fun p ↦ Fin.cases rfl (fun _ ↦ by simp [ej]) p
    have hi1 : Prod.fst ∘ ei.symm (i₁, i₂) = i₁ := funext fun _ ↦ by simp [ei]
    have hi2 : Prod.snd ∘ ei.symm (i₁, i₂) = i₂ := funext fun _ ↦ by simp [ei]
    have hpi : (∏ q, Hypermatrix.kroneckerVec w y (ei.symm (i₁, i₂) q)) =
        (∏ q, w (i₁ q)) * (∏ q, y (i₂ q)) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [ei]
    have hpj : (∏ r, Hypermatrix.kroneckerVec x z (ej.symm (j₁, j₂) r)) =
        (∏ r, x (j₁ r)) * (∏ r, z (j₂ r)) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [ej]
    rw [hpi, hpj]; simp only [Hypermatrix.kronecker_apply, fst_comp_interleaveCubicalIdx,
      snd_comp_interleaveCubicalIdx, hj1, hj2, hi1, hi2]; ring

/-- Mixed-product factorization of `mContractRight` under `Hypermatrix.kronecker`. -/
theorem mContractRight_kronecker {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (B : Hypermatrix (2 * k) V ℝ) (C : Hypermatrix (2 * k) W ℝ) (x w : V → ℝ) (z y : W → ℝ) :
    mContractRight (Hypermatrix.kronecker B C) (Hypermatrix.kroneckerVec x z)
        (Hypermatrix.kroneckerVec w y) =
      Hypermatrix.kroneckerVec (mContractRight B x w) (mContractRight C z y) := by
  rw [mContractRight_eq_mContractLeft, mContractRight_eq_mContractLeft B,
    mContractRight_eq_mContractLeft C]
  exact mContractLeft_kronecker (fun m ↦ B (m ∘ swapMode)) (fun m ↦ C (m ∘ swapMode)) x w z y

/-- **Property 2.12 (M-eigentriples of Kronecker products)** (`main.tex:497–499`,
`\label{prop: M-eigentriple}`). -/
theorem IsMEigentriple.kronecker {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {B : Hypermatrix (2 * k) V ℝ} {C : Hypermatrix (2 * k) W ℝ}
    {α β : ℝ} {w x : V → ℝ} {y z : W → ℝ}
    (hB : IsMEigentriple B α w x) (hC : IsMEigentriple C β y z) :
    IsMEigentriple (Hypermatrix.kronecker B C) (α * β)
      (Hypermatrix.kroneckerVec w y) (Hypermatrix.kroneckerVec x z) := by
  refine ⟨by rw [sum_sq_kroneckerVec, hB.1, hC.1, mul_one],
    by rw [sum_sq_kroneckerVec, hB.2.1, hC.2.1, mul_one], ?_, ?_⟩
  · rw [mContractLeft_kronecker, hB.2.2.1, hC.2.2.1]
    funext ⟨_, _⟩; simp only [Hypermatrix.kroneckerVec_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [mContractRight_kronecker, hB.2.2.2, hC.2.2.2]
    funext ⟨_, _⟩; simp only [Hypermatrix.kroneckerVec_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem isMEigentriple_singleEntry_fin_two (c : ℝ) (v : Fin 2) :
    IsMEigentriple (k := 2) (fun m : Fin (2 * 2) → Fin 2 ↦ if ∀ r, m r = v then c else 0)
      c (fun a ↦ if a = v then 1 else 0) (fun a ↦ if a = v then 1 else 0) := by
  let T : Hypermatrix (2 * 2) (Fin 2) ℝ := fun m ↦ if ∀ r, m r = v then c else 0
  let ev : Fin 2 → ℝ := fun a ↦ if a = v then 1 else 0
  have hnorm : (∑ a : Fin 2, (ev a) ^ 2) = 1 := by fin_cases v <;> simp [ev]
  have hleft : mContractLeft (k := 2) T ev ev = c • ev := funext fun j₀ ↦ by
    dsimp only [mContractLeft, Pi.smul_apply, smul_eq_mul, T, ev]
    rw [Finset.sum_eq_single (fun _ ↦ v), Finset.sum_eq_single (fun _ ↦ v)]
    · fin_cases v <;> fin_cases j₀ <;> simp [interleaveCubicalIdx, Fin.forall_fin_succ]
    · intro i _ hi; obtain ⟨q, hq⟩ := Function.ne_iff.mp hi
      rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])]; ring
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro j_rem _ hj; obtain ⟨q, hq⟩ := Function.ne_iff.mp hj
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])]; ring
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hswap : (fun m : Fin (2 * 2) → Fin 2 ↦ T (m ∘ swapMode (k := 2))) = T := funext fun m ↦ by
    have heq : (∀ r : Fin (2 * 2), m (swapMode (k := 2) r) = v) ↔ ∀ r : Fin (2 * 2), m r = v :=
      ⟨fun h r ↦ by
        fin_cases r
        · exact h 1
        · exact h 0
        · exact h 3
        · exact h 2,
       fun h r ↦ h (swapMode (k := 2) r)⟩
    simp only [T, Function.comp_apply, heq]
  exact ⟨hnorm, hnorm, hleft, by rw [mContractRight_eq_mContractLeft, hswap, hleft]⟩

/-- Non-vacuity witness for Property 2.12 on order-4 tensors (`k = 2`) over `Fin 2`. -/
theorem exists_isMEigentriple_kronecker_order_four_fin_two :
    ∃ (B C : Hypermatrix (2 * 2) (Fin 2) ℝ) (w x y z : Fin 2 → ℝ),
      IsMEigentriple B 2 w x ∧ IsMEigentriple C 3 y z ∧
        IsMEigentriple (Hypermatrix.kronecker B C) 6
          (Hypermatrix.kroneckerVec w y) (Hypermatrix.kroneckerVec x z) := by
  have hB := isMEigentriple_singleEntry_fin_two 2 0
  have hC := isMEigentriple_singleEntry_fin_two 3 1
  exact ⟨_, _, _, _, _, _, hB, hC, by convert hB.kronecker hC using 2; norm_num⟩

/-- **Definition 2.10 (U-eigenpair)** (`\cite{cui2016eigenvalue}`, `main.tex:297–302`,
`\label{def: Ueigen}`). -/
def IsUEigenpair {k : ℕ} {N : Fin k → Type u} [∀ q, Fintype (N q)]
    (T : ((r : Fin (2 * k)) → EvenModeFamily N N r) → ℝ)
    (lam : ℂ) (X : ((q : Fin k) → N q) → ℂ) : Prop :=
  X ≠ 0 ∧ einsteinProd (fun m ↦ (T m : ℂ)) X = lam • X

@[simp, grind =] theorem isUEigenpair_iff {k : ℕ} {N : Fin k → Type u} [∀ q, Fintype (N q)]
    (T : ((r : Fin (2 * k)) → EvenModeFamily N N r) → ℝ) (lam : ℂ)
    (X : ((q : Fin k) → N q) → ℂ) :
    IsUEigenpair T lam X ↔ X ≠ 0 ∧ einsteinProd (fun m ↦ (T m : ℂ)) X = lam • X := by rfl

/-- Over `[NoZeroDivisors R]`, the `tensorKronecker` product of two nonzero tensors is nonzero. -/
theorem tensorKronecker_ne_zero {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {X : ((p : ι) → Θ₁ p) → R} {Y : ((p : ι) → Θ₂ p) → R} (hX : X ≠ 0) (hY : Y ≠ 0) :
    tensorKronecker X Y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hX; obtain ⟨j, hj⟩ := Function.ne_iff.mp hY
  refine fun h0 ↦ mul_ne_zero hi hj ?_
  simpa [tensorKronecker_apply] using congr_fun h0 fun p ↦ (i p, j p)

/-- **Property 2.13 (U-eigenpairs of Kronecker products)** (`main.tex:501–504`,
`\label{prop: U-eigenpair}`). -/
theorem IsUEigenpair.kronecker {k : ℕ} {N₁ : Fin k → Type u} {N₂ : Fin k → Type v}
    [∀ q, Fintype (N₁ q)] [∀ q, Fintype (N₂ q)]
    {B : ((r : Fin (2 * k)) → EvenModeFamily N₁ N₁ r) → ℝ}
    {C : ((r : Fin (2 * k)) → EvenModeFamily N₂ N₂ r) → ℝ}
    {α β : ℂ} {X : ((q : Fin k) → N₁ q) → ℂ} {Y : ((q : Fin k) → N₂ q) → ℂ}
    (hX : IsUEigenpair B α X) (hY : IsUEigenpair C β Y) :
    IsUEigenpair
      (fun m ↦ tensorKronecker B C (fun r ↦ evenModeProdEquiv N₁ N₁ N₂ N₂ r (m r)))
      (α * β) (tensorKronecker X Y) := by
  refine ⟨tensorKronecker_ne_zero hX.1 hY.1, ?_⟩
  have hcast : (fun m : (r : Fin (2 * k)) →
        EvenModeFamily (fun q ↦ N₁ q × N₂ q) (fun q ↦ N₁ q × N₂ q) r ↦
      ((tensorKronecker B C (fun r ↦ evenModeProdEquiv N₁ N₁ N₂ N₂ r (m r)) : ℝ) : ℂ)) =
      fun m ↦ tensorKronecker (fun m₁ ↦ (B m₁ : ℂ)) (fun m₂ ↦ (C m₂ : ℂ))
        (fun r ↦ evenModeProdEquiv N₁ N₁ N₂ N₂ r (m r)) := funext fun _ ↦ by
    simp [tensorKronecker_apply]
  rw [hcast, einsteinProd_tensorKronecker, hX.2, hY.2]
  funext j; simp only [tensorKronecker_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Non-vacuity witness for Definition 2.10 & Property 2.13 with non-real `Complex.I` on `Fin 2`. -/
theorem exists_isUEigenpair_kronecker_fin_two :
    ∃ (B : ((r : Fin (2 * 1)) → EvenModeFamily (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) r) → ℝ)
      (X : (Fin 1 → Fin 2) → ℂ),
      IsUEigenpair B Complex.I X ∧
        IsUEigenpair (fun m ↦ tensorKronecker B B
          (fun r ↦ evenModeProdEquiv (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
            (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) r (m r))) (-1 : ℂ) (tensorKronecker X X) := by
  let B : ((r : Fin (2 * 1)) → EvenModeFamily (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) r) → ℝ := fun m ↦
    let p := evenModeSplitEquiv (fun _ : Fin 1 ↦ Fin 2) (fun _ : Fin 1 ↦ Fin 2) m
    if p.1 0 = 0 ∧ p.2 0 = 1 then -1 else if p.1 0 = 1 ∧ p.2 0 = 0 then 1 else 0
  let X : (Fin 1 → Fin 2) → ℂ := fun q ↦ if q 0 = 0 then 1 else -Complex.I
  have hB : IsUEigenpair B Complex.I X := by
    refine ⟨fun h0 ↦ by have h := congr_fun h0 (fun _ ↦ 0); simp [X] at h, funext fun j ↦ ?_⟩
    rw [einsteinProd_apply, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm,
      Fin.sum_univ_two]
    have := (j 0).isLt
    interval_cases h : (j 0).1
    · have hj : j = fun _ ↦ 0 := funext fun q ↦ by fin_cases q; exact Fin.ext h
      subst hj; simp [B, X, ← evenModeSplitEquiv_symm_apply, Equiv.apply_symm_apply]
    · have hj : j = fun _ ↦ 1 := funext fun q ↦ by fin_cases q; exact Fin.ext h
      subst hj; simp [B, X, ← evenModeSplitEquiv_symm_apply, Equiv.apply_symm_apply]
  exact ⟨B, X, hB, by simpa using hB.kronecker hB⟩

/-- Entangled Bell unit vector $z = \frac{1}{\sqrt{2}}(e_0 \otimes e_0 + e_1 \otimes e_1)$ on
`Fin 2 × Fin 2`. -/
noncomputable def entangledBellVec (p : Fin 2 × Fin 2) : ℝ :=
  if p = (0, 0) ∨ p = (1, 1) then 1 / Real.sqrt 2 else 0

/-- Entangled Bell-state counterexample to the converses of H-, Z-, and M-eigenpair Kronecker
product closure: for `B = Hypermatrix.diagonalTensor 2 (fun _ ↦ 1)`, `entangledBellVec` satisfies
`IsHEigenpair`, `IsZEigenpair`, and `IsMEigentriple` for `Hypermatrix.kronecker B B` with
eigenvalue `1`, yet is not `Hypermatrix.kroneckerVec x y` for any `x, y : Fin 2 → ℝ`. -/
theorem not_converse_eigenpair_kronecker_fin_two :
    let B : Hypermatrix (2 * 1) (Fin 2) ℝ := Hypermatrix.diagonalTensor 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    IsHEigenpair (Hypermatrix.kronecker B B) 1 entangledBellVec ∧
      IsZEigenpair (Hypermatrix.kronecker B B) 1 entangledBellVec ∧
      IsMEigentriple (k := 1) (Hypermatrix.kronecker B B) 1 entangledBellVec entangledBellVec ∧
      ¬ ∃ x y : Fin 2 → ℝ, entangledBellVec = Hypermatrix.kroneckerVec x y := by
  intro B
  have hBB : Hypermatrix.kronecker B B = Hypermatrix.unitTensor 2 (Fin 2 × Fin 2) :=
    funext fun m ↦ by
      simp only [Hypermatrix.kronecker_apply, B,
        Hypermatrix.diagonalTensor_apply_of_pos (by decide : 0 < 2),
        Hypermatrix.unitTensor_apply_of_pos (by decide : 0 < 2), Function.comp_apply]
      by_cases hm : ∀ j : Fin 2, m j = m 0
      · simp [hm]
      · by_cases h1 : ∀ j : Fin 2, (m j).1 = (m 0).1
        · simp [hm, h1, show ¬ ∀ j : Fin 2, (m j).2 = (m 0).2 from
            fun h2 ↦ hm fun j ↦ Prod.ext (h1 j) (h2 j)]
        · simp [hm, h1]
  have hcontract : Hypermatrix.contract (Hypermatrix.kronecker B B) entangledBellVec =
      entangledBellVec := funext fun p ↦ by
    rw [hBB, Hypermatrix.contract_unitTensor_apply (by decide : 1 ≤ 2)]; simp
  have hnorm : (∑ p : Fin 2 × Fin 2, (entangledBellVec p) ^ 2) = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    simp only [entangledBellVec]; norm_num [hsq]
  have hne : entangledBellVec ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 (0, 0)
    simp only [entangledBellVec, true_or, ↓reduceIte, Pi.zero_apply, one_div, inv_eq_zero] at h
    exact (Real.sqrt_pos.mpr zero_lt_two).ne' h
  have hmleft : mContractLeft (k := 1) (Hypermatrix.kronecker B B)
      entangledBellVec entangledBellVec = (1 : ℝ) • entangledBellVec := funext fun j₀ ↦ by
    have heq : mContractLeft (k := 1) (Hypermatrix.kronecker B B)
        entangledBellVec entangledBellVec j₀ =
        Hypermatrix.contract (Hypermatrix.kronecker B B) entangledBellVec j₀ := by
      dsimp only [mContractLeft]; rw [Hypermatrix.contract_apply_succ, Finset.univ_unique,
        Finset.sum_singleton]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact congr_arg₂ (· * ·)
        (congr_arg (Hypermatrix.kronecker B B) (funext fun r ↦ by fin_cases r <;> rfl)) rfl
    rw [heq, hcontract, one_smul]
  have hsymmBB : (Hypermatrix.kronecker B B).IsSymmetric :=
    (Hypermatrix.isSymmetric_diagonalTensor 2 _).kronecker
      (Hypermatrix.isSymmetric_diagonalTensor 2 _)
  have hswapBB : (fun m : Fin (2 * 1) → Fin 2 × Fin 2 ↦
      Hypermatrix.kronecker B B (m ∘ swapMode (k := 1))) = Hypermatrix.kronecker B B :=
    funext fun m ↦ by
      have hperm : m ∘ swapMode (k := 1) = m ∘ Equiv.swap (0 : Fin 2) 1 :=
        funext fun r ↦ by fin_cases r <;> rfl
      rw [hperm]; exact hsymmBB (Equiv.swap 0 1) m
  refine ⟨⟨hsymmBB, hne, by rw [hcontract]; funext p; simp⟩,
    (isZEigenpair_iff _ _ _).mpr ⟨hnorm, by rw [hcontract]; funext p; simp⟩,
    ⟨hnorm, hnorm, hmleft, by rw [mContractRight_eq_mContractLeft, hswapBB, hmleft]⟩, ?_⟩
  rintro ⟨x, y, hxy⟩
  have h00 : x 0 * y 0 = 1 / Real.sqrt 2 := by
    simpa [entangledBellVec] using (congr_fun hxy (0, 0)).symm
  have h11 : x 1 * y 1 = 1 / Real.sqrt 2 := by
    simpa [entangledBellVec] using (congr_fun hxy (1, 1)).symm
  have h01 : x 0 * y 1 = 0 := by simpa [entangledBellVec] using (congr_fun hxy (0, 1)).symm
  have hmul : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (0 : ℝ) := by
    calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
      _ = (x 0 * y 0) * (x 1 * y 1) := by rw [h00, h11]
      _ = (x 0 * y 1) * (x 1 * y 0) := by ring
      _ = 0 := by rw [h01, zero_mul]
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 : ℝ) / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  linarith

end SpectralProperties

end Papers.arxiv_2305_03875
