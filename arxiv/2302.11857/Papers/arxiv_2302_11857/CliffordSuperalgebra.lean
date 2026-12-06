module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11857.Applications
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading

import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Clifford Superalgebras `Cl(2n)` and Their Queerifications

Formalization of the Clifford superalgebra isomorphism and supertrace classification in Section
3.1 of Dimitry Leites and Irina Shchepochkina, *"Supertraces on queerified algebras"*
(`arXiv:2302.11857v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11857.hyperbolicQuadraticForm`,
  `Papers.arxiv_2302_11857.cliffordHyperbolicHom`,
  `Papers.arxiv_2302_11857.cliffordHyperbolicInv`,
  `Papers.arxiv_2302_11857.cliffordHyperbolicInv_spec`,
  `Papers.arxiv_2302_11857.cliffordHyperbolicAlgEquiv`,
  `Papers.arxiv_2302_11857.cliffordHyperbolicAlgEquiv_mem_grading_iff`:
  the `ZMod 2`-graded `R`-algebra isomorphism `Cl(2n) ≃ₐ[R] Mat(2^{n-1} | 2^{n-1})` (`1 ≤ n`).
- `Papers.arxiv_2302_11857.queerClifford_no_evenSupertrace`,
  `Papers.arxiv_2302_11857.queerCliffordSupertrace`,
  `Papers.arxiv_2302_11857.isOddSupertrace_and_ne_zero_queerCliffordSupertrace`,
  `Papers.arxiv_2302_11857.eq_smul_queerCliffordSupertrace_of_isSupertrace`,
  `Papers.arxiv_2302_11857.finrank_oddSupertraceSubmodule_queerClifford`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queerClifford`,
  `Papers.arxiv_2302_11857.cliffordSupertrace`,
  `Papers.arxiv_2302_11857.isEvenSupertrace_cliffordSupertrace`,
  `Papers.arxiv_2302_11857.cliffordSupertrace_ne_zero`,
  `Papers.arxiv_2302_11857.eq_smul_cliffordSupertrace_of_isSupertrace`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_clifford`:
  vanishing of even supertraces on `q(Cl(2n))`, nonzero odd queertrace on `q(Cl(2n))`,
  even supertrace on `Cl(2n)`, and `1`-dimensional uniqueness of supertraces on both
  `q(Cl(2n))` and `Cl(2n)` for `1 ≤ n`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`): Section 3.1 (`\label{3.1}`,
  lines 271–273).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

@[expose] public section

open Superalgebra LieSuperalgebra

section CliffordSuperalgebra

/-- Split hyperbolic quadratic form `Q(u, v) = ∑ i, u i * v i` of rank `2n` corresponding to the
Clifford superalgebra on `2n` odd generators `ξ_1, ..., ξ_n, ∂_1, ..., ∂_n`. -/
def hyperbolicQuadraticForm (R : Type*) [CommRing R] (n : ℕ) :
    QuadraticForm R ((Fin n → R) × (Fin n → R)) where
  toFun p := ∑ i : Fin n, p.1 i * p.2 i
  toFun_smul r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exists_companion' :=
    ⟨LinearMap.mk₂ R (fun p q ↦ ∑ i : Fin n, (p.1 i * q.2 i + q.1 i * p.2 i))
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring),
     fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.mk₂_apply,
       ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

@[simp, grind =]
theorem hyperbolicQuadraticForm_apply (R : Type*) [CommRing R] (n : ℕ)
    (p : (Fin n → R) × (Fin n → R)) :
    hyperbolicQuadraticForm R n p = ∑ i : Fin n, p.1 i * p.2 i := rfl

/-- Super-tensor index equivalence `(Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k) ⊕ Fin (2 * k)`
realizing `Mat(k | k) ⊗̂ Mat(1 | 1) ≃ Mat(2k | 2k)` by flipping parity on the second block. -/
def blockDoublingEquiv (k : ℕ) :
    (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k) ⊕ Fin (2 * k) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Fin.cast (by omega) (Fin.castAdd k i))
    | Sum.inl (Sum.inr j) => Sum.inr (Fin.cast (by omega) (Fin.castAdd k j))
    | Sum.inr (Sum.inl i) => Sum.inr (Fin.cast (by omega) (Fin.natAdd k i))
    | Sum.inr (Sum.inr j) => Sum.inl (Fin.cast (by omega) (Fin.natAdd k j))
  invFun
    | Sum.inl idx => if h : (idx : ℕ) < k then Sum.inl (Sum.inl ⟨idx, h⟩)
      else Sum.inr (Sum.inr ⟨idx - k, by omega⟩)
    | Sum.inr idx => if h : (idx : ℕ) < k then Sum.inl (Sum.inr ⟨idx, h⟩)
      else Sum.inr (Sum.inl ⟨idx - k, by omega⟩)
  left_inv x := by
    rcases x with (i | j) | (i | j) <;> simp [Nat.not_lt_of_le (Nat.le_add_left k _)]
  right_inv y := by
    rcases y with idx | idx <;> by_cases h : (idx : ℕ) < k
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]; omega
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]; omega

/-- Index equivalence `(Fin (2^m) ⊕ Fin (2^m)) ⊕ (Fin (2^m) ⊕ Fin (2^m)) ≃ Fin (2^{m+1}) ⊕ ...`. -/
def blockDoublingIndexEquiv (m : ℕ) :
    (Fin (2 ^ m) ⊕ Fin (2 ^ m)) ⊕ (Fin (2 ^ m) ⊕ Fin (2 ^ m)) ≃
      Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1)) :=
  (blockDoublingEquiv (2 ^ m)).trans (Equiv.sumCongr (finCongr (by ring)) (finCongr (by ring)))

/-- Block-doubling `R`-algebra equivalence to `Mat(2^{m+1} | 2^{m+1})`. -/
def blockDoublingAlgEquiv (R : Type*) [CommRing R] (m : ℕ) :
    Matrix ((Fin (2 ^ m) ⊕ Fin (2 ^ m)) ⊕ (Fin (2 ^ m) ⊕ Fin (2 ^ m)))
      ((Fin (2 ^ m) ⊕ Fin (2 ^ m)) ⊕ (Fin (2 ^ m) ⊕ Fin (2 ^ m))) R ≃ₐ[R]
      Matrix (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1)))
        (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1))) R :=
  Matrix.reindexAlgEquiv R R (blockDoublingIndexEquiv m)

/-- Grading involution `Γ = diag(1, -1)` on `Mat(k | k)`, which is even, involutive (`Γ^2 = 1`),
and anticommutes with all odd matrices in `Mat(k | k)`. -/
def superGradingInvolution (R : Type*) [CommRing R] (k : ℕ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := Matrix.fromBlocks 1 0 0 (-1)

theorem superGradingInvolution_sq (R : Type*) [CommRing R] (k : ℕ) :
    superGradingInvolution R k * superGradingInvolution R k = 1 := by
  simp [superGradingInvolution, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem superGradingInvolution_mul_odd (R : Type*) [CommRing R] (k : ℕ)
    {M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R} (hM : M ∈ matrixSuperGrading R k k 1) :
    superGradingInvolution R k * M = -(M * superGradingInvolution R k) := by
  ext i j; rcases i with i | i <;> rcases j with j | j
  · have h1 : M (Sum.inl i) (Sum.inl j) = 0 := hM _ _ (by simp)
    simp [superGradingInvolution, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h1]
  · simp [superGradingInvolution, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [superGradingInvolution, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · have h1 : M (Sum.inr i) (Sum.inr j) = 0 := hM _ _ (by simp)
    simp [superGradingInvolution, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h1]

/-- Recursive Jordan–Wigner Clifford generators `(ξ_i, ∂_i)` in `Mat(2^{n-1} | 2^{n-1})`. -/
def cliffordGenPair (R : Type*) [CommRing R] :
    (n : ℕ) → Fin n →
      Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
        (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R ×
      Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
        (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R
  | 0, i => Fin.elim0 i
  | 1, _ => (Matrix.single (Sum.inl 0) (Sum.inr 0) 1, Matrix.single (Sum.inr 0) (Sum.inl 0) 1)
  | m + 2, i =>
    let e := blockDoublingAlgEquiv R m
    Fin.lastCases
      (e (Matrix.fromBlocks 0 1 0 0), e (Matrix.fromBlocks 0 0 1 0))
      (fun j ↦ let p := cliffordGenPair R (m + 1) j
        (e (Matrix.fromBlocks p.1 0 0 (-p.1)), e (Matrix.fromBlocks p.2 0 0 (-p.2)))) i

/-- Each generator pair `(ξ_i, ∂_i)` in `Mat(2^{n-1} | 2^{n-1})` consists of odd square-zero
matrices satisfying the canonical Clifford anticommutation relations. -/
theorem cliffordGenPair_spec (R : Type*) [CommRing R] :
    ∀ (n : ℕ) (i : Fin n),
      (cliffordGenPair R n i).1 ∈ matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) 1 ∧
      (cliffordGenPair R n i).2 ∈ matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) 1 ∧
      (cliffordGenPair R n i).1 * (cliffordGenPair R n i).1 = 0 ∧
      (cliffordGenPair R n i).2 * (cliffordGenPair R n i).2 = 0 ∧
      (∀ j : Fin n,
        (cliffordGenPair R n i).1 * (cliffordGenPair R n j).1 +
          (cliffordGenPair R n j).1 * (cliffordGenPair R n i).1 = 0 ∧
        (cliffordGenPair R n i).2 * (cliffordGenPair R n j).2 +
          (cliffordGenPair R n j).2 * (cliffordGenPair R n i).2 = 0 ∧
        (cliffordGenPair R n i).1 * (cliffordGenPair R n j).2 +
          (cliffordGenPair R n j).2 * (cliffordGenPair R n i).1 = if i = j then 1 else 0)
  | 0, i => Fin.elim0 i
  | 1, i => by
    fin_cases i; dsimp only [cliffordGenPair]; refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_⟩
    · rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · fin_cases j; refine ⟨?_, ?_, ?_⟩ <;>
        · ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  | m + 2, i => by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hpar : ∀ a' b', matrixBlockParity (blockDoublingIndexEquiv m a')
          (blockDoublingIndexEquiv m b') =
        match a', b' with
        | Sum.inl x, Sum.inl y => matrixBlockParity x y
        | Sum.inl x, Sum.inr y => matrixBlockParity x y + 1
        | Sum.inr x, Sum.inl y => matrixBlockParity x y + 1
        | Sum.inr x, Sum.inr y => matrixBlockParity x y := fun a' b' ↦ by
      rcases a' with (x | x) | (x | x) <;> rcases b' with (y | y) | (y | y) <;>
        simp only [blockDoublingIndexEquiv, blockDoublingEquiv, Equiv.trans_apply,
          Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          matrixBlockParity_inl_inl, matrixBlockParity_inl_inr, matrixBlockParity_inr_inl,
          matrixBlockParity_inr_inr, zero_add, h11]
    have he_odd : ∀ {A B C D : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) R},
        A ∈ matrixSuperGrading R (2 ^ m) (2 ^ m) 1 → B ∈ matrixSuperGrading R (2 ^ m) (2 ^ m) 0 →
        C ∈ matrixSuperGrading R (2 ^ m) (2 ^ m) 0 → D ∈ matrixSuperGrading R (2 ^ m) (2 ^ m) 1 →
        blockDoublingAlgEquiv R m (Matrix.fromBlocks A B C D) ∈
          matrixSuperGrading R (2 ^ (m + 1)) (2 ^ (m + 1)) 1 := by
      intro A B C D hA hB hC hD a b hab
      obtain ⟨a', rfl⟩ := (blockDoublingIndexEquiv m).surjective a
      obtain ⟨b', rfl⟩ := (blockDoublingIndexEquiv m).surjective b
      have heval : blockDoublingAlgEquiv R m (Matrix.fromBlocks A B C D)
          (blockDoublingIndexEquiv m a') (blockDoublingIndexEquiv m b') =
          Matrix.fromBlocks A B C D a' b' := by
        simp [blockDoublingAlgEquiv, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
      rw [heval]; rw [hpar] at hab
      rcases a' with x | x <;> rcases b' with y | y
      · exact hA x y hab
      · exact hB x y fun h0 ↦ hab (by dsimp only; rw [h0]; decide)
      · exact hC x y fun h0 ↦ hab (by dsimp only; rw [h0]; decide)
      · exact hD x y hab
    have hone0 : (1 : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) R) ∈
        matrixSuperGrading R (2 ^ m) (2 ^ m) 0 := SetLike.GradedOne.one_mem
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_⟩
      · simpa [cliffordGenPair] using
          he_odd (Submodule.zero_mem _) hone0 (Submodule.zero_mem _) (Submodule.zero_mem _)
      · simpa [cliffordGenPair] using
          he_odd (Submodule.zero_mem _) (Submodule.zero_mem _) hone0 (Submodule.zero_mem _)
      · rw [cliffordGenPair, Fin.lastCases_last, ← map_mul]; simp [Matrix.fromBlocks_multiply]
      · rw [cliffordGenPair, Fin.lastCases_last, ← map_mul]; simp [Matrix.fromBlocks_multiply]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · refine ⟨?_, ?_, ?_⟩
          · rw [cliffordGenPair, Fin.lastCases_last, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply]
          · rw [cliffordGenPair, Fin.lastCases_last, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply]
          · rw [cliffordGenPair, Fin.lastCases_last, ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_one]
        · refine ⟨?_, ?_, ?_⟩
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_last, Fin.lastCases_castSucc,
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_last, Fin.lastCases_castSucc,
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_last, Fin.lastCases_castSucc,
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_ne_last j'),
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    · obtain ⟨h1, h2, hsq1, hsq2, hrel⟩ := cliffordGenPair_spec R (m + 1) i'
      refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_⟩
      · simpa [cliffordGenPair] using
          he_odd h1 (Submodule.zero_mem _) (Submodule.zero_mem _) (neg_mem h1)
      · simpa [cliffordGenPair] using
          he_odd h2 (Submodule.zero_mem _) (Submodule.zero_mem _) (neg_mem h2)
      · rw [cliffordGenPair, Fin.lastCases_castSucc, ← map_mul]
        simp [Matrix.fromBlocks_multiply, hsq1]
      · rw [cliffordGenPair, Fin.lastCases_castSucc, ← map_mul]
        simp [Matrix.fromBlocks_multiply, hsq2]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · refine ⟨?_, ?_, ?_⟩
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_castSucc, Fin.lastCases_last,
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_castSucc, Fin.lastCases_last,
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_castSucc, Fin.lastCases_last,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_ne_last i'),
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
        · obtain ⟨r1, r2, r3⟩ := hrel j'
          refine ⟨?_, ?_, ?_⟩
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, r1]
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
              ← map_mul, ← map_mul, ← map_add]
            simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, r2]
          · rw [cliffordGenPair, cliffordGenPair, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
              ← map_mul, ← map_mul, ← map_add]
            simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, mul_zero, zero_mul,
              add_zero, zero_add, neg_mul_neg, r3, Fin.castSucc_inj]
            split_ifs with hij
            · simp [Matrix.fromBlocks_one]
            · simp

/-- Canonical `R`-algebra homomorphism from the hyperbolic Clifford algebra `Cl(2n)` into
`Mat(2^{n-1} | 2^{n-1})`. -/
def cliffordHyperbolicHom (R : Type*) [CommRing R] (n : ℕ) :
    CliffordAlgebra (hyperbolicQuadraticForm R n) →ₐ[R]
      Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
        (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R :=
  let f : ((Fin n → R) × (Fin n → R)) →ₗ[R]
      Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
        (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R :=
    { toFun := fun p ↦ ∑ i : Fin n,
        (p.1 i • (cliffordGenPair R n i).1 + p.2 i • (cliffordGenPair R n i).2)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, smul_add, RingHom.id_apply] }
  CliffordAlgebra.lift (hyperbolicQuadraticForm R n)
    ⟨f, fun p ↦ by
       set f : Fin n → Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
           (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R := fun i ↦
         p.1 i • (cliffordGenPair R n i).1 + p.2 i • (cliffordGenPair R n i).2
       have hdiag : ∀ i : Fin n, f i * f i = algebraMap R _ (p.1 i * p.2 i) := by
         intro i; obtain ⟨_, _, hsq1, hsq2, hrel⟩ := cliffordGenPair_spec R n i
         obtain ⟨_, _, r3⟩ := hrel i; simp only [↓reduceIte] at r3
         have h21 : (cliffordGenPair R n i).2 * (cliffordGenPair R n i).1 =
             1 - (cliffordGenPair R n i).1 * (cliffordGenPair R n i).2 := eq_sub_of_add_eq' r3
         rw [Algebra.algebraMap_eq_smul_one]
         simp only [f, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hsq1, hsq2,
           h21, smul_zero, zero_add, add_zero, smul_sub]
         rw [mul_comm (p.2 i) (p.1 i)]; abel
       have hoff : ∀ i j : Fin n, i ≠ j → f i * f j + f j * f i = 0 := by
         intro i j hij
         obtain ⟨_, _, _, _, hrel⟩ := cliffordGenPair_spec R n i; obtain ⟨r1, r2, r3⟩ := hrel j
         obtain ⟨_, _, _, _, hrel'⟩ := cliffordGenPair_spec R n j; obtain ⟨_, _, r3'⟩ := hrel' i
         have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte] at r3 r3'
         have h11 : (cliffordGenPair R n j).1 * (cliffordGenPair R n i).1 =
             -((cliffordGenPair R n i).1 * (cliffordGenPair R n j).1) :=
           eq_neg_of_add_eq_zero_right r1
         have h22 : (cliffordGenPair R n j).2 * (cliffordGenPair R n i).2 =
             -((cliffordGenPair R n i).2 * (cliffordGenPair R n j).2) :=
           eq_neg_of_add_eq_zero_right r2
         have h12 : (cliffordGenPair R n j).2 * (cliffordGenPair R n i).1 =
             -((cliffordGenPair R n i).1 * (cliffordGenPair R n j).2) :=
           eq_neg_of_add_eq_zero_right r3
         have h21 : (cliffordGenPair R n j).1 * (cliffordGenPair R n i).2 =
             -((cliffordGenPair R n i).2 * (cliffordGenPair R n j).1) :=
           eq_neg_of_add_eq_zero_left r3'
         simp only [f, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
           h11, h22, h12, h21, smul_neg, mul_comm (p.1 j) (p.1 i), mul_comm (p.2 j) (p.2 i),
           mul_comm (p.2 j) (p.1 i), mul_comm (p.1 j) (p.2 i)]; abel
       change (∑ i : Fin n, f i) * (∑ j : Fin n, f j) =
         algebraMap R _ (∑ i : Fin n, p.1 i * p.2 i)
       rw [Finset.sum_mul_sum, map_sum]
       have hsplit : ∑ i : Fin n, ∑ j : Fin n, f i * f j = ∑ i : Fin n, f i * f i +
           ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n ↦ q.1 ≠ q.2),
             f q.1 * f q.2 := by
         rw [← Finset.sum_product',
           ← Finset.sum_filter_add_sum_filter_not _ (fun q : Fin n × Fin n ↦ q.1 = q.2)]
         congr 1; symm
         refine Finset.sum_nbij (fun i : Fin n ↦ (i, i))
           (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
           (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_ (fun _ _ ↦ rfl)
         rintro ⟨i, j⟩ hq; rcases Finset.mem_filter.mp hq with ⟨_, rfl : i = j⟩
         exact ⟨i, Finset.mem_univ _, rfl⟩
       have hoff_zero :
           ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n ↦ q.1 ≠ q.2),
             f q.1 * f q.2 = 0 := by
         set S := (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n ↦ q.1 ≠ q.2)
         have hinv : ∀ q ∈ S, (q.2, q.1) ∈ S := fun q hq ↦
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm (Finset.mem_filter.mp hq).2⟩
         rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Fin n × Fin n ↦ q.1 < q.2)]
         have hswap : ∑ q ∈ S.filter (fun q : Fin n × Fin n ↦ ¬ q.1 < q.2), f q.1 * f q.2 =
             ∑ q ∈ S.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), f q.2 * f q.1 := by
           refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
             (fun q hq ↦ by
               rcases Finset.mem_filter.mp hq with ⟨hqS, hnot⟩
               exact Finset.mem_filter.mpr ⟨hinv q hqS,
                 lt_of_le_of_ne (not_lt.mp hnot) (Finset.mem_filter.mp hqS).2.symm⟩)
             (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
             (fun q hq ↦ by
               rcases Finset.mem_filter.mp hq with ⟨hqS, hlt⟩
               exact ⟨(q.2, q.1), Finset.mem_filter.mpr
                 ⟨hinv q hqS, not_lt.mpr (le_of_lt hlt)⟩, rfl⟩)
             (fun _ _ ↦ rfl)
         rw [hswap, ← Finset.sum_add_distrib]
         exact Finset.sum_eq_zero fun q hq ↦
           hoff q.1 q.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
       rw [hsplit, hoff_zero, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ hdiag i⟩

private lemma cliffordHyperbolicHom_ι_mem_odd (R : Type*) [CommRing R] (n : ℕ)
    (p : (Fin n → R) × (Fin n → R)) :
    cliffordHyperbolicHom R n (CliffordAlgebra.ι (hyperbolicQuadraticForm R n) p) ∈
      matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) 1 := by
  rw [cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact Submodule.sum_mem _ fun i _ ↦ add_mem
    (Submodule.smul_mem _ _ (cliffordGenPair_spec R n i).1)
    (Submodule.smul_mem _ _ (cliffordGenPair_spec R n i).2.1)

/-- `cliffordHyperbolicHom R n` maps `CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n) d` into
`matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) d`. -/
theorem cliffordHyperbolicHom_mem_grading (R : Type*) [CommRing R] (n : ℕ) (d : ZMod 2)
    {x : CliffordAlgebra (hyperbolicQuadraticForm R n)}
    (hx : x ∈ CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n) d) :
    cliffordHyperbolicHom R n x ∈ matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) d := by
  let Q := hyperbolicQuadraticForm R n
  refine CliffordAlgebra.evenOdd_induction Q d
    (fun v hv ↦ ?_) (fun _ _ _ _ ihx ihy ↦ ?_) (fun m₁ m₂ _ _ ihx ↦ ?_) x hx
  · rcases eq_zero_or_eq_one d with rfl | rfl
    · rw [ZMod.val_zero, pow_zero] at hv
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
      rw [AlgHom.commutes]
      exact SetLike.algebraMap_mem_graded _ r
    · rw [ZMod.val_one, pow_one] at hv
      obtain ⟨p, rfl⟩ := hv
      exact cliffordHyperbolicHom_ι_mem_odd R n p
  · rw [map_add]
    exact add_mem ihx ihy
  · rw [map_mul, map_mul]
    have h12 : cliffordHyperbolicHom R n (CliffordAlgebra.ι _ m₁) *
        cliffordHyperbolicHom R n (CliffordAlgebra.ι _ m₂) ∈
        matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) 0 := by
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      exact SetLike.mul_mem_graded
        (cliffordHyperbolicHom_ι_mem_odd R n m₁) (cliffordHyperbolicHom_ι_mem_odd R n m₂)
    rw [← zero_add d]
    exact SetLike.mul_mem_graded h12 ihx

/-- Isometric `R`-algebra embedding `Cl(2(m+1)) →ₐ[R] Cl(2(m+2))` along the first `m+1` pairs. -/
def hyperbolicEmbed (R : Type*) [CommRing R] (m : ℕ) :
    CliffordAlgebra (hyperbolicQuadraticForm R (m + 1)) →ₐ[R]
      CliffordAlgebra (hyperbolicQuadraticForm R (m + 2)) :=
  CliffordAlgebra.map
    { toFun := fun p ↦ (Fin.lastCases 0 p.1, Fin.lastCases 0 p.2)
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i)
        (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i)
        (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i)
      map_app' := fun _ ↦ by
        simp only [hyperbolicQuadraticForm_apply, Fin.sum_univ_castSucc,
          Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero] }

private lemma hyperbolicEmbed_ι (R : Type*) [CommRing R] (m : ℕ)
    (p : (Fin (m + 1) → R) × (Fin (m + 1) → R)) :
    hyperbolicEmbed R m (CliffordAlgebra.ι (hyperbolicQuadraticForm R (m + 1)) p) =
      CliffordAlgebra.ι (hyperbolicQuadraticForm R (m + 2))
        (Fin.lastCases 0 p.1, Fin.lastCases 0 p.2) :=
  CliffordAlgebra.map_apply_ι _ p

private lemma sum_fromBlocks_neg {R ι α : Type*} [Ring R] (s : Finset ι)
    (g : ι → Matrix α α R) :
    ∑ j ∈ s, Matrix.fromBlocks (g j) 0 0 (-g j) =
      Matrix.fromBlocks (∑ j ∈ s, g j) 0 0 (-∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.fromBlocks_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, neg_add, Matrix.fromBlocks_add, add_zero]

/-- Block parity involution `M₀ - M₁` on `Mat(k | k)`. -/
def matrixParityTwist (R : Type*) [CommRing R] (k : ℕ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R →ₗ[R]
      Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
  matrixBlockProj R k k 0 - matrixBlockProj R k k 1

/-- Last odd generator `ξ_{m+2}` in `Cl(2(m+2))`. -/
def hyperbolicLastX (R : Type*) [CommRing R] (m : ℕ) :
    CliffordAlgebra (hyperbolicQuadraticForm R (m + 2)) :=
  CliffordAlgebra.ι _ (Fin.lastCases 1 (fun _ ↦ 0), fun _ ↦ 0)

/-- Last odd dual generator `∂_{m+2}` in `Cl(2(m+2))`. -/
def hyperbolicLastY (R : Type*) [CommRing R] (m : ℕ) :
    CliffordAlgebra (hyperbolicQuadraticForm R (m + 2)) :=
  CliffordAlgebra.ι _ (fun _ ↦ 0, Fin.lastCases 1 (fun _ ↦ 0))

/-- Inductive linear inverse `Mat(2^{n-1} | 2^{n-1}) →ₗ[R] Cl(2n)` (`n ≥ 1`). -/
def cliffordHyperbolicInv :
    (n : ℕ) → (R : Type*) → [CommRing R] →
      Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
        (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R →ₗ[R]
        CliffordAlgebra (hyperbolicQuadraticForm R n)
  | 0, _, _ => 0
  | 1, R, _ =>
    let Q := hyperbolicQuadraticForm R 1
    let ξ : CliffordAlgebra Q := CliffordAlgebra.ι Q (fun _ ↦ 1, fun _ ↦ 0)
    let η : CliffordAlgebra Q := CliffordAlgebra.ι Q (fun _ ↦ 0, fun _ ↦ 1)
    { toFun := fun M ↦
        algebraMap R _ (M (Sum.inl 0) (Sum.inl 0)) * (ξ * η) +
        algebraMap R _ (M (Sum.inl 0) (Sum.inr 0)) * ξ +
        algebraMap R _ (M (Sum.inr 0) (Sum.inl 0)) * η +
        algebraMap R _ (M (Sum.inr 0) (Sum.inr 0)) * (η * ξ)
      map_add' := fun M N ↦ by simp only [Matrix.add_apply, map_add, add_mul]; abel
      map_smul' := fun r M ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          mul_assoc, mul_add] }
  | m + 2, R, _ =>
    let k := 2 ^ m
    let emb := hyperbolicEmbed R m
    let ψn := cliffordHyperbolicInv (m + 1) R
    let xn := hyperbolicLastX R m
    let yn := hyperbolicLastY R m
    let eInv := (blockDoublingAlgEquiv R m).symm.toLinearMap
    let twist := matrixParityTwist R k
    { toFun := fun M ↦
        (xn * yn) * emb (ψn (Matrix.toBlocks₁₁ (eInv M))) +
        emb (ψn (Matrix.toBlocks₁₂ (eInv M))) * xn +
        yn * emb (ψn (Matrix.toBlocks₂₁ (eInv M))) +
        emb (ψn (twist (Matrix.toBlocks₂₂ (eInv M)))) * (yn * xn)
      map_add' := fun M N ↦ by
        rw [map_add eInv]
        change (xn * yn) * emb (ψn ((eInv M).toBlocks₁₁ + (eInv N).toBlocks₁₁)) +
          emb (ψn ((eInv M).toBlocks₁₂ + (eInv N).toBlocks₁₂)) * xn +
          yn * emb (ψn ((eInv M).toBlocks₂₁ + (eInv N).toBlocks₂₁)) +
          emb (ψn (twist ((eInv M).toBlocks₂₂ + (eInv N).toBlocks₂₂))) * (yn * xn) = _
        simp only [map_add, mul_add, add_mul]
        abel
      map_smul' := fun r M ↦ by
        rw [map_smul eInv, RingHom.id_apply]
        change (xn * yn) * emb (ψn (r • (eInv M).toBlocks₁₁)) +
          emb (ψn (r • (eInv M).toBlocks₁₂)) * xn +
          yn * emb (ψn (r • (eInv M).toBlocks₂₁)) +
          emb (ψn (twist (r • (eInv M).toBlocks₂₂))) * (yn * xn) = _
        simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add] }

private lemma cliffordHyperbolicInv_fromBlocks (R : Type*) [CommRing R] (m : ℕ)
    (B₁₁ B₁₂ B₂₁ B₂₂ :
      Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) R) :
    cliffordHyperbolicInv (m + 2) R
      (blockDoublingAlgEquiv R m (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)) =
    (hyperbolicLastX R m * hyperbolicLastY R m) *
      hyperbolicEmbed R m (cliffordHyperbolicInv (m + 1) R B₁₁) +
    hyperbolicEmbed R m (cliffordHyperbolicInv (m + 1) R B₁₂) * hyperbolicLastX R m +
    hyperbolicLastY R m * hyperbolicEmbed R m (cliffordHyperbolicInv (m + 1) R B₂₁) +
    hyperbolicEmbed R m (cliffordHyperbolicInv (m + 1) R
      (matrixParityTwist R (2 ^ m) B₂₂)) *
      (hyperbolicLastY R m * hyperbolicLastX R m) := by
  simp only [cliffordHyperbolicInv, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_apply_apply, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]

private lemma linearMap_add_smul3_eq {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (r s : R) {a b c : M} {x y z : N}
    (ha : f a = x) (hb : f b = y) (hc : f c = z) :
    f (a + r • b + s • c) = x + r • y + s • z := by
  simp only [map_add, map_smul, ha, hb, hc]

private lemma mul_add_smul3 {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (w : A) (r s : R) (a b c : A) :
    w * (a + r • b + s • c) = w * a + r • (w * b) + s • (w * c) := by
  simp only [mul_add, mul_smul_comm]

private lemma clifford_ι_act_step {R M Cl : Type*} [CommRing R] [Ring M] [Algebra R M]
    [Ring Cl] [Algebra R Cl] (ψ : M →ₗ[R] Cl) (φ : Cl →ₐ[R] M)
    (A₁ A₂ A₃ m0 : M) (b0 x0 y0 ιp : Cl) (r s : R)
    (hp : ιp = b0 + r • x0 + s • y0)
    (him : φ ιp = A₁ + r • A₂ + s • A₃)
    (ha1 : ψ (m0 * A₁) = ψ m0 * b0)
    (ha2 : ψ (m0 * A₂) = ψ m0 * x0)
    (ha3 : ψ (m0 * A₃) = ψ m0 * y0) :
    ψ (m0 * φ ιp) = ψ m0 * ιp := by
  rw [him, mul_add_smul3 m0 r s A₁ A₂ A₃, linearMap_add_smul3_eq ψ r s ha1 ha2 ha3,
    ← mul_add_smul3 (ψ m0) r s b0 x0 y0, ← hp]

private lemma matrixParityTwist_one (R : Type*) [CommRing R] (k : ℕ) :
    matrixParityTwist R k 1 = 1 := by
  ext (i | i) (j | j) <;> simp [matrixParityTwist]

private lemma matrixParityTwist_twist (R : Type*) [CommRing R] (k : ℕ)
    (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) :
    matrixParityTwist R k (matrixParityTwist R k A) = A := by
  ext (i | i) (j | j) <;> simp [matrixParityTwist]

private lemma matrixParityTwist_conj (R : Type*) [CommRing R] (k : ℕ)
    (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) :
    superGradingInvolution R k * A * superGradingInvolution R k = matrixParityTwist R k A := by
  ext (i | i) (j | j) <;>
    simp [matrixParityTwist, superGradingInvolution, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]

private lemma matrixParityTwist_mul (R : Type*) [CommRing R] (k : ℕ)
    (A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) :
    matrixParityTwist R k (A * B) = matrixParityTwist R k A * matrixParityTwist R k B := by
  have hΓsq := superGradingInvolution_sq R k
  rw [← matrixParityTwist_conj, ← matrixParityTwist_conj, ← matrixParityTwist_conj]
  calc superGradingInvolution R k * (A * B) * superGradingInvolution R k
      = superGradingInvolution R k * A *
          ((superGradingInvolution R k * superGradingInvolution R k) * B) *
          superGradingInvolution R k := by rw [hΓsq, one_mul]; simp only [mul_assoc]
    _ = (superGradingInvolution R k * A * superGradingInvolution R k) *
          (superGradingInvolution R k * B * superGradingInvolution R k) := by
          simp only [mul_assoc]

private lemma cliffordHyperbolicInv_involute (R : Type*) [CommRing R] (m : ℕ)
    (hleft_n : ∀ x, cliffordHyperbolicInv (m + 1) R (cliffordHyperbolicHom R (m + 1) x) = x)
    (hright_n : ∀ M, cliffordHyperbolicHom R (m + 1) (cliffordHyperbolicInv (m + 1) R M) = M)
    (A : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) R) :
    CliffordAlgebra.involute (cliffordHyperbolicInv (m + 1) R A) =
      cliffordHyperbolicInv (m + 1) R (matrixParityTwist R (2 ^ m) A) := by
  let ψn : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) R →ₗ[R]
      CliffordAlgebra (hyperbolicQuadraticForm R (m + 1)) := cliffordHyperbolicInv (m + 1) R
  let φn : CliffordAlgebra (hyperbolicQuadraticForm R (m + 1)) →ₐ[R]
      Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) R :=
    cliffordHyperbolicHom R (m + 1)
  have hone_n : ψn 1 = 1 := by rw [← map_one φn]; exact hleft_n 1
  have hψn_mul : ∀ X Y : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) R,
      ψn (X * Y) = ψn X * ψn Y := fun X Y ↦ by
    rw [← hleft_n (ψn X * ψn Y), map_mul φn, hright_n, hright_n]
  have hinv : ∀ y : CliffordAlgebra (hyperbolicQuadraticForm R (m + 1)),
      CliffordAlgebra.involute y = ψn (matrixParityTwist R (2 ^ m) (φn y)) := by
    intro y; induction y using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, map_smul, matrixParityTwist_one, map_smul, hone_n]
    | ι p =>
      have hodd : φn (CliffordAlgebra.ι (hyperbolicQuadraticForm R (m + 1)) p) ∈
          matrixSuperGrading R (2 ^ m) (2 ^ m) 1 := cliffordHyperbolicHom_ι_mem_odd R (m + 1) p
      rw [CliffordAlgebra.involute_ι, ← matrixParityTwist_conj,
        superGradingInvolution_mul_odd R (2 ^ m) hodd, neg_mul, mul_assoc,
        superGradingInvolution_sq, mul_one, map_neg, hleft_n]
    | mul a b iha ihb =>
      rw [map_mul, iha, ihb, map_mul, matrixParityTwist_mul, hψn_mul]
    | add a b iha ihb =>
      rw [map_add, iha, ihb, map_add, map_add, map_add]
  change CliffordAlgebra.involute (ψn A) = ψn (matrixParityTwist R (2 ^ m) A)
  rw [hinv, hright_n]

private lemma cliffordHyperbolicHom_embed (R : Type*) [CommRing R] (m : ℕ)
    (y : CliffordAlgebra (hyperbolicQuadraticForm R (m + 1))) :
    cliffordHyperbolicHom R (m + 2) (hyperbolicEmbed R m y) =
      blockDoublingAlgEquiv R m (Matrix.fromBlocks (cliffordHyperbolicHom R (m + 1) y) 0 0
        (cliffordHyperbolicHom R (m + 1) (CliffordAlgebra.involute y))) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← map_one (blockDoublingAlgEquiv R m), ← map_smul (blockDoublingAlgEquiv R m),
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  | ι p =>
    rw [hyperbolicEmbed_ι, cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply,
      CliffordAlgebra.involute_ι, map_neg, cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, zero_smul, add_zero, Fin.lastCases_castSucc,
      cliffordGenPair, ← map_smul, ← map_add, ← map_sum]
    congr 1
    have hterm : ∀ j : Fin (m + 1),
        p.1 j • Matrix.fromBlocks (cliffordGenPair R (m + 1) j).1 0 0
            (-(cliffordGenPair R (m + 1) j).1) +
          p.2 j • Matrix.fromBlocks (cliffordGenPair R (m + 1) j).2 0 0
            (-(cliffordGenPair R (m + 1) j).2) =
        Matrix.fromBlocks (p.1 j • (cliffordGenPair R (m + 1) j).1 +
            p.2 j • (cliffordGenPair R (m + 1) j).2) 0 0
          (-(p.1 j • (cliffordGenPair R (m + 1) j).1 +
            p.2 j • (cliffordGenPair R (m + 1) j).2)) := fun j ↦ by
      ext (u | u) (v | v)
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]; abel
    simp only [hterm]; exact sum_fromBlocks_neg Finset.univ _
  | mul a b iha ihb =>
    rw [map_mul, map_mul, iha, ihb, map_mul, map_mul, ← map_mul, Matrix.fromBlocks_multiply]
    simp
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb, ← map_add (blockDoublingAlgEquiv R m), Matrix.fromBlocks_add,
      add_zero, ← map_add (cliffordHyperbolicHom R (m + 1)),
      ← map_add (cliffordHyperbolicHom R (m + 1)), ← map_add CliffordAlgebra.involute]

private lemma cliffordHyperbolicHom_lastX (R : Type*) [CommRing R] (m : ℕ) :
    cliffordHyperbolicHom R (m + 2) (hyperbolicLastX R m) =
      blockDoublingAlgEquiv R m (Matrix.fromBlocks 0 1 0 0) := by
  dsimp only [hyperbolicLastX]; rw [cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply]
  simp [Fin.sum_univ_castSucc, cliffordGenPair]

private lemma cliffordHyperbolicHom_lastY (R : Type*) [CommRing R] (m : ℕ) :
    cliffordHyperbolicHom R (m + 2) (hyperbolicLastY R m) =
      blockDoublingAlgEquiv R m (Matrix.fromBlocks 0 0 1 0) := by
  dsimp only [hyperbolicLastY]; rw [cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply]
  simp [Fin.sum_univ_castSucc, cliffordGenPair]

private lemma cliffordHyperbolicInv_base (R : Type*) [CommRing R] :
    (∀ x, cliffordHyperbolicInv 1 R (cliffordHyperbolicHom R 1 x) = x) ∧
    (∀ M, cliffordHyperbolicHom R 1 (cliffordHyperbolicInv 1 R M) = M) := by
  let Q := hyperbolicQuadraticForm R 1
  let ξ : CliffordAlgebra Q := CliffordAlgebra.ι Q (fun _ ↦ 1, fun _ ↦ 0)
  let η : CliffordAlgebra Q := CliffordAlgebra.ι Q (fun _ ↦ 0, fun _ ↦ 1)
  have hξ2 : ξ * ξ = 0 := by rw [CliffordAlgebra.ι_sq_scalar]; simp [Q]
  have hη2 : η * η = 0 := by rw [CliffordAlgebra.ι_sq_scalar]; simp [Q]
  have hcar : ξ * η + η * ξ = 1 := by
    rw [CliffordAlgebra.ι_mul_ι_add_swap]; simp [Q, QuadraticMap.polar]
  have hηξ : η * ξ = 1 - ξ * η := eq_sub_of_add_eq' hcar
  have hone : cliffordHyperbolicInv 1 R 1 = 1 := by
    simpa [cliffordHyperbolicInv, ξ, η] using hcar
  have hact_ξ : ∀ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R, cliffordHyperbolicInv 1 R
      (M * Matrix.single (Sum.inl 0) (Sum.inr 0) 1) = cliffordHyperbolicInv 1 R M * ξ := by
    intro M
    have h1 : ξ * (η * ξ) = ξ := by
      calc ξ * (η * ξ) = ξ * (1 - ξ * η) := by rw [hηξ]
        _ = ξ - (ξ * ξ) * η := by noncomm_ring
        _ = ξ := by rw [hξ2, zero_mul, sub_zero]
    simp only [cliffordHyperbolicInv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.single_apply, Sum.inl.injEq,
      reduceCtorEq, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero,
      zero_add, map_zero, zero_mul, add_mul]
    change algebraMap R _ (M (Sum.inl 0) (Sum.inl 0)) * ξ +
        algebraMap R _ (M (Sum.inr 0) (Sum.inl 0)) * (η * ξ) =
        algebraMap R _ (M (Sum.inl 0) (Sum.inl 0)) * (ξ * η) * ξ +
        algebraMap R _ (M (Sum.inl 0) (Sum.inr 0)) * ξ * ξ +
        algebraMap R _ (M (Sum.inr 0) (Sum.inl 0)) * η * ξ +
        algebraMap R _ (M (Sum.inr 0) (Sum.inr 0)) * (η * ξ) * ξ
    simp only [mul_assoc, h1, hξ2, mul_zero, add_zero]
  have hact_η : ∀ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R, cliffordHyperbolicInv 1 R
      (M * Matrix.single (Sum.inr 0) (Sum.inl 0) 1) = cliffordHyperbolicInv 1 R M * η := by
    intro M
    have h1 : η * (ξ * η) = η := by
      calc η * (ξ * η) = (1 - ξ * η) * η := by rw [← mul_assoc, hηξ]
        _ = η - ξ * (η * η) := by noncomm_ring
        _ = η := by rw [hη2, mul_zero, sub_zero]
    simp only [cliffordHyperbolicInv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.single_apply, Sum.inr.injEq,
      reduceCtorEq, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero,
      zero_add, map_zero, zero_mul, add_mul]
    change algebraMap R _ (M (Sum.inl 0) (Sum.inr 0)) * (ξ * η) +
        algebraMap R _ (M (Sum.inr 0) (Sum.inr 0)) * η =
        algebraMap R _ (M (Sum.inl 0) (Sum.inl 0)) * (ξ * η) * η +
        algebraMap R _ (M (Sum.inl 0) (Sum.inr 0)) * ξ * η +
        algebraMap R _ (M (Sum.inr 0) (Sum.inl 0)) * η * η +
        algebraMap R _ (M (Sum.inr 0) (Sum.inr 0)) * (η * ξ) * η
    simp only [mul_assoc, h1, hη2, mul_zero, add_zero, zero_add]
  have hact : ∀ b : CliffordAlgebra Q, ∀ M,
      cliffordHyperbolicInv 1 R (M * cliffordHyperbolicHom R 1 b) =
        cliffordHyperbolicInv 1 R M * b := by
    intro b; induction b using CliffordAlgebra.induction with
    | algebraMap r =>
      intro M
      rw [AlgHom.commutes, ← Algebra.commutes r M, ← Algebra.smul_def, map_smul,
        Algebra.smul_def, Algebra.commutes]
    | ι p =>
      intro M
      have him : cliffordHyperbolicHom R 1 (CliffordAlgebra.ι Q p) =
          p.1 0 • Matrix.single (Sum.inl 0) (Sum.inr 0) 1 +
          p.2 0 • Matrix.single (Sum.inr 0) (Sum.inl 0) 1 := by
        dsimp only [Q]; rw [cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply]
        simp [cliffordGenPair]
      have hp : CliffordAlgebra.ι Q p = p.1 0 • ξ + p.2 0 • η := by
        have hvec : p = p.1 0 • (fun _ ↦ 1, fun _ ↦ 0) + p.2 0 • (fun _ ↦ 0, fun _ ↦ 1) := by
          ext i <;> fin_cases i <;> simp
        conv_lhs => rw [hvec, map_add, map_smul, map_smul]
      rw [him, mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul, hact_ξ,
        hact_η, hp, mul_add, mul_smul_comm, mul_smul_comm]
    | mul a b iha ihb =>
      intro M; rw [map_mul (cliffordHyperbolicHom R 1), ← mul_assoc, ihb, iha, mul_assoc]
    | add a b iha ihb =>
      intro M; rw [map_add, mul_add, map_add, iha, ihb, mul_add]
  refine ⟨fun x ↦ by simpa [hone] using hact x 1, fun M ↦ ?_⟩
  simp only [cliffordHyperbolicInv, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul,
    AlgHom.commutes]
  have hξim : cliffordHyperbolicHom R 1 ξ = Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inr 0) 1 := by
    dsimp only [ξ, Q]; rw [cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply]
    simp [cliffordGenPair]
  have hηim : cliffordHyperbolicHom R 1 η = Matrix.single (Sum.inr (0 : Fin 1)) (Sum.inl 0) 1 := by
    dsimp only [η, Q]; rw [cliffordHyperbolicHom, CliffordAlgebra.lift_ι_apply]
    simp [cliffordGenPair]
  rw [hξim, hηim]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.algebraMap_eq_diagonal, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma cliffordHyperbolicInv_succ_left (R : Type*) [CommRing R] (m : ℕ)
    (hleft_n : ∀ x, cliffordHyperbolicInv (m + 1) R (cliffordHyperbolicHom R (m + 1) x) = x)
    (hright_n : ∀ M, cliffordHyperbolicHom R (m + 1) (cliffordHyperbolicInv (m + 1) R M) = M)
    (x : CliffordAlgebra (hyperbolicQuadraticForm R (m + 2))) :
    cliffordHyperbolicInv (m + 2) R (cliffordHyperbolicHom R (m + 2) x) = x := by
  let k := 2 ^ m
  let Qn := hyperbolicQuadraticForm R (m + 1)
  let Qn1 := hyperbolicQuadraticForm R (m + 2)
  let e := blockDoublingAlgEquiv R m
  let emb := hyperbolicEmbed R m
  let ψn := cliffordHyperbolicInv (m + 1) R
  let φn := cliffordHyperbolicHom R (m + 1)
  let xn := hyperbolicLastX R m
  let yn := hyperbolicLastY R m
  let twist := matrixParityTwist R k
  have hxn2 : xn * xn = 0 := by
    dsimp only [xn, hyperbolicLastX]; rw [CliffordAlgebra.ι_sq_scalar]; simp
  have hyn2 : yn * yn = 0 := by
    dsimp only [yn, hyperbolicLastY]; rw [CliffordAlgebra.ι_sq_scalar]; simp
  have hcar_n : xn * yn + yn * xn = 1 := by
    dsimp only [xn, yn, hyperbolicLastX, hyperbolicLastY]
    rw [CliffordAlgebra.ι_mul_ι_add_swap]; simp [QuadraticMap.polar, Fin.sum_univ_castSucc]
  have hyn_xn : yn * xn = 1 - xn * yn := eq_sub_of_add_eq' hcar_n
  have hone_n : ψn 1 = 1 := by rw [← map_one φn]; exact hleft_n 1
  have hψn_mul : ∀ A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R,
      ψn (A * B) = ψn A * ψn B := fun A B ↦ by
    rw [← hleft_n (ψn A * ψn B), map_mul φn, hright_n, hright_n]
  have hanticomm_x :
      ∀ y : CliffordAlgebra Qn, emb y * xn = xn * emb (CliffordAlgebra.involute y) := by
    intro y; induction y using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
    | ι p =>
      dsimp only [emb, Qn, xn, hyperbolicLastX]
      rw [CliffordAlgebra.involute_ι, map_neg, hyperbolicEmbed_ι, mul_neg]
      exact CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
        (by simp [QuadraticMap.IsOrtho, Fin.sum_univ_castSucc])
    | mul a b iha ihb =>
      rw [map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc, map_mul, map_mul]
    | add a b iha ihb => rw [map_add, add_mul, iha, ihb, ← mul_add, ← map_add, ← map_add]
  have hanticomm_y :
      ∀ y : CliffordAlgebra Qn, emb y * yn = yn * emb (CliffordAlgebra.involute y) := by
    intro y; induction y using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
    | ι p =>
      dsimp only [emb, Qn, yn, hyperbolicLastY]
      rw [CliffordAlgebra.involute_ι, map_neg, hyperbolicEmbed_ι, mul_neg]
      exact CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
        (by simp [QuadraticMap.IsOrtho, Fin.sum_univ_castSucc])
    | mul a b iha ihb =>
      rw [map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc, map_mul, map_mul]
    | add a b iha ihb => rw [map_add, add_mul, iha, ihb, ← mul_add, ← map_add, ← map_add]
  have hcomm_xy : ∀ y : CliffordAlgebra Qn, emb y * (xn * yn) = (xn * yn) * emb y := fun y ↦ by
    rw [← mul_assoc, hanticomm_x, mul_assoc xn, hanticomm_y, CliffordAlgebra.involute_involute,
      ← mul_assoc]
  have hcomm_yx : ∀ y : CliffordAlgebra Qn, emb y * (yn * xn) = (yn * xn) * emb y := fun y ↦ by
    rw [← mul_assoc, hanticomm_y, mul_assoc yn, hanticomm_x, CliffordAlgebra.involute_involute,
      ← mul_assoc]
  let ψm : Matrix (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1)))
      (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1))) R →ₗ[R] CliffordAlgebra Qn1 :=
    cliffordHyperbolicInv (m + 2) R
  let φm : CliffordAlgebra Qn1 →ₐ[R]
      Matrix (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1)))
        (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1))) R :=
    cliffordHyperbolicHom R (m + 2)
  have hone : ψm 1 = 1 := by
    have h1 : (1 : Matrix (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1)))
        (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1))) R) = e (Matrix.fromBlocks 1 0 0 1) := by
      rw [Matrix.fromBlocks_one, map_one]
    change cliffordHyperbolicInv (m + 2) R 1 = 1
    rw [h1, cliffordHyperbolicInv_fromBlocks]
    dsimp only [xn, yn, emb, ψn, twist, k] at hone_n hcar_n ⊢
    simp only [hone_n, matrixParityTwist_one, map_one, map_zero, mul_one, one_mul, mul_zero,
      zero_mul, add_zero]
    exact hcar_n
  have hact_xn : ∀ M, ψm (M * e (Matrix.fromBlocks 0 1 0 0)) = ψm M * xn := by
    intro M; obtain ⟨B, rfl⟩ := e.surjective M
    change cliffordHyperbolicInv (m + 2) R (e B * e (Matrix.fromBlocks 0 1 0 0)) =
      cliffordHyperbolicInv (m + 2) R (e B) * xn
    rw [← Matrix.fromBlocks_toBlocks B, ← map_mul e, Matrix.fromBlocks_multiply]
    simp only [e, mul_zero, mul_one, add_zero, zero_add, cliffordHyperbolicInv_fromBlocks,
      map_zero, add_mul]
    have h1 : ((xn * yn) * emb (ψn B.toBlocks₁₁)) * xn = emb (ψn B.toBlocks₁₁) * xn := by
      have hxyx : (xn * yn) * xn = xn := by
        calc (xn * yn) * xn = xn * (1 - xn * yn) := by rw [mul_assoc, hyn_xn]
          _ = xn - (xn * xn) * yn := by noncomm_ring
          _ = xn := by rw [hxn2, zero_mul, sub_zero]
      rw [mul_assoc (xn * yn), hanticomm_x, ← mul_assoc, hxyx, ← hanticomm_x]
    have h2 : (emb (ψn B.toBlocks₁₂) * xn) * xn = 0 := by rw [mul_assoc, hxn2, mul_zero]
    have h3 : (yn * emb (ψn B.toBlocks₂₁)) * xn =
        emb (ψn (twist B.toBlocks₂₁)) * (yn * xn) := by
      rw [mul_assoc, hanticomm_x, cliffordHyperbolicInv_involute R m hleft_n hright_n,
        ← mul_assoc, ← hcomm_yx]
    have h4 : (emb (ψn (twist B.toBlocks₂₂)) * (yn * xn)) * xn = 0 := by
      rw [mul_assoc, mul_assoc, hxn2, mul_zero, mul_zero]
    dsimp only [xn, yn, emb, ψn, twist, k] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]; abel
  have hact_yn : ∀ M, ψm (M * e (Matrix.fromBlocks 0 0 1 0)) = ψm M * yn := by
    intro M; obtain ⟨B, rfl⟩ := e.surjective M
    change cliffordHyperbolicInv (m + 2) R (e B * e (Matrix.fromBlocks 0 0 1 0)) =
      cliffordHyperbolicInv (m + 2) R (e B) * yn
    rw [← Matrix.fromBlocks_toBlocks B, ← map_mul e, Matrix.fromBlocks_multiply]
    simp only [e, mul_zero, mul_one, add_zero, zero_add, cliffordHyperbolicInv_fromBlocks,
      map_zero, zero_mul, add_mul]
    have h1 : ((xn * yn) * emb (ψn B.toBlocks₁₁)) * yn = 0 := by
      rw [mul_assoc, hanticomm_y, ← mul_assoc, mul_assoc xn, hyn2, mul_zero, zero_mul]
    have h2 : (emb (ψn B.toBlocks₁₂) * xn) * yn = (xn * yn) * emb (ψn B.toBlocks₁₂) := by
      rw [mul_assoc, hcomm_xy]
    have h3 : (yn * emb (ψn B.toBlocks₂₁)) * yn = 0 := by
      rw [mul_assoc, hanticomm_y, ← mul_assoc, hyn2, zero_mul]
    have h4 : (emb (ψn (twist B.toBlocks₂₂)) * (yn * xn)) * yn = yn * emb (ψn B.toBlocks₂₂) := by
      have hyxy : (yn * xn) * yn = yn := by
        calc (yn * xn) * yn = yn * (1 - yn * xn) := by rw [mul_assoc, eq_sub_of_add_eq hcar_n]
          _ = yn - (yn * yn) * xn := by noncomm_ring
          _ = yn := by rw [hyn2, zero_mul, sub_zero]
      rw [mul_assoc, hyxy, hanticomm_y, cliffordHyperbolicInv_involute R m hleft_n hright_n,
        matrixParityTwist_twist]
    dsimp only [xn, yn, emb, ψn, twist, k] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]; abel
  have hact_emb : ∀ M (q : (Fin (m + 1) → R) × (Fin (m + 1) → R)),
      ψm (M * e (Matrix.fromBlocks (φn (CliffordAlgebra.ι Qn q)) 0 0
        (-φn (CliffordAlgebra.ι Qn q)))) = ψm M * emb (CliffordAlgebra.ι Qn q) := by
    intro M q; obtain ⟨B, rfl⟩ := e.surjective M
    let g : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := φn (CliffordAlgebra.ι Qn q)
    have hg_ψ : ψn g = CliffordAlgebra.ι Qn q := hleft_n _
    have htw_g : twist (-g) = g := by
      have hodd := cliffordHyperbolicHom_ι_mem_odd R (m + 1) q
      ext (i | i) (j | j)
      · simp [twist, matrixParityTwist, g, φn, Qn, hodd (Sum.inl i) (Sum.inl j) (by simp)]
      · simp [twist, matrixParityTwist]
      · simp [twist, matrixParityTwist]
      · simp [twist, matrixParityTwist, g, φn, Qn, hodd (Sum.inr i) (Sum.inr j) (by simp)]
    have htw_B22 : twist (B.toBlocks₂₂ * (-g)) = twist B.toBlocks₂₂ * g := by
      rw [matrixParityTwist_mul, htw_g]
    change cliffordHyperbolicInv (m + 2) R (e B * e (Matrix.fromBlocks g 0 0 (-g))) =
      cliffordHyperbolicInv (m + 2) R (e B) * emb (CliffordAlgebra.ι Qn q)
    rw [← Matrix.fromBlocks_toBlocks B, ← map_mul e, Matrix.fromBlocks_multiply]
    simp only [e, mul_zero, add_zero, zero_add, cliffordHyperbolicInv_fromBlocks]
    dsimp only [xn, yn, emb, ψn, twist, k] at htw_B22 hψn_mul hg_ψ ⊢
    rw [htw_B22, mul_neg, map_neg, hψn_mul, hψn_mul, hψn_mul, hψn_mul, hg_ψ, map_neg,
      map_mul, map_mul, map_mul, map_mul, neg_mul]
    have h1 : (emb (ψn B.toBlocks₁₂) * xn) * emb (CliffordAlgebra.ι Qn q) =
        -((emb (ψn B.toBlocks₁₂) * emb (CliffordAlgebra.ι Qn q)) * xn) := by
      have hx_q : xn * emb (CliffordAlgebra.ι Qn q) = -(emb (CliffordAlgebra.ι Qn q) * xn) := by
        have hc := hanticomm_x (CliffordAlgebra.ι Qn q)
        rw [CliffordAlgebra.involute_ι, map_neg, mul_neg] at hc
        exact neg_eq_iff_eq_neg.mp hc.symm
      rw [mul_assoc, hx_q, mul_neg, mul_assoc]
    have h2 : (emb (ψn (twist B.toBlocks₂₂)) * (yn * xn)) * emb (CliffordAlgebra.ι Qn q) =
        (emb (ψn (twist B.toBlocks₂₂)) * emb (CliffordAlgebra.ι Qn q)) * (yn * xn) := by
      rw [mul_assoc, ← hcomm_yx, mul_assoc]
    dsimp only [xn, yn, emb, ψn, twist, k, Qn] at h1 h2 ⊢
    simp only [add_mul]; rw [h1, h2]; simp only [mul_assoc]
  have hact : ∀ b : CliffordAlgebra Qn1, ∀ M, ψm (M * φm b) = ψm M * b := by
    intro b; induction b using CliffordAlgebra.induction with
    | algebraMap r =>
      intro M; rw [AlgHom.commutes, ← Algebra.commutes r M, ← Algebra.smul_def, map_smul,
        Algebra.smul_def, Algebra.commutes]
    | ι p =>
      intro M
      let q : (Fin (m + 1) → R) × (Fin (m + 1) → R) :=
        (fun j ↦ p.1 j.castSucc, fun j ↦ p.2 j.castSucc)
      have hp : CliffordAlgebra.ι Qn1 p = emb (CliffordAlgebra.ι Qn q) +
          p.1 (Fin.last (m + 1)) • xn + p.2 (Fin.last (m + 1)) • yn := by
        have hvec : p = (Fin.lastCases 0 q.1, Fin.lastCases 0 q.2) +
            p.1 (Fin.last (m + 1)) • (Fin.lastCases 1 (fun _ ↦ 0), fun _ ↦ 0) +
            p.2 (Fin.last (m + 1)) • (fun _ ↦ 0, Fin.lastCases 1 (fun _ ↦ 0)) := by
          ext i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [q]
        conv_lhs => rw [hvec, map_add, map_add, map_smul, map_smul]
        dsimp only [emb, Qn, xn, yn, hyperbolicLastX, hyperbolicLastY, Qn1]; rw [hyperbolicEmbed_ι]
      have him : φm (CliffordAlgebra.ι Qn1 p) =
          e (Matrix.fromBlocks (φn (CliffordAlgebra.ι Qn q)) 0 0 (-φn (CliffordAlgebra.ι Qn q))) +
          p.1 (Fin.last (m + 1)) • e (Matrix.fromBlocks 0 1 0 0) +
          p.2 (Fin.last (m + 1)) • e (Matrix.fromBlocks 0 0 1 0) := by
        rw [hp, map_add, map_add, map_smul, map_smul, cliffordHyperbolicHom_embed,
          cliffordHyperbolicHom_lastX, cliffordHyperbolicHom_lastY,
          CliffordAlgebra.involute_ι, map_neg]
      exact clifford_ι_act_step ψm φm
        (e (Matrix.fromBlocks (φn (CliffordAlgebra.ι Qn q)) 0 0 (-φn (CliffordAlgebra.ι Qn q))))
        (e (Matrix.fromBlocks 0 1 0 0)) (e (Matrix.fromBlocks 0 0 1 0))
        M (emb (CliffordAlgebra.ι Qn q)) xn yn (CliffordAlgebra.ι Qn1 p)
        (p.1 (Fin.last (m + 1))) (p.2 (Fin.last (m + 1)))
        hp him (hact_emb M q) (hact_xn M) (hact_yn M)
    | mul a b iha ihb => intro M; rw [map_mul φm, ← mul_assoc, ihb, iha, mul_assoc]
    | add a b iha ihb =>
      intro M
      have h1 : φm (a + b) = φm a + φm b := map_add φm a b
      have h2 : M * (φm a + φm b) = M * φm a + M * φm b := mul_add M (φm a) (φm b)
      have h3 : ψm (M * φm a + M * φm b) = ψm (M * φm a) + ψm (M * φm b) :=
        map_add ψm (M * φm a) (M * φm b)
      have h4 : ψm M * (a + b) = ψm M * a + ψm M * b := mul_add (ψm M) a b
      exact (congrArg (fun Z ↦ ψm (M * Z)) h1).trans
        ((congrArg ψm h2).trans (h3.trans ((congrArg₂ (· + ·) (iha M) (ihb M)).trans h4.symm)))
  simpa [hone] using hact x 1

private lemma cliffordHyperbolicInv_succ_right (R : Type*) [CommRing R] (m : ℕ)
    (hleft_n : ∀ x, cliffordHyperbolicInv (m + 1) R (cliffordHyperbolicHom R (m + 1) x) = x)
    (hright_n : ∀ M, cliffordHyperbolicHom R (m + 1) (cliffordHyperbolicInv (m + 1) R M) = M)
    (M : Matrix (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1)))
      (Fin (2 ^ (m + 1)) ⊕ Fin (2 ^ (m + 1))) R) :
    cliffordHyperbolicHom R (m + 2) (cliffordHyperbolicInv (m + 2) R M) = M := by
  let e := blockDoublingAlgEquiv R m
  let φm := cliffordHyperbolicHom R (m + 2)
  obtain ⟨B, rfl⟩ := e.surjective M
  have hB : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks B).symm
  have hm_add : ∀ x y, φm (x + y) = φm x + φm y := φm.map_add
  have hm_mul : ∀ x y, φm (x * y) = φm x * φm y := φm.map_mul
  have he_add : ∀ X Y, e X + e Y = e (X + Y) := fun X Y ↦ (e.map_add X Y).symm
  have he_mul : ∀ X Y, e X * e Y = e (X * Y) := fun X Y ↦ (e.map_mul X Y).symm
  change φm (cliffordHyperbolicInv (m + 2) R (e B)) = e B
  conv_lhs => rw [hB, cliffordHyperbolicInv_fromBlocks]
  rw [hm_add, hm_add, hm_add, hm_mul, hm_mul, hm_mul, hm_mul, hm_mul, hm_mul,
    cliffordHyperbolicHom_lastX, cliffordHyperbolicHom_lastY,
    cliffordHyperbolicHom_embed, cliffordHyperbolicHom_embed,
    cliffordHyperbolicHom_embed, cliffordHyperbolicHom_embed,
    cliffordHyperbolicInv_involute R m hleft_n hright_n,
    cliffordHyperbolicInv_involute R m hleft_n hright_n,
    cliffordHyperbolicInv_involute R m hleft_n hright_n,
    cliffordHyperbolicInv_involute R m hleft_n hright_n,
    matrixParityTwist_twist, hright_n, hright_n, hright_n, hright_n, hright_n, hright_n,
    hright_n, hright_n]
  change (e _ * e _) * e _ + e _ * e _ + e _ * e _ + e _ * (e _ * e _) = e B
  rw [he_mul, he_mul, he_mul, he_mul, he_mul, he_mul, he_add, he_add, he_add]
  conv_rhs => rw [hB]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]

/-- For `1 ≤ n`, `cliffordHyperbolicInv n R` is a two-sided `R`-algebra inverse to
`cliffordHyperbolicHom R n`. -/
theorem cliffordHyperbolicInv_spec (n : ℕ) (hn : 1 ≤ n) (R : Type*) [CommRing R] :
    (∀ x, cliffordHyperbolicInv n R (cliffordHyperbolicHom R n x) = x) ∧
    (∀ M, cliffordHyperbolicHom R n (cliffordHyperbolicInv n R M) = M) := by
  induction n with
  | zero => omega
  | succ n0 ih =>
    cases n0 with
    | zero => exact cliffordHyperbolicInv_base R
    | succ m =>
      obtain ⟨hl, hr⟩ := ih (by omega)
      exact ⟨cliffordHyperbolicInv_succ_left R m hl hr,
        cliffordHyperbolicInv_succ_right R m hl hr⟩

/-- `ZMod 2`-graded `R`-algebra isomorphism `Cl(2n) ≃ₐ[R] Mat(2^{n-1} | 2^{n-1})` for `1 ≤ n`. -/
def cliffordHyperbolicAlgEquiv (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    CliffordAlgebra (hyperbolicQuadraticForm R n) ≃ₐ[R]
      Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
        (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := (cliffordHyperbolicHom R n).toLinearMap
      invFun := cliffordHyperbolicInv n R
      left_inv := (cliffordHyperbolicInv_spec n hn R).1
      right_inv := (cliffordHyperbolicInv_spec n hn R).2 }
    (cliffordHyperbolicHom R n).map_one (cliffordHyperbolicHom R n).map_mul

/-- `cliffordHyperbolicAlgEquiv R n hn` preserves the `ZMod 2`-supergrading
`CliffordAlgebra.evenOdd ↔ matrixSuperGrading`. -/
theorem cliffordHyperbolicAlgEquiv_mem_grading_iff (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (d : ZMod 2) (x : CliffordAlgebra (hyperbolicQuadraticForm R n)) :
    cliffordHyperbolicAlgEquiv R n hn x ∈ matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) d ↔
      x ∈ CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n) d := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ cliffordHyperbolicHom_mem_grading R n d hx⟩
  let Q := hyperbolicQuadraticForm R n
  have hdecomp := proj_zero_add_proj_one (CliffordAlgebra.evenOdd Q) x
  have hne : d ≠ d + 1 := by rcases eq_zero_or_eq_one d with rfl | rfl <;> decide
  have hsum : cliffordHyperbolicAlgEquiv R n hn (proj (CliffordAlgebra.evenOdd Q) d x) +
      cliffordHyperbolicAlgEquiv R n hn (proj (CliffordAlgebra.evenOdd Q) (d + 1) x) =
      cliffordHyperbolicAlgEquiv R n hn x := by
    rw [← map_add]; rcases eq_zero_or_eq_one d with rfl | rfl
    · exact congrArg _ hdecomp
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]; exact congrArg _ hdecomp
  have hother : proj (CliffordAlgebra.evenOdd Q) (d + 1) x = 0 := by
    apply (cliffordHyperbolicAlgEquiv R n hn).injective
    rw [map_zero]
    have hm_other := cliffordHyperbolicHom_mem_grading R n (d + 1) (proj_mem _ (d + 1) x)
    have hm_same := cliffordHyperbolicHom_mem_grading R n d (proj_mem _ d x)
    have hm_d : cliffordHyperbolicAlgEquiv R n hn (proj (CliffordAlgebra.evenOdd Q) (d + 1) x) ∈
        matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)) d :=
      eq_sub_of_add_eq' hsum ▸ sub_mem hx hm_same
    ext a b; exact if hp : matrixBlockParity a b = d then hm_other a b (hp ▸ hne) else hm_d a b hp
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [zero_add] at hother; rw [hother, add_zero] at hdecomp; exact hdecomp ▸ proj_mem _ 0 x
  · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hother
    rw [hother, zero_add] at hdecomp; exact hdecomp ▸ proj_mem _ 1 x

/-- Every even supertrace on `q(Cl(2n))` (`[Invertible (2 : R)]`) vanishes. -/
theorem queerClifford_no_evenSupertrace (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    {T : QueerAssoc (CliffordAlgebra (hyperbolicQuadraticForm R n)) →ₗ[R] R}
    (hT :
      let _ := queerSuperLieSuperalgebra (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
      IsEvenSupertrace (queerSuperGrading
        (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))) T) :
    T = 0 :=
  no_evenSupertrace_queerSuper_of_invertible_two
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n)) hT

/-- Pullback odd queertrace on `q(Cl(2n))` (`1 ≤ n`) induced via
`cliffordHyperbolicAlgEquiv R n hn : Cl(2n) ≃ₐ[R] Mat(2^{n-1} | 2^{n-1})`. -/
noncomputable def queerCliffordSupertrace (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    QueerAssoc (CliffordAlgebra (hyperbolicQuadraticForm R n)) →ₗ[R] R :=
  ((Matrix.traceLinearMap _ R R).comp
    (cliffordHyperbolicAlgEquiv R n hn).toLinearMap).comp (queerSndLinearMap R _)

@[simp, grind =]
theorem queerCliffordSupertrace_apply (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (z : QueerAssoc (CliffordAlgebra (hyperbolicQuadraticForm R n))) :
    queerCliffordSupertrace R n hn z = Matrix.trace (cliffordHyperbolicAlgEquiv R n hn z.snd) := rfl

/-- For `1 ≤ n` and `[Nontrivial R]`, `queerCliffordSupertrace R n hn` is a nonzero odd
supertrace on `q(Cl(2n))`. -/
theorem isOddSupertrace_and_ne_zero_queerCliffordSupertrace (R : Type*) [CommRing R]
    [Nontrivial R] (n : ℕ) (hn : 1 ≤ n) :
    let _ := queerSuperLieSuperalgebra
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
    IsOddSupertrace (queerSuperGrading
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n)))
      (queerCliffordSupertrace R n hn) ∧ queerCliffordSupertrace R n hn ≠ 0 := by
  let _ := queerSuperLieSuperalgebra (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
  refine ⟨isOddSupertrace_queerSnd_of_trace
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
    ((Matrix.traceLinearMap _ R R).comp (cliffordHyperbolicAlgEquiv R n hn).toLinearMap)
    (fun x y ↦ by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
        Matrix.traceLinearMap_apply]; exact Matrix.trace_mul_comm _ _)
    (fun a ha ↦ by
      have hm := (cliffordHyperbolicAlgEquiv_mem_grading_iff R n hn 1 a).mpr ha
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Matrix.traceLinearMap_apply,
        Matrix.trace]
      exact Finset.sum_eq_zero fun i _ ↦ hm i i (by simp)), fun h ↦ ?_⟩
  let i₀ : Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)) := Sum.inl ⟨0, Nat.two_pow_pos _⟩
  let M₀ : Matrix (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
      (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) R := Matrix.single i₀ i₀ 1
  have hval := LinearMap.congr_fun h (queerPi ((cliffordHyperbolicAlgEquiv R n hn).symm M₀))
  simp only [queerCliffordSupertrace, LinearMap.comp_apply, queerSndLinearMap_apply, queerPi_snd,
    AlgEquiv.toLinearMap_apply, LinearMap.zero_apply, Matrix.traceLinearMap_apply,
    AlgEquiv.apply_symm_apply] at hval
  simp only [M₀, Matrix.trace_single_eq_same] at hval
  exact one_ne_zero hval

/-- Uniqueness of supertrace on `q(Cl(2n))` (`1 ≤ n`, `[Invertible (2 : R)]`): every supertrace
`T` on `q(Cl(2n))` equals `T (Π (e⁻¹ E_{i₀, i₀})) • queerCliffordSupertrace R n hn`. -/
theorem eq_smul_queerCliffordSupertrace_of_isSupertrace (R : Type*) [CommRing R]
    [Invertible (2 : R)] {n : ℕ} (hn : 1 ≤ n)
    (i₀ : Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
    {T : QueerAssoc (CliffordAlgebra (hyperbolicQuadraticForm R n)) →ₗ[R] R}
    (hT :
      let _ := queerSuperLieSuperalgebra
        (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
      IsSupertrace
        (queerSuperGrading (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))) T) :
    T = T (queerPi ((cliffordHyperbolicAlgEquiv R n hn).symm (Matrix.single i₀ i₀ 1))) •
      queerCliffordSupertrace R n hn := by
  let 𝒜 := CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n)
  let ℬ := matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1))
  let _ := queerSuperLieSuperalgebra 𝒜
  let _ := queerSuperLieSuperalgebra ℬ
  let e := cliffordHyperbolicAlgEquiv R n hn
  let he := cliffordHyperbolicAlgEquiv_mem_grading_iff R n hn
  let S := (queerSupertracePullbackEquiv 𝒜 ℬ e he).symm ⟨T, hT⟩
  have hS := eq_smul_queerBlockSupertrace_of_isSupertrace R i₀ S.2
  have hS_eq : (S : QueerAssoc (Matrix _ _ R) →ₗ[R] R) =
      T.comp (queerCongrAlgEquiv e.symm).toLinearMap :=
    queerSupertracePullbackEquiv_symm_apply 𝒜 ℬ e he ⟨T, hT⟩
  have hS_val : (S : QueerAssoc (Matrix _ _ R) →ₗ[R] R) (queerPi (Matrix.single i₀ i₀ 1)) =
      T (queerPi (e.symm (Matrix.single i₀ i₀ 1))) := by
    rw [hS_eq, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    exact congrArg T (by ext <;> simp)
  ext z
  have hz : T z = (S : QueerAssoc (Matrix _ _ R) →ₗ[R] R) (queerCongrAlgEquiv e z) := by
    have hp := LinearMap.congr_fun
      (congrArg Subtype.val ((queerSupertracePullbackEquiv 𝒜 ℬ e he).right_inv ⟨T, hT⟩)) z
    simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.invFun_eq_symm,
      queerSupertracePullbackEquiv_apply] at hp
    exact hp.symm
  rw [hz, hS, LinearMap.smul_apply, smul_eq_mul, hS_val, queerBlockSupertrace_apply]
  rfl

/-- Over a field `K` of characteristic `≠ 2`, for `1 ≤ n`, `oddSupertraceSubmodule` of
`q(Cl(2n))` has `finrank` `1`. -/
theorem finrank_oddSupertraceSubmodule_queerClifford (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := queerSuperLieSuperalgebra
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
    Module.finrank K (oddSupertraceSubmodule (queerSuperGrading
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n)))) = 1 := by
  let _ := queerSuperLieSuperalgebra (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
  let _ := queerSuperLieSuperalgebra (matrixSuperGrading K (2 ^ (n - 1)) (2 ^ (n - 1)))
  have hpq : 1 ≤ 2 ^ (n - 1) + 2 ^ (n - 1) := le_add_of_le_left Nat.one_le_two_pow
  exact (LinearEquiv.finrank_eq (queerOddSupertracePullbackEquiv
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
    (matrixSuperGrading K (2 ^ (n - 1)) (2 ^ (n - 1)))
    (cliffordHyperbolicAlgEquiv K n hn)
    (cliffordHyperbolicAlgEquiv_mem_grading_iff K n hn))).symm.trans
    (finrank_oddSupertraceSubmodule_queerMatrixSuper K h2 hpq)

/-- Over a field `K` of characteristic `≠ 2`, for `1 ≤ n`, `supertraceSubmodule` of
`q(Cl(2n))` has `finrank` `1`. -/
theorem finrank_supertraceSubmodule_queerClifford (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    let _ := queerSuperLieSuperalgebra
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
    Module.finrank K (supertraceSubmodule (queerSuperGrading
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n)))) = 1 := by
  let _ := queerSuperLieSuperalgebra (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
  let _ := queerSuperLieSuperalgebra (matrixSuperGrading K (2 ^ (n - 1)) (2 ^ (n - 1)))
  have hpq : 1 ≤ 2 ^ (n - 1) + 2 ^ (n - 1) := le_add_of_le_left Nat.one_le_two_pow
  exact (LinearEquiv.finrank_eq (queerSupertracePullbackEquiv
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
    (matrixSuperGrading K (2 ^ (n - 1)) (2 ^ (n - 1)))
    (cliffordHyperbolicAlgEquiv K n hn)
    (cliffordHyperbolicAlgEquiv_mem_grading_iff K n hn))).symm.trans
    (finrank_supertraceSubmodule_queerMatrixSuper K h2 hpq)

/-- Canonical even supertrace on `Cl(2n)` (`1 ≤ n`) pulled back from `blockSupertrace` along
`cliffordHyperbolicAlgEquiv R n hn : Cl(2n) ≃ₐ[R] Mat(2^{n-1} | 2^{n-1})`. -/
noncomputable def cliffordSupertrace (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    CliffordAlgebra (hyperbolicQuadraticForm R n) →ₗ[R] R :=
  (blockSupertrace R (2 ^ (n - 1)) (2 ^ (n - 1))).comp
    (cliffordHyperbolicAlgEquiv R n hn).toLinearMap

@[simp, grind =]
theorem cliffordSupertrace_apply (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (x : CliffordAlgebra (hyperbolicQuadraticForm R n)) :
    cliffordSupertrace R n hn x =
      blockSupertrace R (2 ^ (n - 1)) (2 ^ (n - 1)) (cliffordHyperbolicAlgEquiv R n hn x) := rfl

/-- `cliffordSupertrace R n hn` is an even supertrace on `Cl(2n)` (`1 ≤ n`). -/
theorem isEvenSupertrace_cliffordSupertrace (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    let _ := LieSuperalgebra.ofGradedAlgebra
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
    IsEvenSupertrace (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
      (cliffordSupertrace R n hn) := by
  let _ := LieSuperalgebra.ofGradedAlgebra
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
  let _ := LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)))
  have hp := (evenSupertracePullbackEquiv
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
    (matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1)))
    (cliffordHyperbolicAlgEquiv R n hn)
    (cliffordHyperbolicAlgEquiv_mem_grading_iff R n hn)
    ⟨blockSupertrace R (2 ^ (n - 1)) (2 ^ (n - 1)),
      isEvenSupertrace_blockSupertrace R (2 ^ (n - 1)) (2 ^ (n - 1))⟩).2
  rwa [evenSupertracePullbackEquiv_apply] at hp

/-- For `1 ≤ n` and `[Nontrivial R]`, `cliffordSupertrace R n hn` is nonzero. -/
theorem cliffordSupertrace_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 1 ≤ n) :
    cliffordSupertrace R n hn ≠ 0 := by
  intro h
  let j₀ : Fin (2 ^ (n - 1)) := ⟨0, Nat.two_pow_pos _⟩
  let i₀ : Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)) := Sum.inl j₀
  have hv := LinearMap.congr_fun h
    ((cliffordHyperbolicAlgEquiv R n hn).symm (Matrix.single i₀ i₀ 1))
  simp only [cliffordSupertrace, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, blockSupertrace_apply, LinearMap.zero_apply, i₀,
    Matrix.single_apply, reduceCtorEq, and_self, ↓reduceIte, Finset.sum_const_zero,
    sub_zero] at hv
  rw [Finset.sum_eq_single j₀ (fun _ _ hne ↦ by simp [hne.symm])
    (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)] at hv
  simp at hv

/-- Uniqueness of supertrace on `Cl(2n)` (`1 ≤ n`): every supertrace `T` on `Cl(2n)` is a
scalar multiple of `cliffordSupertrace R n hn`, with scalar `±T (e⁻¹ E_{i₀, i₀})`. -/
theorem eq_smul_cliffordSupertrace_of_isSupertrace (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (i₀ : Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)))
    {T : CliffordAlgebra (hyperbolicQuadraticForm R n) →ₗ[R] R}
    (hT :
      let _ := LieSuperalgebra.ofGradedAlgebra
        (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n))
      IsSupertrace (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n)) T) :
    let x₀ := (cliffordHyperbolicAlgEquiv R n hn).symm (Matrix.single i₀ i₀ 1)
    let c : R := Sum.elim (fun _ ↦ T x₀) (fun _ ↦ -T x₀) i₀
    T = c • cliffordSupertrace R n hn := by
  let 𝒜 := CliffordAlgebra.evenOdd (hyperbolicQuadraticForm R n)
  let ℬ := matrixSuperGrading R (2 ^ (n - 1)) (2 ^ (n - 1))
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  let _ := LieSuperalgebra.ofGradedAlgebra ℬ
  let e := cliffordHyperbolicAlgEquiv R n hn
  let he := cliffordHyperbolicAlgEquiv_mem_grading_iff R n hn
  let S := (supertracePullbackEquiv 𝒜 ℬ e he).symm ⟨T, hT⟩
  have hS := eq_smul_blockSupertrace_of_isSupertrace R i₀ S.2
  have hS_eq : (S : Matrix _ _ R →ₗ[R] R) = T.comp e.symm.toLinearMap :=
    supertracePullbackEquiv_symm_apply 𝒜 ℬ e he ⟨T, hT⟩
  have hS_val : (S : Matrix _ _ R →ₗ[R] R) (Matrix.single i₀ i₀ 1) =
      T (e.symm (Matrix.single i₀ i₀ 1)) := by
    rw [hS_eq]; rfl
  ext x
  have hx : T x = (S : Matrix _ _ R →ₗ[R] R) (e x) := by
    have hp := LinearMap.congr_fun
      (congrArg Subtype.val ((supertracePullbackEquiv 𝒜 ℬ e he).right_inv ⟨T, hT⟩)) x
    simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.invFun_eq_symm,
      supertracePullbackEquiv_apply] at hp
    exact hp.symm
  rw [hx, hS, LinearMap.smul_apply, smul_eq_mul, hS_val]
  rfl

/-- Over a field `K`, for `1 ≤ n`, the space of supertraces on `Cl(2n)` is `1`-dimensional
(spanned by `cliffordSupertrace K n hn`). -/
theorem finrank_supertraceSubmodule_clifford (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    let _ := LieSuperalgebra.ofGradedAlgebra
      (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
    Module.finrank K
      (supertraceSubmodule (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))) = 1 := by
  let _ := LieSuperalgebra.ofGradedAlgebra
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
  let _ := LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading K (2 ^ (n - 1)) (2 ^ (n - 1)))
  have hpq : 1 ≤ 2 ^ (n - 1) + 2 ^ (n - 1) := le_add_of_le_left Nat.one_le_two_pow
  exact (LinearEquiv.finrank_eq (supertracePullbackEquiv
    (CliffordAlgebra.evenOdd (hyperbolicQuadraticForm K n))
    (matrixSuperGrading K (2 ^ (n - 1)) (2 ^ (n - 1)))
    (cliffordHyperbolicAlgEquiv K n hn)
    (cliffordHyperbolicAlgEquiv_mem_grading_iff K n hn))).symm.trans
    (finrank_supertraceSubmodule_matrixSuper K hpq)

end CliffordSuperalgebra

end

end Papers.arxiv_2302_11857
