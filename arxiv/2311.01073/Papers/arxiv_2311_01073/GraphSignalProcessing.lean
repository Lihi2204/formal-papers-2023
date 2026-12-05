module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, Milos Dakovic, Ali
   Bagheri Bardi, Milos Brajovic, Isidora Stankovic, "Fourier Analysis of Signals on Directed
   Acyclic Graphs (DAG) Using Graph Zero-Padding", arXiv:2311.01073 (v1),
   https://arxiv.org/abs/2311.01073. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01073.Defs
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Spectral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Graph Signal Processing and Classical Zero-Padding

Formalizes Sections 2 and 4 of Stankovic et al., "Fourier Analysis of Signals on Directed Acyclic
Graphs (DAG) Using Graph Zero-Padding":
1. GFT/IGFT inversion and coordinate sums (Eqs. 3–4), Cayley–Hamilton filter order reduction
   (`S < N`), and spectral transfer-function representation (Eqs. 5–6).
2. Directed path `pathDigraph N`: nilpotency `A^N = 0`, characteristic polynomial `X ^ N`,
   vanishing eigenvalues, and non-diagonalizability for `2 ≤ N`.
3. Directed cycle `cycleDigraph N`: circulant form (`\label{AcMat}`), `A_C^N = 1`, complex
   diagonalizability via Fourier–Vandermonde DFT matrices, distinct `N`-th root eigenvalues
   `cycleEigenvalue N k`, unit circle and argument identities, and total variation symmetry
   `E_{TV}(N - k) = E_{TV}(k)`.
4. Classical FIR convolution and exact recovery via zero-padded circular DFT for `S ≤ M`.

## Source correspondence

- `GraphZeroPadding_V12_DSP_Arxiv.tex`: Sections 2 and 4
  (`\label{systemGA}`, `\label{formulagft}`, `\label{formula_igft}`, `\label{AcMat}`).
-/

public section

namespace Papers.arxiv_2311_01073

open Matrix Finset

section GraphSignalProcessing

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Inverse GFT cancels GFT: `igft V_eig (gft V_eig x) = x`. -/
@[simp]
theorem igft_gft (V_eig : (Matrix V V R)ˣ) (x : V → R) : igft V_eig (gft V_eig x) = x := by
  rw [igft_def, gft_def, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- GFT cancels inverse GFT: `gft V_eig (igft V_eig X) = X`. -/
@[simp]
theorem gft_igft (V_eig : (Matrix V V R)ˣ) (X : V → R) : gft V_eig (igft V_eig X) = X := by
  rw [gft_def, igft_def, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Entrywise coordinate formula for the GFT (Eq. 3): `X(k) = ∑ n, x(n) * (V⁻¹)_{k, n}`. -/
theorem gft_eq_sum (V_eig : (Matrix V V R)ˣ) (x : V → R) (k : V) :
    gft V_eig x k = ∑ n : V, x n * (↑V_eig⁻¹ : Matrix V V R) k n := by
  rw [gft_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- Entrywise coordinate formula for the IGFT (Eq. 4): `x(n) = ∑ k, X(k) * V_{n, k}`. -/
theorem igft_eq_sum (V_eig : (Matrix V V R)ˣ) (X : V → R) (n : V) :
    igft V_eig X n = ∑ k : V, X k * (V_eig : Matrix V V R) n k := by
  rw [igft_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- By Cayley–Hamilton, every matrix power `T ^ n` is an `R`-linear combination of
`{T ^ m | m < Fintype.card V}`. -/
theorem exists_pow_eq_sum_lt_card (T : Matrix V V R) (n : ℕ) :
    ∃ c : Fin (Fintype.card V) → R,
      T ^ n = ∑ m : Fin (Fintype.card V), c m • T ^ (m : ℕ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  · set N := Fintype.card V
    have hdeg : T.charpoly.natDegree = N := T.charpoly_natDegree_eq_dim
    have hlead : T.charpoly.coeff N = 1 := by rw [← hdeg]; exact T.charpoly_monic.leadingCoeff
    have hpoly : (Polynomial.aeval T) T.charpoly =
        T ^ N + ∑ m : Fin N, T.charpoly.coeff m • T ^ (m : ℕ) := by
      have hsum : T.charpoly = ∑ i ∈ Finset.range (N + 1),
          Polynomial.C (T.charpoly.coeff i) * Polynomial.X ^ i := by
        rw [← hdeg]; exact T.charpoly.as_sum_range_C_mul_X_pow
      conv_lhs => rw [hsum, Finset.sum_range_succ, hlead, Polynomial.C_1, one_mul]
      simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [add_comm, Fin.sum_univ_eq_sum_range (fun x ↦ T.charpoly.coeff x • T ^ x)]
    have hTN : T ^ N = ∑ m : Fin N, (-T.charpoly.coeff m) • T ^ (m : ℕ) := by
      have haeval := Matrix.aeval_self_charpoly T
      rw [hpoly] at haeval
      rw [eq_neg_of_add_eq_zero_left haeval, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (neg_smul _ _).symm
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < N
      · refine ⟨Pi.single ⟨n, hn⟩ 1, ?_⟩
        rw [Finset.sum_eq_single ⟨n, hn⟩ (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp
      · obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
        choose d hd using fun m : Fin N ↦ ih ((m : ℕ) + k) (by omega)
        refine ⟨fun j ↦ ∑ m : Fin N, (-T.charpoly.coeff m) * d m j, ?_⟩
        rw [pow_add, hTN, Finset.sum_mul]
        simp_rw [smul_mul_assoc, ← pow_add, hd, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul ..).symm

/-- Any polynomial graph system of order `S` equals an `R`-linear combination of shifts
`T ^ m *ᵥ x` for `m < Fintype.card V`. -/
theorem exists_graphSystemOutput_eq_sum_lt_card (T : Matrix V V R) (S : ℕ) (h : Fin (S + 1) → R) :
    ∃ h' : Fin (Fintype.card V) → R, ∀ x : V → R,
      graphSystemOutput T S h x = ∑ m : Fin (Fintype.card V), h' m • ((T ^ (m : ℕ)) *ᵥ x) := by
  choose c hc using fun s : Fin (S + 1) ↦ exists_pow_eq_sum_lt_card T s.1
  refine ⟨fun m ↦ ∑ s : Fin (S + 1), h s * c s m, fun x ↦ ?_⟩
  rw [graphSystemOutput_def]
  simp_rw [hc, Matrix.sum_mulVec, Finset.smul_sum, Matrix.smul_mulVec, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_smul ..).symm

/-- Cayley–Hamilton system order reduction (Section 2): on a nonempty graph of size `N`, every
polynomial graph filter of order `S` is realized by a filter of order `S' < N`. -/
theorem exists_graphSystemOutput_order_lt [Nonempty V] (T : Matrix V V R) (S : ℕ)
    (h : Fin (S + 1) → R) :
    ∃ S' : ℕ, S' < Fintype.card V ∧ ∃ h' : Fin (S' + 1) → R,
      ∀ x : V → R, graphSystemOutput T S h x = graphSystemOutput T S' h' x := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨h0, hh0⟩ := exists_graphSystemOutput_eq_sum_lt_card T S h
  refine ⟨Fintype.card V - 1, by omega, fun m ↦ h0 (Fin.cast (by omega) m), fun x ↦ ?_⟩
  rw [hh0 x, graphSystemOutput_def]
  exact Finset.sum_equiv (Fin.castOrderIso (by omega)).toEquiv (fun _ ↦ by simp) fun _ _ ↦ rfl

/-- Powers of a diagonalized matrix satisfy `A ^ s = V * diag(λ ^ s) * V⁻¹`. -/
theorem pow_eq_conj_diagonal_pow {A : Matrix V V R} {V_eig : (Matrix V V R)ˣ} {lam : V → R}
    (hA : A = (V_eig : Matrix V V R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix V V R))
    (s : ℕ) :
    A ^ s = (V_eig : Matrix V V R) * Matrix.diagonal (fun k ↦ lam k ^ s) *
      (↑V_eig⁻¹ : Matrix V V R) := by
  induction s with
  | zero => simp [Matrix.diagonal_one]
  | succ s ih =>
    rw [pow_succ, ih, hA]
    have hmid : (V_eig : Matrix V V R) * Matrix.diagonal (fun k ↦ lam k ^ s) *
          (↑V_eig⁻¹ : Matrix V V R) *
          ((V_eig : Matrix V V R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix V V R)) =
        (V_eig : Matrix V V R) * (Matrix.diagonal (fun k ↦ lam k ^ s) * Matrix.diagonal lam) *
          (↑V_eig⁻¹ : Matrix V V R) := by
      simp only [Matrix.mul_assoc]; congr 2
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [hmid, Matrix.diagonal_mul_diagonal]
    simp_rw [← pow_succ]

/-- Spectral domain system identity (Eqs. 5–6):
`gft V_eig (graphSystemOutput A S h x) = spectralFilter lam S h (gft V_eig x)`. -/
theorem gft_graphSystemOutput {A : Matrix V V R} {V_eig : (Matrix V V R)ˣ} {lam : V → R}
    (hA : A = (V_eig : Matrix V V R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix V V R))
    (S : ℕ) (h : Fin (S + 1) → R) (x : V → R) :
    gft V_eig (graphSystemOutput A S h x) = spectralFilter lam S h (gft V_eig x) := by
  ext k
  rw [gft_apply, graphSystemOutput_def, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    spectralFilter_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpow : (↑V_eig⁻¹ : Matrix V V R) *ᵥ ((A ^ (s : ℕ)) *ᵥ x) =
      Matrix.diagonal (fun m ↦ lam m ^ (s : ℕ)) *ᵥ gft V_eig x := by
    rw [pow_eq_conj_diagonal_pow hA (s : ℕ), Matrix.mulVec_mulVec, gft_def, Matrix.mulVec_mulVec]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [hpow, Matrix.mulVec_diagonal, mul_assoc]

/-- Spatial graph system output recovered by IGFT of the spectral filter output. -/
theorem graphSystemOutput_eq_igft_spectralFilter {A : Matrix V V R} {V_eig : (Matrix V V R)ˣ}
    {lam : V → R}
    (hA : A = (V_eig : Matrix V V R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix V V R))
    (S : ℕ) (h : Fin (S + 1) → R) (x : V → R) :
    graphSystemOutput A S h x = igft V_eig (spectralFilter lam S h (gft V_eig x)) := by
  rw [← gft_graphSystemOutput hA S h x, igft_gft]

end GraphSignalProcessing

section ClassicalZeroPadding

private lemma sum_ite_val_mul {N : ℕ} {R : Type*} [Semiring R] (k : ℕ) (f : Fin N → R) :
    ∑ m : Fin N, (if k = m.1 then (1 : R) else 0) * f m =
      if hk : k < N then f ⟨k, hk⟩ else 0 := by
  by_cases hk : k < N
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro m _ hm; have hne : k ≠ m.1 := fun heq ↦ hm (Fin.ext heq.symm); simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun m _ ↦
      by have hne : k ≠ m.1 := fun heq ↦ hk (heq ▸ m.isLt); simp [hne]

private lemma sum_ite_add_val_mul {N : ℕ} {R : Type*} [Semiring R] (s n : ℕ) (f : Fin N → R)
    (hn : n < N) :
    ∑ m : Fin N, (if m.1 + s = n then (1 : R) else 0) * f m =
      if s ≤ n then f ⟨n - s, by omega⟩ else 0 := by
  by_cases hs : s ≤ n
  · simp only [hs, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨n - s, by omega⟩]
    · simp [Nat.sub_add_cancel hs]
    · intro m _ hm; have hne : m.1 + s ≠ n := fun heq ↦ hm (Fin.ext (by dsimp only; omega))
      simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : m.1 + s ≠ n := by omega
    simp [hne]

/-- Entrywise formula for `(pathDigraph N).adjMatrix R` (super-diagonal `1` at `(i, i + 1)`). -/
theorem adjMatrix_pathDigraph_apply (N : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin N) :
    (pathDigraph N).adjMatrix R i j = if i.1 + 1 = j.1 then 1 else 0 := by
  by_cases h : i.1 + 1 = j.1
  · simp [h, Digraph.adjMatrix_apply_of_adj ((pathDigraph_adj N i j).mpr h)]
  · simp [h, Digraph.adjMatrix_apply_of_not_adj (mt (pathDigraph_adj N i j).mp h)]

/-- `(pathDigraph N).adjMatrix R` is strictly upper triangular (hence upper triangular). -/
theorem isUpperTriangular_adjMatrix_pathDigraph (N : ℕ) (R : Type*) [Zero R] [One R] :
    ((pathDigraph N).adjMatrix R).IsUpperTriangular := by
  intro i j hij; rw [adjMatrix_pathDigraph_apply]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : i.1 < j.1) (Nat.not_lt_of_ge hij.le)

/-- Entrywise `s`-th power of `(pathDigraph N).adjMatrix R`. -/
theorem pow_adjMatrix_pathDigraph_apply (N : ℕ) (R : Type*) [Semiring R] (s : ℕ) (i j : Fin N) :
    ((pathDigraph N).adjMatrix R ^ s) i j = if i.1 + s = j.1 then 1 else 0 := by
  induction s generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, adjMatrix_pathDigraph_apply]
    rw [sum_ite_val_mul (i.1 + s) (fun m : Fin N ↦ if m.1 + 1 = j.1 then (1 : R) else 0)]
    by_cases hlt : i.1 + s < N
    · simp only [hlt, ↓reduceDIte]; split_ifs <;> first | rfl | omega
    · simp only [hlt, ↓reduceDIte]
      have hj := j.isLt
      exact (ite_eq_right_iff.mpr fun _ ↦ by omega).symm

/-- The directed path adjacency matrix is nilpotent of index `N`: `A ^ N = 0`. -/
theorem adjMatrix_pathDigraph_pow_eq_zero (N : ℕ) (R : Type*) [Semiring R] :
    (pathDigraph N).adjMatrix R ^ N = 0 := by
  ext i j; rw [pow_adjMatrix_pathDigraph_apply, Matrix.zero_apply]
  exact ite_eq_right_iff.mpr fun _ ↦ by omega

/-- The characteristic polynomial of `(pathDigraph N).adjMatrix R` is `X ^ N`. -/
theorem charpoly_adjMatrix_pathDigraph (N : ℕ) (R : Type*) [CommRing R] :
    ((pathDigraph N).adjMatrix R).charpoly = Polynomial.X ^ N := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_adjMatrix_pathDigraph N R)]
  have hdiag : ∀ i : Fin N, Polynomial.X - Polynomial.C ((pathDigraph N).adjMatrix R i i) =
      Polynomial.X := fun i ↦ by
    rw [adjMatrix_pathDigraph_apply, ite_eq_right_iff.mpr (by omega), map_zero, sub_zero]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- All eigenvalues of `(pathDigraph N).adjMatrix R` (`0 < N`) vanish over a reduced ring. -/
theorem det_adjMatrix_pathDigraph_sub_smul_eq_zero_iff {N : ℕ} (hN : 0 < N) {R : Type*}
    [CommRing R] [IsReduced R] (μ : R) :
    ((pathDigraph N).adjMatrix R - μ • (1 : Matrix (Fin N) (Fin N) R)).det = 0 ↔ μ = 0 := by
  have hmat : (pathDigraph N).adjMatrix R - μ • (1 : Matrix (Fin N) (Fin N) R) =
      -(Matrix.scalar (Fin N) μ - (pathDigraph N).adjMatrix R) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly,
    charpoly_adjMatrix_pathDigraph, Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨fun hm ↦ IsNilpotent.eq_zero ⟨N, ((isUnit_one.neg).pow N).mul_right_eq_zero.mp hm⟩,
    fun h ↦ by rw [h, zero_pow (Nat.ne_of_gt hN), mul_zero]⟩

/-- A square matrix `A : Matrix V V R` is diagonalizable over `R` if there exists an invertible
matrix `V_eig : (Matrix V V R)ˣ` and eigenvalue vector `lam : V → R` such that
`A = V_eig * Matrix.diagonal lam * V_eig⁻¹`. -/
def IsMatrixDiagonalizable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) : Prop :=
  ∃ (V_eig : (Matrix V V R)ˣ) (lam : V → R),
    A = (V_eig : Matrix V V R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix V V R)

/-- For `2 ≤ N`, `(pathDigraph N).adjMatrix R` is not diagonalizable (Section 4). -/
theorem not_isDiagonalizable_adjMatrix_pathDigraph {N : ℕ} (hN : 2 ≤ N) (R : Type*)
    [CommRing R] [IsReduced R] [Nontrivial R] :
    ¬ IsMatrixDiagonalizable ((pathDigraph N).adjMatrix R) := by
  rintro ⟨V_eig, lam, hA⟩
  have hpowN := pow_eq_conj_diagonal_pow hA N
  rw [adjMatrix_pathDigraph_pow_eq_zero N R] at hpowN
  have hdiag0 : Matrix.diagonal (fun k ↦ lam k ^ N) = 0 := by
    have h1 := congrArg (fun M ↦ (↑V_eig⁻¹ : Matrix (Fin N) (Fin N) R) * M *
      (V_eig : Matrix (Fin N) (Fin N) R)) hpowN
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mul_one] at h1
    exact h1.symm
  have hlam0 : lam = 0 := by
    ext k
    have hk : Matrix.diagonal (fun k ↦ lam k ^ N) k k = 0 := by rw [hdiag0]; rfl
    rw [Matrix.diagonal_apply_eq] at hk
    exact IsNilpotent.eq_zero ⟨N, hk⟩
  have hA0 : (pathDigraph N).adjMatrix R = 0 := by
    rw [hA, hlam0]; simp
  have h01 := congrFun (congrFun hA0 ⟨0, by omega⟩) ⟨1, by omega⟩
  rw [adjMatrix_pathDigraph_apply, ite_eq_left_iff.mpr (fun h ↦ by simp at h),
    Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- Entrywise formula for `(cycleDigraph N).adjMatrix R` (`\label{AcMat}`). -/
theorem adjMatrix_cycleDigraph_apply (N : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin N) :
    (cycleDigraph N).adjMatrix R i j = if (i.1 + 1) % N = j.1 then 1 else 0 := by
  by_cases h : (i.1 + 1) % N = j.1
  · simp [h, Digraph.adjMatrix_apply_of_adj ((cycleDigraph_adj N i j).mpr h)]
  · simp [h, Digraph.adjMatrix_apply_of_not_adj (mt (cycleDigraph_adj N i j).mp h)]

/-- For `0 < N` (`[NeZero N]`), `(cycleDigraph N).adjMatrix R` is the circulant shift matrix
`Matrix.circulant (Pi.single (-1 : Fin N) (1 : R))`. -/
theorem adjMatrix_cycleDigraph_eq_circulant (N : ℕ) [NeZero N] (R : Type*) [Zero R] [One R] :
    (cycleDigraph N).adjMatrix R = Matrix.circulant (Pi.single (-1 : Fin N) (1 : R)) := by
  ext i j; rw [adjMatrix_cycleDigraph_apply, Matrix.circulant_apply]
  have hiff : (i.1 + 1) % N = j.1 ↔ i - j = (-1 : Fin N) := by
    refine ⟨fun hmod ↦ ?_, fun hsub ↦ ?_⟩
    · have hadd : i + 1 = j := by
        ext; simpa [Fin.val_add, Fin.val_one, Nat.mod_mod_of_dvd] using hmod
      exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hadd, sub_self])
    · have hadd : i + 1 = j := by calc i + 1 = (i - j + j) + 1 := by abel
        _ = (-1 + j) + 1 := by rw [hsub]
        _ = j := by abel
      simpa [Fin.val_add, Fin.val_one] using congrArg Fin.val hadd
  by_cases h1 : (i.1 + 1) % N = j.1
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

/-- Entrywise `s`-th power of `(cycleDigraph N).adjMatrix R` for `0 < N`. -/
theorem pow_adjMatrix_cycleDigraph_apply {N : ℕ} (hN : 0 < N) (R : Type*) [Semiring R]
    (s : ℕ) (i j : Fin N) :
    ((cycleDigraph N).adjMatrix R ^ s) i j = if (i.1 + s) % N = j.1 then 1 else 0 := by
  induction s generalizing i j with
  | zero => simp [Matrix.one_apply, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, adjMatrix_cycleDigraph_apply]
    rw [sum_ite_val_mul ((i.1 + s) % N)
      (fun m : Fin N ↦ if (m.1 + 1) % N = j.1 then (1 : R) else 0)]
    have hmod : (((i.1 + s) % N) + 1) % N = (i.1 + (s + 1)) % N := by
      rw [Nat.add_mod ((i.1 + s) % N) 1 N, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    simp only [Nat.mod_lt _ hN, ↓reduceDIte, hmod]

/-- The `N`-th power of `(cycleDigraph N).adjMatrix R` is the identity: `(A_C) ^ N = 1`. -/
theorem adjMatrix_cycleDigraph_pow_eq_one (N : ℕ) (R : Type*) [Semiring R] :
    (cycleDigraph N).adjMatrix R ^ N = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · ext i j; simp [pow_adjMatrix_cycleDigraph_apply hN, Matrix.one_apply, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt, Fin.ext_iff]

/-- Explicit complex eigenvalues of `cycleDigraph N`: `λ_k = exp (2 * π * i * k / N)`. -/
noncomputable def cycleEigenvalue (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ))

lemma cycleEigenvalue_def (N : ℕ) (k : Fin N) :
    cycleEigenvalue N k = Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) := by rfl

theorem cycleEigenvalue_apply (N : ℕ) (k : Fin N) :
    cycleEigenvalue N k = Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) := by rfl

private lemma cycleEigenvalue_eq_primRoot_pow (N : ℕ) (k : Fin N) :
    cycleEigenvalue N k = (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ (k.1 : ℕ) := by
  rw [cycleEigenvalue_def, ← Complex.exp_nat_mul]; congr 1; ring

/-- Every `cycleEigenvalue N k` satisfies `λ_k ^ N = 1`. -/
@[simp]
theorem cycleEigenvalue_pow_eq_one (N : ℕ) (k : Fin N) : cycleEigenvalue N k ^ N = 1 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [cycleEigenvalue_def, ← Complex.exp_nat_mul]
  have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) =
      (k.1 : ℤ) * (2 * Real.pi * Complex.I) := by field_simp; norm_cast
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

/-- All `N` eigenvalues `cycleEigenvalue N k` (`k : Fin N`) are pairwise distinct. -/
theorem cycleEigenvalue_injective (N : ℕ) : Function.Injective (cycleEigenvalue N) := by
  intro k₁ k₂ heq
  have hprim := Complex.isPrimitiveRoot_exp N (Nat.zero_lt_of_lt k₁.isLt).ne'
  rw [cycleEigenvalue_eq_primRoot_pow N k₁, cycleEigenvalue_eq_primRoot_pow N k₂] at heq
  exact Fin.ext (hprim.pow_inj k₁.isLt k₂.isLt heq)

/-- Harmonic eigenvector equation for `(cycleDigraph N).adjMatrix ℂ` and `cycleEigenvalue N k`. -/
theorem adjMatrix_cycleDigraph_mulVec_eigenvector (N : ℕ) (k : Fin N) :
    (cycleDigraph N).adjMatrix ℂ *ᵥ (fun n : Fin N ↦ cycleEigenvalue N k ^ n.1) =
      cycleEigenvalue N k • (fun n : Fin N ↦ cycleEigenvalue N k ^ n.1) := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hpowN := cycleEigenvalue_pow_eq_one N k
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; simp_rw [adjMatrix_cycleDigraph_apply]
  rw [sum_ite_val_mul ((i.1 + 1) % N) (fun n : Fin N ↦ cycleEigenvalue N k ^ n.1)]
  simp only [Nat.mod_lt _ hN, ↓reduceDIte]
  conv_rhs => rw [← pow_succ', ← Nat.div_add_mod (i.1 + 1) N]
  rw [pow_add, pow_mul, hpowN, one_pow, one_mul]

/-- Invertible DFT Fourier–Vandermonde matrix diagonalizing `(cycleDigraph N).adjMatrix ℂ`. -/
noncomputable def cycleDFTEigenvectorMatrix (N : ℕ) (hN : 0 < N) :
    (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hprim := Complex.isPrimitiveRoot_exp N (Nat.ne_of_gt hN)
  have hinj : Function.Injective (fun i : Fin N ↦ ζ ^ i.1) :=
    fun i j hij ↦ Fin.ext (hprim.pow_inj i.isLt j.isLt hij)
  have hdet : (Matrix.vandermonde (fun i : Fin N ↦ ζ ^ i.1)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.2 hinj
  ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit).unit

theorem cycleDFTEigenvectorMatrix_val (N : ℕ) (hN : 0 < N) :
    (cycleDFTEigenvectorMatrix N hN : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.vandermonde
        (fun i : Fin N ↦ (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ i.1) :=
  IsUnit.unit_spec _

/-- Explicit diagonalization `(cycleDigraph N).adjMatrix ℂ = V * diag(λ) * V⁻¹`. -/
theorem adjMatrix_cycleDigraph_eq_conj_diagonal {N : ℕ} (hN : 0 < N) :
    (cycleDigraph N).adjMatrix ℂ =
      (cycleDFTEigenvectorMatrix N hN : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (cycleEigenvalue N) *
        (↑(cycleDFTEigenvectorMatrix N hN)⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
  have hcol : (cycleDigraph N).adjMatrix ℂ *
        (cycleDFTEigenvectorMatrix N hN : Matrix (Fin N) (Fin N) ℂ) =
      (cycleDFTEigenvectorMatrix N hN : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (cycleEigenvalue N) := by
    ext i k
    have heig := congrFun (adjMatrix_cycleDigraph_mulVec_eigenvector N k) i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hfv : ∀ r j : Fin N, (cycleDFTEigenvectorMatrix N hN : Matrix (Fin N) (Fin N) ℂ) r j =
        cycleEigenvalue N j ^ r.1 := fun r j ↦ by
      rw [cycleDFTEigenvectorMatrix_val, Matrix.vandermonde_apply,
        cycleEigenvalue_eq_primRoot_pow N j, ← pow_mul, ← pow_mul, mul_comm r.1 j.1]
    simp_rw [hfv]; rw [heig, mul_comm]
  calc (cycleDigraph N).adjMatrix ℂ
      = (cycleDigraph N).adjMatrix ℂ *
          ((cycleDFTEigenvectorMatrix N hN : Matrix (Fin N) (Fin N) ℂ) *
            (↑(cycleDFTEigenvectorMatrix N hN)⁻¹ : Matrix (Fin N) (Fin N) ℂ)) := by
        rw [Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hcol]

/-- `(cycleDigraph N).adjMatrix ℂ` is diagonalizable over `ℂ`. -/
theorem isDiagonalizable_adjMatrix_cycleDigraph (N : ℕ) :
    IsMatrixDiagonalizable ((cycleDigraph N).adjMatrix ℂ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, 0, ?_⟩
    ext i; exact Fin.elim0 i
  · exact ⟨cycleDFTEigenvectorMatrix N hN, cycleEigenvalue N,
      adjMatrix_cycleDigraph_eq_conj_diagonal hN⟩

/-- The characteristic polynomial of `(cycleDigraph N).adjMatrix ℂ` (`0 < N`) is `X ^ N - 1`. -/
theorem charpoly_adjMatrix_cycleDigraph {N : ℕ} (hN : 0 < N) :
    ((cycleDigraph N).adjMatrix ℂ).charpoly = Polynomial.X ^ N - 1 := by
  have hchar : ((cycleDigraph N).adjMatrix ℂ).charpoly =
      (Matrix.diagonal (cycleEigenvalue N)).charpoly := by
    rw [adjMatrix_cycleDigraph_eq_conj_diagonal hN, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]
  have hprim := Complex.isPrimitiveRoot_exp N (Nat.ne_of_gt hN)
  rw [Polynomial.X_pow_sub_one_eq_prod hN hprim]
  refine Finset.prod_bij (fun k _ ↦ cycleEigenvalue N k)
    (fun k _ ↦ (Polynomial.mem_nthRootsFinset hN 1).mpr (cycleEigenvalue_pow_eq_one N k))
    (fun k₁ _ k₂ _ h ↦ cycleEigenvalue_injective N h) ?_ (fun _ _ ↦ rfl)
  intro ζ hζ; rw [Polynomial.mem_nthRootsFinset hN] at hζ
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨m, hm, rfl⟩ := hprim.eq_pow_of_pow_eq_one hζ
  exact ⟨⟨m, hm⟩, Finset.mem_univ _, cycleEigenvalue_eq_primRoot_pow N ⟨m, hm⟩⟩

/-- Eigenvalues of `(cycleDigraph N).adjMatrix ℂ` (`0 < N`) are the roots of `μ ^ N = 1`. -/
theorem det_adjMatrix_cycleDigraph_sub_smul_eq_zero_iff {N : ℕ} (hN : 0 < N) (μ : ℂ) :
    ((cycleDigraph N).adjMatrix ℂ - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0 ↔ μ ^ N = 1 := by
  have hmat : (cycleDigraph N).adjMatrix ℂ - μ • (1 : Matrix (Fin N) (Fin N) ℂ) =
      -(Matrix.scalar (Fin N) μ - (cycleDigraph N).adjMatrix ℂ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly,
    charpoly_adjMatrix_cycleDigraph hN, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  have hpow_ne : (-1 : ℂ) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr one_ne_zero)
  rw [mul_eq_zero, or_iff_right hpow_ne, sub_eq_zero]

/-- Every cycle eigenvalue lies on the unit circle: `‖cycleEigenvalue N k‖ = 1`. -/
@[simp]
theorem norm_cycleEigenvalue (N : ℕ) (k : Fin N) : ‖cycleEigenvalue N k‖ = 1 := by
  rw [cycleEigenvalue_def]
  have heq : 2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- For `2 * k.1 ≤ N`, `arg (cycleEigenvalue N k)` equals the discrete frequency `2 * π * k / N`. -/
theorem arg_cycleEigenvalue_of_two_mul_le {N : ℕ} (hN : 0 < N) (k : Fin N) (hk : 2 * k.1 ≤ N) :
    (cycleEigenvalue N k).arg = 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) := by
  rw [cycleEigenvalue_def]
  have heq : 2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlow : -Real.pi < 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) := by
    have : 0 ≤ 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) := by positivity
    linarith [Real.pi_pos]
  have hhigh : 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]; have : 2 * (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  rw [heq, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨hlow, hhigh⟩

/-- The maximum modulus `max_m ‖cycleEigenvalue N m‖` equals `1`. -/
theorem sup'_norm_cycleEigenvalue (N : ℕ) [NeZero N] :
    Finset.univ.sup' Finset.univ_nonempty (fun m : Fin N ↦ ‖cycleEigenvalue N m‖) = 1 := by
  simp_rw [norm_cycleEigenvalue]; exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)

/-- Total variation simplifies to `‖1 - cycleEigenvalue N k‖` on `cycleDigraph N`. -/
theorem totalVariationEigenvalue_cycleEigenvalue_eq (N : ℕ) [NeZero N] (k : Fin N) :
    totalVariationEigenvalue (cycleEigenvalue N) k = ‖(1 : ℂ) - cycleEigenvalue N k‖ := by
  rw [totalVariationEigenvalue_def, sup'_norm_cycleEigenvalue, Complex.ofReal_one, div_one]

/-- Conjugate-frequency symmetry: for `0 < k.1`, `cycleEigenvalue N (N - k)` equals the conjugate
of `cycleEigenvalue N k`. -/
theorem cycleEigenvalue_neg {N : ℕ} (k : Fin N) (hk : 0 < k.1) :
    cycleEigenvalue N ⟨N - k.1, by omega⟩ = starRingEnd ℂ (cycleEigenvalue N k) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [cycleEigenvalue_def, cycleEigenvalue_def, ← Complex.exp_conj]
  have hsub : 2 * Real.pi * Complex.I * (((N - k.1 : ℕ) : ℂ)) / (N : ℂ) =
      2 * Real.pi * Complex.I +
        starRingEnd ℂ (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) := by
    rw [Nat.cast_sub (Nat.le_of_lt k.isLt)]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; field_simp; ring
  rw [hsub, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- Total variation `E_{TV}` cannot distinguish conjugate frequencies `k` and `N - k`. -/
theorem totalVariationEigenvalue_cycleEigenvalue_neg (N : ℕ) [NeZero N] (k : Fin N)
    (hk : 0 < k.1) :
    totalVariationEigenvalue (cycleEigenvalue N) ⟨N - k.1, by omega⟩ =
      totalVariationEigenvalue (cycleEigenvalue N) k := by
  rw [totalVariationEigenvalue_cycleEigenvalue_eq, totalVariationEigenvalue_cycleEigenvalue_eq,
    cycleEigenvalue_neg k hk]
  have hconj : (1 : ℂ) - starRingEnd ℂ (cycleEigenvalue N k) =
      starRingEnd ℂ ((1 : ℂ) - cycleEigenvalue N k) := by simp
  rw [hconj, Complex.norm_conj]

/-- For `2 < N`, `k = 1` and `k_neg = N - 1` have distinct indices and eigenvalues yet identical
total variation `E_{TV}` (Section 4). -/
theorem cycleEigenvalue_one_ne_neg {N : ℕ} [NeZero N] (hN : 2 < N) :
    let k : Fin N := ⟨1, by omega⟩
    let k_neg : Fin N := ⟨N - 1, by omega⟩
    k ≠ k_neg ∧ cycleEigenvalue N k ≠ cycleEigenvalue N k_neg ∧
      totalVariationEigenvalue (cycleEigenvalue N) k_neg =
        totalVariationEigenvalue (cycleEigenvalue N) k := by
  intro k k_neg
  have hne : k ≠ k_neg := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k, k_neg] at this; omega
  exact ⟨hne, fun heq ↦ hne (cycleEigenvalue_injective N heq),
    totalVariationEigenvalue_cycleEigenvalue_neg N k (by simp [k])⟩

/-- Discrete-time coordinate evaluation of `graphSystemOutput` on `pathDigraph N`. -/
theorem graphSystemOutput_adjMatrix_pathDigraph_apply {N : ℕ} {R : Type*} [CommRing R]
    (S : ℕ) (h : Fin (S + 1) → R) (x : Fin N → R) (i : Fin N) :
    graphSystemOutput ((pathDigraph N).adjMatrix R) S h x i =
      ∑ s : Fin (S + 1), if hs : i.1 + s.1 < N then h s * x ⟨i.1 + s.1, hs⟩ else 0 := by
  rw [graphSystemOutput_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]; simp_rw [pow_adjMatrix_pathDigraph_apply]
  rw [sum_ite_val_mul (i.1 + s.1) x]; split_ifs <;> simp

/-- Classical causal FIR convolution `y(n) = ∑ s, h_s x(n - s)` on `((pathDigraph N).adjMatrix R)ᵀ`.
-/
theorem graphSystemOutput_adjMatrix_pathDigraph_transpose_apply {N : ℕ} {R : Type*} [CommRing R]
    (S : ℕ) (h : Fin (S + 1) → R) (x : Fin N → R) (n : Fin N) :
    graphSystemOutput ((pathDigraph N).adjMatrix R)ᵀ S h x n =
      ∑ s : Fin (S + 1), if hs : s.1 ≤ n.1 then h s * x ⟨n.1 - s.1, by omega⟩ else 0 := by
  rw [graphSystemOutput_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.transpose_pow, Matrix.mulVec, dotProduct]
  simp_rw [Matrix.transpose_apply, pow_adjMatrix_pathDigraph_apply]
  rw [sum_ite_add_val_mul s.1 n.1 x n.isLt]; split_ifs <;> simp

/-- For `0 < N` and `0 < M`, `zeroPadConnectedDigraph (pathDigraph N) M` is isomorphic to
`cycleDigraph (N + M)` via `finSumFinEquiv`. -/
def zeroPadConnectedPathIsoCycle (N M : ℕ) (hN : 0 < N) (hM : 0 < M) :
    (zeroPadConnectedDigraph (pathDigraph N) M).Iso (cycleDigraph (N + M)) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {u v} := by
    rcases u with i | i <;> rcases v with j | j
    · simp only [finSumFinEquiv_apply_left, cycleDigraph_adj, Fin.val_castAdd,
        zeroPadConnectedDigraph_adj_inl_inl, pathDigraph_adj]
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, cycleDigraph_adj,
        Fin.val_castAdd, Fin.val_natAdd, zeroPadConnectedDigraph_adj_inl_inr]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, cycleDigraph_adj,
        Fin.val_natAdd, Fin.val_castAdd, zeroPadConnectedDigraph_adj_inr_inl]
      by_cases hi : i.1 + 1 = M
      · rw [show N + i.1 + 1 = N + M by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [finSumFinEquiv_apply_right, cycleDigraph_adj, Fin.val_natAdd,
        zeroPadConnectedDigraph_adj_inr_inr]
      by_cases hi : i.1 + 1 = M
      · rw [show N + i.1 + 1 = N + M by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega

@[simp]
theorem zeroPadConnectedPathIsoCycle_apply (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (u : Fin N ⊕ Fin M) : zeroPadConnectedPathIsoCycle N M hN hM u = finSumFinEquiv u := by rfl

/-- Transporting `graphSystemOutput` from `zeroPadConnectedDigraph (pathDigraph N) M` to
`cycleDigraph (N + M)` along `finSumFinEquiv`. -/
theorem graphSystemOutput_zeroPadConnected_eq_cycleDigraph {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {R : Type*} [CommRing R] (S : ℕ) (h : Fin (S + 1) → R) (z : Fin N ⊕ Fin M → R)
    (u : Fin N ⊕ Fin M) :
    graphSystemOutput ((zeroPadConnectedDigraph (pathDigraph N) M).adjMatrix R) S h z u =
      graphSystemOutput ((cycleDigraph (N + M)).adjMatrix R) S h
        (z ∘ finSumFinEquiv.symm) (finSumFinEquiv u) := by
  have hadj : (zeroPadConnectedDigraph (pathDigraph N) M).adjMatrix R =
      ((cycleDigraph (N + M)).adjMatrix R).submatrix finSumFinEquiv finSumFinEquiv := by
    classical
    ext a b
    have heq := (zeroPadConnectedPathIsoCycle N M hN hM).map_rel_iff (a := a) (b := b)
    rw [zeroPadConnectedPathIsoCycle_apply, zeroPadConnectedPathIsoCycle_apply] at heq
    by_cases hrel : (zeroPadConnectedDigraph (pathDigraph N) M).Adj a b
    · rw [Digraph.adjMatrix_apply_of_adj hrel, Matrix.submatrix_apply,
        Digraph.adjMatrix_apply_of_adj (heq.mpr hrel)]
    · rw [Digraph.adjMatrix_apply_of_not_adj hrel, Matrix.submatrix_apply,
        Digraph.adjMatrix_apply_of_not_adj (mt heq.mp hrel)]
  have hpow : ∀ s : ℕ, ((zeroPadConnectedDigraph (pathDigraph N) M).adjMatrix R ^ s) =
      ((cycleDigraph (N + M)).adjMatrix R ^ s).submatrix finSumFinEquiv finSumFinEquiv := by
    intro s; induction s with
    | zero => ext a b; simp [Matrix.one_apply]
    | succ s ih => rw [pow_succ, ih, hadj, pow_succ, Matrix.submatrix_mul_equiv]
  rw [graphSystemOutput_apply, graphSystemOutput_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hpow (s : ℕ), Matrix.submatrix_mulVec_equiv]; rfl

/-- Exact equivalence of zero-padded graph filtering and non-periodic FIR filtering on
`pathDigraph N` for `S ≤ M` (Section 4). -/
theorem graphSystemOutput_zeroPadConnected_pathDigraph_inl {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {S : ℕ} (hSM : S ≤ M) {R : Type*} [CommRing R] (h : Fin (S + 1) → R) (x : Fin N → R)
    (i : Fin N) :
    graphSystemOutput ((zeroPadConnectedDigraph (pathDigraph N) M).adjMatrix R) S h
        (zeroPadSignal M x) (Sum.inl i) =
      graphSystemOutput ((pathDigraph N).adjMatrix R) S h x i := by
  rw [graphSystemOutput_zeroPadConnected_eq_cycleDigraph hN hM, graphSystemOutput_apply,
    graphSystemOutput_adjMatrix_pathDigraph_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]; have hNM : 0 < N + M := by omega
  simp_rw [pow_adjMatrix_cycleDigraph_apply hNM]
  have hmod : ((finSumFinEquiv (Sum.inl i : Fin N ⊕ Fin M)).1 + s.1) % (N + M) = i.1 + s.1 := by
    rw [finSumFinEquiv_apply_left, Fin.val_castAdd]; exact Nat.mod_eq_of_lt (by omega)
  simp_rw [hmod]
  rw [sum_ite_val_mul (i.1 + s.1) (zeroPadSignal M x ∘ finSumFinEquiv.symm)]
  have hltNM : i.1 + s.1 < N + M := by omega
  simp only [hltNM, ↓reduceDIte]
  by_cases hi : i.1 + s.1 < N
  · simp only [hi, ↓reduceDIte]
    have hfin : (⟨i.1 + s.1, hltNM⟩ : Fin (N + M)) = Fin.castAdd M ⟨i.1 + s.1, hi⟩ := rfl
    rw [hfin, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, zeroPadSignal_inl]
  · simp only [hi, ↓reduceDIte]
    let k : Fin M := ⟨i.1 + s.1 - N, by omega⟩
    have hfin : (⟨i.1 + s.1, hltNM⟩ : Fin (N + M)) = Fin.natAdd N k := by ext; simp [k]; omega
    rw [hfin, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, zeroPadSignal_inr, mul_zero]

/-- Recovering the non-periodic FIR output on `pathDigraph N` from the circular DFT spectral
transfer function on `N + M` samples (`S ≤ M`, Section 4). -/
theorem igft_spectralFilter_gft_zeroPad_pathDigraph {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {S : ℕ} (hSM : S ≤ M) (h : Fin (S + 1) → ℂ) (x : Fin N → ℂ) (i : Fin N) :
    igft (cycleDFTEigenvectorMatrix (N + M) (by omega))
        (spectralFilter (cycleEigenvalue (N + M)) S h
          (gft (cycleDFTEigenvectorMatrix (N + M) (by omega))
            (zeroPadSignal M x ∘ finSumFinEquiv.symm)))
        (Fin.castAdd M i) =
      graphSystemOutput ((pathDigraph N).adjMatrix ℂ) S h x i := by
  have hdiag := adjMatrix_cycleDigraph_eq_conj_diagonal (N := N + M) (by omega)
  rw [← graphSystemOutput_eq_igft_spectralFilter hdiag S h
    (zeroPadSignal M x ∘ finSumFinEquiv.symm),
    ← finSumFinEquiv_apply_left (m := N) (n := M) i,
    ← graphSystemOutput_zeroPadConnected_eq_cycleDigraph hN hM S h (zeroPadSignal M x) (Sum.inl i)]
  exact graphSystemOutput_zeroPadConnected_pathDigraph_inl hN hM hSM h x i

end ClassicalZeroPadding

end Papers.arxiv_2311_01073
