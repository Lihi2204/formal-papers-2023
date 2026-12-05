module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yatharth Dubey, Siyue Liu, "On the smallest
   support size of integer solutions to linear equations", arXiv:2307.08826,
   https://arxiv.org/abs/2307.08826, DOI: https://doi.org/10.1007/s10107-025-02202-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Decomposition
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unimodular Column Operations, Jacobi's Complementary Minor Theorem, and Prime Support Bounds

This module develops the linear-algebraic and arithmetic infrastructure in Lean with standard
axioms for Dubey and Liu, *On the smallest support size of integer solutions to linear equations*
(`arXiv:2307.08826`).

## Main declarations

* `Papers.arxiv_2307_08826.submatrixFinset`: the ordered submatrix $A_{I \times J}$ on row
  subset $I \subseteq [m]$ and column subset $J \subseteq [n]$.
* `Papers.arxiv_2307_08826.maxSubdet`: the largest absolute value $\Gamma(A)$ among all
  $m \times m$ subdeterminants of an $m \times n$ integer matrix $A$, paired with `Matrix.minorGcd`
  for $\gcd(A)$.
* `Papers.arxiv_2307_08826.minorGcd_mul_unimodular` and
  `Papers.arxiv_2307_08826.minorGcd_eq_zero_iff_not_linearIndependent_row`: invariance of the
  maximal-minor greatest common divisor under right multiplication by unimodular integer matrices
  and characterization of its vanishing via row linear dependence.
* `Papers.arxiv_2307_08826.IsLowerHermiteDecomposition` and
  `Papers.arxiv_2307_08826.exists_isLowerHermiteDecomposition`: column-style lower-triangular
  Hermite decomposition $A U = \begin{pmatrix} D & 0 \end{pmatrix}$ for full-row-rank integer
  matrices, with $\gcd(A) = \det(D)$.
* `Papers.arxiv_2307_08826.classicalAdjoint`,
  `Papers.arxiv_2307_08826.det_submatrixFinset_classicalAdjoint`,
  `Papers.arxiv_2307_08826.det_classicalAdjoint_submatrix_perm`, and
  `Papers.arxiv_2307_08826.det_inv_submatrix_unimodular_real`: the classical adjoint $A^*$,
  Jacobi's complementary minor identity in both index-subset and two-line permutation forms, and
  its specialization to subdeterminants of inverses of unimodular matrices over $\mathbb{R}$ and
  $\mathbb{Z}$.
* `Papers.arxiv_2307_08826.nthPrimeOne`, `Papers.arxiv_2307_08826.primeSupportBound`,
  `Papers.arxiv_2307_08826.primeSupportBound_le_prod_primes`, and
  `Papers.arxiv_2307_08826.truncatedPrimeOmega`: $1$-indexed primes $p_i$, the prime-power
  bound $p_2^m \cdots p_{\lfloor N/m \rfloor}^m p_{\lceil N/m \rceil}^{N - m \lfloor N/m \rfloor}$,
  its greedy multiset optimality over odd primes of multiplicity at most $m$, and the truncated
  prime $\Omega$-function $\Omega_m(z)$.

## Source correspondence

* Section 1 (`main.tex`, lines 104–121, 132): ordered submatrices $A_{I \times J}$, maximal minor
  invariants $\Gamma(A)$ (`maxSubdet`) and $\gcd(A)$ (`Matrix.minorGcd`), $1$-indexed primes $p_i$
  (`nthPrimeOne`), and the prime-power lower-bound expression (`primeSupportBound`).
* Section 2 (`main.tex`, lines 150–156): the truncated prime $\Omega$-function $\Omega_m(z)$
  (`truncatedPrimeOmega`) and its divisibility monotonicity and prime-product evaluation.
* Section 3.2 (`main.tex`, lines 206–215): lower-triangular Hermite decomposition
  $A U = \begin{pmatrix} D & 0 \end{pmatrix}$ (`IsLowerHermiteDecomposition`), Fact 1 (`fact:1`,
  `minorGcd_mul_unimodular`), and Fact 2 (`fact:2`,
  `minorGcd_eq_zero_iff_not_linearIndependent_row`).
* Section 3.2 (`main.tex`, lines 262–286): Lemma 7 (`lemma:jacob`,
  `det_submatrixFinset_classicalAdjoint` and `det_classicalAdjoint_submatrix_perm`) and Corollary 8
  (`cor:jacobi`, `det_inv_submatrix_unimodular_real` and
  `natAbs_det_inv_submatrix_unimodular_int`).
-/

public section

namespace Papers.arxiv_2307_08826

/-! ### Ordered submatrices and maximal minor invariants -/

/-- The submatrix $A_{I \times J}$ of an $m \times n$ matrix $A$ on row subset $I$ and column
subset $J$, with both index sets listed in increasing order. -/
def submatrixFinset {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : Matrix (Fin I.card) (Fin J.card) R :=
  A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)

/-- Unfolding equation for `submatrixFinset`. -/
theorem submatrixFinset_def {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    submatrixFinset A I J = A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) := by
  rfl

/-- Entrywise evaluation of `submatrixFinset` along the increasing enumerations of $I$ and $J$. -/
@[simp, grind =]
theorem submatrixFinset_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (i : Fin I.card) (j : Fin J.card) :
    submatrixFinset A I J i j = A (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j) := by
  rfl

/-- Applying a function entrywise commutes with extracting an ordered submatrix. -/
theorem submatrixFinset_map {m n : ℕ} {R S : Type*} (A : Matrix (Fin m) (Fin n) R) (f : R → S)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    submatrixFinset (A.map f) I J = (submatrixFinset A I J).map f := by
  rfl

/-- Reindexing `submatrixFinset A I J` along cardinality equalities `I.card = p` and `J.card = q`
recovers `A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)`. -/
theorem submatrixFinset_reindex {m n p q : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    {I : Finset (Fin m)} {J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = q) :
    (submatrixFinset A I J).reindex (finCongr hI) (finCongr hJ) =
      A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) := by
  subst hI hJ
  simp [submatrixFinset_def]

/-- The largest absolute value $\Gamma(A)$ among all $m \times m$ subdeterminants of an
$m \times n$ integer matrix $A$. When $n < m$, there are no embeddings
$\mathrm{Fin}\, m \hookrightarrow \mathrm{Fin}\, n$ and `maxSubdet A = 0`. -/
noncomputable def maxSubdet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Finset.univ.sup fun e : Fin m ↪ Fin n ↦ (A.submatrix id e).det.natAbs

/-- Unfolding equation for `maxSubdet`. -/
theorem maxSubdet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    maxSubdet A = Finset.univ.sup fun e : Fin m ↪ Fin n ↦ (A.submatrix id e).det.natAbs := by
  rfl

/-- Every maximal minor of $A$ has absolute value at most `maxSubdet A`. -/
theorem natAbs_det_submatrix_le_maxSubdet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (e : Fin m ↪ Fin n) :
    (A.submatrix id e).det.natAbs ≤ maxSubdet A := by
  rw [maxSubdet_def]
  exact Finset.le_sup (f := fun e : Fin m ↪ Fin n ↦ (A.submatrix id e).det.natAbs)
    (Finset.mem_univ e)

/-- Any $m \times m$ submatrix of an $m \times n$ integer matrix $A$ selected by row and column
embeddings has determinant absolute value at most `maxSubdet A`. -/
theorem natAbs_det_submatrix_emb_le_maxSubdet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin m ↪ Fin m) (c : Fin m ↪ Fin n) :
    (A.submatrix r c).det.natAbs ≤ maxSubdet A := by
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
  have hsub : A.submatrix r c = (A.submatrix id c).submatrix τ id := rfl
  rw [hsub, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
    simpa [h] using natAbs_det_submatrix_le_maxSubdet A c

/-- Every maximal minor on an $m$-element column subset listed in increasing order has absolute
value at most `maxSubdet A`. -/
theorem natAbs_det_submatrix_orderEmbOfFin_le_maxSubdet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {J : Finset (Fin n)} (hJ : J.card = m) :
    (A.submatrix id (J.orderEmbOfFin hJ)).det.natAbs ≤ maxSubdet A :=
  natAbs_det_submatrix_le_maxSubdet A (J.orderEmbOfFin hJ).toEmbedding

private theorem exists_perm_det_submatrix_eq {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (e : Fin m ↪ Fin n) :
    ∃ (J : Finset (Fin n)) (hJ : J ∈ Finset.powersetCard m Finset.univ)
      (σ : Equiv.Perm (Fin m)),
      (A.submatrix id e).det =
        ((Equiv.Perm.sign σ : ℤ) : R) *
          (A.submatrix id (J.orderEmbOfFin (Finset.mem_powersetCard.mp hJ).2)).det := by
  let J : Finset (Fin n) := Finset.univ.map e
  have hJcard : J.card = m := by simp [J]
  have hJ : J ∈ Finset.powersetCard m Finset.univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩
  let g := J.orderEmbOfFin (Finset.mem_powersetCard.mp hJ).2
  have hmem : ∀ i : Fin m, e i ∈ Set.range g := by
    intro i
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_map_of_mem e (Finset.mem_univ i))
  choose f hf using hmem
  have hfinj : Function.Injective f := fun a b hab ↦
    e.injective (by rw [← hf a, ← hf b, hab])
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have heq : A.submatrix id e = (A.submatrix id g).submatrix id σ := by
    ext i j
    simp [σ, hf]
  exact ⟨J, hJ, σ, by rw [heq, Matrix.det_permute']⟩

/-- The invariant `maxSubdet A` equals the supremum of $|\det(A_{[m] \times J})|$ over all
$m$-element subsets $J \subseteq [n]$. -/
theorem maxSubdet_eq_sup_powersetCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    maxSubdet A =
      (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach.sup fun J ↦
        (A.submatrix id (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2)).det.natAbs := by
  let g : {K // K ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n))} → ℕ := fun K ↦
    (A.submatrix id (K.1.orderEmbOfFin (Finset.mem_powersetCard.mp K.2).2)).det.natAbs
  change maxSubdet A = (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach.sup g
  rw [maxSubdet_def]
  refine le_antisymm (Finset.sup_le fun e _ ↦ ?_) (Finset.sup_le fun J _ ↦ ?_)
  · obtain ⟨J, hJ, σ, hdet⟩ := exists_perm_det_submatrix_eq A e
    let K : {K // K ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n))} := ⟨J, hJ⟩
    have hnat : (A.submatrix id e).det.natAbs = g K := by
      change (A.submatrix id e).det.natAbs =
        (A.submatrix id (J.orderEmbOfFin (Finset.mem_powersetCard.mp hJ).2)).det.natAbs
      rw [hdet]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hnat]
    exact Finset.le_sup (f := g) (Finset.mem_attach _ K)
  · rw [← maxSubdet_def]
    exact natAbs_det_submatrix_orderEmbOfFin_le_maxSubdet A (Finset.mem_powersetCard.mp J.2).2

/-- The maximal-minor greatest common divisor `A.minorGcd` equals the normalized greatest common
divisor of $\det(A_{[m] \times J})$ over all $m$-element column subsets $J \subseteq [n]$. -/
theorem minorGcd_eq_gcd_powersetCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.minorGcd =
      (Finset.powersetCard m (Finset.univ : Finset (Fin n))).attach.gcd fun J ↦
        (A.submatrix id (J.1.orderEmbOfFin (Finset.mem_powersetCard.mp J.2).2)).det := by
  refine dvd_antisymm_of_normalize_eq A.normalize_minorGcd Finset.normalize_gcd
    (Finset.dvd_gcd fun J _ ↦ A.minorGcd_dvd (J.1.orderEmbOfFin _).toEmbedding) ?_
  refine Matrix.dvd_minorGcd_iff.mpr fun e ↦ ?_
  obtain ⟨J, hJ, σ, hdet⟩ := exists_perm_det_submatrix_eq A e
  rw [hdet]
  exact (Finset.gcd_dvd (Finset.mem_attach _ ⟨J, hJ⟩)).mul_left _

/-! ### Full-row-rank bridges and invariance under unimodular operations -/

/-- An $m \times n$ integer matrix has rank $m$ if and only if its rows are $\mathbb{Z}$-linearly
independent. -/
theorem rank_eq_rows_iff_linearIndependent_row {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    A.rank = m ↔ LinearIndependent ℤ A.row := by
  obtain ⟨k, H, U, hH⟩ := A.exists_isHermiteDecomposition
  have hrank : (A.map ((↑) : ℤ → ℚ)).rank = A.rank :=
    (hH.rank_map_eq (R := ℚ)).trans hH.rank_eq.symm
  calc
    A.rank = m ↔ (A.map ((↑) : ℤ → ℚ)).rank = Fintype.card (Fin m) := by
      rw [hrank, Fintype.card_fin]
    _ ↔ Function.Injective (A.map ((↑) : ℤ → ℚ)).vecMul :=
      Matrix.rank_eq_card_iff_vecMul_injective _
    _ ↔ LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row := Matrix.vecMul_injective_iff
    _ ↔ LinearIndependent ℤ A.row := Matrix.linearIndependent_rat_row_iff

/-- An $m \times n$ integer matrix has rank $m$ if and only if its maximal-minor greatest common
divisor is strictly positive. -/
theorem rank_eq_rows_iff_minorGcd_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    A.rank = m ↔ 0 < A.minorGcd :=
  rank_eq_rows_iff_linearIndependent_row.trans A.minorGcd_pos_iff.symm

/-- Every full-row-rank $m \times n$ integer matrix has at least as many columns as rows. -/
theorem rows_le_cols_of_rank_eq_rows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.rank = m) :
    m ≤ n :=
  hA ▸ A.rank_le_width

/-- The absolute value of `A.minorGcd` divides `maxSubdet A`. -/
theorem minorGcd_natAbs_dvd_maxSubdet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.minorGcd.natAbs ∣ maxSubdet A := by
  by_cases hne : (Finset.univ : Finset (Fin m ↪ Fin n)).Nonempty
  · obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun e : Fin m ↪ Fin n ↦ (A.submatrix id e).det.natAbs)
    rw [maxSubdet_def, he]
    exact Int.natAbs_dvd_natAbs.mpr (A.minorGcd_dvd e)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [maxSubdet_def, hne]

/-- For a full-row-rank integer matrix $A$, the maximal-minor greatest common divisor is bounded
above by the largest maximal subdeterminant `maxSubdet A`. -/
theorem minorGcd_le_maxSubdet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.rank = m) :
    A.minorGcd ≤ (maxSubdet A : ℤ) := by
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (rank_eq_rows_iff_linearIndependent_row.mp hA)
  have hmax : 0 < maxSubdet A :=
    lt_of_lt_of_le (Int.natAbs_pos.mpr he) (natAbs_det_submatrix_le_maxSubdet A e)
  have hle : A.minorGcd.natAbs ≤ maxSubdet A :=
    Nat.le_of_dvd hmax (minorGcd_natAbs_dvd_maxSubdet A)
  have hcast : (A.minorGcd.natAbs : ℤ) ≤ (maxSubdet A : ℤ) := by exact_mod_cast hle
  rwa [Int.ofNat_natAbs_of_nonneg A.minorGcd_nonneg] at hcast

/-- Left multiplication by an invertible $m \times m$ integer matrix preserves `maxSubdet`. -/
theorem maxSubdet_unit_mul {m n : ℕ} (U : GL (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    maxSubdet ((U : Matrix (Fin m) (Fin m) ℤ) * A) = maxSubdet A := by
  rw [maxSubdet_def, maxSubdet_def]
  have hU : (U : Matrix (Fin m) (Fin m) ℤ).det.natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp (Matrix.isUnits_det_units U)
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  rw [Matrix.det_submatrix_mul_left, Int.natAbs_mul, hU, one_mul]

/-- Selecting a subset of columns via an embedding does not increase `maxSubdet`. -/
theorem maxSubdet_submatrix_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : Fin k ↪ Fin n) :
    maxSubdet (A.submatrix id f) ≤ maxSubdet A := by
  rw [maxSubdet_def]
  refine Finset.sup_le fun e _ ↦ ?_
  change ((A.submatrix id (e.trans f)).det).natAbs ≤ maxSubdet A
  exact natAbs_det_submatrix_le_maxSubdet A (e.trans f)

/-- Permuting the columns of $A$ preserves `maxSubdet`. -/
theorem maxSubdet_submatrix_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) :
    maxSubdet (A.submatrix id σ) = maxSubdet A := by
  refine le_antisymm (maxSubdet_submatrix_le A σ.toEmbedding) ?_
  have h := maxSubdet_submatrix_le (A.submatrix id σ) σ.symm.toEmbedding
  simpa [Matrix.submatrix_submatrix] using h

/-- Selecting a subset of columns via an embedding preserves divisibility by `A.minorGcd`. -/
theorem minorGcd_dvd_minorGcd_submatrix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : Fin k ↪ Fin n) :
    A.minorGcd ∣ (A.submatrix id f).minorGcd := by
  refine Matrix.dvd_minorGcd_iff.mpr fun e ↦ ?_
  change A.minorGcd ∣ (A.submatrix id (e.trans f)).det
  exact A.minorGcd_dvd (e.trans f)

/-- Permuting the columns of $A$ preserves `Matrix.minorGcd`. -/
theorem minorGcd_submatrix_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) :
    (A.submatrix id σ).minorGcd = A.minorGcd := by
  refine dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) A.normalize_minorGcd ?_
    (minorGcd_dvd_minorGcd_submatrix A σ.toEmbedding)
  have h := minorGcd_dvd_minorGcd_submatrix (A.submatrix id σ) σ.symm.toEmbedding
  simpa [Matrix.submatrix_submatrix] using h

/-- Right multiplication by an arbitrary integer matrix multiplies maximal minors by integer
combinations of maximal minors, so `A.minorGcd` divides `(A * B).minorGcd`. -/
theorem minorGcd_dvd_mul_right {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin n) ℤ) :
    A.minorGcd ∣ (A * B).minorGcd := by
  have hc : ∀ (f : Fin k → Fin k) (g : Fin k → Fin m), A.minorGcd ∣ (A.submatrix f g).det := by
    intro f g
    by_cases hf : Function.Injective f
    swap
    · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
      rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [hfeq])]
      exact dvd_zero _
    by_cases hg : Function.Injective g
    swap
    · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
      rw [Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
      exact dvd_zero _
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    let emb : Fin k ↪ Fin m := ⟨g, hg⟩
    have hsub : A.submatrix f g = (A.submatrix id emb).submatrix τ id := rfl
    rw [hsub, Matrix.det_permute]
    exact (A.minorGcd_dvd emb).mul_left _
  refine Matrix.dvd_minorGcd_iff.mpr fun e ↦ ?_
  simpa only [Matrix.one_mul] using Matrix.dvd_det_submatrix_mul_mul hc 1 B id e

/-- Right multiplication by a unimodular $n \times n$ integer matrix preserves the greatest common
divisor of all $m \times m$ subdeterminants. -/
theorem minorGcd_mul_unimodular {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℤ)
    {V : Matrix (Fin n) (Fin n) ℤ} (hV : IsUnit V.det) :
    (C * V).minorGcd = C.minorGcd := by
  refine dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) C.normalize_minorGcd ?_
    (minorGcd_dvd_mul_right C V)
  have hinv := minorGcd_dvd_mul_right (C * V) V⁻¹
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.mul_one] at hinv

/-- Right multiplication by an element of $\mathrm{GL}_n(\mathbb{Z})$ preserves the greatest
common divisor of all $m \times m$ subdeterminants. -/
theorem minorGcd_mul_gl {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℤ) (V : GL (Fin n) ℤ) :
    (C * (V : Matrix (Fin n) (Fin n) ℤ)).minorGcd = C.minorGcd :=
  minorGcd_mul_unimodular C (Matrix.isUnits_det_units V)

/-- The greatest common divisor of all $m \times m$ subdeterminants of an $m \times n$ integer
matrix vanishes if and only if its rows are $\mathbb{Z}$-linearly dependent. -/
theorem minorGcd_eq_zero_iff_not_linearIndependent_row {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℤ) :
    C.minorGcd = 0 ↔ ¬ LinearIndependent ℤ C.row := by
  simpa using C.minorGcd_ne_zero_iff.not

/-! ### Lower-triangular column Hermite decomposition -/

/-- A column-style lower-triangular Hermite decomposition
$A U = \begin{pmatrix} D & 0 \end{pmatrix}$ of an $m \times n$ integer matrix $A$, where
$m \le n$, $D \in \mathbb{Z}^{m \times m}$ is lower triangular with strictly positive diagonal
entries, and $U \in \mathbb{Z}^{n \times n}$ is unimodular. -/
def IsLowerHermiteDecomposition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin m) ℤ) (U : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  m ≤ n ∧ D.IsLowerTriangular ∧ (∀ i : Fin m, 0 < D i i) ∧
    IsUnit U.det ∧ A * U = Matrix.hermitePad D n

/-- Unfolding characterization of `IsLowerHermiteDecomposition`. -/
theorem isLowerHermiteDecomposition_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin m) ℤ) (U : Matrix (Fin n) (Fin n) ℤ) :
    IsLowerHermiteDecomposition A D U ↔
      m ≤ n ∧ D.IsLowerTriangular ∧ (∀ i : Fin m, 0 < D i i) ∧
        IsUnit U.det ∧ A * U = Matrix.hermitePad D n := by
  rfl

namespace IsLowerHermiteDecomposition

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {D : Matrix (Fin m) (Fin m) ℤ}
  {U : Matrix (Fin n) (Fin n) ℤ}

/-- A matrix admitting a lower-triangular Hermite decomposition has at least as many columns as
rows. -/
theorem rows_le_cols (h : IsLowerHermiteDecomposition A D U) : m ≤ n :=
  (isLowerHermiteDecomposition_def A D U |>.mp h).1

/-- The square factor $D$ in a lower-triangular Hermite decomposition is lower triangular. -/
theorem isLowerTriangular (h : IsLowerHermiteDecomposition A D U) : D.IsLowerTriangular :=
  (isLowerHermiteDecomposition_def A D U |>.mp h).2.1

/-- Every diagonal entry of $D$ in a lower-triangular Hermite decomposition is positive. -/
theorem diag_pos (h : IsLowerHermiteDecomposition A D U) (i : Fin m) : 0 < D i i :=
  (isLowerHermiteDecomposition_def A D U |>.mp h).2.2.1 i

/-- The column transformation matrix $U$ in a lower-triangular Hermite decomposition is
unimodular. -/
theorem isUnit_det (h : IsLowerHermiteDecomposition A D U) : IsUnit U.det :=
  (isLowerHermiteDecomposition_def A D U |>.mp h).2.2.2.1

/-- The unimodular transformation $U$ brings $A$ to $\begin{pmatrix} D & 0 \end{pmatrix}$. -/
theorem mul_eq_hermitePad (h : IsLowerHermiteDecomposition A D U) :
    A * U = Matrix.hermitePad D n :=
  (isLowerHermiteDecomposition_def A D U |>.mp h).2.2.2.2

/-- The determinant of $D$ equals the product of its diagonal entries. -/
theorem det_eq_prod_diag (h : IsLowerHermiteDecomposition A D U) :
    D.det = ∏ i : Fin m, D i i :=
  Matrix.det_of_isLowerTriangular D h.isLowerTriangular

/-- The determinant of $D$ in a lower-triangular Hermite decomposition is strictly positive. -/
theorem det_pos (h : IsLowerHermiteDecomposition A D U) : 0 < D.det := by
  rw [h.det_eq_prod_diag]
  exact Finset.prod_pos fun i _ ↦ h.diag_pos i

/-- Reconstruction identity $A = \begin{pmatrix} D & 0 \end{pmatrix} U^{-1}$. -/
theorem eq_hermitePad_mul_inv (h : IsLowerHermiteDecomposition A D U) :
    A = Matrix.hermitePad D n * U⁻¹ := by
  rw [← h.mul_eq_hermitePad, Matrix.mul_assoc, Matrix.mul_nonsing_inv U h.isUnit_det,
    Matrix.mul_one]

end IsLowerHermiteDecomposition

/-- Every full-row-rank $m \times n$ integer matrix admits a column-style lower-triangular Hermite
decomposition $A U = \begin{pmatrix} D & 0 \end{pmatrix}$ with $U$ unimodular and $D$ lower
triangular of positive diagonal. -/
theorem exists_isLowerHermiteDecomposition {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.rank = m) :
    ∃ (D : Matrix (Fin m) (Fin m) ℤ) (U : Matrix (Fin n) (Fin n) ℤ),
      IsLowerHermiteDecomposition A D U := by
  let P : Matrix (Fin m) (Fin m) ℤ := (1 : Matrix (Fin m) (Fin m) ℤ).submatrix Fin.revPerm id
  have hP : IsUnit P.det := by
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
    exact Units.isUnit _
  let A' : Matrix (Fin m) (Fin n) ℤ := A.submatrix Fin.revPerm id
  have hPA : P * A = A' := by
    ext i j
    simp [P, A', Matrix.mul_apply, Matrix.one_apply]
  have hA'rank : A'.rank = m := by
    rw [← hPA, Matrix.rank_mul_eq_right_of_isUnit_det P A hP]
    exact hA
  obtain ⟨k, H, U₀, hH⟩ := A'.exists_isHermiteDecomposition
  have hk : k = m := hH.rank_eq.symm.trans hA'rank
  subst k
  have hm : m ≤ n := hH.le
  let D : Matrix (Fin m) (Fin m) ℤ := H.submatrix Fin.revPerm Fin.revPerm
  have hDlow : D.IsLowerTriangular := fun i j hij ↦
    hH.isHermiteNormalForm.isUpperTriangular (Fin.rev_lt_rev.mpr hij)
  have hDpos : ∀ i : Fin m, 0 < D i i := fun i ↦
    hH.isHermiteNormalForm.diag_pos (Fin.revPerm i)
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let τ : Equiv.Perm (Fin n) :=
    e.permCongr (Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin (n - m))))
  let U : Matrix (Fin n) (Fin n) ℤ := (U₀ : Matrix (Fin n) (Fin n) ℤ).submatrix id τ
  have hU : IsUnit U.det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (Matrix.isUnits_det_units U₀)
  refine ⟨D, U, (isLowerHermiteDecomposition_def A D U).mpr ⟨hm, hDlow, hDpos, hU, ?_⟩⟩
  ext i j
  have hAU₀ : (A * (U₀ : Matrix (Fin n) (Fin n) ℤ)) i =
      (Matrix.hermitePad H n) (Fin.revPerm i) := by
    ext l
    have h1 := congr_fun (congr_fun hH.mul_eq_hermitePad (Fin.revPerm i)) l
    simpa [A', Matrix.mul_apply] using h1
  have hAU : (A * U) i j = (Matrix.hermitePad H n) (Fin.revPerm i) (τ j) := by
    change ((A * (U₀ : Matrix (Fin n) (Fin n) ℤ)).submatrix id τ) i j = _
    rw [Matrix.submatrix_apply, id_eq, hAU₀]
  rw [hAU]
  by_cases hj : (j : ℕ) < m
  · have hej : e (Sum.inl ⟨j, hj⟩) = j := by
      ext
      simp [e]
    have hτj : τ j = e (Sum.inl (Fin.revPerm ⟨j, hj⟩)) := by
      rw [← congr_arg τ hej]
      simp [τ]
    have hτlt : (τ j : ℕ) < m := by
      rw [hτj]
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
        Fin.val_castAdd]
      exact (Fin.revPerm ⟨j, hj⟩).isLt
    have hidx : (⟨(τ j : ℕ), hτlt⟩ : Fin m) = Fin.revPerm ⟨j, hj⟩ := by
      apply Fin.ext
      change (τ j : ℕ) = (Fin.revPerm ⟨j, hj⟩ : ℕ)
      rw [hτj]
      simp [e]
    simp [Matrix.hermitePad_apply, hj, hτlt, hidx, D]
  · have hjge : m ≤ (j : ℕ) := not_lt.mp hj
    have hej : e (Sum.inr ⟨j - m, by omega⟩) = j := by
      ext
      simp [e]
      omega
    have hτj : τ j = j :=
      calc
        τ j = τ (e (Sum.inr ⟨j - m, by omega⟩)) := congr_arg τ hej.symm
        _ = e (Sum.inr ⟨j - m, by omega⟩) := by simp [τ]
        _ = j := hej
    rw [hτj]
    simp [Matrix.hermitePad_apply, hj]

/-- In a lower-triangular Hermite decomposition $A U = \begin{pmatrix} D & 0 \end{pmatrix}$, the
maximal-minor greatest common divisor `A.minorGcd` equals $\det(D)$. -/
theorem minorGcd_eq_det_of_isLowerHermiteDecomposition {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {D : Matrix (Fin m) (Fin m) ℤ}
    {U : Matrix (Fin n) (Fin n) ℤ} (h : IsLowerHermiteDecomposition A D U) :
    A.minorGcd = D.det := by
  rw [← minorGcd_mul_unimodular A h.isUnit_det, h.mul_eq_hermitePad]
  refine Int.dvd_antisymm (Matrix.minorGcd_nonneg _) h.det_pos.le ?_ ?_
  · have hsub := (Matrix.hermitePad D n).minorGcd_dvd (Fin.castLEEmb h.rows_le_cols)
    rwa [Fin.coe_castLEEmb, Matrix.submatrix_hermitePad D h.rows_le_cols] at hsub
  · refine Matrix.dvd_minorGcd_iff.mpr fun e ↦ ?_
    by_cases hall : ∀ j : Fin m, (e j : ℕ) < m
    · let f : Fin m → Fin m := fun j ↦ ⟨e j, hall j⟩
      have hfinj : Function.Injective f := by
        intro a b hab
        simp only [f, Fin.mk.injEq] at hab
        exact e.injective (Fin.ext hab)
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have heq : (Matrix.hermitePad D n).submatrix id e = D.submatrix id σ := by
        ext i j
        simp [σ, f, Matrix.hermitePad_apply, hall j]
      rw [heq, Matrix.det_permute']
      exact dvd_mul_left D.det _
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hzero : ((Matrix.hermitePad D n).submatrix id e).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by
          rw [Matrix.submatrix_apply, id_eq]
          exact Matrix.hermitePad_apply_of_le D i hj
      rw [hzero]
      exact dvd_zero _

/-- Since $\det(D) > 0$ in a lower-triangular Hermite decomposition, $|\det(D)|$ also equals
`A.minorGcd`. -/
theorem abs_det_eq_minorGcd_of_isLowerHermiteDecomposition {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {D : Matrix (Fin m) (Fin m) ℤ}
    {U : Matrix (Fin n) (Fin n) ℤ} (h : IsLowerHermiteDecomposition A D U) :
    |D.det| = A.minorGcd := by
  rw [abs_of_pos h.det_pos, minorGcd_eq_det_of_isLowerHermiteDecomposition h]

/-! ### Classical adjoint, Jacobi's complementary minor theorem, and unimodular inverses -/

/-- The classical adjoint $A^*$ (adjugate matrix) of an $n \times n$ matrix $A$. -/
def classicalAdjoint {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  A.adjugate

/-- Unfolding equation identifying `classicalAdjoint` with `Matrix.adjugate`. -/
theorem classicalAdjoint_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    classicalAdjoint A = A.adjugate := by
  rfl

/-- Entrywise evaluation of `classicalAdjoint`. -/
@[simp, grind =]
theorem classicalAdjoint_apply {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    classicalAdjoint A i j = A.adjugate i j := by
  rfl

/-- **Jacobi's complementary minor theorem (subset form over a commutative ring).** For a square
matrix $A$ over a commutative ring $R$ and index subsets $I, J \subseteq [n]$ of cardinality
$p \ge 1$, the minor of `classicalAdjoint A` on $I \times J$ equals
$(-1)^{\sum I + \sum J} \det(A_{J^c \times I^c}) \det(A)^{p - 1}$. -/
theorem det_submatrixFinset_classicalAdjoint {n p : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {I J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = p)
    (hp1 : 1 ≤ p) :
    ((classicalAdjoint A).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
      (-1 : R) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) *
        (A.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det *
        A.det ^ (p - 1) := by
  have hpn : p ≤ n := by simpa [hI] using I.card_le_univ
  have hIc : Iᶜ.card = n - p := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hJc : Jᶜ.card = n - p := by rw [Finset.card_compl, Fintype.card_fin, hJ]
  let X := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  suffices hX :
      ((X.adjugate).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
        (-1 : MvPolynomial (Fin n × Fin n) ℤ) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) *
          (X.submatrix (Jᶜ.orderEmbOfFin hJc) (Iᶜ.orderEmbOfFin hIc)).det *
          X.det ^ (p - 1) by
    let φ : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] R :=
      MvPolynomial.aeval fun ij : Fin n × Fin n ↦ A ij.1 ij.2
    have hmap : φ.mapMatrix X = A := Matrix.mvPolynomialX_mapMatrix_aeval ℤ A
    have hLHS :
        φ (((X.adjugate).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det) =
          ((classicalAdjoint A).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
      rw [classicalAdjoint_def, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
        ← AlgHom.mapMatrix_apply, AlgHom.map_adjugate, hmap]
    have hRHS_minor :
        φ ((X.submatrix (Jᶜ.orderEmbOfFin hJc) (Iᶜ.orderEmbOfFin hIc)).det) =
          (A.submatrix (Jᶜ.orderEmbOfFin hJc) (Iᶜ.orderEmbOfFin hIc)).det := by
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
        ← AlgHom.mapMatrix_apply, hmap]
    have hRHS_det : φ X.det = A.det := by
      rw [AlgHom.map_det, hmap]
    have eval_hX := congr_arg φ hX
    rw [hLHS, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hRHS_minor, hRHS_det]
      at eval_hX
    exact eval_hX
  apply mul_left_cancel₀ (Matrix.det_mvPolynomialX_ne_zero (Fin n) ℤ)
  have hjac := Matrix.det_mul_det_submatrix_adjugate X (k := n - p) hJc hIc
  have hnp : n - (n - p) = p := by omega
  let e : Fin p ≃ Fin (n - (n - p)) := finCongr hnp.symm
  have hI'' : Iᶜᶜ.card = n - (n - p) := by rw [Finset.card_compl, Fintype.card_fin, hIc]
  have hJ'' : Jᶜᶜ.card = n - (n - p) := by rw [Finset.card_compl, Fintype.card_fin, hJc]
  have hI_emb : (Iᶜᶜ.orderEmbOfFin hI'') ∘ e = I.orderEmbOfFin hI := by
    have hsm1 : StrictMono ((Iᶜᶜ.orderEmbOfFin hI'') ∘ e) :=
      (Iᶜᶜ.orderEmbOfFin hI'').strictMono.comp fun _ _ h ↦ h
    have hsm2 : StrictMono (I.orderEmbOfFin hI) := (I.orderEmbOfFin hI).strictMono
    have hrng : Set.range ((Iᶜᶜ.orderEmbOfFin hI'') ∘ e) = Set.range (I.orderEmbOfFin hI) := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin,
        Finset.range_orderEmbOfFin, compl_compl]
    exact (hsm1.range_inj_of_wellFoundedLT hsm2).mp hrng
  have hJ_emb : (Jᶜᶜ.orderEmbOfFin hJ'') ∘ e = J.orderEmbOfFin hJ := by
    have hsm1 : StrictMono ((Jᶜᶜ.orderEmbOfFin hJ'') ∘ e) :=
      (Jᶜᶜ.orderEmbOfFin hJ'').strictMono.comp fun _ _ h ↦ h
    have hsm2 : StrictMono (J.orderEmbOfFin hJ) := (J.orderEmbOfFin hJ).strictMono
    have hrng : Set.range ((Jᶜᶜ.orderEmbOfFin hJ'') ∘ e) = Set.range (J.orderEmbOfFin hJ) := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin,
        Finset.range_orderEmbOfFin, compl_compl]
    exact (hsm1.range_inj_of_wellFoundedLT hsm2).mp hrng
  have hadj_eq :
      ((X.adjugate).submatrix (Iᶜᶜ.orderEmbOfFin hI'') (Jᶜᶜ.orderEmbOfFin hJ'')).det =
        ((X.adjugate).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    simp only [Matrix.submatrix_submatrix, hI_emb, hJ_emb]
  have hsign :
      (-1 : MvPolynomial (Fin n × Fin n) ℤ) ^ (∑ i ∈ Jᶜ, (i : ℕ) + ∑ j ∈ Iᶜ, (j : ℕ)) =
        (-1 : MvPolynomial (Fin n × Fin n) ℤ) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) := by
    have hsumI := Finset.sum_add_sum_compl I (fun x : Fin n ↦ (x : ℕ))
    have hsumJ := Finset.sum_add_sum_compl J (fun x : Fin n ↦ (x : ℕ))
    have hparity :
        (∑ i ∈ Jᶜ, (i : ℕ) + ∑ j ∈ Iᶜ, (j : ℕ)) + (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) =
          2 * ∑ x : Fin n, (x : ℕ) := by
      omega
    calc
      (-1 : MvPolynomial (Fin n × Fin n) ℤ) ^ (∑ i ∈ Jᶜ, (i : ℕ) + ∑ j ∈ Iᶜ, (j : ℕ)) =
          (-1) ^ (∑ i ∈ Jᶜ, (i : ℕ) + ∑ j ∈ Iᶜ, (j : ℕ)) *
            ((-1) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) *
              (-1) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ))) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1) ^ ((∑ i ∈ Jᶜ, (i : ℕ) + ∑ j ∈ Iᶜ, (j : ℕ)) +
            (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ))) *
            (-1) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) := by
        rw [← mul_assoc, ← pow_add]
      _ = (-1) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) := by
        rw [hparity, pow_mul, neg_one_sq, one_pow, one_mul]
  have hpow : X.det ^ (n - (n - p)) = X.det * X.det ^ (p - 1) := by
    rw [hnp, ← pow_succ', Nat.sub_add_cancel hp1]
  rw [hadj_eq, hsign, hpow] at hjac
  linear_combination hjac

/-- **Jacobi's complementary minor theorem (subset form over $\mathbb{R}$).** -/
theorem det_submatrixFinset_classicalAdjoint_real {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {I J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = p) (hp1 : 1 ≤ p) :
    ((classicalAdjoint A).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
      (-1 : ℝ) ^ (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ)) *
        (A.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det *
        A.det ^ (p - 1) :=
  det_submatrixFinset_classicalAdjoint A hI hJ hp1

/-- Cofactor expansion of each entry of `classicalAdjoint A`: the $(i, j)$ entry equals
$(-1)^{i + j}$ times the $(j, i)$ complementary $(n - 1) \times (n - 1)$ minor of $A$. -/
theorem classicalAdjoint_eq_cofactor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    classicalAdjoint A i j =
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) *
        (A.submatrix
          ((Finset.univ.erase j).orderEmbOfFin (k := n - 1) (by simp))
          ((Finset.univ.erase i).orderEmbOfFin (k := n - 1) (by simp))).det := by
  have hI : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  have hJ : ({j} : Finset (Fin n)).card = 1 := Finset.card_singleton j
  have hjac := det_submatrixFinset_classicalAdjoint A hI hJ le_rfl
  have hi0 : ({i} : Finset (Fin n)).orderEmbOfFin hI 0 = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({i} : Finset (Fin n)) hI 0)
  have hj0 : ({j} : Finset (Fin n)).orderEmbOfFin hJ 0 = j :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({j} : Finset (Fin n)) hJ 0)
  rw [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply, hi0, hj0,
    Finset.sum_singleton, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one] at hjac
  have hIc : ({i} : Finset (Fin n))ᶜ.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hI]
  have hJc : ({j} : Finset (Fin n))ᶜ.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hJ]
  have hEi : (Finset.univ.erase i).card = n - 1 := by simp
  have hEj : (Finset.univ.erase j).card = n - 1 := by simp
  have hsub :
      A.submatrix (({j} : Finset (Fin n))ᶜ.orderEmbOfFin hJc)
          (({i} : Finset (Fin n))ᶜ.orderEmbOfFin hIc) =
        A.submatrix ((Finset.univ.erase j).orderEmbOfFin hEj)
          ((Finset.univ.erase i).orderEmbOfFin hEi) := by
    congr 1
    · exact ((({j} : Finset (Fin n))ᶜ.orderEmbOfFin hJc).strictMono.range_inj_of_wellFoundedLT
        ((Finset.univ.erase j).orderEmbOfFin hEj).strictMono).mp
        (by simp [Finset.range_orderEmbOfFin, Finset.compl_singleton])
    · exact ((({i} : Finset (Fin n))ᶜ.orderEmbOfFin hIc).strictMono.range_inj_of_wellFoundedLT
        ((Finset.univ.erase i).orderEmbOfFin hEi).strictMono).mp
        (by simp [Finset.range_orderEmbOfFin, Finset.compl_singleton])
  rwa [hsub] at hjac

/-- Cofactor expansion of `classicalAdjoint A` written via `submatrixFinset` on
`Finset.univ.erase j` and `Finset.univ.erase i`. -/
theorem classicalAdjoint_eq_cofactor_submatrixFinset {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    classicalAdjoint A i j =
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) *
        ((submatrixFinset A (Finset.univ.erase j) (Finset.univ.erase i)).reindex
          (finCongr (m := n - 1) (by simp)) (finCongr (m := n - 1) (by simp))).det := by
  rw [classicalAdjoint_eq_cofactor, submatrixFinset_reindex]

/-- **Jacobi's complementary minor theorem (two-line permutation form over a commutative ring).**
For permutations $i, j \in S_n$ representing $\sigma = \binom{i_1 \dots i_n}{j_1 \dots j_n}$ via
$\sigma = i^{-1} \circ j$, and $1 \le p \le n$, the minor of `classicalAdjoint A` on
$(i_1, \dots, i_p) \times (j_1, \dots, j_p)$ equals
$\mathrm{sign}(\sigma) \det(A_{(j_{p+1}, \dots, j_n) \times (i_{p+1}, \dots, i_n)}) \det(A)^{p-1}$.
-/
theorem det_classicalAdjoint_submatrix_perm_commRing {n p : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Equiv.Perm (Fin n)) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    ((classicalAdjoint A).submatrix
        (fun k : Fin p ↦ i (Fin.castLE hpn k))
        (fun k : Fin p ↦ j (Fin.castLE hpn k))).det =
      ((Equiv.Perm.sign (i.symm.trans j) : ℤ) : R) *
        (A.submatrix
          (fun k : Fin (n - p) ↦ j (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))
          (fun k : Fin (n - p) ↦ i (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))).det *
        A.det ^ (p - 1) := by
  let E : Fin (n - p) ⊕ Fin p ≃ Fin n :=
    (Equiv.sumComm (Fin (n - p)) (Fin p)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hpn)))
  let P : Fin (n - p) ⊕ Fin p ≃ Fin n := E.trans j
  let Q : Fin (n - p) ⊕ Fin p ≃ Fin n := E.trans i
  let X := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  suffices hX :
      ((X.adjugate).submatrix
          (fun k : Fin p ↦ i (Fin.castLE hpn k))
          (fun k : Fin p ↦ j (Fin.castLE hpn k))).det =
        ((Equiv.Perm.sign (i.symm.trans j) : ℤ) : MvPolynomial (Fin n × Fin n) ℤ) *
          (X.submatrix
            (fun k : Fin (n - p) ↦ j (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))
            (fun k : Fin (n - p) ↦ i (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))).det *
          X.det ^ (p - 1) by
    let φ : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] R :=
      MvPolynomial.aeval fun ij : Fin n × Fin n ↦ A ij.1 ij.2
    have hmap : φ.mapMatrix X = A := Matrix.mvPolynomialX_mapMatrix_aeval ℤ A
    have hLHS :
        φ (((X.adjugate).submatrix
            (fun k : Fin p ↦ i (Fin.castLE hpn k))
            (fun k : Fin p ↦ j (Fin.castLE hpn k))).det) =
          ((classicalAdjoint A).submatrix
            (fun k : Fin p ↦ i (Fin.castLE hpn k))
            (fun k : Fin p ↦ j (Fin.castLE hpn k))).det := by
      rw [classicalAdjoint_def, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
        ← AlgHom.mapMatrix_apply, AlgHom.map_adjugate, hmap]
    have hRHS_minor :
        φ ((X.submatrix
            (fun k : Fin (n - p) ↦ j (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))
            (fun k : Fin (n - p) ↦ i (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))).det) =
          (A.submatrix
            (fun k : Fin (n - p) ↦ j (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))
            (fun k : Fin (n - p) ↦ i (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))).det := by
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
        ← AlgHom.mapMatrix_apply, hmap]
    have hRHS_det : φ X.det = A.det := by
      rw [AlgHom.map_det, hmap]
    have hsign_map :
        φ ((Equiv.Perm.sign (i.symm.trans j) : ℤ) : MvPolynomial (Fin n × Fin n) ℤ) =
          ((Equiv.Perm.sign (i.symm.trans j) : ℤ) : R) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (i.symm.trans j)) with h | h <;> simp [h]
    have eval_hX := congr_arg φ hX
    rw [hLHS, map_mul, map_mul, map_pow, hsign_map, hRHS_minor, hRHS_det] at eval_hX
    exact eval_hX
  apply mul_left_cancel₀ (Matrix.det_mvPolynomialX_ne_zero (Fin n) ℤ)
  let B := X.submatrix P Q
  let C := (X.adjugate).submatrix Q P
  have hBC : B * C = Matrix.fromBlocks (X.det • 1) 0 0 (X.det • 1) := by
    ext (a | a) (b | b) <;> simp [B, C, Matrix.mul_adjugate, Matrix.one_apply]
  rw [← Matrix.fromBlocks_toBlocks B, ← Matrix.fromBlocks_toBlocks C,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hBC
  have hBM : B * Matrix.fromBlocks 1 C.toBlocks₁₂ 0 C.toBlocks₂₂ =
      Matrix.fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (X.det • 1) := by
    rw [← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
    simp [hBC.2.1, hBC.2.2.2]
  have hQP : Q.symm.trans P = i.symm.trans j := by
    ext x
    simp [P, Q]
  have hBdet : B.det =
      ((Equiv.Perm.sign (i.symm.trans j) : ℤ) : MvPolynomial (Fin n × Fin n) ℤ) * X.det := by
    have hB : B = X.reindex P.symm Q.symm := rfl
    rw [hB, Matrix.det_reindex, Equiv.symm_symm, hQP]
  have hdet := congr_arg Matrix.det hBM
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, hBdet] at hdet
  simp only [Matrix.det_one, one_mul, mul_one, Fintype.card_fin] at hdet
  set ε : MvPolynomial (Fin n × Fin n) ℤ :=
    ((Equiv.Perm.sign (i.symm.trans j) : ℤ) : MvPolynomial (Fin n × Fin n) ℤ)
  have hε : ε ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (i.symm.trans j)) with h | h <;> simp [ε, h]
  have hC₂₂ : C.toBlocks₂₂ =
      (X.adjugate).submatrix
        (fun k : Fin p ↦ i (Fin.castLE hpn k))
        (fun k : Fin p ↦ j (Fin.castLE hpn k)) := by
    ext a b
    rfl
  have hB₁₁ : B.toBlocks₁₁ =
      X.submatrix
        (fun k : Fin (n - p) ↦ j (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))
        (fun k : Fin (n - p) ↦ i (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k))) := by
    ext a b
    rfl
  have hpow : X.det ^ p = X.det * X.det ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp1]
  rw [← hC₂₂, ← hB₁₁]
  rw [hpow] at hdet
  linear_combination ε * hdet - X.det * C.toBlocks₂₂.det * hε

/-- **Jacobi's complementary minor theorem (two-line permutation form over $\mathbb{R}$).** -/
theorem det_classicalAdjoint_submatrix_perm {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Equiv.Perm (Fin n)) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    ((classicalAdjoint A).submatrix
        (fun k : Fin p ↦ i (Fin.castLE hpn k))
        (fun k : Fin p ↦ j (Fin.castLE hpn k))).det =
      ((Equiv.Perm.sign (i.symm.trans j) : ℤ) : ℝ) *
        (A.submatrix
          (fun k : Fin (n - p) ↦ j (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))
          (fun k : Fin (n - p) ↦ i (Fin.cast (Nat.add_sub_of_le hpn) (Fin.natAdd p k)))).det *
        A.det ^ (p - 1) :=
  det_classicalAdjoint_submatrix_perm_commRing A i j hp1 hpn

private theorem pow_eq_one_or_neg_one {R : Type*} [CommRing R] {c : R} (hc : c = 1 ∨ c = -1)
    (k : ℕ) :
    c ^ k = 1 ∨ c ^ k = -1 := by
  induction k with
  | zero => exact Or.inl (pow_zero c)
  | succ k ih =>
    rcases ih with hk | hk <;> rcases hc with h | h
    · left
      rw [pow_succ, hk, h, one_mul]
    · right
      rw [pow_succ, hk, h, one_mul]
    · right
      rw [pow_succ, hk, h, mul_one]
    · left
      rw [pow_succ, hk, h, neg_mul_neg, one_mul]

private theorem det_inv_submatrix_of_det_eq_one_or_neg_one {n p : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin n) (Fin n) R) (hU : U.det = 1 ∨ U.det = -1)
    {I J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = p) :
    ((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
        (U.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det ∨
      ((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
        -(U.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp hI
    have hJempty : J = ∅ := Finset.card_eq_zero.mp hJ
    have hIc : Iᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hI, Nat.sub_zero]
    have hJc : Jᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hJ, Nat.sub_zero]
    have hI_id : (Iᶜ.orderEmbOfFin hIc : Fin n → Fin n) = id :=
      ((Iᶜ.orderEmbOfFin hIc).strictMono.range_inj_of_wellFoundedLT strictMono_id).mp
        (by simp [Finset.range_orderEmbOfFin, hIempty])
    have hJ_id : (Jᶜ.orderEmbOfFin hJc : Fin n → Fin n) = id :=
      ((Jᶜ.orderEmbOfFin hJc).strictMono.range_inj_of_wellFoundedLT strictMono_id).mp
        (by simp [Finset.range_orderEmbOfFin, hJempty])
    simp only [Matrix.det_fin_zero, hI_id, hJ_id, Matrix.submatrix_id_id]
    rcases hU with h1 | h1 <;> simp [h1]
  · have hinv : U⁻¹ = U.det • classicalAdjoint U := by
      rw [Matrix.inv_def, classicalAdjoint_def]
      rcases hU with h1 | h1
      · simp [h1]
      · have hneg1 : Ring.inverse (-1 : R) = -1 := by
          change Ring.inverse (((-1 : Rˣ) : R)) = -1
          rw [Ring.inverse_unit]
          simp
        rw [h1, hneg1]
    have hsub : (U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) =
        U.det • (classicalAdjoint U).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) := by
      rw [hinv]
      rfl
    rw [hsub, Matrix.det_smul, Fintype.card_fin,
      det_submatrixFinset_classicalAdjoint U hI hJ hp]
    set M := (U.submatrix
      (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
      (Iᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det
    have h1 := pow_eq_one_or_neg_one hU p
    have h2 := pow_eq_one_or_neg_one (Or.inr rfl : (-1 : R) = 1 ∨ (-1 : R) = -1)
      (∑ a ∈ I, (a : ℕ) + ∑ b ∈ J, (b : ℕ))
    have h3 := pow_eq_one_or_neg_one hU (p - 1)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      rw [h1, h2, h3]
      simp

/-- For a real unimodular matrix $U \in \mathbb{R}^{n \times n}$ ($|\det(U)| = 1$) and any subsets
$I, J \subseteq [n]$ of equal cardinality $p$ (including $p = 0$), the $(I, J)$ subdeterminant of
$U^{-1}$ equals $\pm \det(U_{J^c \times I^c})$. -/
theorem det_inv_submatrix_unimodular_real {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : |U.det| = 1) {I J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = p) :
    ((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
        (U.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det ∨
      ((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
        -(U.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det :=
  det_inv_submatrix_of_det_eq_one_or_neg_one U ((abs_eq (zero_le_one' ℝ)).mp hU) hI hJ

/-- Absolute-value form of Jacobi's identity for inverses of real unimodular matrices:
$|\det((U^{-1})_{I \times J})| = |\det(U_{J^c \times I^c})|$. -/
theorem abs_det_inv_submatrix_unimodular_real {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : |U.det| = 1) {I J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = p) :
    |((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det| =
      |(U.submatrix
        (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
        (Iᶜ.orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det| := by
  rcases det_inv_submatrix_unimodular_real U hU hI hJ with h | h <;> simp [h]

/-- Signed complementary-minor identity for the inverse of a unimodular integer matrix
$U \in \mathbb{Z}^{n \times n}$. -/
theorem det_inv_submatrix_unimodular_int {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) {I J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = p) :
    ((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
        (U.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det ∨
      ((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
        -(U.submatrix
          (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          (Iᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det :=
  det_inv_submatrix_of_det_eq_one_or_neg_one U (Int.isUnit_iff.mp hU) hI hJ

/-- Natural-number absolute-value form of Jacobi's complementary-minor identity for the inverse of
a unimodular integer matrix $U \in \mathbb{Z}^{n \times n}$. -/
theorem natAbs_det_inv_submatrix_unimodular_int {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) {I J : Finset (Fin n)} (hI : I.card = p) (hJ : J.card = p) :
    ((U⁻¹).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det.natAbs =
      (U.submatrix
        (Jᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
        (Iᶜ.orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, hI]))).det.natAbs := by
  rcases det_inv_submatrix_unimodular_int U hU hI hJ with h | h <;> simp [h]

/-! ### One-indexed primes, prime-power support bounds, and truncated prime $\Omega$ -/

/-- The $1$-indexed $i$-th prime number $p_i$, satisfying $p_1 = 2$, $p_2 = 3$, and
$p_{i+1} = \mathrm{nth}\,\mathrm{Prime}\,i$. -/
noncomputable def nthPrimeOne (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i - 1)

/-- Unfolding equation for `nthPrimeOne`. -/
theorem nthPrimeOne_def (i : ℕ) : nthPrimeOne i = Nat.nth Nat.Prime (i - 1) := by
  rfl

/-- The first prime in $1$-indexed convention is $p_1 = 2$. -/
@[simp]
theorem nthPrimeOne_one : nthPrimeOne 1 = 2 := by
  simp [nthPrimeOne]

/-- The second prime in $1$-indexed convention is $p_2 = 3$. -/
@[simp]
theorem nthPrimeOne_two : nthPrimeOne 2 = 3 := by
  simp [nthPrimeOne]

/-- Shifting from $1$-indexed primes to $0$-indexed `Nat.nth Nat.Prime`. -/
theorem nthPrimeOne_succ (i : ℕ) : nthPrimeOne (i + 1) = Nat.nth Nat.Prime i := by
  simp [nthPrimeOne]

/-- For every $i \ge 1$, `nthPrimeOne i` is prime. -/
theorem prime_nthPrimeOne {i : ℕ} (hi : 1 ≤ i) : (nthPrimeOne i).Prime := by
  rw [← Nat.sub_add_cancel hi, nthPrimeOne_succ]
  exact Nat.prime_nth_prime (i - 1)

/-- The sequence `nthPrimeOne` is strictly increasing on $\{i \in \mathbb{N} \mid 1 \le i\}$. -/
theorem strictMonoOn_nthPrimeOne : StrictMonoOn nthPrimeOne (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [nthPrimeOne_def, nthPrimeOne_def]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Every prime $p_i$ with $i \ge 2$ is at least $3$. -/
theorem three_le_nthPrimeOne {i : ℕ} (hi : 2 ≤ i) : 3 ≤ nthPrimeOne i := by
  rw [← nthPrimeOne_two]
  exact strictMonoOn_nthPrimeOne.monotoneOn (by decide : (1 : ℕ) ≤ 2) (by omega : (1 : ℕ) ≤ i) hi

/-- The prime-power product bound
$p_2^m p_3^m \cdots p_{\lfloor N/m \rfloor}^m p_{\lceil N/m \rceil}^{N - m \lfloor N/m \rfloor}$
governing the subdeterminant ratio $\Gamma(A) / \gcd(A)$ for $m \times N$ integrally independent
matrices. -/
noncomputable def primeSupportBound (m N : ℕ) : ℕ :=
  (∏ i ∈ Finset.Icc 2 ⌊(N : ℚ) / (m : ℚ)⌋₊, nthPrimeOne i ^ m) *
    nthPrimeOne ⌈(N : ℚ) / (m : ℚ)⌉₊ ^ (N - m * ⌊(N : ℚ) / (m : ℚ)⌋₊)

/-- Unfolding equation for `primeSupportBound`. -/
theorem primeSupportBound_def (m N : ℕ) :
    primeSupportBound m N =
      (∏ i ∈ Finset.Icc 2 ⌊(N : ℚ) / (m : ℚ)⌋₊, nthPrimeOne i ^ m) *
        nthPrimeOne ⌈(N : ℚ) / (m : ℚ)⌉₊ ^ (N - m * ⌊(N : ℚ) / (m : ℚ)⌋₊) := by
  rfl

/-- Every value of `primeSupportBound` is strictly positive. -/
theorem primeSupportBound_pos (m N : ℕ) : 0 < primeSupportBound m N := by
  rw [primeSupportBound_def]
  refine Nat.mul_pos (Finset.prod_pos fun i _ ↦ ?_) ?_
  · exact Nat.pow_pos (Nat.prime_nth_prime _).pos
  · exact Nat.pow_pos (Nat.prime_nth_prime _).pos

private theorem rat_floor_div_nat_eq (m N : ℕ) (hm : 1 ≤ m) :
    ⌊(N : ℚ) / (m : ℚ)⌋₊ = N / m := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hnonneg : (0 : ℚ) ≤ (N : ℚ) / (m : ℚ) := div_nonneg (Nat.cast_nonneg N) hm_pos.le
  rw [Nat.floor_eq_iff hnonneg, le_div_iff₀ hm_pos, div_lt_iff₀ hm_pos]
  have hdiv := Nat.div_add_mod N m
  have hlt := Nat.mod_lt N hm
  constructor
  · exact_mod_cast (Nat.div_mul_le_self N m)
  · exact_mod_cast (show N < (N / m + 1) * m by
      calc
        N = m * (N / m) + N % m := hdiv.symm
        _ < m * (N / m) + m := by omega
        _ = (N / m + 1) * m := by ring)

private theorem primeSupportBound_eq_nat_div_mod {m N : ℕ} (hm : 1 ≤ m) :
    primeSupportBound m N =
      (∏ i ∈ Finset.Icc 2 (N / m), nthPrimeOne i ^ m) * nthPrimeOne (N / m + 1) ^ (N % m) := by
  have hfl := rat_floor_div_nat_eq m N hm
  have hsub : N - m * (N / m) = N % m := by
    have hdiv := Nat.div_add_mod N m
    omega
  rw [primeSupportBound_def, hfl, hsub]
  rcases Nat.eq_zero_or_pos (N % m) with hmod | hmod
  · simp [hmod]
  · have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hdiv := Nat.div_add_mod N m
    have hlt := Nat.mod_lt N hm
    have hceil : ⌈(N : ℚ) / (m : ℚ)⌉₊ = N / m + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one,
        lt_div_iff₀ hm_pos, div_le_iff₀ hm_pos]
      constructor
      · exact_mod_cast (show (N / m) * m < N by
          calc
            (N / m) * m = m * (N / m) := mul_comm _ _
            _ < m * (N / m) + N % m := by omega
            _ = N := hdiv)
      · exact_mod_cast (show N ≤ (N / m + 1) * m by
          calc
            N = m * (N / m) + N % m := hdiv.symm
            _ ≤ m * (N / m) + m := by omega
            _ = (N / m + 1) * m := by ring)
    rw [hceil]

/-- At $N = m \ge 1$, the prime-power bound equals $1$. -/
theorem primeSupportBound_self {m : ℕ} (hm : 1 ≤ m) : primeSupportBound m m = 1 := by
  rw [primeSupportBound_eq_nat_div_mod hm, Nat.div_self hm, Nat.mod_self, pow_zero, mul_one]
  simp

private theorem finset_Icc_two_add_two (q : ℕ) :
    Finset.Icc 2 (q + 2) = insert (q + 2) (Finset.Icc 2 (q + 1)) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Rewriting `primeSupportBound m N` for $1 \le m \le N$ as the flat product of $N - m$ prime
factors $\prod_{t=0}^{N-m-1} p_{\lfloor t/m \rfloor + 2}$, where each odd prime $p_2, p_3, \dots$
is repeated $m$ times in succession. -/
theorem primeSupportBound_eq_prod_fin {m N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ N) :
    primeSupportBound m N = ∏ t : Fin (N - m), nthPrimeOne (t.1 / m + 2) := by
  suffices haux : ∀ k : ℕ,
      (∏ i ∈ Finset.Icc 2 (k / m + 1), nthPrimeOne i ^ m) *
          nthPrimeOne (k / m + 2) ^ (k % m) =
        ∏ t : Fin k, nthPrimeOne (t.1 / m + 2) by
    have hN : N = (N - m) + m := (Nat.sub_add_cancel hmn).symm
    have hdiv : N / m = (N - m) / m + 1 := by
      conv_lhs => rw [hN]
      exact Nat.add_div_right (N - m) hm
    have hmod : N % m = (N - m) % m := by
      conv_lhs => rw [hN]
      exact Nat.add_mod_right (N - m) m
    rw [primeSupportBound_eq_nat_div_mod hm, hdiv, hmod, haux (N - m)]
  intro k
  induction k with
  | zero =>
    simp [Nat.zero_div, Nat.zero_mod]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    set q := k / m
    set r := k % m
    have hkr : m * q + r = k := Nat.div_add_mod k m
    have hrlt : r < m := Nat.mod_lt k hm
    by_cases hrm : r + 1 < m
    · have hk1 : k + 1 = (r + 1) + m * q := by omega
      have hdiv1 : (k + 1) / m = q := by
        rw [hk1, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hrm, zero_add]
      have hmod1 : (k + 1) % m = r + 1 := by
        rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrm]
      rw [hdiv1, hmod1, pow_succ, mul_assoc]
    · have hreq : r + 1 = m := by omega
      have hk1 : k + 1 = m * (q + 1) := by
        calc
          k + 1 = m * q + (r + 1) := by omega
          _ = m * q + m := by rw [hreq]
          _ = m * (q + 1) := by ring
      have hdiv1 : (k + 1) / m = q + 1 := by
        rw [hk1, Nat.mul_div_right _ hm]
      have hmod1 : (k + 1) % m = 0 := by
        rw [hk1, Nat.mul_mod_right]
      have hpow : nthPrimeOne (q + 2) ^ m = nthPrimeOne (q + 2) ^ r * nthPrimeOne (q + 2) := by
        rw [← hreq, pow_succ]
      rw [hdiv1, hmod1, pow_zero, mul_one, show q + 1 + 1 = q + 2 by omega,
        finset_Icc_two_add_two q, Finset.prod_insert (by simp),
        mul_comm (nthPrimeOne (q + 2) ^ m), hpow, mul_assoc]

/-- When $N = k m$ with $m \ge 1$ and $k \ge 1$, the remainder exponent vanishes and
`primeSupportBound m (k * m)` reduces to $\prod_{i=2}^k p_i^m$. -/
theorem primeSupportBound_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    primeSupportBound m (k * m) = ∏ i ∈ Finset.Icc 2 k, nthPrimeOne i ^ m := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [one_mul, primeSupportBound_self hm]
    simp
  | succ d hd ih =>
    have hdm : m ≤ d * m := Nat.le_mul_of_pos_left m hd
    have hdm' : m ≤ (d + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    rw [primeSupportBound_eq_prod_fin hm hdm']
    have hsub : (d + 1) * m - m = d * m - m + m := by
      calc
        (d + 1) * m - m = d * m + m - m := by ring_nf
        _ = d * m := Nat.add_sub_cancel _ _
        _ = d * m - m + m := (Nat.sub_add_cancel hdm).symm
    let e : Fin (d * m - m) ⊕ Fin m ≃ Fin ((d + 1) * m - m) :=
      finSumFinEquiv.trans (finCongr hsub.symm)
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    have hleft :
        (∏ a : Fin (d * m - m), nthPrimeOne ((e (Sum.inl a)).1 / m + 2)) =
          primeSupportBound m (d * m) := by
      rw [primeSupportBound_eq_prod_fin hm hdm]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [e]
    have hright :
        (∏ b : Fin m, nthPrimeOne ((e (Sum.inr b)).1 / m + 2)) = nthPrimeOne (d + 1) ^ m := by
      have hterm : ∀ b : Fin m, (e (Sum.inr b)).1 / m + 2 = d + 1 := by
        intro b
        have hval : (e (Sum.inr b)).1 = b.1 + m * (d - 1) := by
          simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          have hdm_eq : d * m - m = m * (d - 1) := by
            calc
              d * m - m = (d - 1 + 1) * m - m := by rw [Nat.sub_add_cancel hd]
              _ = (d - 1) * m + m - m := by ring_nf
              _ = (d - 1) * m := Nat.add_sub_cancel _ _
              _ = m * (d - 1) := mul_comm _ _
          omega
        rw [hval, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt b.isLt, zero_add]
        omega
      simp [hterm]
    have hIcc : Finset.Icc 2 (d + 1) = insert (d + 1) (Finset.Icc 2 d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hleft, ih, hright, hIcc, Finset.prod_insert (by simp), mul_comm]

/-- **Greedy multiset prime lower bound.** Any family $q : \mathrm{Fin}(n - m) \to \mathbb{N}$ of
odd primes in which each prime occurs at most $m$ times has product at least
`primeSupportBound m n`. -/
theorem primeSupportBound_le_prod_primes {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {q : Fin (n - m) → ℕ} (hprime : ∀ t, (q t).Prime) (hne2 : ∀ t, q t ≠ 2)
    (hmult : ∀ p, (Finset.univ.filter fun t ↦ q t = p).card ≤ m) :
    primeSupportBound m n ≤ ∏ t, q t := by
  let σ : Equiv.Perm (Fin (n - m)) := Tuple.sort q
  rw [primeSupportBound_eq_prod_fin hm hmn, ← Equiv.prod_comp σ q]
  refine Finset.prod_le_prod fun t _ ↦ ?_
  by_contra! hlt
  have hcard_lt :
      t.1 < (Finset.univ.filter fun s : Fin (n - m) ↦
        (q ∘ σ) s < nthPrimeOne (t.1 / m + 2)).card :=
    (Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort q)).mpr hlt
  have hcard_eq :
      (Finset.univ.filter fun s : Fin (n - m) ↦ (q ∘ σ) s < nthPrimeOne (t.1 / m + 2)).card =
        (Finset.univ.filter fun s : Fin (n - m) ↦ q s < nthPrimeOne (t.1 / m + 2)).card := by
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Function.comp_apply]
    exact ⟨fun ⟨a, ha, has⟩ ↦ has ▸ ha, fun hs ↦ ⟨σ.symm s, by simpa using hs, by simp⟩⟩
  rw [hcard_eq] at hcard_lt
  set d := t.1 / m
  let P : Finset ℕ := (Finset.Ico 1 (d + 1)).image (Nat.nth Nat.Prime)
  have hsub :
      (Finset.univ.filter fun s : Fin (n - m) ↦ q s < nthPrimeOne (d + 2)) ⊆
        P.biUnion fun p ↦ Finset.univ.filter fun s : Fin (n - m) ↦ q s = p := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [show d + 2 = (d + 1) + 1 by omega, nthPrimeOne_succ] at hs
    let idx := Nat.count Nat.Prime (q s)
    have hnth : Nat.nth Nat.Prime idx = q s := Nat.nth_count (hprime s)
    have hidx0 : idx ≠ 0 := by
      intro h0
      apply hne2 s
      rw [← hnth, h0, Nat.nth_prime_zero_eq_two]
    have hidx_lt : idx < d + 1 := by
      rw [← hnth] at hs
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hs
    refine Finset.mem_biUnion.mpr ⟨q s, ?_, by simp⟩
    exact Finset.mem_image.mpr ⟨idx, Finset.mem_Ico.mpr ⟨by omega, hidx_lt⟩, hnth⟩
  have hle :
      (Finset.univ.filter fun s : Fin (n - m) ↦ q s < nthPrimeOne (d + 2)).card ≤ t.1 := by
    calc
      (Finset.univ.filter fun s : Fin (n - m) ↦ q s < nthPrimeOne (d + 2)).card ≤
          (P.biUnion fun p ↦ Finset.univ.filter fun s : Fin (n - m) ↦ q s = p).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (Finset.univ.filter fun s : Fin (n - m) ↦ q s = p).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, m := Finset.sum_le_sum fun p _ ↦ hmult p
      _ = P.card * m := by simp
      _ ≤ (Finset.Ico 1 (d + 1)).card * m := Nat.mul_le_mul_right m Finset.card_image_le
      _ = d * m := by simp
      _ ≤ t.1 := Nat.div_mul_le_self t.1 m
  exact absurd hcard_lt (not_lt.mpr hle)

/-- `primeSupportBound m N` is nondecreasing in the column count $N$ for $N \ge m \ge 1$. -/
theorem primeSupportBound_mono_cols {m n₁ n₂ : ℕ} (hm : 1 ≤ m) (hmn₁ : m ≤ n₁) (hn : n₁ ≤ n₂) :
    primeSupportBound m n₁ ≤ primeSupportBound m n₂ := by
  have hmn₂ : m ≤ n₂ := hmn₁.trans hn
  rw [primeSupportBound_eq_prod_fin hm hmn₁, primeSupportBound_eq_prod_fin hm hmn₂]
  let emb : Fin (n₁ - m) ↪ Fin (n₂ - m) := Fin.castLEEmb (Nat.sub_le_sub_right hn m)
  have hmap :
      (∏ t : Fin (n₁ - m), nthPrimeOne (t.1 / m + 2)) =
        ∏ s ∈ Finset.univ.map emb, nthPrimeOne (s.1 / m + 2) := by
    rw [Finset.prod_map]
    rfl
  rw [hmap]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun s _ _ ↦
    (prime_nthPrimeOne (Nat.le_add_left 1 (s.1 / m + 1))).one_le

/-- **Row-antitonicity of `primeSupportBound`.** Decreasing the row count from $m$ to $r$
($1 \le r \le m \le N$) does not decrease `primeSupportBound`. -/
theorem primeSupportBound_anti_rows {r m N : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (hmN : m ≤ N) :
    primeSupportBound m N ≤ primeSupportBound r N := by
  have hm : 1 ≤ m := hr.trans hrm
  have hrN : r ≤ N := hrm.trans hmN
  rw [primeSupportBound_eq_prod_fin hm hmN, primeSupportBound_eq_prod_fin hr hrN]
  let emb : Fin (N - m) ↪ Fin (N - r) := Fin.castLEEmb (Nat.sub_le_sub_left hrm N)
  calc
    (∏ t : Fin (N - m), nthPrimeOne (t.1 / m + 2)) ≤
        ∏ t : Fin (N - m), nthPrimeOne ((emb t).1 / r + 2) := by
      refine Finset.prod_le_prod fun t _ ↦ ?_
      have hdiv : t.1 / m ≤ (emb t).1 / r := Nat.div_le_div_left hrm hr
      exact strictMonoOn_nthPrimeOne.monotoneOn
        (Nat.le_add_left 1 (t.1 / m + 1))
        (Nat.le_add_left 1 ((emb t).1 / r + 1))
        (Nat.add_le_add_right hdiv 2)
    _ = ∏ s ∈ Finset.univ.map emb, nthPrimeOne (s.1 / r + 2) := by
      rw [Finset.prod_map]
    _ ≤ ∏ s : Fin (N - r), nthPrimeOne (s.1 / r + 2) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun s _ _ ↦
        (prime_nthPrimeOne (Nat.le_add_left 1 (s.1 / r + 1))).one_le

/-- The truncated prime $\Omega$-function
$\Omega_m(z) = \sum_{p \in \mathrm{primeFactors}(z)} \min(v_p(z), m)$, capping each prime's
multiplicity in $z$ at $m$. -/
noncomputable def truncatedPrimeOmega (m z : ℕ) : ℕ :=
  ∑ p ∈ z.primeFactors, min (z.factorization p) m

/-- Unfolding equation for `truncatedPrimeOmega`. -/
theorem truncatedPrimeOmega_def (m z : ℕ) :
    truncatedPrimeOmega m z = ∑ p ∈ z.primeFactors, min (z.factorization p) m := by
  rfl

/-- At $z = 1$, the truncated prime $\Omega$-function vanishes. -/
@[simp]
theorem truncatedPrimeOmega_one (m : ℕ) : truncatedPrimeOmega m 1 = 0 := by
  simp [truncatedPrimeOmega]

/-- At $z = 0$, the truncated prime $\Omega$-function vanishes by Mathlib's
`0.primeFactors = ∅`. -/
@[simp]
theorem truncatedPrimeOmega_zero (m : ℕ) : truncatedPrimeOmega m 0 = 0 := by
  simp [truncatedPrimeOmega]

/-- Divisibility monotonicity of $\Omega_m$: if $x \mid y$ and $y > 0$, then
$\Omega_m(x) \le \Omega_m(y)$. -/
theorem truncatedPrimeOmega_mono_of_dvd {m x y : ℕ} (hy : 0 < y) (hxy : x ∣ y) :
    truncatedPrimeOmega m x ≤ truncatedPrimeOmega m y := by
  have hx : 0 < x := Nat.pos_of_dvd_of_pos hxy hy
  have hsub : x.primeFactors ⊆ y.primeFactors := Nat.primeFactors_mono hxy hy.ne'
  have hle : ∀ p, x.factorization p ≤ y.factorization p :=
    (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr hxy
  rw [truncatedPrimeOmega_def, truncatedPrimeOmega_def]
  calc
    (∑ p ∈ x.primeFactors, min (x.factorization p) m) ≤
        ∑ p ∈ x.primeFactors, min (y.factorization p) m :=
      Finset.sum_le_sum fun p _ ↦ min_le_min_right m (hle p)
    _ ≤ ∑ p ∈ y.primeFactors, min (y.factorization p) m :=
      Finset.sum_le_sum_of_subset hsub

/-- For a finite family $q : \iota \to \mathbb{N}$ of primes in which each prime occurs at most $m$
times, $\Omega_m(\prod_i q_i)$ equals the cardinality of $\iota$. -/
theorem truncatedPrimeOmega_prod_primes_eq_card {ι : Type*} [Fintype ι] {m : ℕ}
    {q : ι → ℕ} (hprime : ∀ i, (q i).Prime)
    (hmult : ∀ p, (Finset.univ.filter fun i ↦ q i = p).card ≤ m) :
    truncatedPrimeOmega m (∏ i, q i) = Fintype.card ι := by
  have hfact : ∀ p : ℕ, (∏ i, q i).factorization p =
      (Finset.univ.filter fun i ↦ q i = p).card := by
    intro p
    rw [Nat.factorization_prod_apply fun i _ ↦ (hprime i).ne_zero]
    have hsingle : ∀ i : ι, (q i).factorization p = if q i = p then 1 else 0 := by
      intro i
      rw [(hprime i).factorization, Finsupp.single_apply]
    simp [hsingle]
  have hpf : (∏ i, q i).primeFactors = Finset.univ.image q := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact, ne_eq,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  rw [truncatedPrimeOmega_def, hpf]
  calc
    (∑ p ∈ Finset.univ.image q, min ((∏ i, q i).factorization p) m) =
        ∑ p ∈ Finset.univ.image q, (Finset.univ.filter fun i ↦ q i = p).card := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hfact p, Nat.min_eq_left (hmult p)]
    _ = (Finset.univ : Finset ι).card := (Finset.card_eq_sum_card_image q Finset.univ).symm
    _ = Fintype.card ι := Finset.card_univ

end Papers.arxiv_2307_08826
