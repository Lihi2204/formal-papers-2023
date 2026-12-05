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

public import Papers.arxiv_2307_08826.IntegralIndependence
public import Papers.arxiv_2307_08826.UnimodularJacobi
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Prime-Power Subdeterminant Bounds for Integer Linear Rank

This module formalizes under standard Lean axioms the core subdeterminant and integer linear rank
bounds of Yatharth Dubey and Siyue Liu, *On the smallest support size of integer solutions to
linear equations* (`arXiv:2307.08826`).

Given a full-row-rank integer matrix $A \in \mathbb{Z}^{m \times n}$ and a column-style
lower-triangular Hermite decomposition $A U = \begin{pmatrix} D & 0 \end{pmatrix}$ with
$U = \begin{pmatrix} U_1 & U_2 \end{pmatrix}$ unimodular, we establish the structural properties of
the null-space block $U_2 \in \mathbb{Z}^{n \times (n - m)}$, connect the $(n - m) \times (n - m)$
minors of $U_2$ to the complementary $m \times m$ minors of $A$ via Jacobi's complementary minor
identity, prove the prime-power lower bound on $\Gamma(A) / \gcd(A)$ first for integrally
independent matrices and then in general in terms of the integer linear rank $f(A)$, and deduce the
truncated prime $\Omega$-function upper bound on $f(A)$ due to Aliev, Averkov, De Loera, and Oertel.

## Main declarations

* `Papers.arxiv_2307_08826.hermiteNullBlock`: the right $n \times (n - m)$ submatrix $U_2$ formed
  by the last $n - m$ columns of an $n \times n$ integer matrix $U$ when $m \le n$.
* `Papers.arxiv_2307_08826.minorGcd_transpose_hermiteNullBlock_eq_one`,
  `Papers.arxiv_2307_08826.exists_det_submatrix_hermiteNullBlock_ne_zero`,
  `Papers.arxiv_2307_08826.exists_prime_dvd_row_hermiteNullBlock`, and
  `Papers.arxiv_2307_08826.hermiteNullBlock_properties_of_isIntegrallyIndependentMatrix`:
  nonsingularity, unit minor greatest common divisor, and rowwise prime divisibility of $U_2$ for
  integrally independent matrices.
* `Papers.arxiv_2307_08826.natAbs_det_submatrix_eq_minorGcd_mul_det_hermiteNullBlock` and
  `Papers.arxiv_2307_08826.hermiteNullPrimeRows`: exact complementary-minor factorization
  $|\det(A_{[m] \times J})| = \gcd(A) \cdot |\det((U_2)_{J^c \times [n - m]})|$ and row-index sets
  $I_p$ of $U_2$ divisible by a prime $p$ (`(hermiteNullPrimeRows U hmn p).card ≤ m`).
* `primeSupportBound_mul_minorGcd_le_maxSubdet_of_isIntegrallyIndependentMatrix` and
  `primeSupportBound_le_maxSubdet_div_minorGcd_of_isIntegrallyIndependentMatrix`: the prime-power
  subdeterminant ratio bound for full-row-rank integrally independent matrices.
* `Papers.arxiv_2307_08826.primeSupportBound_mul_minorGcd_le_maxSubdet` and
  `Papers.arxiv_2307_08826.primeSupportBound_le_maxSubdet_div_minorGcd`: the prime-power lower
  bound $\Gamma(A) / \gcd(A) \ge p_2^m \cdots p_{\lfloor f(A)/m \rfloor}^m
  p_{\lceil f(A)/m \rceil}^{f(A) - m \lfloor f(A)/m \rfloor}$ for arbitrary full-row-rank integer
  matrices.
* `Papers.arxiv_2307_08826.cols_le_add_truncatedPrimeOmega_of_isIntegrallyIndependentMatrix`,
  `Papers.arxiv_2307_08826.integerLinearRank_le_add_truncatedPrimeOmega`, and
  `Papers.arxiv_2307_08826.integerLinearRank_le_add_sInf_truncatedPrimeOmega`: the truncated prime
  $\Omega$-function upper bound $f(A) \le m + \min_{\tau} \Omega_m(|\det(A_\tau)| / \gcd(A))$.

## Source correspondence

* Section 1 (`main.tex`, lines 115–121, Theorem 2 (`thm:main`), upper-bound inequality
  `eq:integer:equation:bound`) and Section 3.2 (`main.tex`, lines 325–327):
  `primeSupportBound_mul_minorGcd_le_maxSubdet` and
  `primeSupportBound_le_maxSubdet_div_minorGcd`.
* Section 2 (`main.tex`, lines 150–156, equation `eq:bound:Omega`) and Section 3.2 (`main.tex`,
  lines 329–349, Remark 1): `cols_le_add_truncatedPrimeOmega_of_isIntegrallyIndependentMatrix`,
  `integerLinearRank_le_add_truncatedPrimeOmega`, and
  `integerLinearRank_le_add_sInf_truncatedPrimeOmega`.
* Section 3.2 (`main.tex`, lines 218–232, Lemma 5 (`lemma:propertynull`)): `hermiteNullBlock`,
  `exists_det_submatrix_hermiteNullBlock_ne_zero`, `minorGcd_transpose_hermiteNullBlock_eq_one`,
  `gcd_det_submatrix_hermiteNullBlock_eq_one`, `exists_prime_dvd_row_hermiteNullBlock`, and
  `hermiteNullBlock_properties_of_isIntegrallyIndependentMatrix`.
* Section 3.2 (`main.tex`, lines 236–242 and 288–319, Theorem 6 (`thm:integer:equation:support`)):
  `natAbs_det_submatrix_eq_minorGcd_mul_det_hermiteNullBlock`, `hermiteNullPrimeRows`,
  `exists_disjoint_submatrix_hermiteNullBlock_det_ne_zero`,
  `card_hermiteNullPrimeRows_le`,
  `primeSupportBound_mul_minorGcd_le_maxSubdet_of_isIntegrallyIndependentMatrix`, and
  `primeSupportBound_le_maxSubdet_div_minorGcd_of_isIntegrallyIndependentMatrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2307_08826

/-! ### The Hermite null-space block and its unimodular and arithmetic properties -/

section HermiteNullBlock

/-- The right $n \times (n - m)$ submatrix $U_2$ consisting of the last $n - m$ columns of an
$n \times n$ integer matrix $U$ when $m \le n$. -/
def hermiteNullBlock {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hmn : m ≤ n) :
    Matrix (Fin n) (Fin (n - m)) ℤ :=
  U.submatrix id (fun j : Fin (n - m) ↦ ⟨m + j.1, by omega⟩)

/-- Unfolding equation for `hermiteNullBlock`. -/
theorem hermiteNullBlock_def {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hmn : m ≤ n) :
    hermiteNullBlock U hmn = U.submatrix id (fun j : Fin (n - m) ↦ ⟨m + j.1, by omega⟩) := by
  rfl

/-- Entrywise evaluation of `hermiteNullBlock` at row $i$ and column $j$. -/
@[simp, grind =]
theorem hermiteNullBlock_apply {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hmn : m ≤ n)
    (i : Fin n) (j : Fin (n - m)) :
    hermiteNullBlock U hmn i j = U i ⟨m + j.1, by omega⟩ := by
  rfl

/-- In a lower-triangular Hermite decomposition $A U = \begin{pmatrix} D & 0 \end{pmatrix}$, the
columns of the right block $U_2$ lie in the right kernel of $A$: $A U_2 = 0$. -/
theorem mul_hermiteNullBlock_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {D : Matrix (Fin m) (Fin m) ℤ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsLowerHermiteDecomposition A D U) :
    A * hermiteNullBlock U hH.rows_le_cols = 0 := by
  ext i j
  have hmul : (A * hermiteNullBlock U hH.rows_le_cols) i j =
      (A * U) i ⟨m + j.1, by omega⟩ := by
    simp only [Matrix.mul_apply, hermiteNullBlock_apply]
  rw [hmul, hH.mul_eq_hermitePad, Matrix.zero_apply]
  exact Matrix.hermitePad_apply_of_le D i (Nat.le_add_right m j.1)

/-- For any unimodular $n \times n$ integer matrix $U$ and $m \le n$, the transpose of the right
$n \times (n - m)$ block $U_2$ has maximal-minor greatest common divisor equal to $1$. -/
theorem minorGcd_transpose_hermiteNullBlock_eq_one {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) (hmn : m ≤ n) :
    (hermiteNullBlock U hmn)ᵀ.minorGcd = 1 := by
  let e₁ : Fin (n - m) ⊕ Fin m ≃ Fin n :=
    (Equiv.sumComm (Fin (n - m)) (Fin m)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
  let e₂ : Fin (n - m) ⊕ Fin m ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : (n - m) + m = n))
  let σ : Equiv.Perm (Fin n) := e₂.symm.trans e₁
  let W : Matrix (Fin n) (Fin n) ℤ := ((U⁻¹)ᵀ).submatrix id σ
  have hUinv : IsUnit (U⁻¹).det :=
    Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv U hU)
  have hW : IsUnit W.det := by
    rw [Matrix.det_permute', Matrix.det_transpose]
    exact (Units.isUnit _).mul hUinv
  have hlow : IsLowerHermiteDecomposition (hermiteNullBlock U hmn)ᵀ 1 W := by
    rw [isLowerHermiteDecomposition_def]
    refine ⟨Nat.sub_le n m, ?_, fun i ↦ by rw [Matrix.one_apply_eq]; exact zero_lt_one, hW, ?_⟩
    · intro a b hab
      exact Matrix.one_apply_ne (ne_of_lt hab)
    · ext j k
      have hprod : ((hermiteNullBlock U hmn)ᵀ * W) j k =
          (U⁻¹ * U) (σ k) ⟨m + j.1, by omega⟩ := by
        simp only [W, Matrix.mul_apply, Matrix.transpose_apply, hermiteNullBlock_apply,
          Matrix.submatrix_apply, id_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hprod, Matrix.nonsing_inv_mul U hU]
      by_cases hk : k.1 < n - m
      · have he₂ : e₂ (Sum.inl ⟨k.1, hk⟩) = k := by
          ext
          simp [e₂]
        have hσk : (σ k).1 = m + k.1 := by
          conv_lhs => rw [← he₂]
          simp [σ, e₁]
        have hidx : (σ k = ⟨m + j.1, by omega⟩) ↔ (⟨k.1, hk⟩ : Fin (n - m)) = j := by
          simp only [Fin.ext_iff, hσk]
          omega
        simp only [Matrix.hermitePad_apply, hk, ↓reduceDIte, Matrix.one_apply, hidx, eq_comm]
      · have he₂ : e₂ (Sum.inr ⟨k.1 - (n - m), by omega⟩) = k := by
          ext
          simp [e₂]
          omega
        have hσk : (σ k).1 = k.1 - (n - m) := by
          conv_lhs => rw [← he₂]
          simp [σ, e₁]
        have hne : σ k ≠ ⟨m + j.1, by omega⟩ := by
          intro hEq
          have hval : (σ k).1 = m + j.1 := congrArg Fin.val hEq
          omega
        rw [Matrix.hermitePad_apply_of_le _ _ (not_lt.mp hk), Matrix.one_apply_ne hne]
  rw [minorGcd_eq_det_of_isLowerHermiteDecomposition hlow, Matrix.det_one]

/-- For any unimodular $n \times n$ integer matrix $U$ and $m \le n$, the normalized greatest
common divisor of all $(n - m) \times (n - m)$ subdeterminants of $U_2$ equals $1$. -/
theorem gcd_det_submatrix_hermiteNullBlock_eq_one {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) (hmn : m ≤ n) :
    (Finset.univ.gcd fun e : Fin (n - m) ↪ Fin n ↦
      ((hermiteNullBlock U hmn).submatrix e id).det) = 1 := by
  have htr :
      (Finset.univ.gcd fun e : Fin (n - m) ↪ Fin n ↦
        ((hermiteNullBlock U hmn).submatrix e id).det) =
        (hermiteNullBlock U hmn)ᵀ.minorGcd := by
    rw [Matrix.minorGcd_def]
    refine Finset.gcd_congr rfl fun e _ ↦ ?_
    rw [← Matrix.det_transpose]
    rfl
  rw [htr, minorGcd_transpose_hermiteNullBlock_eq_one U hU hmn]

/-- For any unimodular $n \times n$ integer matrix $U$ and $m \le n$, the right $n \times (n - m)$
block $U_2$ admits at least one nonsingular $(n - m) \times (n - m)$ submatrix. -/
theorem exists_det_submatrix_hermiteNullBlock_ne_zero {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) (hmn : m ≤ n) :
    ∃ e : Fin (n - m) ↪ Fin n, ((hermiteNullBlock U hmn).submatrix e id).det ≠ 0 := by
  have hpos : 0 < (hermiteNullBlock U hmn)ᵀ.minorGcd := by
    rw [minorGcd_transpose_hermiteNullBlock_eq_one U hU hmn]
    exact zero_lt_one
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (Matrix.minorGcd_pos_iff.mp hpos)
  refine ⟨e, ?_⟩
  rw [← Matrix.det_transpose]
  exact he

private lemma exists_linear_comb_eq_finset_gcd {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∃ μ : ι → ℤ, ∑ j ∈ s, μ j * f j = s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨μ₀, hμ₀⟩ := ih
    let g := s.gcd f
    let u := Int.gcdA (f a) g
    let v := Int.gcdB (f a) g
    refine ⟨fun j ↦ if j = a then u else v * μ₀ j, ?_⟩
    rw [Finset.sum_insert ha, Finset.gcd_insert]
    simp only [↓reduceIte]
    have hsum : (∑ j ∈ s, (if j = a then u else v * μ₀ j) * f j) = v * ∑ j ∈ s, μ₀ j * f j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
      simp only [hja, ↓reduceIte, mul_assoc]
    rw [hsum, hμ₀, ← Int.coe_gcd, Int.gcd_eq_gcd_ab (f a) g]
    ring

private lemma exists_prime_dvd_row_hermiteNullBlock_of_forall_ker_ne_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {D : Matrix (Fin m) (Fin m) ℤ}
    {U : Matrix (Fin n) (Fin n) ℤ} (hH : IsLowerHermiteDecomposition A D U)
    {i : Fin n} (hi : ∀ x : Fin n → ℤ, A *ᵥ x = 0 → x i ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ ∀ j : Fin (n - m), (q : ℤ) ∣ hermiteNullBlock U hH.rows_le_cols i j := by
  let U₂ := hermiteNullBlock U hH.rows_le_cols
  let g : ℤ := Finset.univ.gcd fun j : Fin (n - m) ↦ U₂ i j
  have hg_nonneg : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have hg_ne_one : g ≠ 1 := by
    intro hg1
    obtain ⟨μ, hμ⟩ := exists_linear_comb_eq_finset_gcd Finset.univ (fun j : Fin (n - m) ↦ U₂ i j)
    let x : Fin n → ℤ := U₂ *ᵥ μ
    have hx_ker : A *ᵥ x = 0 := by
      change A *ᵥ (U₂ *ᵥ μ) = 0
      rw [Matrix.mulVec_mulVec, mul_hermiteNullBlock_eq_zero hH, Matrix.zero_mulVec]
    have hxi : x i = 1 := by
      calc
        x i = ∑ j : Fin (n - m), U₂ i j * μ j := rfl
        _ = ∑ j : Fin (n - m), μ j * U₂ i j := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = g := hμ
        _ = 1 := hg1
    exact hi x hx_ker hxi
  by_cases hg0 : g = 0
  · refine ⟨2, Nat.prime_two, fun j ↦ ?_⟩
    have hj : g ∣ U₂ i j := Finset.gcd_dvd (Finset.mem_univ j)
    rw [hg0, zero_dvd_iff] at hj
    change (2 : ℤ) ∣ U₂ i j
    rw [hj]
    exact dvd_zero 2
  · have hg_abs_ne_one : g.natAbs ≠ 1 := by
      intro habs
      have hcast : (g.natAbs : ℤ) = g := Int.ofNat_natAbs_of_nonneg hg_nonneg
      rw [habs, Nat.cast_one] at hcast
      exact hg_ne_one hcast.symm
    refine ⟨g.natAbs.minFac, Nat.minFac_prime hg_abs_ne_one, fun j ↦ ?_⟩
    have hmin : (g.natAbs.minFac : ℤ) ∣ (g.natAbs : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd g.natAbs)
    rw [Int.ofNat_natAbs_of_nonneg hg_nonneg] at hmin
    exact hmin.trans (Finset.gcd_dvd (Finset.mem_univ j))

/-- For an integrally independent matrix $A$ with lower-triangular Hermite decomposition
$A U = \begin{pmatrix} D & 0 \end{pmatrix}$, every row of the null-space block $U_2$ is divisible
entrywise by some prime number. -/
theorem exists_prime_dvd_row_hermiteNullBlock {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {D : Matrix (Fin m) (Fin m) ℤ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hIndep : IsIntegrallyIndependentMatrix A) (hH : IsLowerHermiteDecomposition A D U)
    (i : Fin n) :
    ∃ q : ℕ, q.Prime ∧ ∀ j : Fin (n - m), (q : ℤ) ∣ hermiteNullBlock U hH.rows_le_cols i j := by
  have hker := Set.eq_empty_iff_forall_notMem.mp
    (isIntegrallyIndependentMatrix_iff_ker_one_eq_empty.mp hIndep)
  exact exists_prime_dvd_row_hermiteNullBlock_of_forall_ker_ne_one hH
    fun x hx hxi ↦ hker x ⟨hx, i, hxi⟩

/-- Combined structural properties of the null-space block $U_2$ of a lower-triangular Hermite
decomposition $A U = \begin{pmatrix} D & 0 \end{pmatrix}$ when $A$ has integrally independent
columns: (1) $U_2$ has a nonsingular $(n - m) \times (n - m)$ submatrix; (2) the greatest common
divisor of all $(n - m) \times (n - m)$ subdeterminants of $U_2$ equals $1$; and (3) each row of
$U_2$ has a prime common divisor across all of its entries. -/
theorem hermiteNullBlock_properties_of_isIntegrallyIndependentMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {D : Matrix (Fin m) (Fin m) ℤ}
    {U : Matrix (Fin n) (Fin n) ℤ} (hIndep : IsIntegrallyIndependentMatrix A)
    (hH : IsLowerHermiteDecomposition A D U) :
    (∃ e : Fin (n - m) ↪ Fin n, ((hermiteNullBlock U hH.rows_le_cols).submatrix e id).det ≠ 0) ∧
      (Finset.univ.gcd fun e : Fin (n - m) ↪ Fin n ↦
        ((hermiteNullBlock U hH.rows_le_cols).submatrix e id).det) = 1 ∧
      ∀ i : Fin n, ∃ q : ℕ, q.Prime ∧
        ∀ j : Fin (n - m), (q : ℤ) ∣ hermiteNullBlock U hH.rows_le_cols i j :=
  ⟨exists_det_submatrix_hermiteNullBlock_ne_zero U hH.isUnit_det hH.rows_le_cols,
    gcd_det_submatrix_hermiteNullBlock_eq_one U hH.isUnit_det hH.rows_le_cols,
    exists_prime_dvd_row_hermiteNullBlock hIndep hH⟩

end HermiteNullBlock

/-! ### Complementary minor factorization and bound for integrally independent matrices -/

section IntegrallyIndependentBound

/-- For any lower-triangular Hermite decomposition $A U = \begin{pmatrix} D & 0 \end{pmatrix}$ and
any $m$-element column subset $J \subseteq [n]$, the absolute value of the maximal minor
$\det(A_{[m] \times J})$ equals $\gcd(A)$ times the absolute value of the complementary
$(n - m) \times (n - m)$ minor of the null-space block $U_2$ on $J^c$. -/
theorem natAbs_det_submatrix_eq_minorGcd_mul_det_hermiteNullBlock {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {D : Matrix (Fin m) (Fin m) ℤ}
    {U : Matrix (Fin n) (Fin n) ℤ} (hH : IsLowerHermiteDecomposition A D U)
    {J : Finset (Fin n)} (hJ : J.card = m) :
    (A.submatrix id (J.orderEmbOfFin hJ)).det.natAbs =
      A.minorGcd.natAbs *
        ((hermiteNullBlock U hH.rows_le_cols).submatrix
          (Jᶜ.orderEmbOfFin (k := n - m) (by rw [Finset.card_compl, Fintype.card_fin, hJ]))
          id).det.natAbs := by
  have hmn : m ≤ n := hH.rows_le_cols
  let rowSet : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hmn)
  have hRowCard : rowSet.card = m := by simp [rowSet]
  have hRowCompl : rowSetᶜ.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hRowCard]
  have hJc : Jᶜ.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hJ]
  have hRowEmb : (rowSet.orderEmbOfFin hRowCard : Fin m → Fin n) = Fin.castLE hmn := by
    have hsm : StrictMono (Fin.castLE hmn) := fun _ _ h ↦ h
    refine ((rowSet.orderEmbOfFin hRowCard).strictMono.range_inj_of_wellFoundedLT hsm).mp ?_
    rw [Finset.range_orderEmbOfFin]
    ext x
    simp [rowSet, Fin.castLEEmb]
  let tail : Fin (n - m) → Fin n := fun j ↦ ⟨m + j.1, by omega⟩
  have hTailEmb : (rowSetᶜ.orderEmbOfFin hRowCompl : Fin (n - m) → Fin n) = tail := by
    have hsm : StrictMono tail := fun a b (hab : a.1 < b.1) ↦
      show m + a.1 < m + b.1 by omega
    refine ((rowSetᶜ.orderEmbOfFin hRowCompl).strictMono.range_inj_of_wellFoundedLT hsm).mp ?_
    rw [Finset.range_orderEmbOfFin]
    ext x
    simp only [Finset.mem_coe, Finset.mem_compl, rowSet, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.castLEEmb_apply, Set.mem_range, tail]
    constructor
    · intro hx
      have hge : m ≤ x.1 := by
        by_contra hlt
        exact hx ⟨⟨x.1, Nat.lt_of_not_le hlt⟩, Fin.ext rfl⟩
      exact ⟨⟨x.1 - m, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨j, rfl⟩ ⟨a, ha⟩
      have hval : a.1 = m + j.1 := congrArg Fin.val ha
      omega
  have hsubA :
      A.submatrix id (J.orderEmbOfFin hJ) =
        D * (U⁻¹).submatrix (rowSet.orderEmbOfFin hRowCard) (J.orderEmbOfFin hJ) := by
    rw [hRowEmb]
    conv_lhs => rw [hH.eq_hermitePad_mul_inv]
    ext i k
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    refine (Fintype.sum_of_injective (Fin.castLE hmn) (Fin.castLE_injective hmn) _ _
      (fun l hl ↦ ?_) (fun a ↦ ?_)).symm
    · have hge : m ≤ l.1 := by
        by_contra hlt
        exact hl ⟨⟨l.1, Nat.lt_of_not_le hlt⟩, Fin.ext rfl⟩
      rw [Matrix.hermitePad_apply_of_le D i hge, zero_mul]
    · rw [Matrix.hermitePad_apply_castLE D hmn i a]
  rw [hsubA, Matrix.det_mul, Int.natAbs_mul,
    ← minorGcd_eq_det_of_isLowerHermiteDecomposition hH,
    natAbs_det_inv_submatrix_unimodular_int U hH.isUnit_det hRowCard hJ]
  congr 2
  rw [hTailEmb, hermiteNullBlock_def]
  rfl

private lemma dvd_det_of_dvd_row {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (r : Fin k) {d : ℤ}
    (hd : ∀ j : Fin k, d ∣ M r j) :
    d ∣ M.det := by
  classical
  have hMem : r ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ r
  choose q hq using hd
  let Q : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j ↦ if i = r then q j else M i j
  have hM : M = Matrix.diagonal (Function.update (fun _ : Fin k ↦ (1 : ℤ)) r d) * Q := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hir : i = r
    · subst hir
      simp only [Function.update_self, Q, Matrix.of_apply, ↓reduceIte, ← hq j]
    · simp only [Function.update_of_ne hir, one_mul, Q, Matrix.of_apply, hir, ↓reduceIte]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem hMem]
  exact dvd_mul_of_dvd_left (dvd_mul_right d _) Q.det

private lemma prod_dvd_natAbs_det_of_forall_dvd_row {k : ℕ} (V : Matrix (Fin k) (Fin k) ℤ)
    {q : Fin k → ℕ} (hdvd : ∀ i j : Fin k, (q i : ℤ) ∣ V i j) :
    (∏ i : Fin k, q i) ∣ V.det.natAbs := by
  choose R hR using fun i j ↦ hdvd i j
  have hV : V = Matrix.diagonal (fun i : Fin k ↦ (q i : ℤ)) * Matrix.of R := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, hR i j]
  have hdet : V.det = (↑(∏ i : Fin k, q i) : ℤ) * (Matrix.of R).det := by
    rw [hV, Matrix.det_mul, Matrix.det_diagonal, Nat.cast_prod]
  rw [hdet, Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_right _ _

/-- The subset $I_p = \{i \in [n] \mid \forall j \in [n - m],\, p \mid (U_2)_{i j}\}$ of row
indices of `hermiteNullBlock U hmn` whose entries are all divisible by $p$. -/
noncomputable def hermiteNullPrimeRows {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hmn : m ≤ n)
    (p : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin (n - m), (p : ℤ) ∣ hermiteNullBlock U hmn i j

/-- Membership characterization for `hermiteNullPrimeRows`. -/
@[simp, grind =]
theorem mem_hermiteNullPrimeRows_iff {m n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} {hmn : m ≤ n}
    {p : ℕ} {i : Fin n} :
    i ∈ hermiteNullPrimeRows U hmn p ↔
      ∀ j : Fin (n - m), (p : ℤ) ∣ hermiteNullBlock U hmn i j := by
  classical
  simp [hermiteNullPrimeRows]

private lemma exists_perm_comp_orderEmbOfFin_map {k n : ℕ} (e : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin k),
      (e : Fin k → Fin n) =
        ((Finset.univ.map e).orderEmbOfFin (by simp)) ∘ σ := by
  let I : Finset (Fin n) := Finset.univ.map e
  have hI : I.card = k := by simp [I]
  have hmem : ∀ a : Fin k, e a ∈ Set.range (I.orderEmbOfFin hI) := by
    intro a
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_map_of_mem e (Finset.mem_univ a))
  choose f hf using hmem
  have hfinj : Function.Injective f := fun a b hab ↦
    e.injective (by rw [← hf a, ← hf b, hab])
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  funext a
  simpa using (hf a).symm

/-- For any unimodular $n \times n$ integer matrix $U$, $m \le n$, and prime $p$, the null-space
block $U_2$ admits a nonsingular $(n - m) \times (n - m)$ submatrix whose row index set is disjoint
from `hermiteNullPrimeRows U hmn p`. -/
theorem exists_disjoint_submatrix_hermiteNullBlock_det_ne_zero {m n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (hmn : m ≤ n) {p : ℕ} (hp : p.Prime) :
    ∃ (I : Finset (Fin n)) (hI : I.card = n - m),
      Disjoint I (hermiteNullPrimeRows U hmn p) ∧
      ((hermiteNullBlock U hmn).submatrix (I.orderEmbOfFin hI) id).det ≠ 0 := by
  let U₂ := hermiteNullBlock U hmn
  let Ip := hermiteNullPrimeRows U hmn p
  by_contra! hcontra
  have hdvd_gcd : (p : ℤ) ∣ U₂ᵀ.minorGcd := by
    refine Matrix.dvd_minorGcd_iff.mpr fun e ↦ ?_
    have htr : (U₂ᵀ.submatrix id e).det = (U₂.submatrix e id).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [htr]
    by_cases hdisj : Disjoint (Finset.univ.map e) Ip
    · obtain ⟨σ, hσ⟩ := exists_perm_comp_orderEmbOfFin_map e
      have hsub : U₂.submatrix e id =
          (U₂.submatrix ((Finset.univ.map e).orderEmbOfFin (by simp)) id).submatrix σ id := by
        rw [hσ]
        rfl
      rw [hsub, Matrix.det_permute, hcontra (Finset.univ.map e) (by simp) hdisj, mul_zero]
      exact dvd_zero _
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨x, hx_map, hx_Ip⟩ := hdisj
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hx_map
      have hr_dvd : ∀ j : Fin (n - m), (p : ℤ) ∣ (U₂.submatrix e id) r j :=
        mem_hermiteNullPrimeRows_iff.mp hx_Ip
      exact dvd_det_of_dvd_row (U₂.submatrix e id) r hr_dvd
  rw [minorGcd_transpose_hermiteNullBlock_eq_one U hU hmn] at hdvd_gcd
  exact hp.not_dvd_one (Int.natAbs_dvd_natAbs.mpr hdvd_gcd)

/-- For any unimodular $n \times n$ integer matrix $U$, $m \le n$, and prime $p$, at most $m$ rows
of $U_2$ are divisible entrywise by $p$. -/
theorem card_hermiteNullPrimeRows_le {m n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) (hmn : m ≤ n) {p : ℕ} (hp : p.Prime) :
    (hermiteNullPrimeRows U hmn p).card ≤ m := by
  obtain ⟨I, hI, hdisj, -⟩ :=
    exists_disjoint_submatrix_hermiteNullBlock_det_ne_zero U hU hmn hp
  have hunion : (I ∪ hermiteNullPrimeRows U hmn p).card ≤ n := by
    simpa using Finset.card_le_univ (I ∪ hermiteNullPrimeRows U hmn p)
  rw [Finset.card_union_of_disjoint hdisj, hI] at hunion
  omega

private lemma card_filter_prime_choice_le {m n k : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) (hmn : m ≤ n) (emb : Fin k ↪ Fin n) {q : Fin k → ℕ}
    (hq_prime : ∀ t, (q t).Prime)
    (hq_dvd : ∀ t (j : Fin (n - m)), (q t : ℤ) ∣ hermiteNullBlock U hmn (emb t) j) (p : ℕ) :
    (Finset.univ.filter fun t : Fin k ↦ q t = p).card ≤ m := by
  by_cases hp : p.Prime
  · have hsub :
        (Finset.univ.filter fun t : Fin k ↦ q t = p).map emb ⊆ hermiteNullPrimeRows U hmn p := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hi
      have hqt : q t = p := (Finset.mem_filter.mp ht).2
      exact mem_hermiteNullPrimeRows_iff.mpr fun j ↦ hqt ▸ hq_dvd t j
    calc
      (Finset.univ.filter fun t : Fin k ↦ q t = p).card =
          ((Finset.univ.filter fun t : Fin k ↦ q t = p).map emb).card :=
        (Finset.card_map emb).symm
      _ ≤ (hermiteNullPrimeRows U hmn p).card := Finset.card_le_card hsub
      _ ≤ m := card_hermiteNullPrimeRows_le U hU hmn hp
  · have hempty : (Finset.univ.filter fun t : Fin k ↦ q t = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ htp
      exact hp (htp ▸ hq_prime t)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le m

private lemma minorGcd_natAbs_le_maxSubdet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.rank = m) :
    A.minorGcd.natAbs ≤ maxSubdet A := by
  have hle := minorGcd_le_maxSubdet hA
  rw [← Int.ofNat_natAbs_of_nonneg A.minorGcd_nonneg] at hle
  exact Int.ofNat_le.mp hle

private lemma not_isIntegrallyIndependentMatrix_fin_zero_of_pos {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin 0) (Fin n) ℤ) :
    ¬ IsIntegrallyIndependentMatrix A := by
  intro hIndep
  have hker := Set.eq_empty_iff_forall_notMem.mp
    (isIntegrallyIndependentMatrix_iff_ker_one_eq_empty.mp hIndep)
  let j₀ : Fin n := ⟨0, hn⟩
  let x : Fin n → ℤ := Pi.single j₀ 1
  exact hker x ⟨Subsingleton.elim _ _, j₀, Pi.single_eq_same j₀ 1⟩

/-- Integer-product form of the prime-power subdeterminant lower bound for full-row-rank integrally
independent matrices: $\mathrm{primeSupportBound}(m, n) \cdot \gcd(A) \le \Gamma(A)$. -/
theorem primeSupportBound_mul_minorGcd_le_maxSubdet_of_isIntegrallyIndependentMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.rank = m)
    (hIndep : IsIntegrallyIndependentMatrix A) :
    primeSupportBound m n * A.minorGcd.natAbs ≤ maxSubdet A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hpsb : primeSupportBound 0 0 = 1 := by simp [primeSupportBound_def]
      rw [hpsb, one_mul]
      exact minorGcd_natAbs_le_maxSubdet hA
    · exact (not_isIntegrallyIndependentMatrix_fin_zero_of_pos hn A hIndep).elim
  · obtain ⟨D, U, hH⟩ := exists_isLowerHermiteDecomposition hA
    have hmn : m ≤ n := hH.rows_le_cols
    let U₂ := hermiteNullBlock U hmn
    choose q hq_prime hq_dvd using exists_prime_dvd_row_hermiteNullBlock hIndep hH
    obtain ⟨I, hI, hdisj, hV_ne⟩ :=
      exists_disjoint_submatrix_hermiteNullBlock_det_ne_zero U hH.isUnit_det hmn Nat.prime_two
    let J : Finset (Fin n) := Iᶜ
    have hJ : J.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, hI]
      omega
    have hJc : Jᶜ.card = n - m := by
      rw [Finset.card_compl, Fintype.card_fin, hJ]
    have hJ_emb : (Jᶜ.orderEmbOfFin hJc : Fin (n - m) → Fin n) = I.orderEmbOfFin hI := by
      refine ((Jᶜ.orderEmbOfFin hJc).strictMono.range_inj_of_wellFoundedLT
        (I.orderEmbOfFin hI).strictMono).mp ?_
      rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, compl_compl]
    let V : Matrix (Fin (n - m)) (Fin (n - m)) ℤ := U₂.submatrix (I.orderEmbOfFin hI) id
    let q' : Fin (n - m) → ℕ := fun t ↦ q (I.orderEmbOfFin hI t)
    have hne2 : ∀ t : Fin (n - m), q' t ≠ 2 := by
      intro t ht2
      have hi_mem : I.orderEmbOfFin hI t ∈ I := Finset.orderEmbOfFin_mem I hI t
      have hi_two : I.orderEmbOfFin hI t ∈ hermiteNullPrimeRows U hmn 2 := by
        refine mem_hermiteNullPrimeRows_iff.mpr fun j ↦ ?_
        have hd := hq_dvd (I.orderEmbOfFin hI t) j
        rwa [show q (I.orderEmbOfFin hI t) = 2 from ht2] at hd
      exact Finset.disjoint_left.mp hdisj hi_mem hi_two
    have hmult : ∀ p : ℕ, (Finset.univ.filter fun t : Fin (n - m) ↦ q' t = p).card ≤ m :=
      card_filter_prime_choice_le U hH.isUnit_det hmn (I.orderEmbOfFin hI).toEmbedding
        (fun t ↦ hq_prime _) (fun t j ↦ hq_dvd _ j)
    have hpsb_le : primeSupportBound m n ≤ ∏ t : Fin (n - m), q' t :=
      primeSupportBound_le_prod_primes hm hmn (fun t ↦ hq_prime _) hne2 hmult
    have hprod_le : (∏ t : Fin (n - m), q' t) ≤ V.det.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hV_ne)
        (prod_dvd_natAbs_det_of_forall_dvd_row V fun t j ↦ hq_dvd _ j)
    have hcomp := natAbs_det_submatrix_eq_minorGcd_mul_det_hermiteNullBlock hH hJ
    have hV_eq :
        ((hermiteNullBlock U hH.rows_le_cols).submatrix (Jᶜ.orderEmbOfFin hJc) id).det.natAbs =
          V.det.natAbs := by
      congr 2
      rw [hJ_emb]
    rw [hV_eq] at hcomp
    calc
      primeSupportBound m n * A.minorGcd.natAbs ≤ V.det.natAbs * A.minorGcd.natAbs :=
        Nat.mul_le_mul_right _ (hpsb_le.trans hprod_le)
      _ = A.minorGcd.natAbs * V.det.natAbs := mul_comm _ _
      _ = (A.submatrix id (J.orderEmbOfFin hJ)).det.natAbs := hcomp.symm
      _ ≤ maxSubdet A := natAbs_det_submatrix_orderEmbOfFin_le_maxSubdet A hJ

private lemma real_le_div_minorGcd_of_mul_natAbs_le {m n K : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.rank = m) (hle : K * A.minorGcd.natAbs ≤ maxSubdet A) :
    (K : ℝ) ≤ (maxSubdet A : ℝ) / (A.minorGcd : ℝ) := by
  have hpos_int : 0 < A.minorGcd := rank_eq_rows_iff_minorGcd_pos.mp hA
  have hpos_real : (0 : ℝ) < (A.minorGcd : ℝ) := Int.cast_pos.mpr hpos_int
  have hcast_gcd : ((A.minorGcd.natAbs : ℕ) : ℝ) = (A.minorGcd : ℝ) := by
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg A.minorGcd_nonneg]
  rw [le_div_iff₀ hpos_real, ← hcast_gcd]
  exact_mod_cast hle

/-- Real-ratio form of the prime-power subdeterminant lower bound for full-row-rank integrally
independent matrices:
$\Gamma(A) / \gcd(A) \ge p_2^m p_3^m \cdots p_{\lfloor n/m \rfloor}^m
p_{\lceil n/m \rceil}^{n - m \lfloor n/m \rfloor}$. -/
theorem primeSupportBound_le_maxSubdet_div_minorGcd_of_isIntegrallyIndependentMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.rank = m)
    (hIndep : IsIntegrallyIndependentMatrix A) :
    (primeSupportBound m n : ℝ) ≤ (maxSubdet A : ℝ) / (A.minorGcd : ℝ) :=
  real_le_div_minorGcd_of_mul_natAbs_le hA
    (primeSupportBound_mul_minorGcd_le_maxSubdet_of_isIntegrallyIndependentMatrix hA hIndep)

end IntegrallyIndependentBound

/-! ### Prime-power bound on the integer linear rank `f(A)` -/

section MainUpperBound

private lemma block_upper_submatrix_bounds {r m f n : ℕ} (hr_le_m : r ≤ m)
    {A' : Matrix (Fin m) (Fin n) ℤ} (hA'_rank : A'.rank = m)
    {e : Fin f ↪ Fin n} {B : Matrix (Fin r) (Fin f) ℤ} (hB_rank : B.rank = r)
    (htop : A'.submatrix (Fin.castLEEmb hr_le_m) e = B)
    (hbot : ∀ (i : Fin (m - r)) (j : Fin f), A' ⟨r + i.1, by omega⟩ (e j) = 0) :
    ∃ C₂ : Matrix (Fin (m - r)) (Fin (n - f)) ℤ,
      C₂.rank = m - r ∧
        maxSubdet B * maxSubdet C₂ ≤ maxSubdet A' ∧
        A'.minorGcd.natAbs ≤ B.minorGcd.natAbs * C₂.minorGcd.natAbs := by
  let S : Finset (Fin n) := Finset.univ.map e
  have hS : S.card = f := by simp [S]
  have hSc : Sᶜ.card = n - f := by rw [Finset.card_compl, Fintype.card_fin, hS]
  let e_compl : Fin (n - f) ↪ Fin n := (Sᶜ.orderEmbOfFin hSc).toEmbedding
  have hdisj_col : ∀ (a : Fin f) (b : Fin (n - f)), e a ≠ e_compl b := by
    intro a b hEq
    have hmemS : e_compl b ∈ S := hEq ▸ Finset.mem_map_of_mem e (Finset.mem_univ a)
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc b) hmemS
  let rowEquiv : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_le_m))
  let r_top : Fin r ↪ Fin m := (Function.Embedding.inl).trans rowEquiv.toEmbedding
  let r_bot : Fin (m - r) ↪ Fin m := (Function.Embedding.inr).trans rowEquiv.toEmbedding
  have hr_top_eq (a : Fin r) : r_top a = Fin.castLE hr_le_m a := by
    ext
    simp [r_top, rowEquiv]
  have hr_bot_eq (b : Fin (m - r)) : r_bot b = ⟨r + b.1, by omega⟩ := by
    ext
    simp [r_bot, rowEquiv]
  let B₂ : Matrix (Fin r) (Fin (n - f)) ℤ := A'.submatrix r_top e_compl
  let C₂ : Matrix (Fin (m - r)) (Fin (n - f)) ℤ := A'.submatrix r_bot e_compl
  have hC₂_li : LinearIndependent ℤ C₂.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hA'_li := Fintype.linearIndependent_iff.mp
      (rank_eq_rows_iff_linearIndependent_row.mp hA'_rank)
    let c' : Fin m → ℤ := Sum.elim 0 c ∘ rowEquiv.symm
    have hc'_zero : ∑ k : Fin m, c' k • A'.row k = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply]
      rw [← rowEquiv.sum_comp (fun k ↦ c' k * A' k j), Fintype.sum_sum_type]
      have hleft : (∑ a : Fin r, c' (rowEquiv (Sum.inl a)) * A' (rowEquiv (Sum.inl a)) j) = 0 := by
        simp [c']
      rw [hleft, zero_add]
      by_cases hjS : j ∈ S
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hjS
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hzero : A' (rowEquiv (Sum.inr b)) (e a) = 0 := by
          change A' (r_bot b) (e a) = 0
          rw [hr_bot_eq b]
          exact hbot b a
        rw [hzero, mul_zero]
      · have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
        have hj_rng : j ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by
          rw [Finset.range_orderEmbOfFin]
          exact hjSc
        obtain ⟨l, rfl⟩ := hj_rng
        have hgoal := congrFun hc l
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply] at hgoal
        calc
          (∑ b : Fin (m - r), c' (rowEquiv (Sum.inr b)) * A' (rowEquiv (Sum.inr b)) (e_compl l)) =
              ∑ b : Fin (m - r), c b * C₂ b l := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp [c', C₂, r_bot]
          _ = 0 := hgoal
    intro b
    simpa [c'] using hA'_li c' hc'_zero (rowEquiv (Sum.inr b))
  have hC₂_rank : C₂.rank = m - r := rank_eq_rows_iff_linearIndependent_row.mpr hC₂_li
  have hcol_inj (e_B : Fin r ↪ Fin f) (e_C : Fin (m - r) ↪ Fin (n - f)) :
      Function.Injective (Sum.elim (e_B.trans e) (e_C.trans e_compl)) := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl ((e_B.trans e).injective h)
    · exact (hdisj_col (e_B a₁) (e_C b₂) h).elim
    · exact (hdisj_col (e_B a₂) (e_C b₁) h.symm).elim
    · exact congrArg Sum.inr ((e_C.trans e_compl).injective h)
  let cEmb (e_B : Fin r ↪ Fin f) (e_C : Fin (m - r) ↪ Fin (n - f)) : Fin m ↪ Fin n :=
    rowEquiv.symm.toEmbedding.trans ⟨Sum.elim (e_B.trans e) (e_C.trans e_compl), hcol_inj e_B e_C⟩
  have hdet_block (e_B : Fin r ↪ Fin f) (e_C : Fin (m - r) ↪ Fin (n - f)) :
      (A'.submatrix id (cEmb e_B e_C)).det =
        (B.submatrix id e_B).det * (C₂.submatrix id e_C).det := by
    let M : Matrix (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (m - r)) ℤ :=
      Matrix.fromBlocks (B.submatrix id e_B) (B₂.submatrix id e_C) 0 (C₂.submatrix id e_C)
    have hsub : (A'.submatrix id (cEmb e_B e_C)).submatrix rowEquiv rowEquiv = M := by
      ext (a | b) (a' | b')
      · have hB_eq := congrFun (congrFun htop a) (e_B a')
        simp only [Matrix.submatrix_apply, id_eq, cEmb, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Function.Embedding.coeFn_mk,
          Sum.elim_inl, M, Matrix.fromBlocks_apply₁₁]
        change A' (r_top a) (e (e_B a')) = B a (e_B a')
        rw [hr_top_eq a]
        exact hB_eq
      · simp [cEmb, M, B₂, r_top]
      · simp only [Matrix.submatrix_apply, id_eq, cEmb, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Function.Embedding.coeFn_mk,
          Sum.elim_inl, M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        change A' (r_bot b) (e (e_B a')) = 0
        rw [hr_bot_eq b]
        exact hbot b (e_B a')
      · simp [cEmb, M, C₂, r_bot]
    rw [← Matrix.det_submatrix_equiv_self rowEquiv, hsub]
    exact Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hmax_mul : maxSubdet B * maxSubdet C₂ ≤ maxSubdet A' := by
    have hneB : (Finset.univ : Finset (Fin r ↪ Fin f)).Nonempty :=
      ⟨Fin.castLEEmb (rows_le_cols_of_rank_eq_rows hB_rank), Finset.mem_univ _⟩
    have hneC : (Finset.univ : Finset (Fin (m - r) ↪ Fin (n - f))).Nonempty :=
      ⟨Fin.castLEEmb (rows_le_cols_of_rank_eq_rows hC₂_rank), Finset.mem_univ _⟩
    obtain ⟨e_B, -, he_B⟩ := Finset.exists_mem_eq_sup Finset.univ hneB
      (fun x : Fin r ↪ Fin f ↦ (B.submatrix id x).det.natAbs)
    obtain ⟨e_C, -, he_C⟩ := Finset.exists_mem_eq_sup Finset.univ hneC
      (fun y : Fin (m - r) ↪ Fin (n - f) ↦ (C₂.submatrix id y).det.natAbs)
    rw [maxSubdet_def B, maxSubdet_def C₂, he_B, he_C, ← Int.natAbs_mul, ← hdet_block e_B e_C]
    exact natAbs_det_submatrix_le_maxSubdet A' (cEmb e_B e_C)
  have hdvd_gcd : A'.minorGcd ∣ B.minorGcd * C₂.minorGcd := by
    have hdvd_step : ∀ e_B : Fin r ↪ Fin f,
        A'.minorGcd ∣ (B.submatrix id e_B).det * C₂.minorGcd := by
      intro e_B
      have hdvd_all :
          A'.minorGcd ∣ Finset.univ.gcd fun e_C : Fin (m - r) ↪ Fin (n - f) ↦
            (B.submatrix id e_B).det * (C₂.submatrix id e_C).det := by
        refine Finset.dvd_gcd fun e_C _ ↦ ?_
        rw [← hdet_block e_B e_C]
        exact A'.minorGcd_dvd (cEmb e_B e_C)
      rw [Finset.gcd_mul_left, ← C₂.minorGcd_def] at hdvd_all
      exact hdvd_all.trans
        (mul_dvd_mul_right (normalize_associated (B.submatrix id e_B).det).dvd _)
    have hdvd_outer :
        A'.minorGcd ∣ Finset.univ.gcd fun e_B : Fin r ↪ Fin f ↦
          (B.submatrix id e_B).det * C₂.minorGcd :=
      Finset.dvd_gcd fun e_B _ ↦ hdvd_step e_B
    rwa [Finset.gcd_mul_right, ← B.minorGcd_def, C₂.normalize_minorGcd] at hdvd_outer
  have hB_pos : 0 < B.minorGcd.natAbs :=
    Int.natAbs_pos.mpr (rank_eq_rows_iff_minorGcd_pos.mp hB_rank).ne'
  have hC₂_pos : 0 < C₂.minorGcd.natAbs :=
    Int.natAbs_pos.mpr (rank_eq_rows_iff_minorGcd_pos.mp hC₂_rank).ne'
  have hgcd_le : A'.minorGcd.natAbs ≤ B.minorGcd.natAbs * C₂.minorGcd.natAbs := by
    have hnat_dvd : A'.minorGcd.natAbs ∣ B.minorGcd.natAbs * C₂.minorGcd.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natAbs_dvd_natAbs.mpr hdvd_gcd
    exact Nat.le_of_dvd (Nat.mul_pos hB_pos hC₂_pos) hnat_dvd
  exact ⟨C₂, hC₂_rank, hmax_mul, hgcd_le⟩

/-- Integer-product form of the prime-power bound on the integer linear rank $f(A)$ for any
full-row-rank $m \times n$ integer matrix $A$:
$\mathrm{primeSupportBound}(m, f(A)) \cdot \gcd(A) \le \Gamma(A)$. -/
theorem primeSupportBound_mul_minorGcd_le_maxSubdet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.rank = m) :
    primeSupportBound m (integerLinearRank A) * A.minorGcd.natAbs ≤ maxSubdet A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨b, -, hb_eq⟩ := exists_mem_colLattice_minSupportSize_eq A
    have hb0 : b = 0 := Subsingleton.elim b 0
    rw [← hb_eq, hb0, minSupportSize_zero]
    have hpsb : primeSupportBound 0 0 = 1 := by simp [primeSupportBound_def]
    rw [hpsb, one_mul]
    exact minorGcd_natAbs_le_maxSubdet hA
  · obtain ⟨b, hb, hb_eq⟩ := exists_mem_colLattice_minSupportSize_eq A
    rw [← hb_eq]
    set f := minSupportSize A b
    have hmf : m ≤ f := by
      rw [show f = integerLinearRank A from hb_eq]
      exact rows_le_integerLinearRank_of_rank_eq hA
    obtain ⟨e, hIndepS, -⟩ := exists_isIntegrallyIndependentMatrix_submatrix_of_mem_colLattice hb
    set AS : Matrix (Fin m) (Fin f) ℤ := A.submatrix id e
    obtain ⟨r, H, U₀, hdecomp⟩ := (ASᵀ).exists_isHermiteDecomposition
    have hr_le_m : r ≤ m := hdecomp.le
    have hr_pos : 1 ≤ r := by
      by_contra! hr0
      have hr_zero : r = 0 := Nat.lt_one_iff.mp hr0
      subst hr_zero
      have hpad0 : Matrix.hermitePad H m = 0 := by
        ext j i
        exact Matrix.hermitePad_apply_of_le H j (Nat.zero_le i.1)
      have hAS_tr0 : ASᵀ = 0 := by
        calc
          ASᵀ = ASᵀ * ((U₀ : Matrix (Fin m) (Fin m) ℤ) * ↑U₀⁻¹) := by
            rw [U₀.mul_inv, Matrix.mul_one]
          _ = (ASᵀ * (U₀ : Matrix (Fin m) (Fin m) ℤ)) * ↑U₀⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = 0 := by rw [hdecomp.mul_eq_hermitePad, hpad0, Matrix.zero_mul]
      have hAS0 : AS = 0 := Matrix.transpose_eq_zero.mp hAS_tr0
      have hf_pos : 1 ≤ f := hm.trans_le hmf
      have hker := Set.eq_empty_iff_forall_notMem.mp
        (isIntegrallyIndependentMatrix_iff_ker_one_eq_empty.mp hIndepS)
      let j₀ : Fin f := ⟨0, hf_pos⟩
      exact hker (Pi.single j₀ 1)
        ⟨by rw [hAS0, Matrix.zero_mulVec], j₀, Pi.single_eq_same j₀ 1⟩
    let Q : GL (Fin m) ℤ :=
      { val := (U₀ : Matrix (Fin m) (Fin m) ℤ)ᵀ
        inv := ((U₀⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ)ᵀ
        val_inv := by rw [← Matrix.transpose_mul, U₀.inv_mul, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, U₀.mul_inv, Matrix.transpose_one] }
    let A' : Matrix (Fin m) (Fin n) ℤ := (Q : Matrix (Fin m) (Fin m) ℤ) * A
    have hQ_AS : (Q : Matrix (Fin m) (Fin m) ℤ) * AS = (Matrix.hermitePad H m)ᵀ := by
      calc
        (Q : Matrix (Fin m) (Fin m) ℤ) * AS = (ASᵀ * (U₀ : Matrix (Fin m) (Fin m) ℤ))ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (Matrix.hermitePad H m)ᵀ := by rw [hdecomp.mul_eq_hermitePad]
    have hA'_sub : A'.submatrix id e = (Matrix.hermitePad H m)ᵀ := by
      calc
        A'.submatrix id e = (Q : Matrix (Fin m) (Fin m) ℤ) * AS := by
          ext i j
          simp [A', AS, Matrix.mul_apply]
        _ = (Matrix.hermitePad H m)ᵀ := hQ_AS
    have hA'_gcd : A'.minorGcd = A.minorGcd := Matrix.minorGcd_unit_mul Q A
    have hA'_max : maxSubdet A' = maxSubdet A := maxSubdet_unit_mul Q A
    have hA'_rank : A'.rank = m :=
      rank_eq_rows_iff_minorGcd_pos.mpr (hA'_gcd.symm ▸ rank_eq_rows_iff_minorGcd_pos.mp hA)
    let B : Matrix (Fin r) (Fin f) ℤ := Hᵀ
    have hB_rank : B.rank = r :=
      rank_eq_rows_iff_linearIndependent_row.mpr hdecomp.isHermiteNormalForm.linearIndependent_cols
    have hB_indep : IsIntegrallyIndependentMatrix B := by
      rw [isIntegrallyIndependentMatrix_iff_ker_one_eq_empty, Set.eq_empty_iff_forall_notMem]
      have hkerS := Set.eq_empty_iff_forall_notMem.mp
        (isIntegrallyIndependentMatrix_iff_ker_one_eq_empty.mp hIndepS)
      rintro x ⟨hxB, j, hxj⟩
      have hpad_mul : (Matrix.hermitePad H m)ᵀ *ᵥ x = 0 := by
        ext i
        by_cases hi : i.1 < r
        · have hpad_row : ∀ l : Fin f, Matrix.hermitePad H m l i = B ⟨i.1, hi⟩ l :=
            fun l ↦ Matrix.hermitePad_apply_castLE H hr_le_m l ⟨i.1, hi⟩
          simpa [Matrix.mulVec, dotProduct, hpad_row] using congrFun hxB ⟨i.1, hi⟩
        · simp [Matrix.mulVec, dotProduct, Matrix.hermitePad_apply_of_le H _ (not_lt.mp hi)]
      have hAS_x : AS *ᵥ x = 0 := by
        have hQ_mul : ((Q : Matrix (Fin m) (Fin m) ℤ) * AS) *ᵥ x = 0 := by
          rw [hQ_AS, hpad_mul]
        calc
          AS *ᵥ x = (((Q⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) *
              (Q : Matrix (Fin m) (Fin m) ℤ) * AS) *ᵥ x := by
            rw [Q.inv_mul, Matrix.one_mul]
          _ = ((Q⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) *ᵥ
              (((Q : Matrix (Fin m) (Fin m) ℤ) * AS) *ᵥ x) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hQ_mul, Matrix.mulVec_zero]
      exact hkerS x ⟨hAS_x, j, hxj⟩
    have htop : A'.submatrix (Fin.castLEEmb hr_le_m) e = B := by
      ext a j
      have h1 := congrFun (congrFun hA'_sub (Fin.castLE hr_le_m a)) j
      simpa [B] using h1
    have hbot : ∀ (i : Fin (m - r)) (j : Fin f), A' ⟨r + i.1, by omega⟩ (e j) = 0 := by
      intro i j
      have h1 := congrFun (congrFun hA'_sub ⟨r + i.1, by omega⟩) j
      rw [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply] at h1
      exact h1.trans
        (Matrix.hermitePad_apply_of_le H j (j := ⟨r + i.1, by omega⟩) (Nat.le_add_right r i.1))
    obtain ⟨C₂, hC₂_rank, hmax_mul, hgcd_le⟩ :=
      block_upper_submatrix_bounds hr_le_m hA'_rank hB_rank htop hbot
    have hB_thm6 :=
      primeSupportBound_mul_minorGcd_le_maxSubdet_of_isIntegrallyIndependentMatrix hB_rank hB_indep
    have hC₂_le : C₂.minorGcd.natAbs ≤ maxSubdet C₂ := minorGcd_natAbs_le_maxSubdet hC₂_rank
    have hanti : primeSupportBound m f ≤ primeSupportBound r f :=
      primeSupportBound_anti_rows hr_pos hr_le_m hmf
    rw [← hA'_gcd, ← hA'_max]
    calc
      primeSupportBound m f * A'.minorGcd.natAbs ≤
          primeSupportBound r f * (B.minorGcd.natAbs * C₂.minorGcd.natAbs) :=
        Nat.mul_le_mul hanti hgcd_le
      _ = (primeSupportBound r f * B.minorGcd.natAbs) * C₂.minorGcd.natAbs :=
        (mul_assoc _ _ _).symm
      _ ≤ maxSubdet B * maxSubdet C₂ := Nat.mul_le_mul hB_thm6 hC₂_le
      _ ≤ maxSubdet A' := hmax_mul

/-- Real-ratio form of the prime-power subdeterminant bound on the integer linear rank $f(A)$ for
any full-row-rank $m \times n$ integer matrix $A$:
$\Gamma(A) / \gcd(A) \ge p_2^m p_3^m \cdots p_{\lfloor f(A)/m \rfloor}^m
p_{\lceil f(A)/m \rceil}^{f(A) - m \lfloor f(A)/m \rfloor}$. -/
theorem primeSupportBound_le_maxSubdet_div_minorGcd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.rank = m) :
    (primeSupportBound m (integerLinearRank A) : ℝ) ≤ (maxSubdet A : ℝ) / (A.minorGcd : ℝ) :=
  real_le_div_minorGcd_of_mul_natAbs_le hA (primeSupportBound_mul_minorGcd_le_maxSubdet hA)

end MainUpperBound

/-! ### Truncated prime $\Omega$-function upper bounds on `f(A)` -/

section TruncatedPrimeOmegaBound

private lemma exists_prod_primes_dvd_minor_div_minorGcd {m N : ℕ} {M : Matrix (Fin m) (Fin N) ℤ}
    (hM : M.rank = m) {τ₀ : Finset (Fin N)} (hτ₀ : τ₀.card = m)
    (hker : ∀ i ∈ τ₀ᶜ, ∀ z : Fin N → ℤ, M *ᵥ z = 0 → z i ≠ 1) :
    ∃ P : ℕ, truncatedPrimeOmega m P = N - m ∧
      P ∣ (M.submatrix id (τ₀.orderEmbOfFin hτ₀)).det.natAbs / M.minorGcd.natAbs := by
  obtain ⟨D, U, hH⟩ := exists_isLowerHermiteDecomposition hM
  have hmN : m ≤ N := hH.rows_le_cols
  have hτ₀c : τ₀ᶜ.card = N - m := by
    rw [Finset.card_compl, Fintype.card_fin, hτ₀]
  let emb : Fin (N - m) ↪ Fin N := (τ₀ᶜ.orderEmbOfFin hτ₀c).toEmbedding
  have hprime_row : ∀ t : Fin (N - m),
      ∃ q : ℕ, q.Prime ∧ ∀ j : Fin (N - m), (q : ℤ) ∣ hermiteNullBlock U hmN (emb t) j := by
    intro t
    have hmem : emb t ∈ τ₀ᶜ := Finset.orderEmbOfFin_mem τ₀ᶜ hτ₀c t
    exact exists_prime_dvd_row_hermiteNullBlock_of_forall_ker_ne_one hH (hker (emb t) hmem)
  choose q hq_prime hq_dvd using hprime_row
  have hmult : ∀ p : ℕ, (Finset.univ.filter fun t : Fin (N - m) ↦ q t = p).card ≤ m :=
    card_filter_prime_choice_le U hH.isUnit_det hmN emb hq_prime hq_dvd
  refine ⟨∏ t : Fin (N - m), q t, ?_, ?_⟩
  · simpa using truncatedPrimeOmega_prod_primes_eq_card hq_prime hmult
  · let V : Matrix (Fin (N - m)) (Fin (N - m)) ℤ :=
      (hermiteNullBlock U hmN).submatrix (τ₀ᶜ.orderEmbOfFin hτ₀c) id
    have hdvd_V : (∏ t : Fin (N - m), q t) ∣ V.det.natAbs :=
      prod_dvd_natAbs_det_of_forall_dvd_row V hq_dvd
    have hcomp := natAbs_det_submatrix_eq_minorGcd_mul_det_hermiteNullBlock hH hτ₀
    have hg_pos : 0 < M.minorGcd.natAbs :=
      Int.natAbs_pos.mpr (rank_eq_rows_iff_minorGcd_pos.mp hM).ne'
    have hdiv_eq :
        (M.submatrix id (τ₀.orderEmbOfFin hτ₀)).det.natAbs / M.minorGcd.natAbs = V.det.natAbs := by
      rw [hcomp, Nat.mul_div_right _ hg_pos]
    rwa [hdiv_eq]

/-- For a full-row-rank integrally independent $m \times n$ integer matrix $A$ and any nonsingular
$m \times m$ column submatrix $A_\tau$ ($\tau \subseteq [n]$, $|\tau| = m$), the column count is
bounded by $n \le m + \Omega_m(|\det(A_\tau)| / \gcd(A))$. -/
theorem cols_le_add_truncatedPrimeOmega_of_isIntegrallyIndependentMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.rank = m) (hIndep : IsIntegrallyIndependentMatrix A)
    {τ : Finset (Fin n)} (hτ : τ.card = m)
    (hdet : (A.submatrix id (τ.orderEmbOfFin hτ)).det ≠ 0) :
    n ≤ m + truncatedPrimeOmega m ((A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs /
      A.minorGcd.natAbs) := by
  have hmn : m ≤ n := rows_le_cols_of_rank_eq_rows hA
  have hker := Set.eq_empty_iff_forall_notMem.mp
    (isIntegrallyIndependentMatrix_iff_ker_one_eq_empty.mp hIndep)
  obtain ⟨P, hP_omega, hP_dvd⟩ := exists_prod_primes_dvd_minor_div_minorGcd hA hτ
    fun i _ z hz hzi ↦ hker z ⟨hz, i, hzi⟩
  have hdet_pos : 0 < (A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs :=
    Int.natAbs_pos.mpr hdet
  have hgcd_dvd : A.minorGcd.natAbs ∣ (A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs :=
    Int.natAbs_dvd_natAbs.mpr (A.minorGcd_dvd (τ.orderEmbOfFin hτ).toEmbedding)
  have hquot_pos : 0 < (A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs / A.minorGcd.natAbs := by
    by_contra! hzero
    have hmul := Nat.mul_div_cancel' hgcd_dvd
    rw [Nat.le_zero.mp hzero, mul_zero] at hmul
    exact hdet_pos.ne' hmul.symm
  have homega_le := truncatedPrimeOmega_mono_of_dvd (m := m) hquot_pos hP_dvd
  rw [hP_omega] at homega_le
  omega

private lemma lift_submatrix_mulVec {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (e : Fin k ↪ Fin n) (y : Fin k → ℤ) :
    A *ᵥ (∑ l : Fin k, y l • (Pi.single (e l) (1 : ℤ) : Fin n → ℤ)) = A.submatrix id e *ᵥ y := by
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma support_lift_subset_range {n k : ℕ} (e : Fin k ↪ Fin n) (y : Fin k → ℤ)
    {j : Fin n} (hj : (∑ l : Fin k, y l • (Pi.single (e l) (1 : ℤ) : Fin n → ℤ)) j ≠ 0) :
    ∃ l : Fin k, e l = j ∧ y l ≠ 0 := by
  have hj_mem : j ∈ Set.range e := by
    by_contra hnot
    apply hj
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : e l ≠ j := fun hEq ↦ hnot ⟨l, hEq⟩
    simp [Pi.single_eq_of_ne' hne]
  obtain ⟨l, rfl⟩ := hj_mem
  refine ⟨l, rfl, ?_⟩
  have hval : (∑ a : Fin k, y a • (Pi.single (e a) (1 : ℤ) : Fin n → ℤ)) (e l) = y l := by
    simp [Pi.single_apply, e.injective.eq_iff]
  rwa [hval] at hj

/-- Pointwise truncated prime $\Omega$-function bound: for any full-row-rank $m \times n$ integer
matrix $A$ and any $m$-element column subset $\tau \subseteq [n]$ with $\det(A_\tau) \ne 0$,
$f(A) \le m + \Omega_m(|\det(A_\tau)| / \gcd(A))$. -/
theorem integerLinearRank_le_add_truncatedPrimeOmega {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.rank = m) {τ : Finset (Fin n)} (hτ : τ.card = m)
    (hdet : (A.submatrix id (τ.orderEmbOfFin hτ)).det ≠ 0) :
    integerLinearRank A ≤
      m + truncatedPrimeOmega m ((A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs /
        A.minorGcd.natAbs) := by
  obtain ⟨b, hb, hb_eq⟩ := exists_mem_colLattice_minSupportSize_eq A
  let K : Set ℕ :=
    {c : ℕ | ∃ S : Finset (Fin n),
      τ ⊆ S ∧ b ∈ colLattice (A.submatrix id (S.orderEmbOfFin rfl)) ∧ S.card = c}
  have hK_ne : K.Nonempty := by
    obtain ⟨x, hx⟩ := mem_colLattice_iff.mp hb
    have hsupp :
        {j : Fin n | x j ≠ 0} ⊆
          Set.range ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl).toEmbedding := by
      intro j _
      change j ∈ Set.range ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_univ j)
    exact ⟨(Finset.univ : Finset (Fin n)).card, Finset.univ, Finset.subset_univ τ,
      mem_colLattice_submatrix_of_mulVec_eq hx hsupp, rfl⟩
  obtain ⟨S, hτS, hbS, hS_min⟩ := Nat.sInf_mem hK_ne
  set N := S.card
  let eS : Fin N ↪o Fin n := S.orderEmbOfFin rfl
  let AS : Matrix (Fin m) (Fin N) ℤ := A.submatrix id eS.toEmbedding
  have hilr_le_N : integerLinearRank A ≤ N := by
    obtain ⟨y, hy⟩ := mem_colLattice_iff.mp hbS
    let x : Fin n → ℤ := ∑ l : Fin N, y l • (Pi.single (eS l) (1 : ℤ) : Fin n → ℤ)
    have hx : A *ᵥ x = b := (lift_submatrix_mulVec A eS.toEmbedding y).trans hy
    have hsub : (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) ⊆ S := by
      intro j hj
      obtain ⟨l, rfl, -⟩ :=
        support_lift_subset_range eS.toEmbedding y (Finset.mem_filter.mp hj).2
      exact Finset.orderEmbOfFin_mem S rfl l
    rw [← hb_eq]
    exact (minSupportSize_le_of_mulVec_eq hx).trans
      (zeroNorm_def x ▸ Finset.card_le_card hsub)
  let τ₀ : Finset (Fin N) := Finset.univ.filter fun l : Fin N ↦ eS l ∈ τ
  have hmap_τ₀ : τ₀.map eS.toEmbedding = τ := by
    ext j
    simp only [τ₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hl, hEq⟩ ↦ hEq ▸ hl, fun hj ↦ ?_⟩
    have hj_rng : j ∈ Set.range eS := by
      rw [Finset.range_orderEmbOfFin]
      exact hτS hj
    obtain ⟨l, rfl⟩ := hj_rng
    exact ⟨l, hj, rfl⟩
  have hτ₀ : τ₀.card = m := by
    rw [← Finset.card_map eS.toEmbedding, hmap_τ₀, hτ]
  have hemb_eq : (eS ∘ τ₀.orderEmbOfFin hτ₀ : Fin m → Fin n) = τ.orderEmbOfFin hτ := by
    have hsm : StrictMono (eS ∘ τ₀.orderEmbOfFin hτ₀) :=
      eS.strictMono.comp (τ₀.orderEmbOfFin hτ₀).strictMono
    refine (hsm.range_inj_of_wellFoundedLT (τ.orderEmbOfFin hτ).strictMono).mp ?_
    rw [Set.range_comp, Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, ← hmap_τ₀]
    ext j
    simp
  have hsub_τ :
      AS.submatrix id (τ₀.orderEmbOfFin hτ₀) = A.submatrix id (τ.orderEmbOfFin hτ) := by
    ext i j
    change A i ((eS ∘ τ₀.orderEmbOfFin hτ₀) j) = A i (τ.orderEmbOfFin hτ j)
    rw [hemb_eq]
  have hdet₀ : (AS.submatrix id (τ₀.orderEmbOfFin hτ₀)).det ≠ 0 := by
    rwa [hsub_τ]
  have hAS_rank : AS.rank = m :=
    rank_eq_rows_iff_linearIndependent_row.mpr
      (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr
        ⟨(τ₀.orderEmbOfFin hτ₀).toEmbedding, hdet₀⟩)
  have hmN : m ≤ N := rows_le_cols_of_rank_eq_rows hAS_rank
  have hker₀ : ∀ i ∈ τ₀ᶜ, ∀ z : Fin N → ℤ, AS *ᵥ z = 0 → z i ≠ 1 := by
    intro i hi z hz hzi
    obtain ⟨y₀, hy₀⟩ := mem_colLattice_iff.mp hbS
    have hy₀' : AS *ᵥ y₀ = b := hy₀
    let y₁ : Fin N → ℤ := y₀ - y₀ i • z
    have hy₁ : AS *ᵥ y₁ = b := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hz, smul_zero, sub_zero, hy₀']
    have hy₁_i : y₁ i = 0 := by simp [y₁, hzi]
    let x₁ : Fin n → ℤ := ∑ l : Fin N, y₁ l • (Pi.single (eS l) (1 : ℤ) : Fin n → ℤ)
    have hx₁ : A *ᵥ x₁ = b := (lift_submatrix_mulVec A eS.toEmbedding y₁).trans hy₁
    let S' : Finset (Fin n) := S.erase (eS i)
    have hτS' : τ ⊆ S' := by
      intro j hj
      have hjne : j ≠ eS i := by
        rintro rfl
        exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩)
      exact Finset.mem_erase.mpr ⟨hjne, hτS hj⟩
    have hsupp' :
        {j : Fin n | x₁ j ≠ 0} ⊆ Set.range (S'.orderEmbOfFin rfl).toEmbedding := by
      intro j hj
      obtain ⟨l, rfl, hyl⟩ := support_lift_subset_range eS.toEmbedding y₁ hj
      have hli : l ≠ i := fun hEq ↦ hyl (hEq ▸ hy₁_i)
      have hmemS' : eS l ∈ S' :=
        Finset.mem_erase.mpr ⟨eS.injective.ne hli, Finset.orderEmbOfFin_mem S rfl l⟩
      change eS l ∈ Set.range (S'.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact hmemS'
    have hbS' : b ∈ colLattice (A.submatrix id (S'.orderEmbOfFin rfl)) :=
      mem_colLattice_submatrix_of_mulVec_eq hx₁ hsupp'
    have hle_min : N ≤ S'.card := by
      rw [show N = sInf K from hS_min]
      exact Nat.sInf_le ⟨S', hτS', hbS', rfl⟩
    have hlt_erase : S'.card < N :=
      Finset.card_erase_lt_of_mem (Finset.orderEmbOfFin_mem S rfl i)
    exact hlt_erase.not_ge hle_min
  obtain ⟨P, hP_omega, hP_dvd⟩ := exists_prod_primes_dvd_minor_div_minorGcd hAS_rank hτ₀ hker₀
  rw [hsub_τ] at hP_dvd
  set Δ := (A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs
  set gS := AS.minorGcd.natAbs
  set gA := A.minorGcd.natAbs
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hdet
  have hgA_pos : 0 < gA := Int.natAbs_pos.mpr (rank_eq_rows_iff_minorGcd_pos.mp hA).ne'
  have hgS_dvd_Δ : gS ∣ Δ := by
    have hd := Int.natAbs_dvd_natAbs.mpr (AS.minorGcd_dvd (τ₀.orderEmbOfFin hτ₀).toEmbedding)
    change gS ∣ (AS.submatrix id (τ₀.orderEmbOfFin hτ₀)).det.natAbs at hd
    rwa [hsub_τ] at hd
  obtain ⟨k, hk⟩ : gA ∣ gS :=
    Int.natAbs_dvd_natAbs.mpr (minorGcd_dvd_minorGcd_submatrix A eS.toEmbedding)
  have hΔ_eq : Δ = gA * (k * (Δ / gS)) := by
    calc
      Δ = gS * (Δ / gS) := (Nat.mul_div_cancel' hgS_dvd_Δ).symm
      _ = gA * (k * (Δ / gS)) := by rw [hk, mul_assoc]
  have hdiv_eq : Δ / gA = k * (Δ / gS) := by
    conv_lhs => rw [hΔ_eq]
    exact Nat.mul_div_right _ hgA_pos
  have hquot_dvd : Δ / gS ∣ Δ / gA := ⟨k, by rw [hdiv_eq, mul_comm]⟩
  have hquotA_pos : 0 < Δ / gA := by
    by_contra! hzero
    rw [Nat.le_zero.mp hzero] at hdiv_eq
    rw [← hdiv_eq, mul_zero] at hΔ_eq
    exact hΔ_pos.ne' hΔ_eq
  have homega_le := truncatedPrimeOmega_mono_of_dvd (m := m) hquotA_pos (hP_dvd.trans hquot_dvd)
  rw [hP_omega] at homega_le
  omega

/-- Minimum form of the truncated prime $\Omega$-function upper bound on the integer linear rank of
any full-row-rank $m \times n$ integer matrix $A$:
$f(A) \le m + \min_{\tau \in \binom{[n]}{m},\, \det(A_\tau) \ne 0}
\Omega_m(|\det(A_\tau)| / \gcd(A))$. -/
theorem integerLinearRank_le_add_sInf_truncatedPrimeOmega {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.rank = m) :
    integerLinearRank A ≤
      m + sInf {k : ℕ | ∃ (τ : Finset (Fin n)) (hτ : τ.card = m),
        (A.submatrix id (τ.orderEmbOfFin hτ)).det ≠ 0 ∧
          k = truncatedPrimeOmega m
            ((A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs / A.minorGcd.natAbs)} := by
  let T : Set ℕ :=
    {k : ℕ | ∃ (τ : Finset (Fin n)) (hτ : τ.card = m),
      (A.submatrix id (τ.orderEmbOfFin hτ)).det ≠ 0 ∧
        k = truncatedPrimeOmega m
          ((A.submatrix id (τ.orderEmbOfFin hτ)).det.natAbs / A.minorGcd.natAbs)}
  have hT_ne : T.Nonempty := by
    obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
      (rank_eq_rows_iff_linearIndependent_row.mp hA)
    obtain ⟨σ, hσ⟩ := exists_perm_comp_orderEmbOfFin_map e
    have hsub : A.submatrix id e =
        (A.submatrix id ((Finset.univ.map e).orderEmbOfFin (by simp))).submatrix id σ := by
      rw [hσ]
      rfl
    have hdet : (A.submatrix id ((Finset.univ.map e).orderEmbOfFin (by simp))).det ≠ 0 := by
      intro hzero
      rw [hsub, Matrix.det_permute', hzero, mul_zero] at he
      exact he rfl
    exact ⟨_, Finset.univ.map e, by simp, hdet, rfl⟩
  obtain ⟨τ, hτ, hdet, hk⟩ := Nat.sInf_mem hT_ne
  rw [hk]
  exact integerLinearRank_le_add_truncatedPrimeOmega hA hτ hdet

end TruncatedPrimeOmegaBound

end Papers.arxiv_2307_08826
