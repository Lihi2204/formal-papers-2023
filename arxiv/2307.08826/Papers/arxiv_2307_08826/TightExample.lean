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

/-!
# Tight Block-Matrix Construction for Integer Support Bounds

This module formalizes under standard Lean axioms the explicit block-diagonal prime-quotient
matrix construction from Section 3.4 of Yatharth Dubey and Siyue Liu, *On the smallest support size
of integer solutions to linear equations* (`arXiv:2307.08826`), establishing tightness of the
prime-power lower bound on $\Gamma(A) / \gcd(A)$ in terms of the integer linear rank $f(A)$ for
matrices of arbitrarily large row count and entrywise supremum norm.

For $m$ rows and block width $k$, the $m \times (k m)$ integer matrix `tightMatrix m k` places
$(p_1 \cdots p_k) / p_r$ in row $i$ at the $r$-th column of the $i$-th block of length $k$ and $0$
elsewhere, paired with the all-ones column sum `tightTarget m k`. Every integer solution to
`tightMatrix m k *ᵥ x = tightTarget m k` has full support $k m$, while
`maxSubdet (tightMatrix m k) = ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s ^ m` and
`(tightMatrix m k).minorGcd = 1`, achieving exact equality with
`primeSupportBound m (integerLinearRank (tightMatrix m k))`.

## Main declarations

* `Papers.arxiv_2307_08826.tightMatrix` and `Papers.arxiv_2307_08826.tightTarget`: the
  $m \times (k m)$ prime-quotient block matrix $A$ and right-hand side vector $b = A \mathbf{1}$.
* `Papers.arxiv_2307_08826.tightCol`, `Papers.arxiv_2307_08826.tightMatrix_tightCol_self`, and
  `Papers.arxiv_2307_08826.tightMatrix_tightCol_of_ne`: block-column indexing $(i, r) \mapsto
  i k + r$ and entry evaluation via erased prime products.
* `Papers.arxiv_2307_08826.norm_tightMatrix`: exact entrywise supremum norm
  `‖tightMatrix m k‖ = ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s` for $m \ge 1$ and $k \ge 1$.
* `Papers.arxiv_2307_08826.det_submatrix_tightMatrix`,
  `Papers.arxiv_2307_08826.maxSubdet_tightMatrix`,
  `Papers.arxiv_2307_08826.maxSubdet_tightMatrix_eq_primeSupportBound`,
  `Papers.arxiv_2307_08826.minorGcd_tightMatrix`, and
  `Papers.arxiv_2307_08826.rank_tightMatrix`: characterization of all $m \times m$ minors,
  evaluation of $\Gamma(A) = p_2^m \cdots p_k^m$, $\gcd(A) = 1$, and $\mathrm{rank}(A) = m$.
* `Papers.arxiv_2307_08826.not_nthPrimeOne_dvd_tightTarget`,
  `Papers.arxiv_2307_08826.zeroNorm_eq_of_tightMatrix_mulVec_eq`,
  `Papers.arxiv_2307_08826.isIntegrallyIndependentMatrix_tightMatrix`,
  `Papers.arxiv_2307_08826.minSupportSize_tightMatrix_tightTarget`,
  `Papers.arxiv_2307_08826.integerLinearRank_tightMatrix`, and
  `Papers.arxiv_2307_08826.maxSubdet_div_minorGcd_tightMatrix`: prime non-divisibility of $b_i$,
  full support $k m$ of all integer solutions, integral independence, $f(A) = k m$, and exact
  equality $\Gamma(A) / \gcd(A) = p_2^m \cdots p_k^m$.
* `Papers.arxiv_2307_08826.exists_tight_matrix_of_rows_pos` and
  `Papers.arxiv_2307_08826.exists_arbitrarily_large_tight_matrix`: existence of full-row-rank
  integer matrices with arbitrarily large row count and `‖A‖ > t` attaining equality in the
  subdeterminant prime-product bound.

## Source correspondence

* Section 1 (`main.tex`, lines 115–123, `thm:main`, `eq:integer:equation:bound` tightness clause)
  and Section 3.4 (`main.tex`, lines 410–435, `sec:tight_example`, Proposition 10):
  `tightMatrix`, `tightTarget`, `norm_tightMatrix`, `maxSubdet_tightMatrix`,
  `minorGcd_tightMatrix`, `rank_tightMatrix`, `minSupportSize_tightMatrix_tightTarget`,
  `integerLinearRank_tightMatrix`, `maxSubdet_div_minorGcd_tightMatrix`,
  `exists_tight_matrix_of_rows_pos`, and `exists_arbitrarily_large_tight_matrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2307_08826

/-! ### Prime-quotient block matrix and block-column coordinates -/

/-- The $m \times (k m)$ block-diagonal prime-quotient integer matrix $A$ whose $(i, j)$ entry
equals $(p_1 p_2 \cdots p_k) / p_r$ when $j = i k + (r - 1)$ with $1 \le r \le k$, and $0$
otherwise. -/
noncomputable def tightMatrix (m k : ℕ) : Matrix (Fin m) (Fin (k * m)) ℤ :=
  Matrix.of fun i j ↦
    if i.1 * k ≤ j.1 ∧ j.1 < (i.1 + 1) * k then
      (((∏ s ∈ Finset.Icc 1 k, nthPrimeOne s) / nthPrimeOne (j.1 - i.1 * k + 1) : ℕ) : ℤ)
    else
      0

/-- Definitional unfolding of `tightMatrix`. -/
theorem tightMatrix_def (m k : ℕ) :
    tightMatrix m k =
      Matrix.of fun i j ↦
        if i.1 * k ≤ j.1 ∧ j.1 < (i.1 + 1) * k then
          (((∏ s ∈ Finset.Icc 1 k, nthPrimeOne s) / nthPrimeOne (j.1 - i.1 * k + 1) : ℕ) : ℤ)
        else
          0 := by
  rfl

/-- Entrywise evaluation of `tightMatrix`. -/
theorem tightMatrix_apply (m k : ℕ) (i : Fin m) (j : Fin (k * m)) :
    tightMatrix m k i j =
      if i.1 * k ≤ j.1 ∧ j.1 < (i.1 + 1) * k then
        (((∏ s ∈ Finset.Icc 1 k, nthPrimeOne s) / nthPrimeOne (j.1 - i.1 * k + 1) : ℕ) : ℤ)
      else
        0 := by
  rfl

/-- The target vector $b = A \mathbf{1} \in \mathbb{Z}^m$ obtained by multiplying `tightMatrix m k`
by the all-ones vector in $\mathbb{Z}^{k m}$. -/
noncomputable def tightTarget (m k : ℕ) : Fin m → ℤ :=
  tightMatrix m k *ᵥ fun _ ↦ 1

/-- Definitional unfolding of `tightTarget`. -/
theorem tightTarget_def (m k : ℕ) :
    tightTarget m k = tightMatrix m k *ᵥ fun _ ↦ 1 := by
  rfl

/-- The column index $i k + r \in \mathrm{Fin}(k m)$ corresponding to block $i \in \mathrm{Fin}\,m$
and intra-block offset $r \in \mathrm{Fin}\,k$. -/
def tightCol (m k : ℕ) (i : Fin m) (r : Fin k) : Fin (k * m) :=
  ⟨i.1 * k + r.1, by
    calc
      i.1 * k + r.1 < i.1 * k + k := Nat.add_lt_add_left r.isLt _
      _ = (i.1 + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k i.isLt
      _ = k * m := Nat.mul_comm m k⟩

/-- Definitional unfolding of `tightCol`. -/
theorem tightCol_def (m k : ℕ) (i : Fin m) (r : Fin k) :
    tightCol m k i r =
      ⟨i.1 * k + r.1, by
        calc
          i.1 * k + r.1 < i.1 * k + k := Nat.add_lt_add_left r.isLt _
          _ = (i.1 + 1) * k := by ring
          _ ≤ m * k := Nat.mul_le_mul_right k i.isLt
          _ = k * m := Nat.mul_comm m k⟩ := by
  rfl

/-- Underlying natural-number index of `tightCol m k i r`. -/
@[simp, grind =]
theorem val_tightCol (m k : ℕ) (i : Fin m) (r : Fin k) :
    (tightCol m k i r).1 = i.1 * k + r.1 := by
  rfl

private def tightColEquiv (m k : ℕ) : Fin m × Fin k ≃ Fin (k * m) where
  toFun p := tightCol m k p.1 p.2
  invFun j :=
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at j
        exact j.elim0
      · exact hk
    (⟨j.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (j.isLt.trans_eq (Nat.mul_comm k m))⟩,
      ⟨j.1 % k, Nat.mod_lt j.1 hk⟩)
  left_inv := fun ⟨i, r⟩ ↦ by
    have hk : 0 < k := Nat.zero_lt_of_lt r.isLt
    have hrewrite : i.1 * k + r.1 = r.1 + k * i.1 := by ring
    ext
    · simp only [val_tightCol, hrewrite, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt r.isLt,
        zero_add]
    · simp only [val_tightCol, hrewrite, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  right_inv j := by
    apply Fin.ext
    simp only [val_tightCol]
    rw [Nat.mul_comm (j.1 / k) k, Nat.div_add_mod]

private lemma prod_Icc_div_nthPrimeOne {k s₀ : ℕ} (hs₁ : 1 ≤ s₀) (hsk : s₀ ≤ k) :
    (∏ s ∈ Finset.Icc 1 k, nthPrimeOne s) / nthPrimeOne s₀ =
      ∏ s ∈ (Finset.Icc 1 k).erase s₀, nthPrimeOne s := by
  have hmem : s₀ ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hs₁, hsk⟩
  rw [← Finset.mul_prod_erase (Finset.Icc 1 k) nthPrimeOne hmem]
  exact Nat.mul_div_cancel_left _ (prime_nthPrimeOne hs₁).pos

/-- Within row $i$, the entry of `tightMatrix m k` at block-column `tightCol m k i r` equals the
product $\prod_{s \in [1, k] \setminus \{r + 1\}} p_s$. -/
theorem tightMatrix_tightCol_self (m k : ℕ) (i : Fin m) (r : Fin k) :
    tightMatrix m k i (tightCol m k i r) =
      ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ) := by
  rw [tightMatrix_apply]
  split_ifs with hcond
  · have hsub : (tightCol m k i r).1 - i.1 * k + 1 = r.1 + 1 := by
      simp only [val_tightCol]
      omega
    rw [hsub, prod_Icc_div_nthPrimeOne (by omega) (by omega), Nat.cast_prod]
  · exfalso
    apply hcond
    simp only [val_tightCol]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    calc
      i.1 * k + r.1 < i.1 * k + k := Nat.add_lt_add_left r.isLt _
      _ = (i.1 + 1) * k := by ring

/-- Outside block $i$ ($i' \ne i$), the entry of `tightMatrix m k` at `tightCol m k i r` is $0$. -/
theorem tightMatrix_tightCol_of_ne {m k : ℕ} {i' i : Fin m} (hne : i' ≠ i) (r : Fin k) :
    tightMatrix m k i' (tightCol m k i r) = 0 := by
  rw [tightMatrix_apply]
  split_ifs with hcond
  · exfalso
    simp only [val_tightCol] at hcond
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (i'.1 + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hlt
      omega
    · have hle : (i.1 + 1) * k ≤ i'.1 * k := Nat.mul_le_mul_right k hgt
      have hmul : (i.1 + 1) * k = i.1 * k + k := by ring
      have hr : r.1 < k := r.isLt
      omega
  · rfl

/-- Evaluation of `tightMatrix m k` at any row $i'$ and block-column `tightCol m k i r`. -/
theorem tightMatrix_tightCol (m k : ℕ) (i' i : Fin m) (r : Fin k) :
    tightMatrix m k i' (tightCol m k i r) =
      if i' = i then ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ) else 0 := by
  split_ifs with h
  · exact h ▸ tightMatrix_tightCol_self m k i r
  · exact tightMatrix_tightCol_of_ne h r

/-! ### Entrywise supremum norm of `tightMatrix` -/

private lemma erase_one_Icc (k : ℕ) : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
  ext s
  simp only [Finset.mem_erase, Finset.mem_Icc]
  omega

private lemma prod_erase_nthPrimeOne_le {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), nthPrimeOne s ≤
      ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s := by
  have hmem1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  have hmemr : r.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle_p : nthPrimeOne 1 ≤ nthPrimeOne (r.1 + 1) :=
    strictMonoOn_nthPrimeOne.monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by omega)) (by omega)
  have hmul :
      nthPrimeOne 1 * ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), nthPrimeOne s ≤
        nthPrimeOne 1 * ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s := by
    calc
      nthPrimeOne 1 * ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), nthPrimeOne s ≤
          nthPrimeOne (r.1 + 1) * ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), nthPrimeOne s :=
        Nat.mul_le_mul_right _ hle_p
      _ = ∏ s ∈ Finset.Icc 1 k, nthPrimeOne s :=
        Finset.mul_prod_erase (Finset.Icc 1 k) nthPrimeOne hmemr
      _ = nthPrimeOne 1 * ∏ s ∈ (Finset.Icc 1 k).erase 1, nthPrimeOne s :=
        (Finset.mul_prod_erase (Finset.Icc 1 k) nthPrimeOne hmem1).symm
      _ = nthPrimeOne 1 * ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s := by
        rw [erase_one_Icc]
  exact Nat.le_of_mul_le_mul_left hmul (by simp)

private lemma natAbs_tightMatrix_le {m k : ℕ} (hk : 1 ≤ k) (i : Fin m) (j : Fin (k * m)) :
    (tightMatrix m k i j).natAbs ≤ ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s := by
  let p := (tightColEquiv m k).symm j
  have hj : tightCol m k p.1 p.2 = j := (tightColEquiv m k).apply_symm_apply j
  rw [← hj, tightMatrix_tightCol]
  split_ifs with h
  · rw [← Nat.cast_prod, Int.natAbs_natCast]
    exact prod_erase_nthPrimeOne_le hk p.2
  · simp

/-- For $m \ge 1$ and $k \ge 1$, the entrywise supremum norm of `tightMatrix m k` equals
$\prod_{s=2}^k p_s$. -/
theorem norm_tightMatrix {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ‖tightMatrix m k‖ = (∏ s ∈ Finset.Icc 2 k, nthPrimeOne s : ℝ) := by
  let M : ℕ := ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s
  have hM_cast : (M : ℝ) = (∏ s ∈ Finset.Icc 2 k, nthPrimeOne s : ℝ) := Nat.cast_prod _ _
  rw [← hM_cast]
  refine le_antisymm (norm_int_matrix_le_nat_iff.mpr (natAbs_tightMatrix_le hk)) ?_
  let i₀ : Fin m := ⟨0, hm⟩
  let r₀ : Fin k := ⟨0, hk⟩
  have hentry : tightMatrix m k i₀ (tightCol m k i₀ r₀) = (M : ℤ) := by
    rw [tightMatrix_tightCol_self, show r₀.1 + 1 = 1 from rfl, erase_one_Icc, Nat.cast_prod]
  have hle : ‖tightMatrix m k i₀ (tightCol m k i₀ r₀)‖ ≤ ‖tightMatrix m k‖ :=
    Matrix.norm_apply_le_norm (tightMatrix m k)
  rw [hentry] at hle
  simpa [Int.norm_eq_abs] using hle

/-! ### Maximal minors, `maxSubdet`, `minorGcd`, and rank of `tightMatrix` -/

/-- Column embedding $\mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}(k m)$ selecting column offset
`r i` from each block $i \in \mathrm{Fin}\,m$. -/
def tightDiagEmb (m k : ℕ) (r : Fin m → Fin k) : Fin m ↪ Fin (k * m) where
  toFun i := tightCol m k i (r i)
  inj' i₁ i₂ h := by
    have hpair : (i₁, r i₁) = (i₂, r i₂) := (tightColEquiv m k).injective h
    exact congrArg Prod.fst hpair

/-- Evaluation of `tightDiagEmb` on row index `i`. -/
@[simp, grind =]
theorem tightDiagEmb_apply (m k : ℕ) (r : Fin m → Fin k) (i : Fin m) :
    tightDiagEmb m k r i = tightCol m k i (r i) := by
  rfl

/-- Selecting one column `tightCol m k i (r i)` per block $i$ yields a diagonal $m \times m$
submatrix of `tightMatrix m k`. -/
theorem submatrix_tightDiagEmb (m k : ℕ) (r : Fin m → Fin k) :
    (tightMatrix m k).submatrix id (tightDiagEmb m k r) =
      Matrix.diagonal fun i ↦
        ∏ s ∈ (Finset.Icc 1 k).erase ((r i).1 + 1), (nthPrimeOne s : ℤ) := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq, tightDiagEmb_apply, tightMatrix_tightCol,
    Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rfl
  · rfl

/-- Determinant of the $m \times m$ submatrix of `tightMatrix m k` formed by picking offset `r i`
in each block $i$. -/
theorem det_submatrix_tightDiagEmb (m k : ℕ) (r : Fin m → Fin k) :
    ((tightMatrix m k).submatrix id (tightDiagEmb m k r)).det =
      ∏ i : Fin m, ∏ s ∈ (Finset.Icc 1 k).erase ((r i).1 + 1), (nthPrimeOne s : ℤ) := by
  rw [submatrix_tightDiagEmb, Matrix.det_diagonal]

/-- Classification of all $m \times m$ minors of `tightMatrix m k`: for any column embedding
`e : Fin m ↪ Fin (k * m)`, either some block contains no selected column and the minor vanishes,
or `e` picks exactly one column `tightCol m k i (r i)` from each block up to a permutation
$\sigma \in S_m$ and its determinant equals
$\mathrm{sign}(\sigma) \prod_{i=1}^m \prod_{s \in [1, k] \setminus \{r_i + 1\}} p_s$. -/
theorem det_submatrix_tightMatrix (m k : ℕ) (e : Fin m ↪ Fin (k * m)) :
    ((tightMatrix m k).submatrix id e).det = 0 ∨
      ∃ (σ : Equiv.Perm (Fin m)) (r : Fin m → Fin k),
        (∀ l : Fin m, e l = tightCol m k (σ l) (r (σ l))) ∧
          ((tightMatrix m k).submatrix id e).det =
            (Equiv.Perm.sign σ : ℤ) *
              ∏ i : Fin m,
                ∏ s ∈ (Finset.Icc 1 k).erase ((r i).1 + 1), (nthPrimeOne s : ℤ) := by
  let b : Fin m → Fin m := fun l ↦ ((tightColEquiv m k).symm (e l)).1
  let c : Fin m → Fin k := fun l ↦ ((tightColEquiv m k).symm (e l)).2
  have he (l : Fin m) : e l = tightCol m k (b l) (c l) :=
    ((tightColEquiv m k).apply_symm_apply (e l)).symm
  by_cases hb : Function.Surjective b
  · right
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective b (Finite.surjective_iff_bijective.mp hb)
    let r : Fin m → Fin k := fun i ↦ c (σ.symm i)
    have hcol (l : Fin m) : e l = tightCol m k (σ l) (r (σ l)) := by
      have hσ : σ l = b l := rfl
      have hr : r (σ l) = c l := by simp [r]
      rw [hr, hσ, ← he l]
    have hsub :
        (tightMatrix m k).submatrix id e =
          ((tightMatrix m k).submatrix id (tightDiagEmb m k r)).submatrix id σ := by
      ext i l
      simp [hcol l]
    refine ⟨σ, r, hcol, ?_⟩
    rw [hsub, Matrix.det_permute', det_submatrix_tightDiagEmb, Int.cast_id]
  · left
    rw [Function.Surjective] at hb
    push Not at hb
    obtain ⟨i, hi⟩ := hb
    refine Matrix.det_eq_zero_of_row_eq_zero i fun l ↦ ?_
    rw [Matrix.submatrix_apply, id_eq, he l]
    exact tightMatrix_tightCol_of_ne (hi l).symm (c l)

/-- For $k \ge 1$, the largest absolute value of an $m \times m$ subdeterminant of
`tightMatrix m k` equals $\prod_{s=2}^k p_s^m$. -/
theorem maxSubdet_tightMatrix {m k : ℕ} (hk : 1 ≤ k) :
    maxSubdet (tightMatrix m k) = ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s ^ m := by
  rw [Finset.prod_pow]
  refine le_antisymm ?_ ?_
  · rw [maxSubdet_def]
    refine Finset.sup_le fun e _ ↦ ?_
    rcases det_submatrix_tightMatrix m k e with h0 | ⟨σ, r, -, hdet⟩
    · simp [h0]
    · have hcast :
          (∏ i : Fin m, ∏ s ∈ (Finset.Icc 1 k).erase ((r i).1 + 1), (nthPrimeOne s : ℤ)) =
            ((∏ i : Fin m, ∏ s ∈ (Finset.Icc 1 k).erase ((r i).1 + 1), nthPrimeOne s : ℕ) : ℤ) := by
        simp [Nat.cast_prod]
      have hnat :
          ((tightMatrix m k).submatrix id e).det.natAbs =
            ∏ i : Fin m, ∏ s ∈ (Finset.Icc 1 k).erase ((r i).1 + 1), nthPrimeOne s := by
        rw [hdet, hcast]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign]
      rw [hnat]
      exact (Finset.prod_le_prod fun i _ ↦ prod_erase_nthPrimeOne_le hk (r i)).trans_eq (by simp)
  · let e₀ := tightDiagEmb m k (fun _ ↦ ⟨0, hk⟩)
    have hle := natAbs_det_submatrix_le_maxSubdet (tightMatrix m k) e₀
    have hdet :
        ((tightMatrix m k).submatrix id e₀).det =
          (((∏ s ∈ Finset.Icc 2 k, nthPrimeOne s) ^ m : ℕ) : ℤ) := by
      rw [det_submatrix_tightDiagEmb]
      have herase : (Finset.Icc 1 k).erase ((⟨0, hk⟩ : Fin k).1 + 1) = Finset.Icc 2 k :=
        erase_one_Icc k
      rw [herase]
      simp [Nat.cast_prod]
    simpa [hdet] using hle

/-- For $m \ge 1$ and $k \ge 1$, `maxSubdet (tightMatrix m k)` coincides with
`primeSupportBound m (k * m)`. -/
theorem maxSubdet_tightMatrix_eq_primeSupportBound {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    maxSubdet (tightMatrix m k) = primeSupportBound m (k * m) := by
  rw [maxSubdet_tightMatrix hk, primeSupportBound_mul hm hk]

private lemma exists_mem_of_prime_dvd_prod {α : Type*} {S : Finset α}
    {f : α → ℕ} {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ S, f x) :
    ∃ x ∈ S, p ∣ f x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨x, hx, hpx⟩ := ih hps
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

/-- For $k \ge 1$, the greatest common divisor of all $m \times m$ subdeterminants of
`tightMatrix m k` is $1$. -/
theorem minorGcd_tightMatrix {m k : ℕ} (hk : 1 ≤ k) :
    (tightMatrix m k).minorGcd = 1 := by
  have hnonneg : 0 ≤ (tightMatrix m k).minorGcd := (tightMatrix m k).minorGcd_nonneg
  suffices hnat : (tightMatrix m k).minorGcd.natAbs = 1 by
    have hcast := Int.ofNat_natAbs_of_nonneg hnonneg
    omega
  by_contra hne1
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hdvd_erase (r₀ : Fin k) :
      q ∣ ∏ s ∈ (Finset.Icc 1 k).erase (r₀.1 + 1), nthPrimeOne s := by
    have hminor :=
      (tightMatrix m k).minorGcd_dvd (tightDiagEmb m k (fun _ ↦ r₀))
    rw [det_submatrix_tightDiagEmb] at hminor
    have hpow :
        (∏ _i : Fin m, ∏ s ∈ (Finset.Icc 1 k).erase (r₀.1 + 1), (nthPrimeOne s : ℤ)) =
          (((∏ s ∈ (Finset.Icc 1 k).erase (r₀.1 + 1), nthPrimeOne s) ^ m : ℕ) : ℤ) := by
      simp [Nat.cast_prod]
    rw [hpow] at hminor
    have hnat_dvd :
        (tightMatrix m k).minorGcd.natAbs ∣
          (∏ s ∈ (Finset.Icc 1 k).erase (r₀.1 + 1), nthPrimeOne s) ^ m := by
      simpa using Int.natAbs_dvd_natAbs.mpr hminor
    exact hq.dvd_of_dvd_pow (hqdvd.trans hnat_dvd)
  have hdvd0 : q ∣ ∏ s ∈ Finset.Icc 2 k, nthPrimeOne s := by
    have h0 := hdvd_erase ⟨0, hk⟩
    rwa [show (⟨0, hk⟩ : Fin k).1 + 1 = 1 from rfl, erase_one_Icc] at h0
  obtain ⟨s₀, hs₀_mem, hqs₀⟩ := exists_mem_of_prime_dvd_prod hq hdvd0
  obtain ⟨hs₀_ge, hs₀_le⟩ := Finset.mem_Icc.mp hs₀_mem
  have hs₀_prime : (nthPrimeOne s₀).Prime := prime_nthPrimeOne (by omega)
  have hq_eq : q = nthPrimeOne s₀ :=
    ((Nat.dvd_prime hs₀_prime).mp hqs₀).resolve_left hq.ne_one
  let r₁ : Fin k := ⟨s₀ - 1, by omega⟩
  have hr₁ : r₁.1 + 1 = s₀ := by
    change s₀ - 1 + 1 = s₀
    omega
  have hdvd1 : nthPrimeOne s₀ ∣ ∏ s ∈ (Finset.Icc 1 k).erase s₀, nthPrimeOne s := by
    have h := hdvd_erase r₁
    rwa [hq_eq, hr₁] at h
  obtain ⟨s, hs_mem, hs_dvd⟩ := exists_mem_of_prime_dvd_prod hs₀_prime hdvd1
  have hs_ne : s ≠ s₀ := (Finset.mem_erase.mp hs_mem).1
  have hs_ge : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_erase.mp hs_mem).2).1
  have hs_prime : (nthPrimeOne s).Prime := prime_nthPrimeOne hs_ge
  have hp_eq : nthPrimeOne s₀ = nthPrimeOne s :=
    ((Nat.dvd_prime hs_prime).mp hs_dvd).resolve_left hs₀_prime.ne_one
  exact hs_ne (strictMonoOn_nthPrimeOne.injOn
    (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hs_ge) hp_eq).symm

/-- For $k \ge 1$, `tightMatrix m k` has full row rank $m$. -/
theorem rank_tightMatrix {m k : ℕ} (hk : 1 ≤ k) :
    (tightMatrix m k).rank = m := by
  rw [rank_eq_rows_iff_minorGcd_pos, minorGcd_tightMatrix hk]
  exact zero_lt_one

/-! ### Full support of integer solutions, `integerLinearRank`, and tight bound attainment -/

/-- Coordinatewise formula for `(tightMatrix m k *ᵥ x) i` summing over the $k$ columns in block
$i$. -/
theorem tightMatrix_mulVec_apply (m k : ℕ) (x : Fin (k * m) → ℤ) (i : Fin m) :
    (tightMatrix m k *ᵥ x) i =
      ∑ r : Fin k,
        (∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ)) * x (tightCol m k i r) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (tightColEquiv m k).sum_comp
    (fun j ↦ tightMatrix m k i j * x j), Fintype.sum_prod_type]
  change
    (∑ i' : Fin m, ∑ r : Fin k, tightMatrix m k i (tightCol m k i' r) * x (tightCol m k i' r)) = _
  have hblock (i' : Fin m) :
      (∑ r : Fin k, tightMatrix m k i (tightCol m k i' r) * x (tightCol m k i' r)) =
        if i' = i then
          ∑ r : Fin k,
            (∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ)) * x (tightCol m k i r)
        else
          0 := by
    split_ifs with h
    · subst h
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [tightMatrix_tightCol_self]
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [tightMatrix_tightCol_of_ne (Ne.symm h), zero_mul]
  simp_rw [hblock]
  simp

/-- Each coordinate of `tightTarget m k` equals $\sum_{r=1}^k (p_1 \cdots p_k) / p_r$. -/
theorem tightTarget_apply (m k : ℕ) (i : Fin m) :
    tightTarget m k i =
      ∑ r : Fin k, ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ) := by
  rw [tightTarget_def, tightMatrix_mulVec_apply]
  simp

/-- The target vector `tightTarget m k` belongs to the column lattice of `tightMatrix m k`. -/
theorem tightTarget_mem_colLattice (m k : ℕ) :
    tightTarget m k ∈ colLattice (tightMatrix m k) :=
  mem_colLattice_iff.mpr ⟨fun _ ↦ 1, rfl⟩

/-- The target vector `tightTarget m k` belongs to the nonnegative integer conic hull of
`tightMatrix m k`. -/
theorem tightTarget_mem_intCone (m k : ℕ) :
    tightTarget m k ∈ intCone (tightMatrix m k) :=
  mem_intCone_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, rfl⟩

private lemma nthPrimeOne_dvd_prod_erase_of_ne {k : ℕ} {r r₀ : Fin k} (hne : r ≠ r₀) :
    (nthPrimeOne (r₀.1 + 1) : ℤ) ∣
      ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ) := by
  have hmem : r₀.1 + 1 ∈ (Finset.Icc 1 k).erase (r.1 + 1) := by
    rw [Finset.mem_erase, Finset.mem_Icc]
    have hval : r.1 ≠ r₀.1 := Fin.val_ne_of_ne hne
    exact ⟨by omega, by omega, by omega⟩
  exact Finset.dvd_prod_of_mem _ hmem

private lemma not_nthPrimeOne_dvd_prod_erase (k : ℕ) (r₀ : Fin k) :
    ¬ ((nthPrimeOne (r₀.1 + 1) : ℤ) ∣
        ∏ s ∈ (Finset.Icc 1 k).erase (r₀.1 + 1), (nthPrimeOne s : ℤ)) := by
  rw [← Nat.cast_prod, Int.natCast_dvd_natCast]
  intro hdvd
  have hr₀_prime : (nthPrimeOne (r₀.1 + 1)).Prime := prime_nthPrimeOne (by omega)
  obtain ⟨s, hs_mem, hs_dvd⟩ := exists_mem_of_prime_dvd_prod hr₀_prime hdvd
  have hs_ne : s ≠ r₀.1 + 1 := (Finset.mem_erase.mp hs_mem).1
  have hs_ge : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_erase.mp hs_mem).2).1
  have hs_prime : (nthPrimeOne s).Prime := prime_nthPrimeOne hs_ge
  have hp_eq : nthPrimeOne (r₀.1 + 1) = nthPrimeOne s :=
    ((Nat.dvd_prime hs_prime).mp hs_dvd).resolve_left hr₀_prime.ne_one
  exact hs_ne (strictMonoOn_nthPrimeOne.injOn
    (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hs_ge) hp_eq).symm

/-- None of the primes $p_1, \dots, p_k$ divides any entry of `tightTarget m k`. -/
theorem not_nthPrimeOne_dvd_tightTarget (m k : ℕ) (i : Fin m) (r₀ : Fin k) :
    ¬ ((nthPrimeOne (r₀.1 + 1) : ℤ) ∣ tightTarget m k i) := by
  rw [tightTarget_apply,
    ← Finset.add_sum_erase Finset.univ
      (fun r : Fin k ↦ ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ))
      (Finset.mem_univ r₀)]
  intro hdvd
  have hsum_dvd :
      (nthPrimeOne (r₀.1 + 1) : ℤ) ∣
        ∑ r ∈ Finset.univ.erase r₀,
          ∏ s ∈ (Finset.Icc 1 k).erase (r.1 + 1), (nthPrimeOne s : ℤ) :=
    Finset.dvd_sum fun r hr ↦ nthPrimeOne_dvd_prod_erase_of_ne (Finset.ne_of_mem_erase hr)
  exact not_nthPrimeOne_dvd_prod_erase k r₀ ((dvd_add_left hsum_dvd).mp hdvd)

/-- Every integer solution $x \in \mathbb{Z}^{k m}$ to `tightMatrix m k *ᵥ x = tightTarget m k`
has full support size `zeroNorm x = k * m`. -/
theorem zeroNorm_eq_of_tightMatrix_mulVec_eq {m k : ℕ} {x : Fin (k * m) → ℤ}
    (hx : tightMatrix m k *ᵥ x = tightTarget m k) :
    zeroNorm x = k * m := by
  rw [zeroNorm_eq_card_iff]
  intro j hj0
  let p := (tightColEquiv m k).symm j
  have hj : tightCol m k p.1 p.2 = j := (tightColEquiv m k).apply_symm_apply j
  have hx0 : x (tightCol m k p.1 p.2) = 0 := by
    rw [hj]
    exact hj0
  have hdvd : (nthPrimeOne (p.2.1 + 1) : ℤ) ∣ (tightMatrix m k *ᵥ x) p.1 := by
    rw [tightMatrix_mulVec_apply]
    refine Finset.dvd_sum fun r _ ↦ ?_
    by_cases hr : r = p.2
    · rw [hr, hx0, mul_zero]
      exact dvd_zero _
    · exact (nthPrimeOne_dvd_prod_erase_of_ne hr).mul_right _
  rw [congrFun hx p.1] at hdvd
  exact not_nthPrimeOne_dvd_tightTarget m k p.1 p.2 hdvd

/-- The columns of `tightMatrix m k` are integrally independent. -/
theorem isIntegrallyIndependentMatrix_tightMatrix (m k : ℕ) :
    IsIntegrallyIndependentMatrix (tightMatrix m k) :=
  isIntegrallyIndependentMatrix_iff_exists_forall_zeroNorm_eq.mpr
    ⟨tightTarget m k, tightTarget_mem_colLattice m k,
      fun _ hx ↦ zeroNorm_eq_of_tightMatrix_mulVec_eq hx⟩

/-- The minimum support size of an integer solution to
`tightMatrix m k *ᵥ x = tightTarget m k` equals $k m$. -/
theorem minSupportSize_tightMatrix_tightTarget (m k : ℕ) :
    minSupportSize (tightMatrix m k) (tightTarget m k) = k * m := by
  obtain ⟨x, hx, hmin⟩ :=
    exists_mulVec_eq_and_zeroNorm_eq_minSupportSize (tightTarget_mem_colLattice m k)
  exact hmin.symm.trans (zeroNorm_eq_of_tightMatrix_mulVec_eq hx)

/-- The integer linear rank $f(A)$ of `tightMatrix m k` equals $k m$. -/
theorem integerLinearRank_tightMatrix (m k : ℕ) :
    integerLinearRank (tightMatrix m k) = k * m :=
  le_antisymm (integerLinearRank_le_cols (tightMatrix m k))
    ((minSupportSize_tightMatrix_tightTarget m k).symm.trans_le
      (minSupportSize_le_integerLinearRank (tightTarget_mem_colLattice m k)))

/-- For $m \ge 1$ and $k \ge 1$, `tightMatrix m k` achieves exact equality between
$\Gamma(A) / \gcd(A)$ and `primeSupportBound m (integerLinearRank A)`. -/
theorem maxSubdet_div_minorGcd_tightMatrix {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (maxSubdet (tightMatrix m k) : ℝ) / ((tightMatrix m k).minorGcd : ℝ) =
      (primeSupportBound m (integerLinearRank (tightMatrix m k)) : ℝ) := by
  rw [maxSubdet_tightMatrix_eq_primeSupportBound hm hk, minorGcd_tightMatrix hk,
    integerLinearRank_tightMatrix, Int.cast_one, div_one]

/-! ### Asymptotic tightness for arbitrarily large row counts and entry norms -/

private lemma exists_lt_prod_nthPrimeOne (t : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ t < (∏ s ∈ Finset.Icc 2 k, nthPrimeOne s : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  refine ⟨N + 2, by omega, ?_⟩
  have hcard : (Finset.Icc 2 (N + 2)).card = N + 1 := by
    rw [Nat.card_Icc]
    omega
  have hpow_le : 3 ^ (N + 1) ≤ ∏ s ∈ Finset.Icc 2 (N + 2), nthPrimeOne s := by
    calc
      3 ^ (N + 1) = ∏ _s ∈ Finset.Icc 2 (N + 2), 3 := by
        rw [Finset.prod_const, hcard]
      _ ≤ ∏ s ∈ Finset.Icc 2 (N + 2), nthPrimeOne s :=
        Finset.prod_le_prod fun s hs ↦ three_le_nthPrimeOne (Finset.mem_Icc.mp hs).1
  have hN_lt : N < ∏ s ∈ Finset.Icc 2 (N + 2), nthPrimeOne s :=
    (Nat.lt_succ_self N).trans ((Nat.lt_pow_self (by decide : 1 < 3)).trans_le hpow_le)
  have hcast : (N : ℝ) < (∏ s ∈ Finset.Icc 2 (N + 2), nthPrimeOne s : ℝ) := by
    simpa [Nat.cast_prod] using (Nat.cast_lt (α := ℝ)).mpr hN_lt
  exact hN.trans hcast

/-- For every positive row count $m \ge 1$ and every real threshold $t$, there exist an integer
matrix $A \in \mathbb{Z}^{m \times n}$ of full row rank with `‖A‖ > t` and a lattice vector
$b \in \mathcal{L}(A)$ attaining `minSupportSize A b = integerLinearRank A` such that
$\Gamma(A) / \gcd(A)$ equals `primeSupportBound m (integerLinearRank A)`. -/
theorem exists_tight_matrix_of_rows_pos {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      A.rank = m ∧ t < ‖A‖ ∧ b ∈ colLattice A ∧
        minSupportSize A b = integerLinearRank A ∧
        (maxSubdet A : ℝ) / (A.minorGcd : ℝ) =
          (primeSupportBound m (integerLinearRank A) : ℝ) := by
  obtain ⟨k, hk, htk⟩ := exists_lt_prod_nthPrimeOne t
  refine ⟨k * m, tightMatrix m k, tightTarget m k, rank_tightMatrix hk, ?_,
    tightTarget_mem_colLattice m k, ?_, maxSubdet_div_minorGcd_tightMatrix hm hk⟩
  · rwa [norm_tightMatrix hm hk]
  · rw [minSupportSize_tightMatrix_tightTarget, integerLinearRank_tightMatrix]

/-- For arbitrarily large row threshold $m_0$ and entry-norm threshold $t$, there exist $m \ge m_0$
($m \ge 1$), a full-row-rank $m \times n$ integer matrix $A$ with `‖A‖ > t`, and a vector
$b \in \mathcal{L}(A)$ attaining `minSupportSize A b = integerLinearRank A` such that
$\Gamma(A) / \gcd(A)$ equals `primeSupportBound m (integerLinearRank A)`. -/
theorem exists_arbitrarily_large_tight_matrix (m₀ : ℕ) (t : ℝ) :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      m₀ ≤ m ∧ 1 ≤ m ∧ A.rank = m ∧ t < ‖A‖ ∧ b ∈ colLattice A ∧
        minSupportSize A b = integerLinearRank A ∧
        (maxSubdet A : ℝ) / (A.minorGcd : ℝ) =
          (primeSupportBound m (integerLinearRank A) : ℝ) := by
  let m := max m₀ 1
  have hm₀ : m₀ ≤ m := le_max_left m₀ 1
  have hm₁ : 1 ≤ m := le_max_right m₀ 1
  obtain ⟨n, A, b, hrank, hnorm, hb, hmin, heq⟩ := exists_tight_matrix_of_rows_pos hm₁ t
  exact ⟨m, n, A, b, hm₀, hm₁, hrank, hnorm, hb, hmin, heq⟩

end Papers.arxiv_2307_08826
