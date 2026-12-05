module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel B. Shapiro, "Divisibility Properties
   of Integer Sequences", arXiv:2302.02243, https://arxiv.org/abs/2302.02243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02243.Defs
public import Papers.arxiv_2302_02243.BinomidTriangle
public import Papers.arxiv_2302_02243.DivisorProducts
public import Papers.arxiv_2302_02243.GcdAndComboSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Binomid Pyramids, Symmetry, and Cross-Section Corollaries

This module formalizes Section 2 of Daniel B. Shapiro's preprint
*Divisibility Properties for Integer Sequences* (`arXiv:2302.02243`, `main.tex:551-705`) together
with cross-section corollaries (`main.tex:336`, `main.tex:965-966`, `main.tex:1049`,
`main.tex:1058`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_02243.IsSymmetricUpToQ`, `Papers.arxiv_2302_02243.IsSymmetricUpTo`,
  `Papers.arxiv_2302_02243.IsSymmetricUpToQ.colSeqQ_eq_rowSeqQ`,
  `Papers.arxiv_2302_02243.IsSymmetricUpTo.colSeq_eq_rowSeq`,
  `Papers.arxiv_2302_02243.IsSymmetricUpToQ.rowSeqQ_top_eq_one`,
  `Papers.arxiv_2302_02243.rowSeqQ_isSymmetricUpTo`,
  `Papers.arxiv_2302_02243.rowSeq_isSymmetricUpTo`:
  three-fold rotational symmetry of $\Delta(f)$ for symmetric finite sequences.
* `Papers.arxiv_2302_02243.binomidCoeffQ_colSeqQ_eq_rowSeqQ`,
  `Papers.arxiv_2302_02243.colSeqQ_rowSeqQ_eq_rowSeqQ_rowSeqQ`,
  `Papers.arxiv_2302_02243.binomidCoeffQ_colSeqQ_eq_rowSeqQ_note`,
  `Papers.arxiv_2302_02243.binomidCoeffQ_colSeq_eq_rowSeq`,
  `Papers.arxiv_2302_02243.binomidPyramid_eq_binomidCoeffQ_colSeq`,
  `Papers.arxiv_2302_02243.binomidCoeffQ_colSeq_eq_binomidPyramid_note`:
  slicing identities equating $\Delta(C_m)$ with planes of the binomid pyramid $\mathbb{BP}(f)$.
* `Papers.arxiv_2302_02243.all_cols_isIntBinomid_iff_all_rows`,
  `Papers.arxiv_2302_02243.isBinomidAtEveryLevel_iff_pyramid_int`:
  equivalence between all columns of $\Delta(f)$ being binomid, all rows of $\Delta(f)$ being
  binomid, and integrality of the entire binomid pyramid $\mathbb{BP}(f)$.
* `Papers.arxiv_2302_02243.isBinomidAtEveryLevel_almostConst`,
  `Papers.arxiv_2302_02243.IsGCDSeq.isBinomidAtEveryLevel`,
  `Papers.arxiv_2302_02243.isBinomidAtEveryLevel_powFibSubOne`,
  `Papers.arxiv_2302_02243.isBinomid_pascalCol_via_DP_Bin`:
  cross-section corollaries combining the binomid pyramid, divisor-chains, divisor-products,
  and GCD sequences.

## Source correspondence

* `main.tex` (`arXiv:2302.02243`):
  * Lemma  (`main.tex:612-631`): `IsSymmetricUpToQ`, `IsSymmetricUpTo`,
    `IsSymmetricUpToQ.colSeqQ_eq_rowSeqQ`, `IsSymmetricUpTo.colSeq_eq_rowSeq`,
    `IsSymmetricUpToQ.rowSeqQ_top_eq_one`, `rowSeqQ_isSymmetricUpTo`, `rowSeq_isSymmetricUpTo`.
  * Proposition  & Note (`main.tex:642-696`): `binomidCoeffQ_colSeqQ_eq_rowSeqQ`,
    `colSeqQ_rowSeqQ_eq_rowSeqQ_rowSeqQ`, `binomidCoeffQ_colSeqQ_eq_rowSeqQ_note`,
    `binomidCoeffQ_colSeq_eq_rowSeq`, `binomidPyramid_eq_binomidCoeffQ_colSeq`,
    `binomidCoeffQ_colSeq_eq_binomidPyramid_note`.
  * Corollary  (`main.tex:681-687`): `all_cols_isIntBinomid_iff_all_rows`,
    `isBinomidAtEveryLevel_iff_pyramid_int`.
  * Cross-section corollaries (`main.tex:336`, `main.tex:965-966`, `main.tex:1049`,
    `main.tex:1058`): `isBinomid_pascalCol_via_DP_Bin`, `isBinomidAtEveryLevel_almostConst`,
    `IsGCDSeq.isBinomidAtEveryLevel`, `isBinomidAtEveryLevel_powFibSubOne`.
-/

public section

namespace Papers.arxiv_2302_02243

open Finset

/-! ### Symmetry of finite sequences and three-fold rotational symmetry of $\Delta(f)$ -/

/-- A rational sequence $f : \mathbb{N} \to \mathbb{Q}$ is symmetric up to length $n$ if it is
never-zero on $1 \le k \le n$ and satisfies $f_k = f_{n + 1 - k}$ for all $1 \le k \le n$. -/
def IsSymmetricUpToQ (n : ℕ) (f : ℕ → ℚ) : Prop :=
  IsNeverZeroUpToQ n f ∧ ∀ k, 1 ≤ k → k ≤ n → f k = f (n + 1 - k)

/-- Unfolding equality for `IsSymmetricUpToQ`. -/
theorem isSymmetricUpToQ_def (n : ℕ) (f : ℕ → ℚ) :
    IsSymmetricUpToQ n f =
      (IsNeverZeroUpToQ n f ∧ ∀ k, 1 ≤ k → k ≤ n → f k = f (n + 1 - k)) := by
  rfl

/-- Unfolding equivalence for `IsSymmetricUpToQ`. -/
@[simp, grind =]
theorem isSymmetricUpToQ_iff {n : ℕ} {f : ℕ → ℚ} :
    IsSymmetricUpToQ n f ↔
      IsNeverZeroUpToQ n f ∧ ∀ k, 1 ≤ k → k ≤ n → f k = f (n + 1 - k) := by
  rfl

/-- An integer sequence $f : \mathbb{N} \to \mathbb{Z}$ is symmetric up to length $n$ if it is
never-zero on $1 \le k \le n$ and satisfies $f_k = f_{n + 1 - k}$ for all $1 \le k \le n$. -/
def IsSymmetricUpTo (n : ℕ) (f : ℕ → ℤ) : Prop :=
  IsNeverZeroUpTo n f ∧ ∀ k, 1 ≤ k → k ≤ n → f k = f (n + 1 - k)

/-- Unfolding equality for `IsSymmetricUpTo`. -/
theorem isSymmetricUpTo_def (n : ℕ) (f : ℕ → ℤ) :
    IsSymmetricUpTo n f =
      (IsNeverZeroUpTo n f ∧ ∀ k, 1 ≤ k → k ≤ n → f k = f (n + 1 - k)) := by
  rfl

/-- Unfolding equivalence for `IsSymmetricUpTo`. -/
@[simp, grind =]
theorem isSymmetricUpTo_iff {n : ℕ} {f : ℕ → ℤ} :
    IsSymmetricUpTo n f ↔
      IsNeverZeroUpTo n f ∧ ∀ k, 1 ≤ k → k ≤ n → f k = f (n + 1 - k) := by
  rfl

/-- Prefix symmetry transfers across casting $\mathbb{Z} \to \mathbb{Q}$. -/
theorem isSymmetricUpToQ_intCast_iff {n : ℕ} {f : ℕ → ℤ} :
    IsSymmetricUpToQ n (fun i ↦ (f i : ℚ)) ↔ IsSymmetricUpTo n f := by
  simp only [isSymmetricUpToQ_iff, isSymmetricUpTo_iff, isNeverZeroUpToQ_intCast_iff,
    Int.cast_inj]

/-- Three-fold rotational symmetry of $\Delta(f)$ for a symmetric rational sequence of length $n$:
column $c$ equals row $n - c$ for all $0 \le c \le n$ and $0 \le k \le n - c$. -/
theorem IsSymmetricUpToQ.colSeqQ_eq_rowSeqQ {n : ℕ} {f : ℕ → ℚ}
    (hf : IsSymmetricUpToQ n f) {c k : ℕ} (hc : c ≤ n) (hk : k ≤ n - c) :
    colSeqQ f c (k + 1) = rowSeqQ f (n - c) (k + 1) := by
  obtain ⟨hnz, hsym⟩ := isSymmetricUpToQ_iff.mp hf
  rw [colSeqQ_def, rowSeqQ_def, show k + 1 + c - 1 = c + k by omega, Nat.add_sub_cancel,
    ← binomidCoeffQ_symm (by omega : c ≤ c + k), show c + k - c = k by omega]
  rw [binomidCoeffQ_eq_prod_div (by omega : k ≤ c + k) (hnz.mono (by omega : c + k ≤ n)),
    binomidCoeffQ_eq_prod_div hk (hnz.mono (Nat.sub_le n c))]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ k + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨k + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [show c + k - k + i = c + i by omega,
      show n - c - k + (k + 1 - i) = n + 1 - (c + i) by omega]
    exact hsym (c + i) (by omega) (by omega)

/-- Three-fold rotational symmetry of $\Delta(f)$ for a symmetric integer sequence of length $n$:
column $c$ equals row $n - c$ for all $0 \le c \le n$ and $0 \le k \le n - c$. -/
theorem IsSymmetricUpTo.colSeq_eq_rowSeq {n : ℕ} {f : ℕ → ℤ}
    (hf : IsSymmetricUpTo n f) {c k : ℕ} (hc : c ≤ n) (hk : k ≤ n - c) :
    colSeq f c (k + 1) = rowSeq f (n - c) (k + 1) := by
  rw [colSeq_eq_colSeqQ, rowSeq_eq_rowSeqQ]
  exact (isSymmetricUpToQ_intCast_iff.mpr hf).colSeqQ_eq_rowSeqQ hc hk

/-- For a symmetric rational sequence of length $n$, the top row $R_n$ consists entirely of $1$s:
$R_n(k + 1) = 1$ for all $0 \le k \le n$. -/
theorem IsSymmetricUpToQ.rowSeqQ_top_eq_one {n : ℕ} {f : ℕ → ℚ}
    (hf : IsSymmetricUpToQ n f) {k : ℕ} (hk : k ≤ n) :
    rowSeqQ f n (k + 1) = 1 := by
  have h := hf.colSeqQ_eq_rowSeqQ (Nat.zero_le n) (by simpa using hk)
  rw [Nat.sub_zero, colSeqQ_def, Nat.add_zero, Nat.add_sub_cancel,
    binomidCoeffQ_zero_right ((isSymmetricUpToQ_iff.mp hf).1.mono hk)] at h
  exact h.symm

/-- For a symmetric integer sequence of length $n$, the top row $R_n$ consists entirely of $1$s:
$R_n(k + 1) = 1$ for all $0 \le k \le n$. -/
theorem IsSymmetricUpTo.rowSeq_top_eq_one {n : ℕ} {f : ℕ → ℤ}
    (hf : IsSymmetricUpTo n f) {k : ℕ} (hk : k ≤ n) :
    rowSeq f n (k + 1) = 1 := by
  rw [rowSeq_eq_rowSeqQ]
  exact (isSymmetricUpToQ_intCast_iff.mpr hf).rowSeqQ_top_eq_one hk

/-- Every row sequence $R_m$ of $\Delta(f)$ for a rational sequence never-zero up to $m$ is
symmetric of length $m + 1$. -/
theorem rowSeqQ_isSymmetricUpTo {m : ℕ} {f : ℕ → ℚ} (hf : IsNeverZeroUpToQ m f) :
    IsSymmetricUpToQ (m + 1) (rowSeqQ f m) := by
  rw [isSymmetricUpToQ_iff, isNeverZeroUpToQ_iff]
  refine ⟨fun k hk1 hkm ↦ ?_, fun k hk1 hkm ↦ ?_⟩
  · rw [rowSeqQ_def]
    exact hf.binomidCoeffQ_ne_zero (by omega) le_rfl
  · rw [rowSeqQ_def, rowSeqQ_def, show m + 1 + 1 - k - 1 = m - (k - 1) by omega,
      binomidCoeffQ_symm (by omega : k - 1 ≤ m)]

/-- Every row sequence $R_m$ of $\Delta(f)$ for an integer sequence never-zero up to $m$ is
symmetric of length $m + 1$. -/
theorem rowSeq_isSymmetricUpTo {m : ℕ} {f : ℕ → ℤ} (hf : IsNeverZeroUpTo m f) :
    IsSymmetricUpToQ (m + 1) (rowSeq f m) := by
  have h := rowSeqQ_isSymmetricUpTo (isNeverZeroUpToQ_intCast_iff.mpr hf)
  simpa only [isSymmetricUpToQ_iff, isNeverZeroUpToQ_iff, rowSeq_eq_rowSeqQ] using h

/-! ### Slicing the binomid pyramid (`ColRow` and its note) -/

private def superFacQ (f : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∏ i ∈ Finset.range t, binomidFactorialQ f i

private lemma superFacQ_ne_zero {N : ℕ} {f : ℕ → ℚ} (hf : IsNeverZeroUpToQ N f)
    {t : ℕ} (ht : t ≤ N + 1) : superFacQ f t ≠ 0 := by
  rw [superFacQ]
  exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
    hf.binomidFactorialQ_ne_zero (by rw [Finset.mem_range] at hi; omega)

private lemma superFacQ_add (f : ℕ → ℚ) (a b : ℕ) :
    superFacQ f (a + b) = superFacQ f a * ∏ j ∈ Finset.range b, binomidFactorialQ f (a + j) :=
  Finset.prod_range_add (binomidFactorialQ f) a b

private lemma prod_range_binomidFactorialQ_sub (f : ℕ → ℚ) {M r : ℕ} (hr : r ≤ M + 1) :
    (∏ j ∈ Finset.range r, binomidFactorialQ f (M - j)) * superFacQ f (M + 1 - r) =
      superFacQ f (M + 1) := by
  have hbij : (∏ j ∈ Finset.range r, binomidFactorialQ f (M - j)) =
      ∏ j ∈ Finset.range r, binomidFactorialQ f ((M + 1 - r) + j) := by
    refine Finset.prod_bij (fun j _ ↦ r - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨r - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [show M + 1 - r + (r - 1 - j) = M - j by omega]
  rw [hbij, mul_comm, ← superFacQ_add, show M + 1 - r + r = M + 1 by omega]

private lemma binomidFactorialQ_colSeqQ {N : ℕ} {f : ℕ → ℚ} (hf : IsNeverZeroUpToQ N f)
    {m r : ℕ} (hm : m ≤ N) (hrm : r + m ≤ N + 1) :
    binomidFactorialQ (colSeqQ f m) r =
      superFacQ f (r + m) / (superFacQ f m * binomidFactorialQ f m ^ r * superFacQ f r) := by
  have hprod : binomidFactorialQ (colSeqQ f m) r =
      (∏ j ∈ Finset.range r, binomidFactorialQ f (m + j)) /
        (binomidFactorialQ f m ^ r * superFacQ f r) := by
    rw [binomidFactorialQ_def]
    have hcongr : (∏ j ∈ Finset.range r, colSeqQ f m (j + 1)) =
        ∏ j ∈ Finset.range r,
          binomidFactorialQ f (m + j) /
            (binomidFactorialQ f m * binomidFactorialQ f j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [colSeqQ_def, show j + 1 + m - 1 = m + j by omega,
        binomidCoeffQ_of_le (Nat.le_add_right m j), Nat.add_sub_cancel_left]
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, superFacQ]
  have hHm : superFacQ f m ≠ 0 := superFacQ_ne_zero hf (by omega)
  have hHr : superFacQ f r ≠ 0 := superFacQ_ne_zero hf (by omega)
  have hFm : binomidFactorialQ f m ^ r ≠ 0 :=
    pow_ne_zero r (hf.binomidFactorialQ_ne_zero hm)
  have hadd := superFacQ_add f m r
  rw [add_comm m r] at hadd
  rw [hprod]
  field_simp
  rw [hadd]
  ring

private lemma binomidFactorialQ_rowSeqQ {M : ℕ} {f : ℕ → ℚ} (hf : IsNeverZeroUpToQ M f)
    {r : ℕ} (hr : r ≤ M + 1) :
    binomidFactorialQ (rowSeqQ f M) r =
      binomidFactorialQ f M ^ r * superFacQ f (M + 1 - r) /
        (superFacQ f r * superFacQ f (M + 1)) := by
  have hprod : binomidFactorialQ (rowSeqQ f M) r =
      binomidFactorialQ f M ^ r /
        (superFacQ f r * ∏ j ∈ Finset.range r, binomidFactorialQ f (M - j)) := by
    rw [binomidFactorialQ_def]
    have hcongr : (∏ j ∈ Finset.range r, rowSeqQ f M (j + 1)) =
        ∏ j ∈ Finset.range r,
          binomidFactorialQ f M /
            (binomidFactorialQ f j * binomidFactorialQ f (M - j)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [rowSeqQ_def, Nat.add_sub_cancel, binomidCoeffQ_of_le (by omega : j ≤ M)]
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, superFacQ]
  have hHr : superFacQ f r ≠ 0 := superFacQ_ne_zero hf hr
  have hHM : superFacQ f (M + 1) ≠ 0 := superFacQ_ne_zero hf le_rfl
  have hsub_ne : (∏ j ∈ Finset.range r, binomidFactorialQ f (M - j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact hf.binomidFactorialQ_ne_zero (Nat.sub_le M j)
  rw [hprod]
  field_simp
  rw [← prod_range_binomidFactorialQ_sub f hr]
  ring

/-- Equality between column $m$ and row $n$ of the horizontal slice $\Delta(R_{n+m-1})$:
for any rational sequence never-zero up to $n + m - 1$ with $1 \le n + m$ and $k \le n$,
column $m$ of $\Delta(R_{n+m-1})$ matches row $n$ of $\Delta(R_{n+m-1})$. -/
theorem colSeqQ_rowSeqQ_eq_rowSeqQ_rowSeqQ {f : ℕ → ℚ} {n m k : ℕ}
    (hnm : 1 ≤ n + m) (hf : IsNeverZeroUpToQ (n + m - 1) f) (hk : k ≤ n) :
    colSeqQ (rowSeqQ f (n + m - 1)) m (k + 1) =
      rowSeqQ (rowSeqQ f (n + m - 1)) n (k + 1) := by
  have hsym := rowSeqQ_isSymmetricUpTo hf
  have hlen : n + m - 1 + 1 = n + m := by omega
  rw [hlen] at hsym
  have h := hsym.colSeqQ_eq_rowSeqQ (by omega : m ≤ n + m) (by omega : k ≤ n + m - m)
  rwa [Nat.add_sub_cancel] at h

/-- Core pyramid slicing identity: for any rational sequence never-zero up to $n + m - 1$ with
$1 \le n + m$ and $k \le n$, row $n$ of $\Delta(C_m)$ equals row $n$ of $\Delta(R_{n+m-1})$,
i.e. $\binom{n}{k}_{C_m} = \binom{n}{k}_{R_{n+m-1}}$. -/
theorem binomidCoeffQ_colSeqQ_eq_rowSeqQ {f : ℕ → ℚ} {n m k : ℕ}
    (hnm : 1 ≤ n + m) (hf : IsNeverZeroUpToQ (n + m - 1) f) (hk : k ≤ n) :
    binomidCoeffQ (colSeqQ f m) n k = binomidCoeffQ (rowSeqQ f (n + m - 1)) n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [binomidCoeffQ_of_le le_rfl, binomidCoeffQ_of_le le_rfl]
    simp
  · set M := n + m - 1
    have hM1 : M + 1 = n + m := by omega
    have hmM : m ≤ M := by omega
    have hFM : binomidFactorialQ f M ≠ 0 := hf.binomidFactorialQ_ne_zero le_rfl
    have hFm : binomidFactorialQ f m ≠ 0 := hf.binomidFactorialQ_ne_zero hmM
    have hHnm : superFacQ f (n + m) ≠ 0 := superFacQ_ne_zero hf (by omega)
    have hHm : superFacQ f m ≠ 0 := superFacQ_ne_zero hf (by omega)
    have hHn : superFacQ f n ≠ 0 := superFacQ_ne_zero hf (by omega)
    have hHk : superFacQ f k ≠ 0 := superFacQ_ne_zero hf (by omega)
    have hHnk : superFacQ f (n - k) ≠ 0 := superFacQ_ne_zero hf (by omega)
    have hHkm : superFacQ f (k + m) ≠ 0 := superFacQ_ne_zero hf (by omega)
    have hHnkm : superFacQ f (n - k + m) ≠ 0 := superFacQ_ne_zero hf (by omega)
    rw [binomidCoeffQ_of_le hk, binomidCoeffQ_of_le hk,
      binomidFactorialQ_colSeqQ hf hmM (by omega),
      binomidFactorialQ_colSeqQ hf hmM (by omega),
      binomidFactorialQ_colSeqQ hf hmM (by omega),
      binomidFactorialQ_rowSeqQ hf (by omega),
      binomidFactorialQ_rowSeqQ hf (by omega),
      binomidFactorialQ_rowSeqQ hf (by omega),
      show M + 1 - n = m by omega,
      show M + 1 - k = n - k + m by omega,
      show M + 1 - (n - k) = k + m by omega,
      hM1]
    have hpow_m : binomidFactorialQ f m ^ k * binomidFactorialQ f m ^ (n - k) =
        binomidFactorialQ f m ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hpow_M : binomidFactorialQ f M ^ k * binomidFactorialQ f M ^ (n - k) =
        binomidFactorialQ f M ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    field_simp
    rw [← hpow_m, ← hpow_M]
    ring

/-- Equivalent symmetric form of the pyramid slicing identity: for any rational sequence
never-zero up to $n + m - 1$ with $1 \le n + m$ and $k \le n$,
$\binom{n}{k}_{C_m} = \binom{k + m}{m}_{R_{n+m-1}}$. -/
theorem binomidCoeffQ_colSeqQ_eq_rowSeqQ_note {f : ℕ → ℚ} {n m k : ℕ}
    (hnm : 1 ≤ n + m) (hf : IsNeverZeroUpToQ (n + m - 1) f) (hk : k ≤ n) :
    binomidCoeffQ (colSeqQ f m) n k = binomidCoeffQ (rowSeqQ f (n + m - 1)) (k + m) m := by
  have h1 := binomidCoeffQ_colSeqQ_eq_rowSeqQ hnm hf hk
  have h2 := colSeqQ_rowSeqQ_eq_rowSeqQ_rowSeqQ hnm hf hk
  rw [colSeqQ_def, rowSeqQ_def, show k + 1 + m - 1 = k + m by omega, Nat.add_sub_cancel] at h2
  exact h1.trans h2.symm

/-- Equality between row $n$ of $\Delta(C_m)$ and column $m$ of $\Delta(R_{n+m-1})$:
for any rational sequence never-zero up to $n + m - 1$ with $1 \le n + m$ and $k \le n$,
row $n$ of $\Delta(C_m)$ matches column $m$ of $\Delta(R_{n+m-1})$. -/
theorem rowSeqQ_colSeqQ_eq_colSeqQ_rowSeqQ {f : ℕ → ℚ} {n m k : ℕ}
    (hnm : 1 ≤ n + m) (hf : IsNeverZeroUpToQ (n + m - 1) f) (hk : k ≤ n) :
    rowSeqQ (colSeqQ f m) n (k + 1) =
      colSeqQ (rowSeqQ f (n + m - 1)) m (k + 1) := by
  rw [rowSeqQ_def, Nat.add_sub_cancel, colSeqQ_def, show k + 1 + m - 1 = k + m by omega]
  exact binomidCoeffQ_colSeqQ_eq_rowSeqQ_note hnm hf hk

/-- Integer-sequence version of the pyramid slicing identity:
$\binom{n}{k}_{C_m} = \binom{n}{k}_{R_{n+m-1}}$. -/
theorem binomidCoeffQ_colSeq_eq_rowSeq {f : ℕ → ℤ} {n m k : ℕ}
    (hnm : 1 ≤ n + m) (hf : IsNeverZeroUpTo (n + m - 1) f) (hk : k ≤ n) :
    binomidCoeffQ (colSeq f m) n k = binomidCoeffQ (rowSeq f (n + m - 1)) n k := by
  have h := binomidCoeffQ_colSeqQ_eq_rowSeqQ hnm (isNeverZeroUpToQ_intCast_iff.mpr hf) hk
  have hcol : colSeq f m = colSeqQ (fun i ↦ (f i : ℚ)) m :=
    funext fun N ↦ colSeq_eq_colSeqQ f m N
  have hrow : rowSeq f (n + m - 1) = rowSeqQ (fun i ↦ (f i : ℚ)) (n + m - 1) :=
    funext fun N ↦ rowSeq_eq_rowSeqQ f (n + m - 1) N
  rwa [← hcol, ← hrow] at h

/-- Every entry of the binomid pyramid $\mathbb{BP}(f)$ equals a nomid coefficient of a column
sequence of $\Delta(f)$: for $k \le n \le m + 1$,
$\mathbb{BP}(f)_{m,n,k} = \binom{n}{k}_{C_{m + 1 - n}}$. -/
theorem binomidPyramid_eq_binomidCoeffQ_colSeq {f : ℕ → ℤ} {m n k : ℕ}
    (hf : IsNeverZeroUpTo m f) (hk : k ≤ n) (hn : n ≤ m + 1) :
    binomidPyramid f m n k = binomidCoeffQ (colSeq f (m + 1 - n)) n k := by
  have hnm : 1 ≤ n + (m + 1 - n) := by omega
  have heq : n + (m + 1 - n) - 1 = m := by omega
  have h := binomidCoeffQ_colSeq_eq_rowSeq hnm (heq.symm ▸ hf) hk
  rw [heq] at h
  rw [binomidPyramid_apply, h]

/-- Symmetric form of the pyramid slicing identity for integer sequences:
$\binom{n}{k}_{C_m} = \mathbb{BP}(f)_{n + m - 1, k + m, m}$. -/
theorem binomidCoeffQ_colSeq_eq_binomidPyramid_note {f : ℕ → ℤ} {n m k : ℕ}
    (hnm : 1 ≤ n + m) (hf : IsNeverZeroUpTo (n + m - 1) f) (hk : k ≤ n) :
    binomidCoeffQ (colSeq f m) n k = binomidPyramid f (n + m - 1) (k + m) m := by
  have h := binomidCoeffQ_colSeqQ_eq_rowSeqQ_note hnm (isNeverZeroUpToQ_intCast_iff.mpr hf) hk
  have hcol : colSeq f m = colSeqQ (fun i ↦ (f i : ℚ)) m :=
    funext fun N ↦ colSeq_eq_colSeqQ f m N
  have hrow : rowSeq f (n + m - 1) = rowSeqQ (fun i ↦ (f i : ℚ)) (n + m - 1) :=
    funext fun N ↦ rowSeq_eq_rowSeqQ f (n + m - 1) N
  rw [binomidPyramid_apply, hcol, hrow]
  exact h

/-! ### Equivalence of column binomidity, row binomidity, and pyramid integrality -/

/-- All columns of $\Delta(f)$ are binomid if and only if all rows of $\Delta(f)$ are binomid. -/
theorem all_cols_isIntBinomid_iff_all_rows {f : ℕ → ℤ} (hf : IsNeverZero f) :
    (∀ c : ℕ, IsIntBinomidQ (colSeq f c)) ↔
      (∀ m : ℕ, IsIntBinomidUpToQ (m + 1) (rowSeq f m)) := by
  simp only [isIntBinomidQ_iff, isIntBinomidUpToQ_iff]
  constructor
  · intro hcols m
    refine ⟨fun N hN1 hNm ↦ ?_, fun n k hk hn ↦ ?_⟩
    · obtain ⟨z, hz0, hz⟩ := (hcols (N - 1)).1 (m - (N - 1) + 1) (by omega)
      refine ⟨z, hz0, ?_⟩
      rw [rowSeq_apply]
      rw [colSeq_apply, show m - (N - 1) + 1 + (N - 1) - 1 = m by omega] at hz
      exact hz
    · rw [← binomidPyramid_apply, binomidPyramid_eq_binomidCoeffQ_colSeq (hf.upTo m) hk hn]
      exact (hcols (m + 1 - n)).2 n k hk
  · intro hrows c
    refine ⟨fun N hN ↦ ?_, fun n k hk ↦ ?_⟩
    · obtain ⟨z, hz0, hz⟩ := (hrows (N + c - 1)).1 (c + 1) (by omega) (by omega)
      refine ⟨z, hz0, ?_⟩
      rw [colSeq_apply]
      rw [rowSeq_apply, Nat.add_sub_cancel] at hz
      exact hz
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨1, by rw [binomidCoeffQ_of_le le_rfl]; simp⟩
      · have hnc : 1 ≤ n + c := by omega
        rw [binomidCoeffQ_colSeq_eq_rowSeq hnc (hf.upTo (n + c - 1)) hk]
        exact (hrows (n + c - 1)).2 n k hk (by omega)

/-- A never-zero integer sequence $f$ is binomid at every level if and only if every row entry
of $\Delta(f)$ is a nonzero integer and every entry of the binomid pyramid $\mathbb{BP}(f)$ is
an integer. -/
theorem isBinomidAtEveryLevel_iff_pyramid_int {f : ℕ → ℤ} (hf : IsNeverZero f) :
    IsBinomidAtEveryLevel f ↔
      (∀ m, ∀ n, 1 ≤ n → n ≤ m + 1 → ∃ z : ℤ, z ≠ 0 ∧ rowSeq f m n = (z : ℚ)) ∧
        ∀ m n k, k ≤ n → n ≤ m + 1 → ∃ z : ℤ, binomidPyramid f m n k = (z : ℚ) := by
  rw [isBinomidAtEveryLevel_iff]
  simp only [hf, true_and, isBinomidAtLevel_iff]
  rw [all_cols_isIntBinomid_iff_all_rows hf]
  simp only [isIntBinomidUpToQ_iff, binomidPyramid_apply, forall_and]

/-! ### Cross-section corollaries -/

/-- For $c > 1$, the almost-constant sequence $(1, c, c, c, \dots)$ is binomid at every level
(while failing to be a divisor-product, as shown by `not_isDivisorProd_almostConst`). -/
theorem isBinomidAtEveryLevel_almostConst {c : ℤ} (hc : 1 < c) :
    IsBinomidAtEveryLevel (almostConstSeq c) :=
  (isDivisorChain_almostConst (by omega)).isBinomidAtEveryLevel

/-- Every GCD sequence is binomid at every level. -/
theorem IsGCDSeq.isBinomidAtEveryLevel {f : ℕ → ℤ} (hf : IsGCDSeq f) :
    IsBinomidAtEveryLevel f :=
  hf.isDivisorProd.isBinomidAtEveryLevel

/-- The Mersenne--Fibonacci sequence $n \mapsto 2^{F_n} - 1$ is binomid at every level. -/
theorem isBinomidAtEveryLevel_powFibSubOne : IsBinomidAtEveryLevel powFibSubOne :=
  isGCDSeq_powFibSubOne.isBinomidAtEveryLevel

/-- Every Pascal column $C_m$ is binomid, deduced via the divisor-product representation of the
identity sequence and the binomid pyramid theorem for divisor-products. -/
theorem isBinomid_pascalCol_via_DP_Bin (m : ℕ) : IsBinomid (pascalCol m) := by
  have hcol : IsIntBinomidQ (colSeq (fun n : ℕ ↦ (n : ℤ)) m) :=
    isBinomidAtLevel_iff.mp ((isBinomidAtEveryLevel_iff.mp
      isDivisorProd_id.isBinomidAtEveryLevel).2 m)
  have hagree : ∀ N, 1 ≤ N → colSeq (fun n : ℕ ↦ (n : ℤ)) m N = (pascalCol m N : ℚ) := by
    intro N hN
    rw [colSeq_apply, binomidCoeff_id (by omega : m ≤ N + m - 1), pascalCol_apply]
    norm_cast
  have hfac : ∀ n, binomidFactorialQ (colSeq (fun i : ℕ ↦ (i : ℤ)) m) n =
      binomidFactorialQ (fun i ↦ (pascalCol m i : ℚ)) n := fun n ↦ by
    rw [binomidFactorialQ_def, binomidFactorialQ_def]
    exact Finset.prod_congr rfl fun j _ ↦ hagree (j + 1) (by omega)
  rw [← isIntBinomidQ_intCast_iff, isIntBinomidQ_iff]
  rw [isIntBinomidQ_iff] at hcol
  refine ⟨fun N hN ↦ ?_, fun n k hk ↦ ?_⟩
  · obtain ⟨z, hz0, hz⟩ := hcol.1 N hN
    exact ⟨z, hz0, by rw [← hagree N hN, hz]⟩
  · obtain ⟨z, hz⟩ := hcol.2 n k hk
    refine ⟨z, ?_⟩
    rw [binomidCoeffQ_of_le hk, ← hfac n, ← hfac k, ← hfac (n - k), ← binomidCoeffQ_of_le hk, hz]

end Papers.arxiv_2302_02243
