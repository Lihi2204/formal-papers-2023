module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wrya K. Kadir, Hsuan-Yin Lin, Eirik Rosnes,
   "Efficient Interpolation-Based Decoding of Reed-Solomon Codes", arXiv:2307.00891 (v1),
   https://arxiv.org/abs/2307.00891. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00891.VandermondeCirculant
public import Papers.arxiv_2307_00891.SubresultantToeplitz

/-!
# Error Interpolation Toeplitz Systems and Interpolation-Based Reed–Solomon Decoding

This module formalizes Section III-B3 (Lemmas 2 and 3), Section III-B4 (Steps 1–4 of the
error-coefficient reconstruction via Toeplitz linear systems), and Section IV (Algorithm 1 and
Theorem 4) of W. K. Kadir, H.-Y. Lin, and E. Rosnes, *Efficient Interpolation-Based Decoding of
Reed-Solomon Codes* (`arXiv:2307.00891v1`).

## Main declarations

1. **Error Interpolation Polynomial Factorization and Subresultant Nonvanishing (Section III-B3,
   Lemma 2)**:
   - `Papers.arxiv_2307_00891.circulantPoly_ne_zero_of_hammingNorm_dftEncode_pos`: a nonzero
     error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ forces
     $\tilde{g}(X) = \mathrm{circulantPoly}(g) \neq 0$.
   - `Papers.arxiv_2307_00891.sub_hammingNorm_le_natDegree_circulantPoly` and
     `Papers.arxiv_2307_00891.natDegree_circulantPoly_le_sub_one`: degree bounds
     $n - t \le \deg(\tilde{g}) \le n - 1$.
   - `Papers.arxiv_2307_00891.errorPoly_satisfiesMainFactorization`: Lemma 2 establishing that
     the error interpolation polynomial $\tilde{g}(X)$ satisfies `SatisfiesMainFactorization` with
     $v = n - t$ and $h(X) = \prod_{x \in \mathrm{nonzeroRoots}(\tilde{g})} (X - x)$, that
     $\mathrm{normalize}(\gcd(X^{q - 1} - 1, \tilde{g})) = h$, and that
     $\mathrm{sres}_{n - t}(X^{q - 1} - 1, \tilde{g}) \neq 0$.

2. **Nonsingularity of the Top-Right $t \times t$ Toeplitz Submatrix of $\tilde{\mathbf{G}}$
   (Section III-B3, Lemma 3)**:
   - `Papers.arxiv_2307_00891.errorTopRightToeplitz`: the $t \times t$ top-right Toeplitz
     submatrix $\mathbf{T}$ of $\tilde{\mathbf{G}} = \mathrm{circulantMatrix}(g)$ formed by the
     first $t$ rows and last $t$ columns.
   - `Papers.arxiv_2307_00891.errorTopRightToeplitz_apply_of_two_mul_le`: explicit Toeplitz entry
     formula $\mathbf{T}_{i, j} = g_{n - t + j - i}$ when $2t \le n + 1$.
   - `Papers.arxiv_2307_00891.errorTopRightToeplitz_eq_subresultantToeplitzSubmatrix` and
     `Papers.arxiv_2307_00891.det_errorTopRightToeplitz_eq_det_subresultantToeplitzSubmatrix`:
     entrywise and determinant identification of $\mathbf{T}$ with the bottom-right Toeplitz
     submatrix of $\mathbf{S}_{n - t}(X^n - 1, \tilde{g})$.
   - `Papers.arxiv_2307_00891.det_errorTopRightToeplitz_ne_zero` and
     `Papers.arxiv_2307_00891.isUnit_errorTopRightToeplitz`: Lemma 3 proving that $\mathbf{T}$ is
     nonsingular whenever $t = \mathrm{hammingNorm}(\tilde{\bm{g}} \cdot \mathbf{G}_\alpha)$
     satisfies $2t \le n + 1$.

3. **Toeplitz Linear Systems and Recursive Reconstruction of $\tilde{\bm{g}}$
   (Section III-B4, Steps 2 & 3)**:
   - `Papers.arxiv_2307_00891.step2RhsVec` and `Papers.arxiv_2307_00891.solveEta`: the Step 2
     right-hand side vector $\bm{b} = (g_{n - t - 1}, \dots, g_{n - 2t})^T$ and unique Toeplitz
     solution $\bm{\eta} = \mathbf{T}^{-1} \bm{b}$, with
     `Papers.arxiv_2307_00891.errorTopRightToeplitz_mulVec_solveEta` and
     `Papers.arxiv_2307_00891.eq_solveEta_iff`.
   - `Papers.arxiv_2307_00891.circulantMatrix_apply_sub_one_eq_sum_solveEta` and
     `Papers.arxiv_2307_00891.errorCoeff_eq_sum_solveEta_mul`: the global column span argument
     combining Lemma 3 (`IsUnit T`) with König–Rado's rank theorem
     ($\mathrm{rank}(\tilde{\mathbf{G}}) = t$) to express column $n - t - 1$ of
     $\tilde{\mathbf{G}}$ as a linear combination of the last $t$ columns across all rows, yielding
     the recurrence $g_i = \sum_{j=0}^{t-1} \eta_{j+1} g_{i + 1 + j}$ for all $0 \le i < n - t$.
   - `Papers.arxiv_2307_00891.step3ToeplitzMat` and
     `Papers.arxiv_2307_00891.step3ToeplitzMat_mulVec_solveEta`: the Step 3 $k \times t$
     Toeplitz convolution matrix $\hat{\mathbf{T}}$ satisfying
     $\hat{\mathbf{T}} \bm{\eta} = (g_{k-1}, \dots, g_0)^T$.
   - `Papers.arxiv_2307_00891.errorTopRightToeplitz_add_padMessage`,
     `Papers.arxiv_2307_00891.step2RhsVec_add_padMessage`,
     `Papers.arxiv_2307_00891.solveEta_add_padMessage`,
     `Papers.arxiv_2307_00891.reconstructErrorCoeffs`, and
     `Papers.arxiv_2307_00891.reconstructErrorCoeffs_eq_of_idftDecode`: invariance of Step 2
     under adding the zero-padded message $\tilde{\bm{f}}$ when $2t \le n - k$, and exact recovery
     of $\tilde{\bm{g}}$ from $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1}$.

4. **Algorithm 1 and Unique Decoding Correctness (Section IV, Theorem 4)**:
   - `Papers.arxiv_2307_00891.rsInterpolationDecode`: the complete four-step interpolation-based
     Reed–Solomon decoding map (Algorithm 1).
   - `Papers.arxiv_2307_00891.rsInterpolationDecode_rsEncodeVec_add_dftEncode`,
     `Papers.arxiv_2307_00891.rsInterpolationDecode_rsEncodeVec_add_error`,
     `Papers.arxiv_2307_00891.rsInterpolationDecode_codeword_add_error`, and
     `Papers.arxiv_2307_00891.existsUnique_codeword_of_hammingNorm_error_le`: Theorem 4 proving
     that Algorithm 1 uniquely decodes every received word $\bm{r} = \bm{c} + \bm{e}$ with
     $\mathrm{hammingNorm}(\bm{e}) = t \le (n - k) / 2$.

## Source correspondence

- **Section III-B3, Lemma 2 (`ISIT.tex`, lines 837–842)**:
  `circulantPoly_ne_zero_of_hammingNorm_dftEncode_pos`,
  `sub_hammingNorm_le_natDegree_circulantPoly`, `natDegree_circulantPoly_le_sub_one`,
  `errorPoly_satisfiesMainFactorization`.
- **Section III-B3, Lemma 3 (`ISIT.tex`, lines 844–849)**: `errorTopRightToeplitz`,
  `errorTopRightToeplitz_apply_of_two_mul_le`,
  `errorTopRightToeplitz_eq_subresultantToeplitzSubmatrix`,
  `det_errorTopRightToeplitz_eq_det_subresultantToeplitzSubmatrix`,
  `det_errorTopRightToeplitz_ne_zero`, `isUnit_errorTopRightToeplitz`.
- **Section III-B4 (`ISIT.tex`, lines 868–959)**: `step2RhsVec`, `solveEta`,
  `errorTopRightToeplitz_mulVec_solveEta`, `eq_solveEta_iff`,
  `circulantMatrix_apply_sub_one_eq_sum_solveEta`, `errorCoeff_eq_sum_solveEta_mul`,
  `step3ToeplitzMat`, `step3ToeplitzMat_mulVec_solveEta`, `reconstructErrorCoeffs`,
  `reconstructErrorCoeffs_eq_of_idftDecode`.
- **Section IV, Theorem 4 & Algorithm 1 (`ISIT.tex`, lines 1048–1071)**: `rsInterpolationDecode`,
  `rsInterpolationDecode_rsEncodeVec_add_dftEncode`,
  `rsInterpolationDecode_rsEncodeVec_add_error`,
  `rsInterpolationDecode_codeword_add_error`,
  `existsUnique_codeword_of_hammingNorm_error_le`.

## Formalization notes

The rootless-$s$ formulation of `SatisfiesMainFactorization` documented in
`Papers.arxiv_2307_00891.SubresultantToeplitz` ensures that Lemma 2
(`errorPoly_satisfiesMainFactorization`) and Lemma 3 (`det_errorTopRightToeplitz_ne_zero`) hold for
every error interpolation polynomial $\tilde{g}(X)$ regardless of whether the product of its
nonlinear irreducible factors is irreducible or reducible.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2307_00891

/-! ### Section III-B3: Lemma 2 — Factorization of the Error Interpolation Polynomial -/

section Lemma2ErrorPoly

/-- If the encoded error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ has positive
Hamming weight, then the error interpolation polynomial $\tilde{g}(X) =
\mathrm{circulantPoly}(g)$ is nonzero. -/
theorem circulantPoly_ne_zero_of_hammingNorm_dftEncode_pos {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {α : F} {g : Fin n → F}
    (ht_pos : 0 < hammingNorm (dftEncode n α g)) :
    Matrix.circulantPoly g ≠ 0 := by
  intro h0
  have he0 : dftEncode n α g = 0 := by
    ext j
    rw [dftEncode_apply_eq_eval_circulantPoly, h0, Polynomial.eval_zero, Pi.zero_apply]
  rw [he0, hammingNorm_zero] at ht_pos
  exact lt_irrefl 0 ht_pos

/-- Over a finite field $F$ with $n = |F| - 1$, the natural degree of $\mathrm{circulantPoly}(g)$
is at most $n - 1$. -/
theorem natDegree_circulantPoly_le_sub_one {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : n = Fintype.card F - 1) (g : Fin n → F) :
    (Matrix.circulantPoly g).natDegree ≤ n - 1 := by
  have hn_pos : 0 < n := by
    rw [hn]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hlt := Matrix.natDegree_circulantPoly_lt hn_pos g
  omega

/-- When $n = |F| - 1$, $\alpha \in F$ is a primitive $n$-th root of unity, and
$\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ has positive Hamming weight $t$, the error
interpolation polynomial $\tilde{g}(X) = \mathrm{circulantPoly}(g)$ has degree at least $n - t$. -/
theorem sub_hammingNorm_le_natDegree_circulantPoly {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : n = Fintype.card F - 1)
    {α : F} (hα : IsPrimitiveRoot α n) {g : Fin n → F}
    (ht_pos : 0 < hammingNorm (dftEncode n α g)) :
    n - hammingNorm (dftEncode n α g) ≤ (Matrix.circulantPoly g).natDegree := by
  have hg0 : Matrix.circulantPoly g ≠ 0 :=
    circulantPoly_ne_zero_of_hammingNorm_dftEncode_pos ht_pos
  rw [← card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm hn hα g,
    nonzeroRoots_eq_roots_toFinset_erase_zero hg0]
  calc ((Matrix.circulantPoly g).roots.toFinset.erase 0).card
      ≤ (Matrix.circulantPoly g).roots.toFinset.card := Finset.card_erase_le
    _ ≤ (Matrix.circulantPoly g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Matrix.circulantPoly g).natDegree := Polynomial.card_roots' _

/-- Over a finite field $F$ with $n = |F| - 1$ and a primitive $n$-th root of unity $\alpha \in F$,
if the error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ (`dftEncode n α g`) has
positive Hamming weight $t > 0$, then the error interpolation polynomial
$\tilde{g}(X) = \mathrm{circulantPoly}(g)$ is nonzero of degree $m \in [n - t, n - 1]$ and
satisfies `SatisfiesMainFactorization` with $v = n - t$ and
$h(X) = \prod_{x \in \mathrm{nonzeroRoots}(\tilde{g})} (X - x)$. Consequently,
$\mathrm{normalize}(\gcd(X^{|F| - 1} - 1, \tilde{g})) = h$ and
$\mathrm{sres}_{n - t}(X^{|F| - 1} - 1, \tilde{g}) \neq 0$. -/
theorem errorPoly_satisfiesMainFactorization {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : n = Fintype.card F - 1)
    {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F) {t : ℕ}
    (ht_eq : hammingNorm (dftEncode n α g) = t) (ht_pos : 0 < t) :
    let a := Matrix.circulantPoly g
    let h := ∏ x ∈ nonzeroRoots a, (Polynomial.X - Polynomial.C x)
    a ≠ 0 ∧ n - t ≤ a.natDegree ∧ a.natDegree ≤ n - 1 ∧
      SatisfiesMainFactorization h a (n - t) a.natDegree ∧
      normalize (EuclideanDomain.gcd (Polynomial.X ^ (Fintype.card F - 1) - 1) a) = h ∧
      sres (Polynomial.X ^ (Fintype.card F - 1) - 1) a (Fintype.card F - 1) a.natDegree
        (n - t) ≠ 0 := by
  dsimp only
  have ht_pos' : 0 < hammingNorm (dftEncode n α g) := ht_eq ▸ ht_pos
  have ha0 : Matrix.circulantPoly g ≠ 0 :=
    circulantPoly_ne_zero_of_hammingNorm_dftEncode_pos ht_pos'
  have hdeg_lb : n - t ≤ (Matrix.circulantPoly g).natDegree := by
    rw [← ht_eq]
    exact sub_hammingNorm_le_natDegree_circulantPoly hn hα ht_pos'
  have hdeg_ub : (Matrix.circulantPoly g).natDegree ≤ n - 1 :=
    natDegree_circulantPoly_le_sub_one hn g
  have hm_ub : (Matrix.circulantPoly g).natDegree ≤ Fintype.card F - 1 := by omega
  have hcard :
      ((Finset.univ.erase (0 : F)).filter
        (fun x ↦ (Matrix.circulantPoly g).eval x = 0)).card = n - t := by
    rw [← nonzeroRoots_def, card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm hn hα g, ht_eq]
  have hfac :
      SatisfiesMainFactorization
        (∏ x ∈ nonzeroRoots (Matrix.circulantPoly g), (Polynomial.X - Polynomial.C x))
        (Matrix.circulantPoly g) (n - t) (Matrix.circulantPoly g).natDegree := by
    rw [nonzeroRoots_def]
    exact satisfiesMainFactorization_of_card_nonzeroRoots_eq ha0 rfl hdeg_lb hm_ub hcard
  have hgcd :
      normalize (EuclideanDomain.gcd (Polynomial.X ^ (Fintype.card F - 1) - 1)
        (Matrix.circulantPoly g)) =
        ∏ x ∈ nonzeroRoots (Matrix.circulantPoly g), (Polynomial.X - Polynomial.C x) :=
    normalize_gcd_X_pow_card_sub_one_left_eq_prod_nonzeroRoots (Matrix.circulantPoly g)
  have hsres :
      sres (Polynomial.X ^ (Fintype.card F - 1) - 1) (Matrix.circulantPoly g)
        (Fintype.card F - 1) (Matrix.circulantPoly g).natDegree (n - t) ≠ 0 :=
    (gcd_X_pow_sub_one_and_sres_ne_zero hfac).2.2
  exact ⟨ha0, hdeg_lb, hdeg_ub, hfac, hgcd, hsres⟩

end Lemma2ErrorPoly

/-! ### Section III-B3: Lemma 3 — Nonsingularity of the Top-Right Toeplitz Submatrix -/

section Lemma3TopRightToeplitz

/-- Private helper: in `Fin n`, subtracting `⟨b, hb⟩` from `⟨a, ha⟩` when `b ≤ a` yields
`⟨a - b, _⟩`. -/
private lemma fin_sub_eq_of_le {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) (hba : b ≤ a) :
    (⟨a, ha⟩ : Fin n) - ⟨b, hb⟩ = ⟨a - b, by omega⟩ := by
  apply Fin.ext
  rw [Fin.sub_def]
  dsimp only
  have hsum : (n - b) + a = (a - b) + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The $t \times t$ top-right Toeplitz submatrix $\mathbf{T}$ of the circulant matrix
$\tilde{\mathbf{G}} = \mathrm{circulantMatrix}(g)$, formed by the first $t$ rows ($0 \le i < t$)
and the last $t$ columns ($n - t \le c < n$, indexed by $c = n - t + j$ for $0 \le j < t$). -/
def errorTopRightToeplitz {R : Type*} {n : ℕ} (g : Fin n → R) (t : ℕ) (ht : t ≤ n) :
    Matrix (Fin t) (Fin t) R :=
  Matrix.of fun (i j : Fin t) ↦
    circulantMatrix g ⟨(i : ℕ), lt_of_lt_of_le i.isLt ht⟩
      ⟨n - t + (j : ℕ), by have := j.isLt; omega⟩

/-- Definitional unfolding of `errorTopRightToeplitz`. -/
theorem errorTopRightToeplitz_def {R : Type*} {n : ℕ} (g : Fin n → R) (t : ℕ) (ht : t ≤ n) :
    errorTopRightToeplitz g t ht =
      Matrix.of fun (i j : Fin t) ↦
        circulantMatrix g ⟨(i : ℕ), lt_of_lt_of_le i.isLt ht⟩
          ⟨n - t + (j : ℕ), by have := j.isLt; omega⟩ := rfl

/-- Entry formula for `errorTopRightToeplitz` in terms of `circulantMatrix`. -/
@[simp, grind =]
theorem errorTopRightToeplitz_apply {R : Type*} {n : ℕ} (g : Fin n → R) (t : ℕ) (ht : t ≤ n)
    (i j : Fin t) :
    errorTopRightToeplitz g t ht i j =
      circulantMatrix g ⟨(i : ℕ), lt_of_lt_of_le i.isLt ht⟩
        ⟨n - t + (j : ℕ), by have := j.isLt; omega⟩ := rfl

/-- When $2t \le n + 1$ (so no circular wrap-around occurs in the top-right $t \times t$ block of
$\tilde{\mathbf{G}}$), the $(i, j)$-entry of `errorTopRightToeplitz g t ht` is
$g_{n - t + j - i}$. -/
theorem errorTopRightToeplitz_apply_of_two_mul_le {R : Type*} {n : ℕ} (g : Fin n → R) {t : ℕ}
    (ht : t ≤ n) (ht2 : 2 * t ≤ n + 1) (i j : Fin t) :
    errorTopRightToeplitz g t ht i j =
      g ⟨n - t + (j : ℕ) - (i : ℕ), by have := i.isLt; have := j.isLt; omega⟩ := by
  rw [errorTopRightToeplitz_apply, circulantMatrix_apply]
  congr 1
  exact fin_sub_eq_of_le (by have := j.isLt; omega) (lt_of_lt_of_le i.isLt ht)
    (by have := i.isLt; omega)

/-- When $t \le n$ and $2t \le n + 1$, the top-right $t \times t$ Toeplitz submatrix
`errorTopRightToeplitz g t ht` of $\tilde{\mathbf{G}}$ coincides entrywise with the reindexed
bottom-right Toeplitz submatrix
`subresultantToeplitzSubmatrix (Matrix.circulantPoly g) n (n - t)` of
$\mathbf{S}_{n - t}(X^n - 1, \tilde{g})$. -/
theorem errorTopRightToeplitz_eq_subresultantToeplitzSubmatrix {R : Type*} [Semiring R] {n : ℕ}
    (g : Fin n → R) {t : ℕ} (ht : t ≤ n) (ht2 : 2 * t ≤ n + 1) :
    errorTopRightToeplitz g t ht =
      (subresultantToeplitzSubmatrix (Matrix.circulantPoly g) n (n - t)).submatrix
        (finCongr (by omega : t = n - (n - t)))
        (finCongr (by omega : t = n - (n - t))) := by
  ext i j
  rw [errorTopRightToeplitz_apply_of_two_mul_le g ht ht2 i j, Matrix.submatrix_apply,
    subresultantToeplitzSubmatrix_apply, finCongr_apply, finCongr_apply, Fin.val_cast,
    Fin.val_cast, ite_eq_left (by have := i.isLt; omega), Matrix.coeff_circulantPoly,
    dite_eq_left (by have := i.isLt; have := j.isLt; omega)]

/-- When $t \le n$ and $2t \le n + 1$, the determinant of `errorTopRightToeplitz g t ht` equals the
determinant of `subresultantToeplitzSubmatrix (Matrix.circulantPoly g) n (n - t)`. -/
theorem det_errorTopRightToeplitz_eq_det_subresultantToeplitzSubmatrix {R : Type*} [CommRing R]
    {n : ℕ} (g : Fin n → R) {t : ℕ} (ht : t ≤ n) (ht2 : 2 * t ≤ n + 1) :
    (errorTopRightToeplitz g t ht).det =
      (subresultantToeplitzSubmatrix (Matrix.circulantPoly g) n (n - t)).det := by
  rw [errorTopRightToeplitz_eq_subresultantToeplitzSubmatrix g ht ht2,
    Matrix.det_submatrix_equiv_self]

/-- **Nonsingularity of the top-right $t \times t$ Toeplitz submatrix of $\tilde{\mathbf{G}}$**:
over a finite field $F$ with $n = |F| - 1$ and primitive $n$-th root of unity $\alpha \in F$, if
the error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ has Hamming weight $t$
satisfying $2t \le n + 1$ (which holds in particular whenever $t \le \lfloor (n - k) / 2 \rfloor$),
then the top-right $t \times t$ Toeplitz submatrix `errorTopRightToeplitz g t ht` of
$\tilde{\mathbf{G}} = \mathrm{circulantMatrix}(g)$ has nonzero determinant. -/
theorem det_errorTopRightToeplitz_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F)
    {t : ℕ} (ht_eq : hammingNorm (dftEncode n α g) = t) (ht : t ≤ n) (ht2 : 2 * t ≤ n + 1) :
    (errorTopRightToeplitz g t ht).det ≠ 0 := by
  subst hn
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · rw [det_errorTopRightToeplitz_eq_det_subresultantToeplitzSubmatrix g ht ht2]
    obtain ⟨_, _, hdeg_ub, hfac, _, _⟩ :=
      errorPoly_satisfiesMainFactorization rfl hα g ht_eq ht_pos
    exact det_subresultantToeplitzSubmatrix_ne_zero hfac (by omega)

/-- Under the hypotheses of `det_errorTopRightToeplitz_ne_zero`, the top-right $t \times t$
Toeplitz submatrix `errorTopRightToeplitz g t ht` is an invertible matrix (`IsUnit`). -/
theorem isUnit_errorTopRightToeplitz {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F)
    {t : ℕ} (ht_eq : hammingNorm (dftEncode n α g) = t) (ht : t ≤ n) (ht2 : 2 * t ≤ n + 1) :
    IsUnit (errorTopRightToeplitz g t ht) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (det_errorTopRightToeplitz_ne_zero hn hα g ht_eq ht ht2).isUnit

end Lemma3TopRightToeplitz

/-! ### Section III-B4: Toeplitz Linear Systems and Reconstruction of $\tilde{\bm{g}}$ -/

section Step2And3Reconstruction

/-- The right-hand side column vector $\bm{b} = (g_{n - t - 1}, g_{n - t - 2}, \dots, g_{n - 2t})^T$
of the $t \times t$ Toeplitz linear system $\mathbf{T} \bm{\eta} = \bm{b}$, consisting of the
first $t$ entries of column $n - t - 1$ of $\tilde{\mathbf{G}} = \mathrm{circulantMatrix}(g)$. -/
def step2RhsVec {R : Type*} {n : ℕ} (g : Fin n → R) (t : ℕ) (ht : 2 * t ≤ n) :
    Fin t → R :=
  fun i ↦ g ⟨n - t - 1 - (i : ℕ), by have := i.isLt; omega⟩

/-- Definitional unfolding of `step2RhsVec`. -/
theorem step2RhsVec_def {R : Type*} {n : ℕ} (g : Fin n → R) (t : ℕ) (ht : 2 * t ≤ n) :
    step2RhsVec g t ht =
      fun i : Fin t ↦ g ⟨n - t - 1 - (i : ℕ), by have := i.isLt; omega⟩ := rfl

/-- Pointwise evaluation of `step2RhsVec`. -/
@[simp, grind =]
theorem step2RhsVec_apply {R : Type*} {n : ℕ} (g : Fin n → R) (t : ℕ) (ht : 2 * t ≤ n)
    (i : Fin t) :
    step2RhsVec g t ht i = g ⟨n - t - 1 - (i : ℕ), by have := i.isLt; omega⟩ := rfl

/-- The $i$-th entry of `step2RhsVec g t ht` is the $(i, n - t - 1)$-entry of
$\tilde{\mathbf{G}} = \mathrm{circulantMatrix}(g)$. -/
theorem step2RhsVec_eq_circulantMatrix_col {R : Type*} {n : ℕ} (g : Fin n → R) {t : ℕ}
    (ht : 2 * t ≤ n) (i : Fin t) :
    step2RhsVec g t ht i =
      circulantMatrix g ⟨(i : ℕ), by have := i.isLt; omega⟩
        ⟨n - t - 1, by have := i.isLt; omega⟩ := by
  rw [step2RhsVec_apply, circulantMatrix_apply]
  congr 1
  exact (fin_sub_eq_of_le (by have := i.isLt; omega) (by have := i.isLt; omega)
    (by have := i.isLt; omega)).symm

/-- The Toeplitz solution vector $\bm{\eta} = (\eta_1, \dots, \eta_t)^T =
\mathbf{T}^{-1} \bm{b}$ over a field $F$. -/
noncomputable def solveEta {F : Type*} [Field F] {n : ℕ} (g : Fin n → F) (t : ℕ)
    (ht : 2 * t ≤ n) : Fin t → F :=
  (errorTopRightToeplitz g t (by omega))⁻¹ *ᵥ step2RhsVec g t ht

/-- Definitional unfolding of `solveEta`. -/
theorem solveEta_def {F : Type*} [Field F] {n : ℕ} (g : Fin n → F) (t : ℕ) (ht : 2 * t ≤ n) :
    solveEta g t ht = (errorTopRightToeplitz g t (by omega))⁻¹ *ᵥ step2RhsVec g t ht := rfl

/-- **Toeplitz linear system satisfaction**: when $n = |F| - 1$, $\alpha \in F$ is a primitive
$n$-th root of unity, $t = \mathrm{hammingNorm}(\tilde{\bm{g}} \cdot \mathbf{G}_\alpha)$, and
$2t \le n$, the vector $\bm{\eta} = \mathrm{solveEta}(g, t, ht)$ satisfies
$\mathbf{T} \bm{\eta} = \bm{b}$. -/
theorem errorTopRightToeplitz_mulVec_solveEta {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F)
    {t : ℕ} (ht_eq : hammingNorm (dftEncode n α g) = t) (ht : 2 * t ≤ n) :
    errorTopRightToeplitz g t (by omega) *ᵥ solveEta g t ht = step2RhsVec g t ht := by
  have hdet : IsUnit (errorTopRightToeplitz g t (by omega)).det :=
    (det_errorTopRightToeplitz_ne_zero hn hα g ht_eq (by omega) (by omega)).isUnit
  rw [solveEta_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Toeplitz linear system uniqueness**: under the hypotheses of
`errorTopRightToeplitz_mulVec_solveEta`, a vector $\bm{\eta} \in F^t$ satisfies
$\mathbf{T} \bm{\eta} = \bm{b}$ if and only if $\bm{\eta} = \mathrm{solveEta}(g, t, ht)$. -/
theorem eq_solveEta_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F)
    {t : ℕ} (ht_eq : hammingNorm (dftEncode n α g) = t) (ht : 2 * t ≤ n) (η : Fin t → F) :
    errorTopRightToeplitz g t (by omega) *ᵥ η = step2RhsVec g t ht ↔
      η = solveEta g t ht := by
  have hdet : IsUnit (errorTopRightToeplitz g t (by omega)).det :=
    (det_errorTopRightToeplitz_ne_zero hn hα g ht_eq (by omega) (by omega)).isUnit
  constructor
  · intro h
    rw [solveEta_def, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    exact errorTopRightToeplitz_mulVec_solveEta hn hα g ht_eq ht

/-- **Global column linear-combination identity across all rows of $\tilde{\mathbf{G}}$**:
when $n = |F| - 1$, $\alpha \in F$ is a primitive $n$-th root of unity,
$t = \mathrm{hammingNorm}(\tilde{\bm{g}} \cdot \mathbf{G}_\alpha)$ satisfies $0 < t$ and
$2t \le n$, the last $t$ columns of $\tilde{\mathbf{G}} = \mathrm{circulantMatrix}(g)$ are
linearly independent (by nonsingularity of the top-right $t \times t$ Toeplitz submatrix) and span
the entire column space of $\tilde{\mathbf{G}}$ (which has dimension
$\mathrm{rank}(\tilde{\mathbf{G}}) = t$ by König–Rado's theorem). Consequently, column $n - t - 1$
of $\tilde{\mathbf{G}}$ equals the linear combination of the last $t$ columns with coefficients
$\bm{\eta} = \mathrm{solveEta}(g, t, ht)$ on **every** row $r \in \mathrm{Fin}\ n$. -/
theorem circulantMatrix_apply_sub_one_eq_sum_solveEta
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F)
    {t : ℕ} (ht_eq : hammingNorm (dftEncode n α g) = t) (ht_pos : 0 < t) (ht : 2 * t ≤ n)
    (r : Fin n) :
    circulantMatrix g r ⟨n - t - 1, by omega⟩ =
      ∑ j : Fin t,
        solveEta g t ht j *
          circulantMatrix g r ⟨n - t + (j : ℕ), by have := j.isLt; omega⟩ := by
  let M := circulantMatrix g
  let T := errorTopRightToeplitz g t (by omega)
  let cols : Fin t → (Fin n → F) :=
    fun j r' ↦ M r' ⟨n - t + (j : ℕ), by have := j.isLt; omega⟩
  let proj : (Fin n → F) →ₗ[F] (Fin t → F) :=
    { toFun := fun v i ↦ v ⟨(i : ℕ), by have := i.isLt; omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hproj_sum : ∀ η : Fin t → F, proj (∑ j : Fin t, η j • cols j) = T *ᵥ η := by
    intro η
    ext i
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, cols, Matrix.mulVec, dotProduct, T, errorTopRightToeplitz_apply, M]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdet : IsUnit T.det :=
    (det_errorTopRightToeplitz_ne_zero hn hα g ht_eq (by omega) (by omega)).isUnit
  have hli : LinearIndependent F cols := by
    rw [Fintype.linearIndependent_iff]
    intro η hη
    have hTη : T *ᵥ η = 0 := by
      rw [← hproj_sum, hη, map_zero]
    have hη0 : η = 0 := by
      calc η = (1 : Matrix (Fin t) (Fin t) F) *ᵥ η := (Matrix.one_mulVec η).symm
        _ = (T⁻¹ * T) *ᵥ η := by rw [Matrix.nonsing_inv_mul _ hdet]
        _ = T⁻¹ *ᵥ (T *ᵥ η) := (Matrix.mulVec_mulVec η T⁻¹ T).symm
        _ = 0 := by rw [hTη, Matrix.mulVec_zero]
    exact fun j ↦ congrFun hη0 j
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range cols)
  let V : Submodule F (Fin n → F) := Submodule.span F (Set.range M.col)
  have hWV : W ≤ V := by
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨n - t + (j : ℕ), by have := j.isLt; omega⟩, rfl⟩
  have hfinW : Module.finrank F W = t := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfinV : Module.finrank F V = t := by
    rw [← Matrix.rank_eq_finrank_span_cols, rank_circulantMatrix_eq_hammingNorm hn hα g, ht_eq]
  have hW_eq_V : W = V := Submodule.eq_of_le_of_finrank_eq hWV (hfinW.trans hfinV.symm)
  have hc0_mem : M.col ⟨n - t - 1, by omega⟩ ∈ W := by
    rw [hW_eq_V]
    exact Submodule.subset_span ⟨⟨n - t - 1, by omega⟩, rfl⟩
  let bW := Module.Basis.span hli
  let η' : Fin t → F := bW.repr ⟨M.col ⟨n - t - 1, by omega⟩, hc0_mem⟩
  have hη' : ∑ j : Fin t, η' j • cols j = M.col ⟨n - t - 1, by omega⟩ := by
    have hsum := congrArg Subtype.val (bW.sum_repr ⟨M.col ⟨n - t - 1, by omega⟩, hc0_mem⟩)
    simpa [bW, η', Submodule.coe_sum, Submodule.coe_smul_of_tower, Module.Basis.span_apply]
      using hsum
  have hTη' : T *ᵥ η' = step2RhsVec g t ht := by
    rw [← hproj_sum, hη']
    ext i
    exact (step2RhsVec_eq_circulantMatrix_col g ht i).symm
  have hη'_eq : η' = solveEta g t ht :=
    (eq_solveEta_iff hn hα g ht_eq ht η').mp hTη'
  rw [hη'_eq] at hη'
  have hr := congrFun hη' r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Matrix.col_apply, M] at hr
  exact hr.symm

/-- **Global Toeplitz Recurrence for $\tilde{\bm{g}}$**: when $n = |F| - 1$, $\alpha \in F$ is a
primitive $n$-th root of unity, $t = \mathrm{hammingNorm}(\tilde{\bm{g}} \cdot \mathbf{G}_\alpha)$,
and $2t \le n$, every coefficient $g_i$ with $i + t < n$ satisfies the Toeplitz recurrence
$$g_i = \sum_{j=0}^{t-1} \eta_{j+1}\, g_{i + 1 + j}$$
where $\bm{\eta} = \mathrm{solveEta}(g, t, ht)$. -/
theorem errorCoeff_eq_sum_solveEta_mul
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F)
    {t : ℕ} (ht_eq : hammingNorm (dftEncode n α g) = t) (ht : 2 * t ≤ n)
    {i : ℕ} (hi : i + t < n) :
    g ⟨i, by omega⟩ =
      ∑ j : Fin t,
        solveEta g t ht j * g ⟨i + 1 + (j : ℕ), by have := j.isLt; omega⟩ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have he0 : dftEncode n α g = 0 := hammingNorm_eq_zero.mp ht_eq
    have hg0 : g = 0 := by
      rw [← idftDecode_dftEncode hα g, he0, idftDecode_def, Matrix.zero_vecMul]
    simp [hg0]
  · let r : Fin n := ⟨n - t - 1 - i, by omega⟩
    have hrow := circulantMatrix_apply_sub_one_eq_sum_solveEta hn hα g ht_eq ht_pos ht r
    have hlhs : circulantMatrix g r ⟨n - t - 1, by omega⟩ = g ⟨i, by omega⟩ := by
      rw [circulantMatrix_apply]
      congr 1
      rw [fin_sub_eq_of_le (by omega) (by omega) (by omega)]
      ext
      dsimp only [r]
      omega
    rw [hlhs] at hrow
    rw [hrow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [circulantMatrix_apply]
    congr 1
    rw [fin_sub_eq_of_le (by have := j.isLt; omega) (by omega) (by omega)]
    ext
    dsimp only [r]
    omega

/-- The $k \times t$ Toeplitz convolution matrix $\hat{\mathbf{T}}$ with $(r, j)$-entry
$g_{k - 1 - r + 1 + j} = g_{k - r + j}$ for $0 \le r < k$ and $0 \le j < t$. -/
def step3ToeplitzMat {R : Type*} {n : ℕ} (g : Fin n → R) (k t : ℕ) (hkt : k + t ≤ n) :
    Matrix (Fin k) (Fin t) R :=
  Matrix.of fun (r : Fin k) (j : Fin t) ↦
    g ⟨k - 1 - (r : ℕ) + 1 + (j : ℕ), by have := r.isLt; have := j.isLt; omega⟩

/-- Definitional unfolding of `step3ToeplitzMat`. -/
theorem step3ToeplitzMat_def {R : Type*} {n : ℕ} (g : Fin n → R) (k t : ℕ) (hkt : k + t ≤ n) :
    step3ToeplitzMat g k t hkt =
      Matrix.of fun (r : Fin k) (j : Fin t) ↦
        g ⟨k - 1 - (r : ℕ) + 1 + (j : ℕ), by have := r.isLt; have := j.isLt; omega⟩ := rfl

/-- Entry formula for `step3ToeplitzMat`. -/
@[simp, grind =]
theorem step3ToeplitzMat_apply {R : Type*} {n : ℕ} (g : Fin n → R) (k t : ℕ) (hkt : k + t ≤ n)
    (r : Fin k) (j : Fin t) :
    step3ToeplitzMat g k t hkt r j =
      g ⟨k - 1 - (r : ℕ) + 1 + (j : ℕ), by have := r.isLt; have := j.isLt; omega⟩ := rfl

/-- **Toeplitz convolution identity for low-order error coefficients**: under the hypotheses of
`errorCoeff_eq_sum_solveEta_mul` and $k + t \le n$, multiplying `step3ToeplitzMat g k t hkt` by
$\bm{\eta} = \mathrm{solveEta}(g, t, ht)$ yields the reversed low-order error coefficient vector
$(g_{k-1}, g_{k-2}, \dots, g_0)^T$. -/
theorem step3ToeplitzMat_mulVec_solveEta
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n) (g : Fin n → F)
    {k t : ℕ} (ht_eq : hammingNorm (dftEncode n α g) = t) (ht : 2 * t ≤ n) (hkt : k + t ≤ n) :
    step3ToeplitzMat g k t hkt *ᵥ solveEta g t ht =
      fun r : Fin k ↦ g ⟨k - 1 - (r : ℕ), by have := r.isLt; omega⟩ := by
  ext r
  rw [Matrix.mulVec, dotProduct,
    errorCoeff_eq_sum_solveEta_mul hn hα g ht_eq ht (i := k - 1 - (r : ℕ))
      (by have := r.isLt; omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [step3ToeplitzMat_apply, mul_comm]

/-! ### Step 2 Invariance Under Message Padding and Algorithmic Reconstruction -/

/-- When $2t \le n - k$, every entry of `errorTopRightToeplitz` lies at an index $\ge n - 2t \ge k$
where `padMessage k n f` vanishes, so `errorTopRightToeplitz (padMessage k n f + g)` equals
`errorTopRightToeplitz g`. -/
theorem errorTopRightToeplitz_add_padMessage {R : Type*} [AddZeroClass R] {k n t : ℕ}
    (htk : 2 * t ≤ n - k) (f : Fin k → R) (g : Fin n → R) :
    errorTopRightToeplitz (padMessage k n f + g) t (by omega) =
      errorTopRightToeplitz g t (by omega) := by
  ext i j
  rw [errorTopRightToeplitz_apply_of_two_mul_le (padMessage k n f + g) (by omega) (by omega),
    errorTopRightToeplitz_apply_of_two_mul_le g (by omega) (by omega), Pi.add_apply,
    padMessage_apply_of_le f (show k ≤ n - t + (j : ℕ) - (i : ℕ) by
      have := i.isLt; have := j.isLt; omega),
    zero_add]

/-- When $2t \le n - k$, every entry of `step2RhsVec` lies at an index $\ge n - 2t \ge k$ where
`padMessage k n f` vanishes, so `step2RhsVec (padMessage k n f + g)` equals `step2RhsVec g`. -/
theorem step2RhsVec_add_padMessage {R : Type*} [AddZeroClass R] {k n t : ℕ}
    (htk : 2 * t ≤ n - k) (f : Fin k → R) (g : Fin n → R) :
    step2RhsVec (padMessage k n f + g) t (by omega) =
      step2RhsVec g t (by omega) := by
  ext i
  rw [step2RhsVec_apply, step2RhsVec_apply, Pi.add_apply,
    padMessage_apply_of_le f (show k ≤ n - t - 1 - (i : ℕ) by
      have := i.isLt; omega),
    zero_add]

/-- When $2t \le n - k$, the Toeplitz solution vector `solveEta` computed from
$\bm{\beta} = \mathrm{padMessage}\ k\ n\ f + g$ coincides with `solveEta g t (by omega)`. -/
theorem solveEta_add_padMessage {F : Type*} [Field F] {k n t : ℕ}
    (htk : 2 * t ≤ n - k) (f : Fin k → F) (g : Fin n → F) :
    solveEta (padMessage k n f + g) t (by omega) =
      solveEta g t (by omega) := by
  rw [solveEta_def, solveEta_def, errorTopRightToeplitz_add_padMessage htk,
    step2RhsVec_add_padMessage htk]

/-- Auxiliary downward recursive reconstruction of the error coefficient $g_i$ ($0 \le i < n$) from
the IDFT vector $\bm{\beta} \in F^n$: for $k \le i < n$, $g_i = \beta_i$; for $0 \le i < k$,
$g_i = \sum_{j=0}^{t-1} \eta_{j+1}\, g_{i + 1 + j}$ where
$\bm{\eta} = \mathrm{solveEta}(\bm{\beta}, t)$. -/
noncomputable def reconstructErrorCoeffsAux {F : Type*} [Field F] (k n t : ℕ)
    (htk : 2 * t ≤ n - k) (β : Fin n → F) (i : ℕ) : F :=
  if hi : i < n then
    if i < k then
      ∑ j : Fin t,
        solveEta β t (by omega) j *
          reconstructErrorCoeffsAux k n t htk β (i + 1 + (j : ℕ))
    else
      β ⟨i, hi⟩
  else
    0
termination_by n - i
decreasing_by omega

/-- Algorithmic reconstruction of the full error coefficient vector
$\tilde{\bm{g}} = (g_0, \dots, g_{n-1}) \in F^n$ from the IDFT vector
$\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1}$ by copying the parity tail
$(g_k, \dots, g_{n-1}) = (\beta_k, \dots, \beta_{n-1})$ and solving the Toeplitz recurrence for
$(g_{k-1}, \dots, g_0)$. -/
noncomputable def reconstructErrorCoeffs {F : Type*} [Field F] (k n t : ℕ)
    (htk : 2 * t ≤ n - k) (β : Fin n → F) : Fin n → F :=
  fun i ↦ reconstructErrorCoeffsAux k n t htk β (i : ℕ)

/-- Definitional unfolding of `reconstructErrorCoeffs`. -/
theorem reconstructErrorCoeffs_def {F : Type*} [Field F] (k n t : ℕ)
    (htk : 2 * t ≤ n - k) (β : Fin n → F) :
    reconstructErrorCoeffs k n t htk β =
      fun i : Fin n ↦ reconstructErrorCoeffsAux k n t htk β (i : ℕ) := rfl

/-- On parity tail indices $k \le i < n$, `reconstructErrorCoeffs` extracts $g_i = \beta_i$. -/
@[simp]
theorem reconstructErrorCoeffs_apply_of_le {F : Type*} [Field F] {k n t : ℕ}
    (htk : 2 * t ≤ n - k) (β : Fin n → F) {i : Fin n} (hi : k ≤ (i : ℕ)) :
    reconstructErrorCoeffs k n t htk β i = β i := by
  rw [reconstructErrorCoeffs_def]
  dsimp only
  rw [reconstructErrorCoeffsAux, dite_eq_left i.isLt, ite_eq_right (not_lt.mpr hi)]

/-- On message indices $0 \le i < k$, `reconstructErrorCoeffs` satisfies the Toeplitz recurrence
$g_i = \sum_{j=0}^{t-1} \eta_{j+1}\, g_{i + 1 + j}$ with
$\bm{\eta} = \mathrm{solveEta}(\bm{\beta}, t)$. -/
theorem reconstructErrorCoeffs_apply_of_lt {F : Type*} [Field F] {k n t : ℕ}
    (htk : 2 * t ≤ n - k) (β : Fin n → F) {i : Fin n} (hi : (i : ℕ) < k) :
    reconstructErrorCoeffs k n t htk β i =
      ∑ j : Fin t,
        solveEta β t (by omega) j *
          reconstructErrorCoeffs k n t htk β
            ⟨(i : ℕ) + 1 + (j : ℕ), by have := i.isLt; have := j.isLt; omega⟩ := by
  rw [reconstructErrorCoeffs_def]
  dsimp only
  rw [reconstructErrorCoeffsAux, dite_eq_left i.isLt, ite_eq_left hi]

/-- The reconstructed low-order coefficients $(g_{k-1}, \dots, g_0)^T$ of
`g' = reconstructErrorCoeffs k n t htk β` satisfy the Toeplitz convolution matrix equation
$\hat{\mathbf{T}} \bm{\eta} = (g_{k-1}, \dots, g_0)^T$. -/
theorem step3ToeplitzMat_mulVec_reconstructErrorCoeffs {F : Type*} [Field F] {k n t : ℕ}
    (hkt : k + t ≤ n) (htk : 2 * t ≤ n - k) (β : Fin n → F) :
    step3ToeplitzMat (reconstructErrorCoeffs k n t htk β) k t hkt *ᵥ
        solveEta β t (by omega) =
      fun r : Fin k ↦
        reconstructErrorCoeffs k n t htk β ⟨k - 1 - (r : ℕ), by have := r.isLt; omega⟩ := by
  ext r
  rw [Matrix.mulVec, dotProduct,
    reconstructErrorCoeffs_apply_of_lt htk β (i := ⟨k - 1 - (r : ℕ), by have := r.isLt; omega⟩)
      (show k - 1 - (r : ℕ) < k by have := r.isLt; omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [step3ToeplitzMat_apply, mul_comm]

/-- When $n = |F| - 1$, $\alpha \in F$ is a primitive $n$-th root of unity, $2t \le n - k$, and
$\mathrm{hammingNorm}(\tilde{\bm{g}} \cdot \mathbf{G}_\alpha) = t$, `reconstructErrorCoeffs`
applied to $\bm{\beta} = \mathrm{padMessage}\ k\ n\ f + g$ recovers $\tilde{\bm{g}}$ exactly. -/
theorem reconstructErrorCoeffs_add_padMessage
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n t : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n)
    (htk : 2 * t ≤ n - k) (f : Fin k → F) (g : Fin n → F)
    (ht_eq : hammingNorm (dftEncode n α g) = t) :
    reconstructErrorCoeffs k n t htk (padMessage k n f + g) = g := by
  suffices h : ∀ (d : ℕ) (i : Fin n), n - (i : ℕ) ≤ d →
      reconstructErrorCoeffs k n t htk (padMessage k n f + g) i = g i by
    ext i
    exact h (n - (i : ℕ)) i le_rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have := i.isLt
    omega
  | succ d ih =>
    intro i hi
    by_cases hik : (i : ℕ) < k
    · rw [reconstructErrorCoeffs_apply_of_lt htk _ hik,
        errorCoeff_eq_sum_solveEta_mul hn hα g ht_eq (by omega) (i := (i : ℕ))
          (by have := i.isLt; omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [solveEta_add_padMessage htk f g,
        ih ⟨(i : ℕ) + 1 + (j : ℕ), by have := i.isLt; have := j.isLt; omega⟩
          (show n - ((i : ℕ) + 1 + (j : ℕ)) ≤ d by have := i.isLt; have := j.isLt; omega)]
    · have hle : k ≤ (i : ℕ) := not_lt.mp hik
      rw [reconstructErrorCoeffs_apply_of_le htk _ hle, Pi.add_apply,
        padMessage_apply_of_le f hle, zero_add]

/-- **Exact Reconstruction of $\tilde{\bm{g}}$ from the IDFT of the Received Word**: when
$n = |F| - 1$, $\alpha \in F$ is a primitive $n$-th root of unity, $2t \le n - k$, and
$\mathrm{hammingNorm}(\tilde{\bm{g}} \cdot \mathbf{G}_\alpha) = t$, applying
`reconstructErrorCoeffs` to the IDFT $\bm{\beta}$ of
$\mathrm{rsEncodeVec}\ k\ n\ \alpha\ f + \mathrm{dftEncode}\ n\ \alpha\ g$ recovers
$\tilde{\bm{g}}$. -/
theorem reconstructErrorCoeffs_eq_of_idftDecode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n t : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n)
    (htk : 2 * t ≤ n - k) (f : Fin k → F) (g : Fin n → F)
    (ht_eq : hammingNorm (dftEncode n α g) = t) :
    reconstructErrorCoeffs k n t htk
      (idftDecode n α (rsEncodeVec k n α f + dftEncode n α g)) = g := by
  rw [idftDecode_receivedWord_eq_add hα,
    reconstructErrorCoeffs_add_padMessage hn hα htk f g ht_eq]

end Step2And3Reconstruction

/-! ### Section IV: Algorithm 1 and Theorem 4 — Unique Decoding of Reed–Solomon Codes -/

section Algorithm1AndTheorem5

/-- **Interpolation-Based Reed–Solomon Decoding**:
Given a received word $\bm{r} \in F^n$, degree bound $k$, length $n$, error weight $t$ with
$2t \le n - k$, and primitive $n$-th root of unity $\alpha \in F$:
1. Compute the IDFT $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1}$ (`idftDecode n α r`);
2. Reconstruct the error interpolation coefficients $\tilde{\bm{g}}$ via the Toeplitz linear
   systems (`reconstructErrorCoeffs k n t htk β`);
3. Subtract the DFT-encoded error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ from
   $\bm{r}$ to return the corrected codeword
   $\bm{c} = \bm{r} - \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$. -/
noncomputable def rsInterpolationDecode {F : Type*} [Field F] (k n t : ℕ)
    (htk : 2 * t ≤ n - k) (α : F) (r : Fin n → F) : Fin n → F :=
  let β := idftDecode n α r
  let g := reconstructErrorCoeffs k n t htk β
  r - dftEncode n α g

/-- Definitional unfolding of `rsInterpolationDecode`. -/
theorem rsInterpolationDecode_def {F : Type*} [Field F] (k n t : ℕ)
    (htk : 2 * t ≤ n - k) (α : F) (r : Fin n → F) :
    rsInterpolationDecode k n t htk α r =
      r - dftEncode n α (reconstructErrorCoeffs k n t htk (idftDecode n α r)) := rfl

/-- **Exact codeword recovery (encoded message + interpolated error form)**: when $n = |F| - 1$,
$\alpha \in F$ is a primitive $n$-th root of unity, $2t \le n - k$, and the error vector
$\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ has Hamming weight $t$,
`rsInterpolationDecode` recovers the transmitted codeword
$\bm{c} = \mathrm{rsEncodeVec}\ k\ n\ \alpha\ f$ from $\bm{r} = \bm{c} + \bm{e}$. -/
theorem rsInterpolationDecode_rsEncodeVec_add_dftEncode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n t : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n)
    (htk : 2 * t ≤ n - k) (f : Fin k → F) (g : Fin n → F)
    (ht_eq : hammingNorm (dftEncode n α g) = t) :
    rsInterpolationDecode k n t htk α (rsEncodeVec k n α f + dftEncode n α g) =
      rsEncodeVec k n α f := by
  rw [rsInterpolationDecode_def, reconstructErrorCoeffs_eq_of_idftDecode hn hα htk f g ht_eq,
    add_sub_cancel_right]

/-- **Exact codeword recovery (arbitrary error vector of weight $t$)**: when $n = |F| - 1$,
$\alpha \in F$ is a primitive $n$-th root of unity, and $2t \le n - k$, for every message
$\bm{f} \in F^k$ and every error vector $\bm{e} \in F^n$ of Hamming weight
$\mathrm{hammingNorm}(\bm{e}) = t$, `rsInterpolationDecode` recovers
$\mathrm{rsEncodeVec}\ k\ n\ \alpha\ f$ from $\mathrm{rsEncodeVec}\ k\ n\ \alpha\ f + \bm{e}$. -/
theorem rsInterpolationDecode_rsEncodeVec_add_error
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n t : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n)
    (htk : 2 * t ≤ n - k) (f : Fin k → F) (e : Fin n → F)
    (ht_eq : hammingNorm e = t) :
    rsInterpolationDecode k n t htk α (rsEncodeVec k n α f + e) =
      rsEncodeVec k n α f := by
  have he : e = dftEncode n α (idftDecode n α e) := (dftEncode_idftDecode hα e).symm
  have ht_g : hammingNorm (dftEncode n α (idftDecode n α e)) = t := by
    rwa [← he]
  conv_lhs => rw [he]
  exact rsInterpolationDecode_rsEncodeVec_add_dftEncode hn hα htk f (idftDecode n α e) ht_g

/-- **Canonical `TauCeti.reedSolomonCode` codeword recovery**: when $n = |F| - 1$, $\alpha \in F$
is a primitive $n$-th root of unity, $k \le n$, and $2t \le n - k$, for every Reed–Solomon codeword
$\bm{c} \in \mathrm{reedSolomonCode}(\mathcal{A}, k)$ and every error vector $\bm{e} \in F^n$ with
$\mathrm{hammingNorm}(\bm{e}) = t$, `rsInterpolationDecode` returns $\bm{c} \in
\mathrm{reedSolomonCode}(\mathcal{A}, k)$. -/
theorem rsInterpolationDecode_codeword_add_error
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n t : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n)
    (hk : k ≤ n) (htk : 2 * t ≤ n - k)
    {c : Fin n → F} (hc : c ∈ TauCeti.reedSolomonCode (evalPoints n α) k)
    {e : Fin n → F} (ht_eq : hammingNorm e = t) :
    rsInterpolationDecode k n t htk α (c + e) = c ∧
      rsInterpolationDecode k n t htk α (c + e) ∈ TauCeti.reedSolomonCode (evalPoints n α) k := by
  obtain ⟨f, rfl⟩ := (mem_reedSolomonCode_iff_exists_rsEncodeVec hk α c).mp hc
  rw [rsInterpolationDecode_rsEncodeVec_add_error hn hα htk f e ht_eq]
  exact ⟨rfl, hc⟩

/-- Every nonzero codeword in `TauCeti.reedSolomonCode (evalPoints n α) k` (for a primitive $n$-th
root of unity $\alpha \in F$ and $k \le n$) has Hamming weight at least $n - k + 1$. -/
theorem sub_add_one_le_hammingNorm_of_mem_reedSolomonCode
    {F : Type*} [Field F] [DecidableEq F] {k n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (hk : k ≤ n)
    {c : Fin n → F} (hc : c ∈ TauCeti.reedSolomonCode (evalPoints n α) k) (hc0 : c ≠ 0) :
    n - k + 1 ≤ hammingNorm c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [TauCeti.reedSolomonCode_zero, Submodule.mem_bot] at hc
    exact absurd hc hc0
  · rw [TauCeti.reedSolomonCode_def, TauCeti.grsCode_def, LinearMap.mem_range] at hc
    obtain ⟨f, rfl⟩ := hc
    have hf0 : f ≠ 0 := fun h ↦ hc0 (by simp [h])
    simpa [Fintype.card_fin] using
      TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap (injective_evalPoints hα) 1
        hk_pos (by simpa [Fintype.card_fin] using hk) hf0

/-- **Unique Decoding of Reed–Solomon Codes up to $\lfloor (n - k) / 2 \rfloor$ Errors**:
Consider an $(n, k)$ Reed–Solomon code $\mathcal{C} = \mathrm{reedSolomonCode}(\mathcal{A}, k)$
over a finite field $F$ of size $q$ with $n = q - 1$, $k \le n$, and evaluation points
$\mathcal{A} = (\alpha^0, \alpha^1, \dots, \alpha^{n-1})$ for a primitive $n$-th root of unity
$\alpha \in F$. For any codeword $\bm{c} \in \mathcal{C}$ and any error vector $\bm{e} \in F^n$ of
Hamming weight $t = \mathrm{hammingNorm}(\bm{e}) \le \lfloor (n - k) / 2 \rfloor$
(i.e. $2t \le n - k$), the output `rsInterpolationDecode k n t htk α (c + e)` equals $\bm{c}$ and
is the **unique** codeword $\bm{c}' \in \mathcal{C}$ within Hamming distance
$\le \lfloor (n - k) / 2 \rfloor$ of the received word $\bm{r} = \bm{c} + \bm{e}$. -/
theorem existsUnique_codeword_of_hammingNorm_error_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n t : ℕ} [NeZero n]
    (hn : n = Fintype.card F - 1) {α : F} (hα : IsPrimitiveRoot α n)
    (hk : k ≤ n) (htk : 2 * t ≤ n - k)
    {c : Fin n → F} (hc : c ∈ TauCeti.reedSolomonCode (evalPoints n α) k)
    {e : Fin n → F} (ht_eq : hammingNorm e = t) :
    rsInterpolationDecode k n t htk α (c + e) = c ∧
      ∃! c' : Fin n → F,
        c' ∈ TauCeti.reedSolomonCode (evalPoints n α) k ∧
          hammingDist (c + e) c' ≤ (n - k) / 2 := by
  have hdec := (rsInterpolationDecode_codeword_add_error hn hα hk htk hc ht_eq).1
  have hdist_c : hammingDist (c + e) c = t := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_cancel_left, ht_eq]
  refine ⟨hdec, c, ⟨hc, ?_⟩, fun c' ⟨hc', hdist⟩ ↦ ?_⟩
  · omega
  · by_contra hne
    have hsub_mem : -c' + c ∈ TauCeti.reedSolomonCode (evalPoints n α) k :=
      Submodule.add_mem _ (Submodule.neg_mem _ hc') hc
    have hsub_ne : -c' + c ≠ 0 := by
      rw [neg_add_eq_sub, sub_ne_zero]
      exact Ne.symm hne
    have hlb : n - k + 1 ≤ hammingDist c' c := by
      rw [hammingDist_eq_hammingNorm]
      exact sub_add_one_le_hammingNorm_of_mem_reedSolomonCode hα hk hsub_mem hsub_ne
    have hub : hammingDist c' c ≤ (n - k) / 2 + t := by
      calc hammingDist c' c
          ≤ hammingDist c' (c + e) + hammingDist (c + e) c := hammingDist_triangle c' (c + e) c
        _ = hammingDist (c + e) c' + t := by rw [hammingDist_comm c' (c + e), hdist_c]
        _ ≤ (n - k) / 2 + t := Nat.add_le_add_right hdist t
    omega

/-- For any vector $g : \mathrm{Fin}\ n \to R$, the Hamming weight of `dftEncode n α g` is at most
$n$. -/
theorem hammingNorm_dftEncode_le {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ} (α : R)
    (g : Fin n → R) :
    hammingNorm (dftEncode n α g) ≤ n := by
  simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := dftEncode n α g)

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over $\mathbb{F}_5$ (`ZMod 5`), $\alpha = 2$ is a primitive $4$-th root of unity. -/
theorem isPrimitiveRoot_two_zmod5 : IsPrimitiveRoot (2 : ZMod 5) 4 := by
  refine ⟨by decide, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hrem : l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  have hpow : (2 : ZMod 5) ^ l = (2 : ZMod 5) ^ (l % 4) := by
    conv_lhs => rw [← Nat.div_add_mod l 4]
    rw [pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]
  rw [hpow] at hl
  rcases hrem with h1 | h2 | h3
  · rw [h1] at hl; revert hl; decide
  · rw [h2] at hl; revert hl; decide
  · rw [h3] at hl; revert hl; decide

/-- **Concrete Non-Vacuity Witness for Top-Right Toeplitz Nonsingularity and Unique Decoding**:
Over $\mathbb{F}_5$ (`ZMod 5`) with $n = 4 = |\mathbb{F}_5| - 1$, $k = 2$, $t = 1 \le (4 - 2) / 2$,
and primitive $4$-th root of unity $\alpha = 2$, for any message vector
$\bm{f} \in (\mathbb{F}_5)^2$ and the weight-$1$ error vector
$\bm{e} = (1, 0, 0, 0) \in (\mathbb{F}_5)^4$, the top-right Toeplitz submatrix of the interpolated
error circulant matrix is invertible and `rsInterpolationDecode` uniquely recovers the transmitted
Reed–Solomon codeword $\bm{c} = \mathrm{rsEncodeVec}\ 2\ 4\ 2\ f$. -/
theorem rsInterpolationDecode_zmod5_witness (f : Fin 2 → ZMod 5) :
    let e : Fin 4 → ZMod 5 := Pi.single 0 1
    let g : Fin 4 → ZMod 5 := idftDecode 4 (2 : ZMod 5) e
    let c : Fin 4 → ZMod 5 := rsEncodeVec 2 4 (2 : ZMod 5) f
    hammingNorm e = 1 ∧
      IsUnit (errorTopRightToeplitz g 1 (by decide)) ∧
      rsInterpolationDecode 2 4 1 (by decide) (2 : ZMod 5) (c + e) = c ∧
      ∃! c' : Fin 4 → ZMod 5,
        c' ∈ TauCeti.reedSolomonCode (evalPoints 4 (2 : ZMod 5)) 2 ∧
          hammingDist (c + e) c' ≤ 1 := by
  dsimp only
  let e : Fin 4 → ZMod 5 := Pi.single 0 1
  have hn : (4 : ℕ) = Fintype.card (ZMod 5) - 1 := by decide
  have hα : IsPrimitiveRoot (2 : ZMod 5) 4 := isPrimitiveRoot_two_zmod5
  have he_wt : hammingNorm e = 1 := by decide
  have hg_wt :
      hammingNorm (dftEncode 4 (2 : ZMod 5) (idftDecode 4 (2 : ZMod 5) e)) = 1 := by
    rw [dftEncode_idftDecode hα, he_wt]
  have hunit :
      IsUnit (errorTopRightToeplitz (idftDecode 4 (2 : ZMod 5) e) 1 (by decide)) :=
    isUnit_errorTopRightToeplitz hn hα _ hg_wt (by decide) (by decide)
  have hc_mem :
      rsEncodeVec 2 4 (2 : ZMod 5) f ∈
        TauCeti.reedSolomonCode (evalPoints 4 (2 : ZMod 5)) 2 :=
    rsEncodeVec_mem_reedSolomonCode 2 4 (2 : ZMod 5) f
  obtain ⟨hdec, huniq⟩ :=
    existsUnique_codeword_of_hammingNorm_error_le hn hα (by decide) (by decide) hc_mem he_wt
  exact ⟨he_wt, hunit, hdec, huniq⟩

end Algorithm1AndTheorem5

end Papers.arxiv_2307_00891
