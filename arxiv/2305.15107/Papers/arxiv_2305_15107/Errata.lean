module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven-Erik Ekström, David Meadon, "On the
   eigenvalues of Toeplitz matrices with two off-diagonals", arXiv:2305.15107,
   https://arxiv.org/abs/2305.15107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15107.Example1
public import Papers.arxiv_2305_15107.SpectralSplits

/-!
# Symmetrically Sparse Case and Compiled-Source Discrepancies (`arXiv:2305.15107`)

This module formalizes:

1. **Unconditional Conjecture 1 for symmetrically sparse tridiagonal matrices (`1 ≤ r = s`)**:
   `conjecture_symmetrically_sparse_tridiagonal`, combining `charpoly_toeplitzG_gcd_split` and
   `example1_conjecture_one_one` (`main.tex:67, 129`, generalizing `1 < r = s` to all `1 ≤ r = s`
   and all `n : ℕ`).
2. **Erratum 1 (`main.tex:175, 281`) — `k = 0` lower index in the union formulas**:
   `errata_union_lower_index_mismatch`, proving that starting the union indices at `k = 0`
   instead of `k = 1` (`main.tex:274, 276, 615-620`) fails at `(n, r, s) = (12, 2, 4)` both in
   multiplicity/degree (`24 ≠ 12`) and as a pure set union (injecting a positive root `x₀ > 0` of
   `q₂(X^3)` with `q₂(X) = X^2 - 5 X + 3` that is not a root of `charpoly(T_{12}(g_{2,4}))`), and
   verifying the sharp repair via 1-indexed counts `γ - β_γ` and `β_γ`.
3. **Erratum 2 (`main.tex:824, 826`) — misplaced transpose on the inverse factors for
   `B_{10}^{87,3,5} - R_{10}^{87,3,5}`**:
   `errata_87_transpose_inverse_typo`, proving that `(upperBidiagInv m)ᵀ` is the exact two-sided
   inverse of `(T_m(e^{-i θ} c(θ)))ᵀ`, that the literal expression printed at `main.tex:823-827`
   disagrees with `rawBMatrix 87 3 5` and the displayed `10 × 10` matrix at `main.tex:830-842`
   (specifically `(1, 0)` is `1 ≠ 27` and `(9, 0)` is `-20 ≠ 0`), and that replacing
   `(T_{10}^ᵀ(...))⁻¹` with untransposed `(T_{10}(e^{-i θ} c(θ)))⁻¹ = upperBidiagInv 10`
   restores exact equality with both `rawBMatrix 87 3 5` and `main.tex:830-842`.

## Main declarations

- `Papers.arxiv_2305_15107.conjecture_symmetrically_sparse_tridiagonal`,
  `Papers.arxiv_2305_15107.errata12LiteralUnionCharpoly`,
  `Papers.arxiv_2305_15107.errata_union_lower_index_mismatch`,
  `Papers.arxiv_2305_15107.toeplitz_shiftBinomial_one_mul_upperBidiagInv`,
  `Papers.arxiv_2305_15107.upperBidiagInv_mul_toeplitz_shiftBinomial_one`,
  `Papers.arxiv_2305_15107.errata87DisplayedRHS`,
  `Papers.arxiv_2305_15107.errata87CorrectedProduct`,
  `Papers.arxiv_2305_15107.errata87DisplayedMatrix`,
  `Papers.arxiv_2305_15107.errata_87_transpose_inverse_typo`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.15107`):
- Symmetrically sparse case (`main.tex:67, 129`): `conjecture_symmetrically_sparse_tridiagonal`.
- Erratum 1 (`main.tex:175, 281`): `errata_union_lower_index_mismatch`.
- Erratum 2 (`main.tex:824, 826`, compared against `main.tex:830-842`):
  `errata_87_transpose_inverse_typo`.

## Formalization notes

Documents and formalizes the two compiled-source discrepancies logged under
`## Formalization Notes` in `Papers/arxiv_2305_15107/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15107

open Matrix Polynomial

/-! ### 1. Unconditional Proof of Conjecture 1 for `1 ≤ r = s` -/

section SymmetricallySparse

private lemma reduced_one_one_congr {a b r1 s1 : ℕ} (ha : a = b) (hr : r1 = 1) (hs : s1 = 1) :
    (Matrix.toeplitzTwoOffDiagReducedMatrix a r1 s1).charpoly =
      (Matrix.toeplitzTwoOffDiagReducedMatrix b 1 1).charpoly := by
  subst ha; subst hr; subst hs; rfl

/-- **Unconditional Conjecture 1 for all symmetrically sparse tridiagonal Toeplitz matrices**
(`1 ≤ r = s`, all `n : ℕ`): via `charpoly_toeplitzG_gcd_split` and `example1_conjecture_one_one`,
the reduced matrices `B₁, B₂` have strictly positive real characteristic roots and
`charpoly(T_n(g_{r,r})) = X^{n₀} · q₁(X^2)^{r - β_γ} · q₂(X^2)^{β_γ}`. -/
theorem conjecture_symmetrically_sparse_tridiagonal (n r : ℕ) (hr : 1 ≤ r) :
    let γ := Nat.gcd r r
    let σ := r + r
    let ω := σ / γ
    let βγ := n % γ
    let nγ := (n - βγ) / γ
    let rγ := r / γ
    let sγ := r / γ
    let n₀ := (γ - βγ) * (nγ % ω) + βγ * ((nγ + 1) % ω)
    let q₁ : Polynomial ℂ :=
      (Matrix.toeplitzTwoOffDiagReducedMatrix nγ rγ sγ).charpoly.map (algebraMap ℤ ℂ)
    let q₂ : Polynomial ℂ :=
      (Matrix.toeplitzTwoOffDiagReducedMatrix (nγ + 1) rγ sγ).charpoly.map (algebraMap ℤ ℂ)
    (∀ z : ℂ, z ∈ q₁.roots → z.im = 0 ∧ 0 < z.re) ∧
    (∀ z : ℂ, z ∈ q₂.roots → z.im = 0 ∧ 0 < z.re) ∧
    (Matrix.toeplitz n (Matrix.twoOffDiagCoeff r r (R := ℂ))).charpoly =
      Polynomial.X ^ n₀ *
        (q₁.comp (Polynomial.X ^ ω)) ^ (γ - βγ) *
        (q₂.comp (Polynomial.X ^ ω)) ^ βγ := by
  dsimp only
  have hgcd : Nat.gcd r r = r := Nat.gcd_self r
  have hω : (r + r) / r = 2 := by
    rw [show r + r = 2 * r by omega, Nat.mul_div_cancel _ (by omega)]
  have hdiv : r / r = 1 := Nat.div_self (by omega)
  have hsub : (n - n % r) / r = n / r := by
    have hdm := Nat.div_add_mod n r
    have hmodlt : n % r < r := Nat.mod_lt n (by omega)
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  rw [hgcd, hω, hdiv, hsub]
  rcases example1_conjecture_one_one (n / r) with ⟨hpos1, hpos2, hcp1⟩
  rcases example1_conjecture_one_one (n / r + 1) with ⟨_, _, hcp2⟩
  have heq1 : ((n / r - n / r % Nat.gcd 1 1) / Nat.gcd 1 1) = n / r := by
    rw [Nat.gcd_self, Nat.mod_one, Nat.sub_zero, Nat.div_one]
  have heq2 : ((n / r + 1 - (n / r + 1) % Nat.gcd 1 1) / Nat.gcd 1 1) = n / r + 1 := by
    rw [Nat.gcd_self, Nat.mod_one, Nat.sub_zero, Nat.div_one]
  have hg1 : Nat.gcd 1 1 = 1 := rfl
  have hred1 :
      (Matrix.toeplitzTwoOffDiagReducedMatrix ((n / r - n / r % Nat.gcd 1 1) / Nat.gcd 1 1)
          (1 / Nat.gcd 1 1) (1 / Nat.gcd 1 1)).charpoly =
        (Matrix.toeplitzTwoOffDiagReducedMatrix (n / r) 1 1).charpoly :=
    reduced_one_one_congr heq1 (by simp) (by simp)
  have hred2 :
      (Matrix.toeplitzTwoOffDiagReducedMatrix ((n / r - n / r % Nat.gcd 1 1) / Nat.gcd 1 1 + 1)
          (1 / Nat.gcd 1 1) (1 / Nat.gcd 1 1)).charpoly =
        (Matrix.toeplitzTwoOffDiagReducedMatrix (n / r + 1) 1 1).charpoly :=
    reduced_one_one_congr (by omega) (by simp) (by simp)
  have hred3 :
      (Matrix.toeplitzTwoOffDiagReducedMatrix
          ((n / r + 1 - (n / r + 1) % Nat.gcd 1 1) / Nat.gcd 1 1)
          (1 / Nat.gcd 1 1) (1 / Nat.gcd 1 1)).charpoly =
        (Matrix.toeplitzTwoOffDiagReducedMatrix (n / r + 1) 1 1).charpoly :=
    reduced_one_one_congr heq2 (by simp) (by simp)
  rw [hred1] at hpos1 hcp1
  rw [hred2] at hpos2 hcp1
  rw [hred3] at hcp2
  have hmod1 : (n / r) % 1 = 0 := Nat.mod_one _
  have hmod1' : (n / r + 1) % 1 = 0 := Nat.mod_one _
  simp only [hg1, Nat.reduceAdd, hmod1, hmod1', Nat.sub_zero, Nat.div_one, one_mul, zero_mul,
    add_zero, pow_one, pow_zero, mul_one] at hpos1 hpos2 hcp1 hcp2
  refine ⟨hpos1, hpos2, ?_⟩
  have hsplit := charpoly_toeplitzG_gcd_split n r 1 1 (by omega)
  simp only [toeplitzG_def, mul_one] at hsplit
  rw [hsplit, hcp1, hcp2]
  set q₁ : Polynomial ℂ :=
    (Matrix.toeplitzTwoOffDiagReducedMatrix (n / r) 1 1).charpoly.map (algebraMap ℤ ℂ)
  set q₂ : Polynomial ℂ :=
    (Matrix.toeplitzTwoOffDiagReducedMatrix (n / r + 1) 1 1).charpoly.map (algebraMap ℤ ℂ)
  calc (Polynomial.X ^ ((n / r) % 2) * q₁.comp (Polynomial.X ^ 2)) ^ (r - n % r) *
        (Polynomial.X ^ ((n / r + 1) % 2) * q₂.comp (Polynomial.X ^ 2)) ^ (n % r)
      = (Polynomial.X ^ ((n / r) % 2 * (r - n % r)) *
          (q₁.comp (Polynomial.X ^ 2)) ^ (r - n % r)) *
        (Polynomial.X ^ (((n / r + 1) % 2) * (n % r)) *
          (q₂.comp (Polynomial.X ^ 2)) ^ (n % r)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ = Polynomial.X ^ ((r - n % r) * ((n / r) % 2) + n % r * ((n / r + 1) % 2)) *
          (q₁.comp (Polynomial.X ^ 2)) ^ (r - n % r) *
          (q₂.comp (Polynomial.X ^ 2)) ^ (n % r) := by
          rw [pow_add]
          ring

end SymmetricallySparse

/-! ### 2. Erratum 1 (`main.tex:175, 281`): `k = 0` Lower Union Index -/

section Erratum1UnionIndex

private def red6List : List (List ℤ) := [[1, 2], [1, 3]]
private def red7List : List (List ℤ) := [[2, 3], [1, 3]]

private def g6List : List (List ℤ) :=
  (List.range 6).map fun i ↦
    (List.range 6).map fun j ↦
      if (i : ℤ) - j = 1 then 1 else if (i : ℤ) - j = -2 then 1 else 0

private def g7List : List (List ℤ) :=
  (List.range 7).map fun i ↦
    (List.range 7).map fun j ↦
      if (i : ℤ) - j = 1 then 1 else if (i : ℤ) - j = -2 then 1 else 0

private lemma redB_6_1_2_eq :
    reducedBMatrix 6 1 2 = (listToMatrix 2 red6List).reindex (finCongr rfl) (finCongr rfl) := by
  have hneg : ¬(2 < 6 % (1 + 2) ∧ 0 < 1 + 2) := by omega
  ext i j
  rw [reducedBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩), Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm : Matrix.toeplitzTwoOffDiagM 1 2 ⟨6 % (1 + 2), by omega⟩ 0 = 1 :=
    Matrix.toeplitzTwoOffDiagM_zero 1 2 (by omega) 0
  have hp : Matrix.toeplitzTwoOffDiagP 1 2 ⟨6 % (1 + 2), by omega⟩ 0 = 2 := by
    rw [Matrix.toeplitzTwoOffDiagP_zero 1 2 (by omega) 0]
    exact by
      have h0 : Matrix.toeplitzTwoOffDiagPerm 1 2 0 = 0 := Subsingleton.elim _ _
      rw [h0]
      decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm, hp, Int.reduceToNat, Nat.reduceAdd, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega)]
  have hmat :
      (Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
        Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 1 (R := ℤ)) ^ 2 =
      listToMatrix 2 red6List := by
    ext a b
    rw [pow_two]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toeplitz_apply,
        Matrix.shiftBinomialCoeff_def, listToMatrix_apply, red6List]
  change ((Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
      Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 1 (R := ℤ)) ^ 2)
      ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩ =
    ((listToMatrix 2 red6List).reindex (finCongr rfl) (finCongr rfl)) i j
  rw [hmat]
  rfl

private lemma redB_7_1_2_eq :
    reducedBMatrix 7 1 2 = (listToMatrix 2 red7List).reindex (finCongr rfl) (finCongr rfl) := by
  have hneg : ¬(2 < 7 % (1 + 2) ∧ 0 < 1 + 2) := by omega
  ext i j
  rw [reducedBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩), Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hperm : Matrix.toeplitzTwoOffDiagPerm 1 2 0 = 0 := Subsingleton.elim _ _
  have hm : Matrix.toeplitzTwoOffDiagM 1 2 ⟨7 % (1 + 2), by omega⟩ 0 = 2 := by
    rw [show (⟨7 % (1 + 2), by omega⟩ : Fin 3) = ⟨0 + 1, by omega⟩ from Fin.ext rfl]
    rw [Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero, hperm]
    decide
  have hp : Matrix.toeplitzTwoOffDiagP 1 2 ⟨7 % (1 + 2), by omega⟩ 0 = 1 := by
    rw [show (⟨7 % (1 + 2), by omega⟩ : Fin 3) = ⟨0 + 1, by omega⟩ from Fin.ext rfl]
    rw [Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero, hperm]
    decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm, hp, Int.reduceToNat, Nat.reduceAdd, pow_one, List.prod_cons, List.prod_nil,
    Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega)]
  have hmat :
      (Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 2 (R := ℤ)))ᵀ *
        Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 1 (R := ℤ)) =
      listToMatrix 2 red7List := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toeplitz_apply,
        Matrix.shiftBinomialCoeff_def, listToMatrix_apply, red7List]
  change ((Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 2 (R := ℤ)))ᵀ *
      Matrix.toeplitz 2 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))
      ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩ =
    ((listToMatrix 2 red7List).reindex (finCongr rfl) (finCongr rfl)) i j
  rw [hmat]
  rfl

private lemma g6_eq : toeplitzGInt 6 1 2 = listToMatrix 6 g6List := by
  ext i j
  rw [toeplitzGInt_def, Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, listToMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma g7_eq : toeplitzGInt 7 1 2 = listToMatrix 7 g7List := by
  ext i j
  rw [toeplitzGInt_def, Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, listToMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma charpoly_eq_of_dim_eq {n m : ℕ} (h : n = m) (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin m) ℤ)
    (hAB : ∀ (i j : Fin n), A i j = B ⟨i.1, h ▸ i.isLt⟩ ⟨j.1, h ▸ j.isLt⟩) :
    A.charpoly = B.charpoly := by
  subst h
  congr 1
  ext i j
  exact hAB i j

private lemma charpoly_redB_6_1_2 :
    (reducedBMatrix 6 1 2).charpoly.map (algebraMap ℤ ℂ) =
      Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by
  have hcp : (reducedBMatrix 6 1 2).charpoly = (listToMatrix 2 red6List).charpoly :=
    charpoly_eq_of_dim_eq (rfl : nSigma 6 1 2 = 2) _ (listToMatrix 2 red6List)
      fun i j ↦ congrFun (congrFun redB_6_1_2_eq i) j
  rw [hcp, charpoly_eq_intPolyOfList_of_newton (listToMatrix 2 red6List) red6List [1, -4, 1] rfl
    (by decide)]
  simp [intPolyOfList_cons, intPolyOfList_nil]
  ring

private lemma charpoly_redB_7_1_2 :
    (reducedBMatrix 7 1 2).charpoly.map (algebraMap ℤ ℂ) =
      Polynomial.X ^ 2 - 5 * Polynomial.X + 3 := by
  have hcp : (reducedBMatrix 7 1 2).charpoly = (listToMatrix 2 red7List).charpoly :=
    charpoly_eq_of_dim_eq (rfl : nSigma 7 1 2 = 2) _ (listToMatrix 2 red7List)
      fun i j ↦ congrFun (congrFun redB_7_1_2_eq i) j
  rw [hcp, charpoly_eq_intPolyOfList_of_newton (listToMatrix 2 red7List) red7List [3, -5, 1] rfl
    (by decide)]
  simp [intPolyOfList_cons, intPolyOfList_nil]
  ring

private lemma charpoly_toeplitzG_6_1_2 :
    (toeplitzG 6 1 2).charpoly =
      ((reducedBMatrix 6 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3) := by
  rw [charpoly_toeplitzG_eq_map, charpoly_redB_6_1_2]
  have hint : (toeplitzGInt 6 1 2).charpoly = intPolyOfList [1, 0, 0, -4, 0, 0, 1] :=
    charpoly_eq_intPolyOfList_of_newton _ g6List [1, 0, 0, -4, 0, 0, 1] g6_eq (by decide)
  rw [hint]
  simp [intPolyOfList_cons, intPolyOfList_nil, Polynomial.pow_comp]
  ring

private lemma charpoly_toeplitzG_7_1_2 :
    (toeplitzG 7 1 2).charpoly =
      Polynomial.X *
        ((reducedBMatrix 7 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3) := by
  rw [charpoly_toeplitzG_eq_map, charpoly_redB_7_1_2]
  have hint : (toeplitzGInt 7 1 2).charpoly = intPolyOfList [0, 3, 0, 0, -5, 0, 0, 1] :=
    charpoly_eq_intPolyOfList_of_newton _ g7List [0, 3, 0, 0, -5, 0, 0, 1] g7_eq (by decide)
  rw [hint]
  simp [intPolyOfList_cons, intPolyOfList_nil, Polynomial.pow_comp]
  ring

/-- Literal characteristic-polynomial product obtained by reading the `k = 0..γ - β_γ` and
`k = 0..β_γ` union formulas in `main.tex:175, 281` at `(n, r, s) = (12, 2, 4)` (`γ = 2, β_γ = 0,
ω = 3, n_γ = 6, r_γ = 1, s_γ = 2`). -/
def errata12LiteralUnionCharpoly : Polynomial ℂ :=
  let γ := gammaParam 2 4
  let ω := omegaParam 2 4
  let βγ := betaGamma 12 2 4
  let nγ := nGamma 12 2 4
  let rγ := rGamma 2 4
  let sγ := sGamma 2 4
  let q₁ : Polynomial ℂ := (reducedBMatrix nγ rγ sγ).charpoly.map (algebraMap ℤ ℂ)
  let q₂ : Polynomial ℂ := (reducedBMatrix (nγ + 1) rγ sγ).charpoly.map (algebraMap ℤ ℂ)
  (∏ _k : Fin (γ - βγ + 1), q₁.comp (Polynomial.X ^ ω)) *
    (∏ _k : Fin (βγ + 1), q₂.comp (Polynomial.X ^ ω))

/-- **Erratum 1 (`main.tex:175, 281`)**: the lower union index `k = 0` in Conjecture 1 and
`\ref{sec:main:constructposreal}` introduces one extra copy of each block, failing at
`(n, r, s) = (12, 2, 4)`:

1. The literal `k = 0` product `errata12LiteralUnionCharpoly` has `natDegree = 24 ≠ 12`.
2. Even as a pure set union (ignoring multiplicity), because `β_γ = 0`, the second literal union
   `⋃_{k=0}^{0} λ_+(T_7(g_{1,2}))` is nonempty and contains a genuine positive eigenvalue `x₀ > 0`
   whose cube `x₀^3` is a root of `q₂(X) = X^2 - 5 X + 3`, yet NO root of `q₂(X^3)` is a root of
   `charpoly(T_{12}(g_{2,4})) = (q₁(X^3))^2`.
3. Sharp repair: using exact multiplicities `γ - β_γ` and `β_γ` (`k = 1..γ - β_γ` and
   `k = 1..β_γ`, matching `main.tex:274, 276, 615-620`) reproduces `(toeplitzG 12 2 4).charpoly`
   identically. -/
theorem errata_union_lower_index_mismatch :
    let γ := gammaParam 2 4
    let ω := omegaParam 2 4
    let βγ := betaGamma 12 2 4
    let nγ := nGamma 12 2 4
    let rγ := rGamma 2 4
    let sγ := sGamma 2 4
    let q₁ : Polynomial ℂ := (reducedBMatrix nγ rγ sγ).charpoly.map (algebraMap ℤ ℂ)
    let q₂ : Polynomial ℂ := (reducedBMatrix (nγ + 1) rγ sγ).charpoly.map (algebraMap ℤ ℂ)
    (toeplitzG 12 2 4).charpoly.natDegree = 12 ∧
      errata12LiteralUnionCharpoly.natDegree = 24 ∧
      (toeplitzG 12 2 4).charpoly ≠ errata12LiteralUnionCharpoly ∧
      (∃ x₀ : ℝ, 0 < x₀ ∧ (toeplitzG 7 1 2).charpoly.IsRoot (x₀ : ℂ) ∧
        q₂.IsRoot ((x₀ : ℂ) ^ 3)) ∧
      (∀ z : ℂ, q₂.IsRoot (z ^ 3) → ¬ (toeplitzG 12 2 4).charpoly.IsRoot z) ∧
      (toeplitzG 12 2 4).charpoly =
        (∏ _k : Fin (γ - βγ), q₁.comp (Polynomial.X ^ ω)) *
          (∏ _k : Fin βγ, q₂.comp (Polynomial.X ^ ω)) := by
  dsimp only
  have hγ : gammaParam 2 4 = 2 := by decide
  have hω : omegaParam 2 4 = 3 := by decide
  have hβ : betaGamma 12 2 4 = 0 := by decide
  have hn : nGamma 12 2 4 = 6 := by decide
  have hr : rGamma 2 4 = 1 := by decide
  have hs : sGamma 2 4 = 2 := by decide
  have hsplit : (toeplitzG 12 2 4).charpoly =
      ((reducedBMatrix 6 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3) ^ 2 := by
    have h0 := charpoly_toeplitzG_gcd_split 12 2 1 2 (by omega)
    norm_num at h0
    rw [h0, charpoly_toeplitzG_6_1_2]
  have h12form :
      (toeplitzG 12 2 4).charpoly = (Polynomial.X ^ 6 - 4 * Polynomial.X ^ 3 + 1) ^ 2 := by
    rw [hsplit, charpoly_redB_6_1_2]
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hq1_deg :
      ((Polynomial.X : Polynomial ℂ) ^ 6 - 4 * Polynomial.X ^ 3 + 1).natDegree = 6 := by
    have hcoeff :
        ((Polynomial.X : Polynomial ℂ) ^ 6 - 4 * Polynomial.X ^ 3 + 1) =
          Polynomial.X ^ 6 + (-4 * Polynomial.X ^ 3 + 1) := by ring
    have hlt : ((-4 : Polynomial ℂ) * Polynomial.X ^ 3 + 1).natDegree < 6 := by
      calc ((-4 : Polynomial ℂ) * Polynomial.X ^ 3 + 1).natDegree
          ≤ max ((-4 : Polynomial ℂ) * Polynomial.X ^ 3).natDegree (1 : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 3 0 := by
            gcongr
            · rw [neg_mul, Polynomial.natDegree_neg,
                show (4 : Polynomial ℂ) = Polynomial.C 4 from rfl]
              exact (Polynomial.natDegree_C_mul_le (4 : ℂ) (Polynomial.X ^ 3)).trans
                (le_of_eq (Polynomial.natDegree_X_pow 3))
            · simp
        _ < 6 := by omega
    rw [hcoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hlt), Polynomial.natDegree_X_pow]
  have h12deg : (toeplitzG 12 2 4).charpoly.natDegree = 12 := by
    rw [h12form]
    have hne : ((Polynomial.X : Polynomial ℂ) ^ 6 - 4 * Polynomial.X ^ 3 + 1) ≠ 0 := by
      intro hz
      have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hz
      simp at h0
    rw [Polynomial.natDegree_pow' (by simp [hne]), hq1_deg]
  have hq1_def : (reducedBMatrix (nGamma 12 2 4) (rGamma 2 4) (sGamma 2 4)).charpoly =
      (reducedBMatrix 6 1 2).charpoly := rfl
  have hq2_def : (reducedBMatrix (nGamma 12 2 4 + 1) (rGamma 2 4) (sGamma 2 4)).charpoly =
      (reducedBMatrix 7 1 2).charpoly := rfl
  have hlit_form :
      errata12LiteralUnionCharpoly =
        (Polynomial.X ^ 6 - 4 * Polynomial.X ^ 3 + 1) ^ 3 *
          (Polynomial.X ^ 6 - 5 * Polynomial.X ^ 3 + 3) := by
    simp only [errata12LiteralUnionCharpoly, hγ, hω, hβ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hq1_def, hq2_def, charpoly_redB_6_1_2, charpoly_redB_7_1_2]
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hq2_deg :
      ((Polynomial.X : Polynomial ℂ) ^ 6 - 5 * Polynomial.X ^ 3 + 3).natDegree = 6 := by
    have hcoeff :
        ((Polynomial.X : Polynomial ℂ) ^ 6 - 5 * Polynomial.X ^ 3 + 3) =
          Polynomial.X ^ 6 + (-5 * Polynomial.X ^ 3 + 3) := by ring
    have hlt : ((-5 : Polynomial ℂ) * Polynomial.X ^ 3 + 3).natDegree < 6 := by
      calc ((-5 : Polynomial ℂ) * Polynomial.X ^ 3 + 3).natDegree
          ≤ max ((-5 : Polynomial ℂ) * Polynomial.X ^ 3).natDegree (3 : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 3 0 := by
            gcongr
            · rw [neg_mul, Polynomial.natDegree_neg,
                show (5 : Polynomial ℂ) = Polynomial.C 5 from rfl]
              exact (Polynomial.natDegree_C_mul_le (5 : ℂ) (Polynomial.X ^ 3)).trans
                (le_of_eq (Polynomial.natDegree_X_pow 3))
            · simp
        _ < 6 := by omega
    rw [hcoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hlt), Polynomial.natDegree_X_pow]
  have hlit_deg : errata12LiteralUnionCharpoly.natDegree = 24 := by
    rw [hlit_form]
    have hne1 : ((Polynomial.X : Polynomial ℂ) ^ 6 - 4 * Polynomial.X ^ 3 + 1) ≠ 0 := by
      intro hz; have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hz; simp at h0
    have hne2 : ((Polynomial.X : Polynomial ℂ) ^ 6 - 5 * Polynomial.X ^ 3 + 3) ≠ 0 := by
      intro hz; have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hz; simp at h0
    rw [Polynomial.natDegree_mul (pow_ne_zero 3 hne1) hne2,
      Polynomial.natDegree_pow' (by simp [hne1]), hq1_deg, hq2_deg]
  have hne_poly : (toeplitzG 12 2 4).charpoly ≠ errata12LiteralUnionCharpoly := by
    intro h
    have hdeg := congrArg Polynomial.natDegree h
    omega
  have hex_root : ∃ x₀ : ℝ, 0 < x₀ ∧ (toeplitzG 7 1 2).charpoly.IsRoot (x₀ : ℂ) ∧
      ((reducedBMatrix (nGamma 12 2 4 + 1) (rGamma 2 4) (sGamma 2 4)).charpoly.map
        (algebraMap ℤ ℂ)).IsRoot ((x₀ : ℂ) ^ 3) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ 2 - 5 * u + 3) (Set.Icc 4 5) := by fun_prop
    have h4 : (4 : ℝ) ^ 2 - 5 * 4 + 3 ≤ 0 := by norm_num
    have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ 2 - 5 * 5 + 3 := by norm_num
    have hivt := intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5) hcont
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hivt ⟨h4, h5⟩
    dsimp only at hu₀_eq
    have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (by norm_num) hu₀_mem.1
    let x₀ : ℝ := u₀ ^ ((1 : ℝ) / 3)
    have hcube : (x₀ : ℂ) ^ 3 = (u₀ : ℂ) := by
      rw [← Complex.ofReal_pow]
      congr 1
      dsimp only [x₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu₀_pos)]
      norm_num
    have hC : (u₀ : ℂ) ^ 2 - 5 * (u₀ : ℂ) + 3 = 0 := by exact_mod_cast hu₀_eq
    refine ⟨x₀, Real.rpow_pos_of_pos hu₀_pos _, ?_, ?_⟩
    · rw [charpoly_toeplitzG_7_1_2, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, charpoly_redB_7_1_2]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, hcube]
      linear_combination (x₀ : ℂ) * hC
    · rw [hq2_def, charpoly_redB_7_1_2, Polynomial.IsRoot]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, hcube]
      exact hC
  have hdisjoint : ∀ z : ℂ,
      ((reducedBMatrix (nGamma 12 2 4 + 1) (rGamma 2 4) (sGamma 2 4)).charpoly.map
        (algebraMap ℤ ℂ)).IsRoot (z ^ 3) →
      ¬ (toeplitzG 12 2 4).charpoly.IsRoot z := by
    intro z hz h12
    rw [hq2_def, charpoly_redB_7_1_2, Polynomial.IsRoot] at hz
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X] at hz
    rw [h12form, Polynomial.IsRoot, Polynomial.eval_pow, pow_eq_zero_iff (by norm_num)] at h12
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at h12
    have hpow6 : (z ^ 3) ^ 2 = z ^ 6 := by ring
    have hz1 : z ^ 6 - 5 * z ^ 3 + 3 = 0 := by linear_combination hz
    have hz2 : z ^ 6 - 4 * z ^ 3 + 1 = 0 := by linear_combination h12
    have hz3 : z ^ 3 = 2 := by linear_combination hz2 - hz1
    have hcontra : (2 : ℂ) ^ 2 - 4 * 2 + 1 = 0 := by
      calc (2 : ℂ) ^ 2 - 4 * 2 + 1 = (z ^ 3) ^ 2 - 4 * (z ^ 3) + 1 := by rw [hz3]
        _ = z ^ 6 - 4 * z ^ 3 + 1 := by ring
        _ = 0 := hz2
    norm_num at hcontra
  have hrepair : (toeplitzG 12 2 4).charpoly =
      (∏ _k : Fin (gammaParam 2 4 - betaGamma 12 2 4),
        ((reducedBMatrix (nGamma 12 2 4) (rGamma 2 4) (sGamma 2 4)).charpoly.map
          (algebraMap ℤ ℂ)).comp (Polynomial.X ^ omegaParam 2 4)) *
      (∏ _k : Fin (betaGamma 12 2 4),
        ((reducedBMatrix (nGamma 12 2 4 + 1) (rGamma 2 4) (sGamma 2 4)).charpoly.map
          (algebraMap ℤ ℂ)).comp (Polynomial.X ^ omegaParam 2 4)) := by
    simp only [hγ, hω, hβ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.sub_zero, pow_zero, mul_one]
    exact hsplit
  exact ⟨h12deg, hlit_deg, hne_poly, hex_root, hdisjoint, hrepair⟩

end Erratum1UnionIndex

/-! ### 3. Erratum 2 (`main.tex:824, 826`): Misplaced Transpose in Inverse Factors -/

section Erratum2TransposeTypo

/-- Left-right inverse identity `T_m(e^{-i θ} c(θ)) · upperBidiagInv m = 1` over `ℤ`. -/
theorem toeplitz_shiftBinomial_one_mul_upperBidiagInv (m : ℕ) :
    Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) * Matrix.upperBidiagInv m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ k : Fin m,
      Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) i k * Matrix.upperBidiagInv m k j =
        (if k = i then Matrix.upperBidiagInv m i j else 0) +
          (if k.1 = i.1 + 1 then Matrix.upperBidiagInv m k j else 0) := by
    intro k
    rw [Matrix.toeplitz_apply]
    by_cases hki : k = i
    · subst hki
      simp
    · by_cases hk1 : k.1 = i.1 + 1
      · have hsb : Matrix.shiftBinomialCoeff 1 (R := ℤ) ((i : ℤ) - k) = 1 := by
          rw [Matrix.shiftBinomialCoeff_def]
          split_ifs with h
          · have h0 : ((i : ℤ) - k + 1).toNat = 0 := by omega
            rw [h0]; rfl
          · omega
        rw [hsb, one_mul, ite_eq_right hki, ite_eq_left hk1, zero_add]
      · have hsb : Matrix.shiftBinomialCoeff 1 (R := ℤ) ((i : ℤ) - k) = 0 := by
          rw [Matrix.shiftBinomialCoeff_def]
          split_ifs with h
          · omega
          · rfl
        rw [hsb, zero_mul, ite_eq_right hki, ite_eq_right hk1, add_zero]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hi1 : i.1 + 1 < m
  · have hsingle :
        ∑ k : Fin m, (if k.1 = i.1 + 1 then Matrix.upperBidiagInv m k j else 0) =
          Matrix.upperBidiagInv m ⟨i.1 + 1, hi1⟩ j := by
      rw [Finset.sum_eq_single (⟨i.1 + 1, hi1⟩ : Fin m)]
      · simp
      · intro k _ hkne
        have hval : k.1 ≠ i.1 + 1 := fun h ↦ hkne (Fin.ext h)
        simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsingle, Matrix.upperBidiagInv_apply, Matrix.upperBidiagInv_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬i.1 + 1 ≤ i.1 := by omega
      simp [hnot]
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      by_cases hlt : i.1 < j.1
      · have h1 : i.1 ≤ j.1 := by omega
        have h2 : i.1 + 1 ≤ j.1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hdiff : j.1 - i.1 = (j.1 - (i.1 + 1)) + 1 := by omega
        rw [hdiff, pow_succ, ite_eq_right hij]
        ring
      · have h1 : ¬i.1 ≤ j.1 := by omega
        have h2 : ¬i.1 + 1 ≤ j.1 := by omega
        simp [hij, h1, h2]
  · have hzero : ∑ k : Fin m, (if k.1 = i.1 + 1 then Matrix.upperBidiagInv m k j else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : k.1 < m := k.isLt
        have hne : k.1 ≠ i.1 + 1 := by omega
        simp [hne]
    rw [hzero, add_zero, Matrix.upperBidiagInv_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have h1 : ¬i.1 ≤ j.1 := by
        have hi := i.isLt; have hj := j.isLt; have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; omega
      simp [hij, h1]

/-- Two-sided inverse identity `upperBidiagInv m · T_m(e^{-i θ} c(θ)) = 1` over `ℤ`. -/
theorem upperBidiagInv_mul_toeplitz_shiftBinomial_one (m : ℕ) :
    Matrix.upperBidiagInv m * Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ k : Fin m,
      Matrix.upperBidiagInv m i k * Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) k j =
        (if k = j then Matrix.upperBidiagInv m i j else 0) +
          (if k.1 + 1 = j.1 then Matrix.upperBidiagInv m i k else 0) := by
    intro k
    rw [Matrix.toeplitz_apply]
    by_cases hkj : k = j
    · subst hkj
      simp
    · by_cases hk1 : k.1 + 1 = j.1
      · have hsb : Matrix.shiftBinomialCoeff 1 (R := ℤ) ((k : ℤ) - j) = 1 := by
          rw [Matrix.shiftBinomialCoeff_def]
          split_ifs with h
          · have h0 : ((k : ℤ) - j + 1).toNat = 0 := by omega
            rw [h0]; rfl
          · omega
        rw [hsb, mul_one, ite_eq_right hkj, ite_eq_left hk1, zero_add]
      · have hsb : Matrix.shiftBinomialCoeff 1 (R := ℤ) ((k : ℤ) - j) = 0 := by
          rw [Matrix.shiftBinomialCoeff_def]
          split_ifs with h
          · omega
          · rfl
        rw [hsb, mul_zero, ite_eq_right hkj, ite_eq_right hk1, add_zero]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hj1 : 1 ≤ j.1
  · have hklt : j.1 - 1 < m := by have hj := j.isLt; omega
    have hsingle :
        ∑ k : Fin m, (if k.1 + 1 = j.1 then Matrix.upperBidiagInv m i k else 0) =
          Matrix.upperBidiagInv m i ⟨j.1 - 1, hklt⟩ := by
      rw [Finset.sum_eq_single (⟨j.1 - 1, hklt⟩ : Fin m)]
      · simp [Nat.sub_add_cancel hj1]
      · intro k _ hkne
        have hval : k.1 + 1 ≠ j.1 := fun h ↦ hkne (Fin.ext (by dsimp; omega))
        simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsingle, Matrix.upperBidiagInv_apply, Matrix.upperBidiagInv_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬i.1 ≤ i.1 - 1 := by omega
      simp [hnot]
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      by_cases hlt : i.1 < j.1
      · have h1 : i.1 ≤ j.1 := by omega
        have h2 : i.1 ≤ j.1 - 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hdiff : j.1 - i.1 = (j.1 - 1 - i.1) + 1 := by omega
        rw [hdiff, pow_succ, ite_eq_right hij]
        ring
      · have h1 : ¬i.1 ≤ j.1 := by omega
        have h2 : ¬i.1 ≤ j.1 - 1 := by omega
        simp [hij, h1, h2]
  · have hj0 : j.1 = 0 := by omega
    have hzero : ∑ k : Fin m, (if k.1 + 1 = j.1 then Matrix.upperBidiagInv m i k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hne : k.1 + 1 ≠ j.1 := by omega
        simp [hne]
    rw [hzero, add_zero, Matrix.upperBidiagInv_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      have h1 : ¬i.1 ≤ j.1 := by omega
      simp [hij, h1]

/-- Literal right-hand side displayed for `B_{10}^{87,3,5} - R_{10}^{87,3,5}` in
`main.tex:823-827`, where the two inverse factors carry an erroneous transpose
`(T_{10}^ᵀ(e^{-i θ} c(θ)))⁻¹ = (upperBidiagInv 10)ᵀ`. -/
def errata87DisplayedRHS : Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 3 (R := ℤ)))ᵀ *
    (Matrix.upperBidiagInv 10)ᵀ *
    (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 4 (R := ℤ)))ᵀ *
    (Matrix.upperBidiagInv 10)ᵀ *
    (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 3 (R := ℤ)))ᵀ

/-- Corrected factor product for `B_{10}^{87,3,5} - R_{10}^{87,3,5}` using untransposed
`(T_{10}(e^{-i θ} c(θ)))⁻¹ = upperBidiagInv 10`, matching `\eqref{eq:realEigMatCode}`,
`main.tex:805`, and Appendix A (`main.tex:1096`). -/
def errata87CorrectedProduct : Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 3 (R := ℤ)))ᵀ *
    Matrix.upperBidiagInv 10 *
    (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 4 (R := ℤ)))ᵀ *
    Matrix.upperBidiagInv 10 *
    (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 3 (R := ℤ)))ᵀ

/-- Explicit `10 × 10` matrix printed on the right-hand side of `B_{10}^{87,3,5} - R_{10}^{87,3,5}`
at `main.tex:830-842`. -/
def errata87DisplayedMatrix : Matrix (Fin 10) (Fin 10) ℤ :=
  !![43, 65, 55, 28, 8, 1, 0, 0, -1, -6;
     27, 56, 70, 56, 28, 8, 1, 0, 0, -1;
     8, 28, 56, 70, 56, 28, 8, 1, 0, 0;
     1, 8, 28, 56, 70, 56, 28, 8, 1, 0;
     0, 1, 8, 28, 56, 70, 56, 28, 8, 1;
     0, 0, 1, 8, 28, 56, 70, 56, 28, 8;
     0, 0, 0, 1, 8, 28, 56, 70, 56, 28;
     0, 0, 0, 0, 1, 8, 28, 56, 70, 55;
     0, 0, 0, 0, 0, 1, 8, 28, 56, 65;
     0, 0, 0, 0, 0, 0, 1, 8, 27, 43]

private def listInv10 : List (List ℤ) :=
  [[1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
   [0, 1, -1, 1, -1, 1, -1, 1, -1, 1],
   [0, 0, 1, -1, 1, -1, 1, -1, 1, -1],
   [0, 0, 0, 1, -1, 1, -1, 1, -1, 1],
   [0, 0, 0, 0, 1, -1, 1, -1, 1, -1],
   [0, 0, 0, 0, 0, 1, -1, 1, -1, 1],
   [0, 0, 0, 0, 0, 0, 1, -1, 1, -1],
   [0, 0, 0, 0, 0, 0, 0, 1, -1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def listInv10T : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
   [-1, 1, -1, 1, 0, 0, 0, 0, 0, 0],
   [1, -1, 1, -1, 1, 0, 0, 0, 0, 0],
   [-1, 1, -1, 1, -1, 1, 0, 0, 0, 0],
   [1, -1, 1, -1, 1, -1, 1, 0, 0, 0],
   [-1, 1, -1, 1, -1, 1, -1, 1, 0, 0],
   [1, -1, 1, -1, 1, -1, 1, -1, 1, 0],
   [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1]]

private def listShiftBinom10T (d : ℕ) : List (List ℤ) :=
  List.ofFn fun i : Fin 10 ↦
    List.ofFn fun j : Fin 10 ↦
      if -1 ≤ (j.1 : ℤ) - i.1 ∧ (j.1 : ℤ) - i.1 < (d : ℤ) then
        (Nat.choose d ((j.1 : ℤ) - i.1 + 1).toNat : ℤ)
      else 0

private def listSB3Lit : List (List ℤ) :=
  [[3, 3, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 3, 3, 1, 0, 0, 0, 0, 0, 0],
   [0, 1, 3, 3, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, 3, 3, 1, 0, 0, 0, 0],
   [0, 0, 0, 1, 3, 3, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 3, 3, 1, 0, 0],
   [0, 0, 0, 0, 0, 1, 3, 3, 1, 0],
   [0, 0, 0, 0, 0, 0, 1, 3, 3, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 3, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 3]]

private def listSB4Lit : List (List ℤ) :=
  [[4, 6, 4, 1, 0, 0, 0, 0, 0, 0],
   [1, 4, 6, 4, 1, 0, 0, 0, 0, 0],
   [0, 1, 4, 6, 4, 1, 0, 0, 0, 0],
   [0, 0, 1, 4, 6, 4, 1, 0, 0, 0],
   [0, 0, 0, 1, 4, 6, 4, 1, 0, 0],
   [0, 0, 0, 0, 1, 4, 6, 4, 1, 0],
   [0, 0, 0, 0, 0, 1, 4, 6, 4, 1],
   [0, 0, 0, 0, 0, 0, 1, 4, 6, 4],
   [0, 0, 0, 0, 0, 0, 0, 1, 4, 6],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 4]]

private def litStep1 : List (List ℤ) :=
  [[1, 2, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 2, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 2, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 2, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 2, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 2, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 2, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 2, 1],
   [-1, 1, -1, 1, -1, 1, -1, 1, 0, 3],
   [-2, 2, -2, 2, -2, 2, -2, 2, -2, 3]]

private def litStep2 : List (List ℤ) :=
  [[6, 15, 20, 15, 6, 1, 0, 0, 0, 0],
   [1, 6, 15, 20, 15, 6, 1, 0, 0, 0],
   [0, 1, 6, 15, 20, 15, 6, 1, 0, 0],
   [0, 0, 1, 6, 15, 20, 15, 6, 1, 0],
   [0, 0, 0, 1, 6, 15, 20, 15, 6, 1],
   [0, 0, 0, 0, 1, 6, 15, 20, 15, 6],
   [0, 0, 0, 0, 0, 1, 6, 15, 20, 15],
   [0, 0, 0, 0, 0, 0, 1, 6, 15, 20],
   [-3, -3, -1, 0, 0, 0, 0, 1, 6, 15],
   [-6, -6, -2, 0, 0, 0, 0, 0, 1, 6]]

private def litStep3 : List (List ℤ) :=
  [[1, 5, 10, 10, 5, 1, 0, 0, 0, 0],
   [0, 1, 5, 10, 10, 5, 1, 0, 0, 0],
   [0, 0, 1, 5, 10, 10, 5, 1, 0, 0],
   [0, 0, 0, 1, 5, 10, 10, 5, 1, 0],
   [0, 0, 0, 0, 1, 5, 10, 10, 5, 1],
   [-1, 1, -1, 1, -1, 2, 4, 11, 9, 6],
   [-5, 5, -5, 5, -5, 5, -4, 10, 5, 15],
   [-10, 10, -10, 10, -10, 10, -10, 11, -5, 20],
   [-11, 8, -11, 10, -10, 10, -10, 10, -9, 15],
   [-7, 1, -7, 5, -5, 5, -5, 5, -5, 6]]

private def litStep4 : List (List ℤ) :=
  [[8, 28, 56, 70, 56, 28, 8, 1, 0, 0],
   [1, 8, 28, 56, 70, 56, 28, 8, 1, 0],
   [0, 1, 8, 28, 56, 70, 56, 28, 8, 1],
   [0, 0, 1, 8, 28, 56, 70, 56, 28, 8],
   [0, 0, 0, 1, 8, 28, 56, 70, 56, 28],
   [-2, -1, 0, 0, 1, 8, 28, 56, 70, 56],
   [-10, -5, 0, 0, 0, 1, 8, 28, 56, 70],
   [-20, -10, 0, 0, 0, 0, 1, 8, 28, 56],
   [-25, -20, -10, -5, -1, 0, 0, 1, 8, 28],
   [-20, -25, -20, -10, -2, 0, 0, 0, 1, 8]]

private def corrStep1 : List (List ℤ) :=
  [[3, 0, 1, -1, 1, -1, 1, -1, 1, -1],
   [1, 2, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 2, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 2, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 2, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 2, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 2, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 2, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 2]]

private def corrStep2 : List (List ℤ) :=
  [[12, 19, 15, 6, 1, 0, 0, 0, 0, -1],
   [6, 15, 20, 15, 6, 1, 0, 0, 0, 0],
   [1, 6, 15, 20, 15, 6, 1, 0, 0, 0],
   [0, 1, 6, 15, 20, 15, 6, 1, 0, 0],
   [0, 0, 1, 6, 15, 20, 15, 6, 1, 0],
   [0, 0, 0, 1, 6, 15, 20, 15, 6, 1],
   [0, 0, 0, 0, 1, 6, 15, 20, 15, 6],
   [0, 0, 0, 0, 0, 1, 6, 15, 20, 15],
   [0, 0, 0, 0, 0, 0, 1, 6, 15, 20],
   [0, 0, 0, 0, 0, 0, 0, 1, 6, 14]]

private def corrStep3 : List (List ℤ) :=
  [[12, 7, 8, -2, 3, -3, 3, -3, 3, -4],
   [6, 9, 11, 4, 2, -1, 1, -1, 1, -1],
   [1, 5, 10, 10, 5, 1, 0, 0, 0, 0],
   [0, 1, 5, 10, 10, 5, 1, 0, 0, 0],
   [0, 0, 1, 5, 10, 10, 5, 1, 0, 0],
   [0, 0, 0, 1, 5, 10, 10, 5, 1, 0],
   [0, 0, 0, 0, 1, 5, 10, 10, 5, 1],
   [0, 0, 0, 0, 0, 1, 5, 10, 10, 5],
   [0, 0, 0, 0, 0, 0, 1, 5, 10, 10],
   [0, 0, 0, 0, 0, 0, 0, 1, 5, 9]]

private def corrStep4 : List (List ℤ) :=
  [[43, 65, 55, 28, 8, 1, 0, 0, -1, -6],
   [27, 56, 70, 56, 28, 8, 1, 0, 0, -1],
   [8, 28, 56, 70, 56, 28, 8, 1, 0, 0],
   [1, 8, 28, 56, 70, 56, 28, 8, 1, 0],
   [0, 1, 8, 28, 56, 70, 56, 28, 8, 1],
   [0, 0, 1, 8, 28, 56, 70, 56, 28, 8],
   [0, 0, 0, 1, 8, 28, 56, 70, 56, 28],
   [0, 0, 0, 0, 1, 8, 28, 56, 70, 55],
   [0, 0, 0, 0, 0, 1, 8, 28, 56, 65],
   [0, 0, 0, 0, 0, 0, 1, 8, 27, 43]]

private lemma inv10_eq : Matrix.upperBidiagInv 10 = listToMatrix 10 listInv10 := by
  ext i j
  rw [Matrix.upperBidiagInv_apply, listToMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma inv10T_eq : (Matrix.upperBidiagInv 10)ᵀ = listToMatrix 10 listInv10T := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.upperBidiagInv_apply, listToMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma shiftBinom10T_eq (d : ℕ) :
    (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff d (R := ℤ)))ᵀ =
      listToMatrix 10 (listShiftBinom10T d) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.toeplitz_apply, Matrix.shiftBinomialCoeff_def,
    listToMatrix_apply]
  dsimp only [listShiftBinom10T]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, ↓reduceDIte,
    Option.getD_some]

private lemma sb10T3_eq_lit : listShiftBinom10T 3 = listSB3Lit := by decide

private lemma sb10T4_eq_lit : listShiftBinom10T 4 = listSB4Lit := by decide

private lemma rawBMatrix_87_3_5_eq_corrected :
    rawBMatrix 87 3 5 =
      errata87CorrectedProduct.reindex (finCongr rfl) (finCongr rfl) := by
  have hperm0 : Matrix.toeplitzTwoOffDiagPerm 3 5 0 = 1 := by
    rw [Matrix.toeplitzTwoOffDiagPerm_def]; decide
  have hm0 : Matrix.toeplitzTwoOffDiagM 3 5 ⟨87 % (3 + 5), by omega⟩ 0 = 3 := by
    rw [show (⟨87 % (3 + 5), by omega⟩ : Fin 8) = ⟨7, by omega⟩ from Fin.ext rfl]
    simp only [Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero, hperm0]
    decide
  have hm1 :
      Matrix.toeplitzTwoOffDiagM 3 5 ⟨87 % (3 + 5), by omega⟩ (Fin.succ 0) = 4 := by
    rw [show (⟨87 % (3 + 5), by omega⟩ : Fin 8) = ⟨7, by omega⟩ from Fin.ext rfl,
      show (Fin.succ 0 : Fin 3) = ⟨1, by omega⟩ from rfl]
    simp only [Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero]
    decide
  have hm2 :
      Matrix.toeplitzTwoOffDiagM 3 5 ⟨87 % (3 + 5), by omega⟩ (Fin.succ (Fin.succ 0)) = 3 := by
    rw [show (⟨87 % (3 + 5), by omega⟩ : Fin 8) = ⟨7, by omega⟩ from Fin.ext rfl,
      show (Fin.succ (Fin.succ 0) : Fin 3) = ⟨2, by omega⟩ from rfl]
    simp only [Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero]
    decide
  have hp0 : Matrix.toeplitzTwoOffDiagP 3 5 ⟨87 % (3 + 5), by omega⟩ 0 = -1 := by
    rw [show (⟨87 % (3 + 5), by omega⟩ : Fin 8) = ⟨7, by omega⟩ from Fin.ext rfl]
    simp only [Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero, hperm0]
    decide
  have hp1 :
      Matrix.toeplitzTwoOffDiagP 3 5 ⟨87 % (3 + 5), by omega⟩ (Fin.succ 0) = -1 := by
    rw [show (⟨87 % (3 + 5), by omega⟩ : Fin 8) = ⟨7, by omega⟩ from Fin.ext rfl,
      show (Fin.succ 0 : Fin 3) = ⟨1, by omega⟩ from rfl]
    simp only [Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero]
    decide
  have hp2 :
      Matrix.toeplitzTwoOffDiagP 3 5 ⟨87 % (3 + 5), by omega⟩ (Fin.succ (Fin.succ 0)) = 0 := by
    rw [show (⟨87 % (3 + 5), by omega⟩ : Fin 8) = ⟨7, by omega⟩ from Fin.ext rfl,
      show (Fin.succ (Fin.succ 0) : Fin 3) = ⟨2, by omega⟩ from rfl]
    simp only [Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero]
    decide
  ext i j
  rw [rawBMatrix_def, Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  have hneg1 : ¬((0 : ℤ) ≤ -1) := by omega
  have hpos0 : (0 : ℤ) ≤ 0 := by omega
  simp only [Matrix.toeplitzTwoOffDiagFactor_def, hm0, hm1, hm2, hp0, hp1, hp2, hneg1, hpos0,
    ↓reduceIte, Int.reduceNeg, Int.reduceToNat, Nat.reduceAdd, pow_zero, pow_one,
    List.prod_cons, List.prod_nil, Matrix.mul_one]
  have hmSize : (87 - 87 % (3 + 5)) / (3 + 5) = 10 := rfl
  rw [show (errata87CorrectedProduct.reindex (finCongr rfl) (finCongr rfl)) i j =
      errata87CorrectedProduct ⟨i.1, hmSize ▸ i.isLt⟩ ⟨j.1, hmSize ▸ j.isLt⟩ from rfl]
  simp only [errata87CorrectedProduct, Matrix.mul_assoc]
  rfl

private def litProd87List : List (List ℤ) :=
  listMatMul 10
    (listMatMul 10
      (listMatMul 10
        (listMatMul 10 (listShiftBinom10T 3) listInv10T)
        (listShiftBinom10T 4))
      listInv10T)
    (listShiftBinom10T 3)

private def corrProd87List : List (List ℤ) :=
  listMatMul 10
    (listMatMul 10
      (listMatMul 10
        (listMatMul 10 (listShiftBinom10T 3) listInv10)
        (listShiftBinom10T 4))
      listInv10)
    (listShiftBinom10T 3)

private lemma litStep1_eq : listMatMul 10 listSB3Lit listInv10T = litStep1 := by decide
private lemma litStep2_eq : listMatMul 10 litStep1 listSB4Lit = litStep2 := by decide
private lemma litStep3_eq : listMatMul 10 litStep2 listInv10T = litStep3 := by decide
private lemma litStep4_eq : listMatMul 10 litStep3 listSB3Lit = litStep4 := by decide

private lemma litProd87List_eq : litProd87List = litStep4 := by
  rw [litProd87List, sb10T3_eq_lit, sb10T4_eq_lit, litStep1_eq, litStep2_eq, litStep3_eq,
    litStep4_eq]

private lemma corrStep1_eq : listMatMul 10 listSB3Lit listInv10 = corrStep1 := by decide
private lemma corrStep2_eq : listMatMul 10 corrStep1 listSB4Lit = corrStep2 := by decide
private lemma corrStep3_eq : listMatMul 10 corrStep2 listInv10 = corrStep3 := by decide
private lemma corrStep4_eq : listMatMul 10 corrStep3 listSB3Lit = corrStep4 := by decide

private lemma corrProd87List_eq : corrProd87List = corrStep4 := by
  rw [corrProd87List, sb10T3_eq_lit, sb10T4_eq_lit, corrStep1_eq, corrStep2_eq, corrStep3_eq,
    corrStep4_eq]

private lemma listShiftBinom10T_valid (d : ℕ) :
    listRowMatches 10 (listShiftBinom10T d) = true := by
  rw [listRowMatches_iff]
  refine ⟨by dsimp only [listShiftBinom10T]; rw [List.length_ofFn], fun i ↦ ?_⟩
  dsimp only [listShiftBinom10T]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some, List.length_ofFn]

private lemma listInv10_valid : listRowMatches 10 listInv10 = true := by
  decide

private lemma listInv10T_valid : listRowMatches 10 listInv10T = true := by
  decide

private lemma errata87DisplayedRHS_eq_list :
    errata87DisplayedRHS = listToMatrix 10 litProd87List := by
  have h1 := listMatMul_valid (listShiftBinom10T_valid 3) listInv10T_valid
  have h2 := listMatMul_valid h1.1 (listShiftBinom10T_valid 4)
  have h3 := listMatMul_valid h2.1 listInv10T_valid
  have h4 := listMatMul_valid h3.1 (listShiftBinom10T_valid 3)
  rw [errata87DisplayedRHS, litProd87List, h4.2, h3.2, h2.2, h1.2,
    ← shiftBinom10T_eq 3, ← shiftBinom10T_eq 4, ← inv10T_eq]

private lemma errata87CorrectedProduct_eq_list :
    errata87CorrectedProduct = listToMatrix 10 corrProd87List := by
  have h1 := listMatMul_valid (listShiftBinom10T_valid 3) listInv10_valid
  have h2 := listMatMul_valid h1.1 (listShiftBinom10T_valid 4)
  have h3 := listMatMul_valid h2.1 listInv10_valid
  have h4 := listMatMul_valid h3.1 (listShiftBinom10T_valid 3)
  rw [errata87CorrectedProduct, corrProd87List, h4.2, h3.2, h2.2, h1.2,
    ← shiftBinom10T_eq 3, ← shiftBinom10T_eq 4, ← inv10_eq]

/-- **Erratum 2 (`main.tex:824, 826`)**: the two inverse factors printed for
`B_{10}^{87,3,5} - R_{10}^{87,3,5}` write `(T_{n_σ}^ᵀ(e^{-i θ} c(θ)))⁻¹` instead of
`(T_{n_σ}(e^{-i θ} c(θ)))⁻¹`. Because `(upperBidiagInv m)ᵀ` is the exact two-sided inverse of
`(T_m(e^{-i θ} c(θ)))ᵀ`:

1. Evaluating the literal formula `errata87DisplayedRHS` disagrees with the `10 × 10` matrix
   printed at `main.tex:830-842` (e.g. `(1, 0)` is `1 ≠ 27` and `(9, 0)` is `-20 ≠ 0`).
2. Replacing the transposed inverses by untransposed `(T_{10}(e^{-i θ} c(θ)))⁻¹ =
   upperBidiagInv 10` (matching `\eqref{eq:realEigMatCode}` and Appendix A, `main.tex:1096`)
   recovers `rawBMatrix 87 3 5` and matches all entries of `errata87DisplayedMatrix`
   (`main.tex:830-842`). -/
theorem errata_87_transpose_inverse_typo :
    ((Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
        (Matrix.upperBidiagInv 10)ᵀ = 1 ∧
      (Matrix.upperBidiagInv 10)ᵀ *
        (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ = 1) ∧
    (errata87DisplayedRHS ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 ∧
      errata87DisplayedMatrix ⟨1, by decide⟩ ⟨0, by decide⟩ = 27) ∧
    (errata87DisplayedRHS ⟨9, by decide⟩ ⟨0, by decide⟩ = -20 ∧
      errata87DisplayedMatrix ⟨9, by decide⟩ ⟨0, by decide⟩ = 0) ∧
    errata87DisplayedRHS ≠ errata87DisplayedMatrix ∧
    (errata87CorrectedProduct = errata87DisplayedMatrix ∧
      rawBMatrix 87 3 5 = errata87DisplayedMatrix.reindex (finCongr rfl) (finCongr rfl)) := by
  have hinvL :
      (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
        (Matrix.upperBidiagInv 10)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, upperBidiagInv_mul_toeplitz_shiftBinomial_one,
      Matrix.transpose_one]
  have hinvR :
      (Matrix.upperBidiagInv 10)ᵀ *
        (Matrix.toeplitz 10 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, toeplitz_shiftBinomial_one_mul_upperBidiagInv,
      Matrix.transpose_one]
  have hlit10 : errata87DisplayedRHS ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := by
    rw [errata87DisplayedRHS_eq_list, litProd87List_eq, listToMatrix_apply]
    decide
  have hlit90 : errata87DisplayedRHS ⟨9, by decide⟩ ⟨0, by decide⟩ = -20 := by
    rw [errata87DisplayedRHS_eq_list, litProd87List_eq, listToMatrix_apply]
    decide
  have hmat10 : errata87DisplayedMatrix ⟨1, by decide⟩ ⟨0, by decide⟩ = 27 := by decide
  have hmat90 : errata87DisplayedMatrix ⟨9, by decide⟩ ⟨0, by decide⟩ = 0 := by decide
  have hne : errata87DisplayedRHS ≠ errata87DisplayedMatrix := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ ↦ M ⟨1, by decide⟩ ⟨0, by decide⟩) h
    omega
  have hcorr : errata87CorrectedProduct = errata87DisplayedMatrix := by
    rw [errata87CorrectedProduct_eq_list, corrProd87List_eq]
    ext i j
    rw [listToMatrix_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hraw :
      rawBMatrix 87 3 5 = errata87DisplayedMatrix.reindex (finCongr rfl) (finCongr rfl) := by
    rw [rawBMatrix_87_3_5_eq_corrected, hcorr]
  exact ⟨⟨hinvL, hinvR⟩, ⟨hlit10, hmat10⟩, ⟨hlit90, hmat90⟩, hne, ⟨hcorr, hraw⟩⟩

end Erratum2TransposeTypo

end Papers.arxiv_2305_15107
