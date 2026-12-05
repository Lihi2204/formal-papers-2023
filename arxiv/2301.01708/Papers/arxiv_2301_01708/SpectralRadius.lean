module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.TreeComplements
public import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

import PaperLib.Combinatorics.DistanceSpectrum.Barbell
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Extremal $\mathcal{E}$-Spectral Radius and Least $\mathcal{E}$-Eigenvalue of Tree Complements

This module formalizes all results of Section 3 (together with Hofmeister's second-maximum
adjacency spectral radius theorem for trees from Section 2) of Iswar Mahato and M. Rajesh Kannan,
*Extremal problems for the eccentricity matrices of complements of trees* (`arXiv:2301.01708v1`),
under standard Lean axioms:

1. **Hofmeister's second-maximum tree spectral radius theorem**: for every finite tree $T$ on
   $n \ge 4$ vertices not isomorphic to $K_{1, n - 1}$,
   $\lambda_1(T) \le \sqrt{\frac{n - 1 + \sqrt{n^2 - 6n + 13}}{2}}$, with equality if and only if
   $T \cong T_{n,3}^{0, n - 4}$.
2. **Diameter-$3$ ordering and extremal corollaries for $\xi_1(T^c)$**: strict monotonicity of
   $\xi_1((T_{n,3}^{a, n - 4 - a})^c)$ along $0 \le a \le \lfloor (n - 4) / 2 \rfloor$, and the
   exact maximum ($T_{n,3}^{0, n - 4}$) and minimum
   ($T_{n,3}^{\lfloor (n - 4) / 2 \rfloor, \lceil (n - 4) / 2 \rceil}$) among trees of diameter $3$.
3. **Global extremal characterizations of $\xi_1(T^c)$ across $\mathcal{T}_n^c$**: among all trees
   on $n \ge 4$ vertices with connected complement ($\mathrm{diam}(T) \ge 3$), $P_n^c$ uniquely
   minimizes $\xi_1(T^c)$ and $(T_{n,3}^{0, n - 4})^c$ uniquely maximizes $\xi_1(T^c)$.
4. **Origin symmetry and global extremal characterizations of $\xi_n(T^c)$**: symmetry of
   `eccSpectrumMultiset Tᶜ` about $0$ (multiplicity equality for $\lambda$ and $-\lambda$), unique
   minimization of $\xi_n(T^c)$ by $(T_{n,3}^{0, n - 4})^c$, and unique maximization of
   $\xi_n(T^c)$ by $P_n^c$.

## Main declarations

- **Hofmeister's tree spectral radius theorem**: `adjSpectralRadius_treeT3`,
  `adjSpectralRadius_treeT3_zero`, `adjSpectralRadius_le_hofmeister_of_not_iso_starGraph`,
  `adjSpectralRadius_eq_hofmeister_iff_iso_treeT3_zero`.
- **Diameter-$3$ $\mathcal{E}$-spectral radius ordering & corollaries**:
  `eccSpectralRadius_compl_treeT3_strictAnti`, `eccSpectralRadius_compl_le_of_diam_eq_three`,
  `eccSpectralRadius_compl_eq_max_diam_three_iff`, `eccSpectralRadius_compl_ge_of_diam_eq_three`,
  `eccSpectralRadius_compl_eq_min_diam_three_iff`.
- **Global $\mathcal{E}$-spectral radius theorems**:
  `eccSpectralRadius_compl_pathGraph_le`, `eccSpectralRadius_compl_eq_pathGraph_iff`,
  `eccSpectralRadius_compl_le_treeT3_zero`, `eccSpectralRadius_compl_eq_treeT3_zero_iff`.
- **Origin symmetry & least $\mathcal{E}$-eigenvalue theorems**:
  `eccSpectrumMultiset_compl_neg_eq_self`, `count_eccSpectrumMultiset_compl_neg`,
  `eccLeastEigenvalue_compl_ge_treeT3_zero`, `eccLeastEigenvalue_compl_eq_treeT3_zero_iff`,
  `eccLeastEigenvalue_compl_le_pathGraph`, `eccLeastEigenvalue_compl_eq_pathGraph_iff`.

## Source correspondence

- Section 2 (`\label{spectral-min}`, `\label{spectral-max}`, lines 196–202):
  `SimpleGraph.IsTree.two_mul_cos_pi_div_le_adjSpectralRadius`,
  `SimpleGraph.IsTree.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso` (re-exported from
  `PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz`),
  `adjSpectralRadius_le_hofmeister_of_not_iso_starGraph`,
  `adjSpectralRadius_eq_hofmeister_iff_iso_treeT3_zero`.
- Section 3 (`\label{comple-spectral-ordering}`, `\label{max-spectral-diam3}`,
  `\label{min-spectral-diam3}`, `\label{spec-min}`, `\label{spec-max}`, `\label{spec-sym}`, and the
  two least-eigenvalue theorems on lines 249–355): all main theorems listed above.
-/

@[expose] public section

open SimpleGraph Polynomial
open scoped Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Exact Adjacency Spectrum of $T_{n,3}^{a,b}$ and Hofmeister's Theorem -/

section HofmeisterTreeMax

private def treeT3AdjPart (a b : ℕ) : EndStarVertex 3 a b → Fin 4
  | .leftLeaf _ => 0
  | .spine ⟨0, _⟩ => 0
  | .spine ⟨1, _⟩ => 1
  | .spine ⟨2, _⟩ => 2
  | .spine ⟨3, _⟩ => 3
  | .rightLeaf _ => 3

private def treeT3AdjInterBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 1, 0;
     0, 1, 0, 1;
     0, 0, 1, 0]

private lemma adjMatrix_treeT3_apply (a b : ℕ) (u v : EndStarVertex 3 a b) :
    (treeT3 a b).adjMatrix ℝ u v =
      treeT3AdjInterBlock (treeT3AdjPart a b u) (treeT3AdjPart a b v) := by
  rw [adjMatrix_apply]
  change (if (endStarTree 3 a b).Adj u v then (1 : ℝ) else 0) = _
  cases u with
  | spine i₁ =>
    cases v with
    | spine i₂ =>
      fin_cases i₁ <;> fin_cases i₂ <;>
        norm_num [treeT3AdjPart, treeT3AdjInterBlock, pathGraph_adj]
    | leftLeaf _ => fin_cases i₁ <;> norm_num [treeT3AdjPart, treeT3AdjInterBlock]
    | rightLeaf _ => fin_cases i₁ <;> norm_num [treeT3AdjPart, treeT3AdjInterBlock]
  | leftLeaf _ =>
    cases v with
    | spine i₂ => fin_cases i₂ <;> norm_num [treeT3AdjPart, treeT3AdjInterBlock]
    | leftLeaf _ => norm_num [treeT3AdjPart, treeT3AdjInterBlock]
    | rightLeaf _ => norm_num [treeT3AdjPart, treeT3AdjInterBlock]
  | rightLeaf _ =>
    cases v with
    | spine i₂ => fin_cases i₂ <;> norm_num [treeT3AdjPart, treeT3AdjInterBlock]
    | leftLeaf _ => norm_num [treeT3AdjPart, treeT3AdjInterBlock]
    | rightLeaf _ => norm_num [treeT3AdjPart, treeT3AdjInterBlock]

private def treeT3AdjBlockSizes (a b : ℕ) : Fin 4 → ℕ := ![a + 1, 1, 1, b + 1]

private def treeT3AdjSigmaEquiv (a b : ℕ) :
    (Σ i : Fin 4, Fin (treeT3AdjBlockSizes a b i)) ≃ EndStarVertex 3 a b where
  toFun
    | ⟨⟨0, _⟩, k⟩ => if hk : k.1 < a then .leftLeaf ⟨k.1, hk⟩ else .spine 0
    | ⟨⟨1, _⟩, _⟩ => .spine 1
    | ⟨⟨2, _⟩, _⟩ => .spine 2
    | ⟨⟨3, _⟩, k⟩ => if hk : k.1 < b then .rightLeaf ⟨k.1, hk⟩ else .spine 3
  invFun
    | .leftLeaf j => ⟨0, ⟨j.1, by dsimp [treeT3AdjBlockSizes]; omega⟩⟩
    | .spine ⟨0, _⟩ => ⟨0, ⟨a, by dsimp [treeT3AdjBlockSizes]; omega⟩⟩
    | .spine ⟨1, _⟩ => ⟨1, ⟨0, by dsimp [treeT3AdjBlockSizes]; omega⟩⟩
    | .spine ⟨2, _⟩ => ⟨2, ⟨0, by dsimp [treeT3AdjBlockSizes]; omega⟩⟩
    | .spine ⟨3, _⟩ => ⟨3, ⟨b, by dsimp [treeT3AdjBlockSizes]; omega⟩⟩
    | .rightLeaf k => ⟨3, ⟨k.1, by dsimp [treeT3AdjBlockSizes]; omega⟩⟩
  left_inv
    | ⟨⟨0, _⟩, k⟩ => by
      by_cases hk : k.1 < a
      · simp [hk]
      · have hka : k.1 = a := by have := k.2; dsimp [treeT3AdjBlockSizes] at this; omega
        simp only [hk, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hka.symm))
    | ⟨⟨1, _⟩, k⟩ => by
      have hk0 : k.1 = 0 := by have := k.2; dsimp [treeT3AdjBlockSizes] at this; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm))
    | ⟨⟨2, _⟩, k⟩ => by
      have hk0 : k.1 = 0 := by have := k.2; dsimp [treeT3AdjBlockSizes] at this; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm))
    | ⟨⟨3, _⟩, k⟩ => by
      by_cases hk : k.1 < b
      · simp [hk]
      · have hkb : k.1 = b := by have := k.2; dsimp [treeT3AdjBlockSizes] at this; omega
        simp only [hk, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hkb.symm))
  right_inv
    | .leftLeaf j => by simp [j.2]
    | .spine ⟨0, _⟩ => by simp
    | .spine ⟨1, _⟩ => rfl
    | .spine ⟨2, _⟩ => rfl
    | .spine ⟨3, _⟩ => by simp
    | .rightLeaf k => by simp [k.2]

private lemma treeT3AdjPart_adjSigmaEquiv (a b : ℕ)
    (s : Σ i : Fin 4, Fin (treeT3AdjBlockSizes a b i)) :
    treeT3AdjPart a b (treeT3AdjSigmaEquiv a b s) = s.1 := by
  rcases s with ⟨i, k⟩
  fin_cases i
  · dsimp [treeT3AdjSigmaEquiv]; split_ifs <;> rfl
  · rfl
  · rfl
  · dsimp [treeT3AdjSigmaEquiv]; split_ifs <;> rfl

private lemma reindex_shiftedBlock_adj_treeT3 (a b : ℕ) :
    Matrix.reindex (treeT3AdjSigmaEquiv a b) (treeT3AdjSigmaEquiv a b)
        (Matrix.shiftedBlockEquitableMatrix (treeT3AdjBlockSizes a b) 0 0 treeT3AdjInterBlock) =
      (treeT3 a b).adjMatrix ℝ := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply,
    adjMatrix_treeT3_apply]
  have hu : ((treeT3AdjSigmaEquiv a b).symm u).1 = treeT3AdjPart a b u := by
    conv_rhs => rw [← (treeT3AdjSigmaEquiv a b).apply_symm_apply u, treeT3AdjPart_adjSigmaEquiv]
  have hv : ((treeT3AdjSigmaEquiv a b).symm v).1 = treeT3AdjPart a b v := by
    conv_rhs => rw [← (treeT3AdjSigmaEquiv a b).apply_symm_apply v, treeT3AdjPart_adjSigmaEquiv]
  rw [hu, hv]
  have hdiag : ∀ i : Fin 4, treeT3AdjInterBlock i i = 0 := fun i ↦ by
    fin_cases i <;> simp [treeT3AdjInterBlock]
  by_cases huv : (treeT3AdjSigmaEquiv a b).symm u = (treeT3AdjSigmaEquiv a b).symm v
  · have huv' : u = v := (treeT3AdjSigmaEquiv a b).symm.injective huv
    subst huv'; simp [hdiag]
  · by_cases hpart : treeT3AdjPart a b u = treeT3AdjPart a b v
    · simp [huv, hpart, hdiag]
    · simp [huv, hpart]

/-- Largest adjacency eigenvalue
$\sqrt{\frac{a + b + 3 + \sqrt{(a + b + 3)^2 - 4(a + 1)(b + 1)}}{2}}$ of `treeT3 a b`. -/
noncomputable def treeT3AdjPosRoot1 (a b : ℕ) : ℝ :=
  Real.sqrt
    (((a + b + 3 : ℝ) + Real.sqrt ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2)

/-- Definitional unfolding of `treeT3AdjPosRoot1`. -/
theorem treeT3AdjPosRoot1_def (a b : ℕ) :
    treeT3AdjPosRoot1 a b =
      Real.sqrt
        (((a + b + 3 : ℝ) +
            Real.sqrt ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2) :=
  rfl

/-- Second largest adjacency eigenvalue
$\sqrt{\frac{a + b + 3 - \sqrt{(a + b + 3)^2 - 4(a + 1)(b + 1)}}{2}}$ of `treeT3 a b`. -/
noncomputable def treeT3AdjPosRoot2 (a b : ℕ) : ℝ :=
  Real.sqrt
    (((a + b + 3 : ℝ) - Real.sqrt ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2)

/-- Definitional unfolding of `treeT3AdjPosRoot2`. -/
theorem treeT3AdjPosRoot2_def (a b : ℕ) :
    treeT3AdjPosRoot2 a b =
      Real.sqrt
        (((a + b + 3 : ℝ) -
            Real.sqrt ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2) :=
  rfl

private lemma treeT3Adj_disc_pos (a b : ℕ) :
    0 < (a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hid : (a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ) =
      ((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 5 := by ring
  rw [hid]
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private lemma treeT3Adj_sqrt_disc_lt (a b : ℕ) :
    Real.sqrt ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ)) < a + b + 3 := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine (Real.sqrt_lt' (by linarith)).mpr ?_
  nlinarith

private lemma treeT3AdjPosRoot2_pos (a b : ℕ) : 0 < treeT3AdjPosRoot2 a b :=
  Real.sqrt_pos.mpr (by linarith [treeT3Adj_sqrt_disc_lt a b])

private lemma treeT3AdjPosRoot2_lt_one (a b : ℕ) :
    treeT3AdjPosRoot2 a b < treeT3AdjPosRoot1 a b := by
  have hsqrt_pos := Real.sqrt_pos.mpr (treeT3Adj_disc_pos a b)
  exact Real.sqrt_lt_sqrt (by linarith [treeT3Adj_sqrt_disc_lt a b]) (by linarith)

private lemma treeT3AdjPosRoot1_pos (a b : ℕ) : 0 < treeT3AdjPosRoot1 a b :=
  (treeT3AdjPosRoot2_pos a b).trans (treeT3AdjPosRoot2_lt_one a b)

private lemma sq_treeT3AdjPosRoot_sum (a b : ℕ) :
    treeT3AdjPosRoot1 a b ^ 2 + treeT3AdjPosRoot2 a b ^ 2 = a + b + 3 := by
  have hlt := treeT3Adj_sqrt_disc_lt a b
  have hpos := Real.sqrt_nonneg ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))
  rw [treeT3AdjPosRoot1, treeT3AdjPosRoot2, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  ring

private lemma sq_treeT3AdjPosRoot_mul (a b : ℕ) :
    treeT3AdjPosRoot1 a b ^ 2 * treeT3AdjPosRoot2 a b ^ 2 = (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have hdisc := (treeT3Adj_disc_pos a b).le
  have hlt := treeT3Adj_sqrt_disc_lt a b
  have hpos := Real.sqrt_nonneg ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))
  rw [treeT3AdjPosRoot1, treeT3AdjPosRoot2, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  set D := Real.sqrt ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))
  have hdiff : ((a + b + 3 + D) / 2) * ((a + b + 3 - D) / 2) =
      ((a + b + 3 : ℝ) ^ 2 - D ^ 2) / 4 := by ring
  rw [hdiff, Real.sq_sqrt hdisc]
  ring

/-- Characteristic polynomial of the adjacency matrix of `treeT3 a b`. -/
theorem charpoly_adjMatrix_treeT3 (a b : ℕ) :
    ((treeT3 a b).adjMatrix ℝ).charpoly =
      X ^ (a + b) * (X - C (treeT3AdjPosRoot1 a b)) * (X + C (treeT3AdjPosRoot1 a b)) *
        (X - C (treeT3AdjPosRoot2 a b)) * (X + C (treeT3AdjPosRoot2 a b)) := by
  have hp : ∀ i : Fin 4, 1 ≤ treeT3AdjBlockSizes a b i := fun i ↦ by
    fin_cases i <;> simp [treeT3AdjBlockSizes]
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 0;
       (a + 1 : ℝ), 0, 1, 0;
       0, 1, 0, (b + 1 : ℝ);
       0, 0, 1, 0]
  have hQ : Matrix.shiftedBlockEquitableQuotient (treeT3AdjBlockSizes a b) 0 0
      treeT3AdjInterBlock = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.shiftedBlockEquitableQuotient_apply, treeT3AdjBlockSizes, treeT3AdjInterBlock,
        Q]
  have hQchar : Q.charpoly =
      (X - C (treeT3AdjPosRoot1 a b)) * (X + C (treeT3AdjPosRoot1 a b)) *
        (X - C (treeT3AdjPosRoot2 a b)) * (X + C (treeT3AdjPosRoot2 a b)) := by
    have hdet : Q.charpoly =
        X ^ 4 - C (a + b + 3 : ℝ) * X ^ 2 + C ((a + 1 : ℝ) * (b + 1 : ℝ)) := by
      rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
        Fin.val_two, Fin.succAbove_zero]
      have h00 : Q.charmatrix 0 0 = X := by simp [Matrix.charmatrix_apply_eq, Q]
      have h01 : Q.charmatrix 0 1 = -1 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [Q]
      have h02 : Q.charmatrix 0 2 = 0 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [Q]
      have h03 : Q.charmatrix 0 3 = 0 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [Q]
      rw [h00, h01, h02, h03]
      simp only [zero_mul, mul_zero, add_zero]
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succAbove, Fin.isValue, Fin.castSucc_lt_iff_succ_le]
      norm_num [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Q]
      simp only [Polynomial.C_ofNat]
      ring
    have hrhs :
        (X - C (treeT3AdjPosRoot1 a b)) * (X + C (treeT3AdjPosRoot1 a b)) *
            (X - C (treeT3AdjPosRoot2 a b)) * (X + C (treeT3AdjPosRoot2 a b)) =
          X ^ 4 - C (treeT3AdjPosRoot1 a b ^ 2 + treeT3AdjPosRoot2 a b ^ 2) * X ^ 2 +
            C (treeT3AdjPosRoot1 a b ^ 2 * treeT3AdjPosRoot2 a b ^ 2) := by
      simp only [map_add, map_mul, map_pow]
      ring
    rw [hdet, hrhs, sq_treeT3AdjPosRoot_sum, sq_treeT3AdjPosRoot_mul]
  rw [← reindex_shiftedBlock_adj_treeT3 a b, Matrix.charpoly_reindex,
    Matrix.charpoly_shiftedBlockEquitableMatrix (treeT3AdjBlockSizes a b) hp 0 0
      treeT3AdjInterBlock,
    hQ, hQchar, Fin.prod_univ_four]
  have hs0 : treeT3AdjBlockSizes a b 0 = a + 1 := rfl
  have hs1 : treeT3AdjBlockSizes a b 1 = 1 := rfl
  have hs2 : treeT3AdjBlockSizes a b 2 = 1 := rfl
  have hs3 : treeT3AdjBlockSizes a b 3 = b + 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  simp only [Pi.zero_apply, sub_zero, Polynomial.C_0, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    mul_one, pow_add]
  ring

/-- Exact adjacency spectral radius of `treeT3 a b`:
`(treeT3 a b).adjSpectralRadius = treeT3AdjPosRoot1 a b`. -/
theorem adjSpectralRadius_treeT3 (a b : ℕ) :
    (treeT3 a b).adjSpectralRadius = treeT3AdjPosRoot1 a b := by
  have hroots :
      ((treeT3 a b).adjMatrix ℝ).charpoly.roots =
        {treeT3AdjPosRoot1 a b, -treeT3AdjPosRoot1 a b,
          treeT3AdjPosRoot2 a b, -treeT3AdjPosRoot2 a b} + Multiset.replicate (a + b) 0 := by
    rw [charpoly_adjMatrix_treeT3]
    have h1 : (X - C (treeT3AdjPosRoot1 a b) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (X + C (treeT3AdjPosRoot1 a b) : ℝ[X]) ≠ 0 := by
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    have h3 : (X - C (treeT3AdjPosRoot2 a b) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h4 : (X + C (treeT3AdjPosRoot2 a b) : ℝ[X]) ≠ 0 := by
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    have hx : (X ^ (a + b) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx h1) h2) h3) h4),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hx h1) h2) h3),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hx h1) h2),
      Polynomial.roots_mul (mul_ne_zero hx h1)]
    have hplus1 : (X + C (treeT3AdjPosRoot1 a b) : ℝ[X]).roots = {-treeT3AdjPosRoot1 a b} := by
      rw [← sub_neg_eq_add, ← map_neg, Polynomial.roots_X_sub_C]
    have hplus2 : (X + C (treeT3AdjPosRoot2 a b) : ℝ[X]).roots = {-treeT3AdjPosRoot2 a b} := by
      rw [← sub_neg_eq_add, ← map_neg, Polynomial.roots_X_sub_C]
    rw [Polynomial.roots_pow, Polynomial.roots_X, Polynomial.roots_X_sub_C, hplus1,
      Polynomial.roots_X_sub_C, hplus2, Multiset.nsmul_singleton]
    abel
  have hmem_root : treeT3AdjPosRoot1 a b ∈ ((treeT3 a b).adjMatrix ℝ).charpoly.roots := by
    rw [hroots]; simp
  have hmax : ∀ μ ∈ ((treeT3 a b).adjMatrix ℝ).charpoly.roots, μ ≤ treeT3AdjPosRoot1 a b := by
    intro μ hμ
    rw [hroots] at hμ
    have hr1 := treeT3AdjPosRoot1_pos a b
    have hr2 := treeT3AdjPosRoot2_pos a b
    have hr12 := treeT3AdjPosRoot2_lt_one a b
    simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.mem_replicate] at hμ
    rcases hμ with ((rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) <;> linarith
  have hchar_roots : ((treeT3 a b).adjMatrix ℝ).charpoly.roots =
      Finset.univ.val.map (treeT3 a b).adjEigenvalues := by
    rw [(treeT3 a b).charpoly_adjMatrix_real_eq_prod, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [(treeT3 a b).adjSpectralRadius_eq_adjEigenvalues_zero]
  refine le_antisymm ?_ ?_
  · refine hmax _ ?_
    rw [hchar_roots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨0, Fintype.card_pos⟩ :
      Fin (Fintype.card (EndStarVertex 3 a b))))
  · rw [hchar_roots] at hmem_root
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem_root
    rw [← hi]
    exact (treeT3 a b).adjEigenvalues_antitone (Fin.zero_le i)

/-- Exact adjacency spectral radius of $T_{n,3}^{0, n - 4}$ (`treeT3 0 (n - 4)`) for `4 ≤ n`:
`√((n - 1 + √(n^2 - 6n + 13)) / 2)`. -/
theorem adjSpectralRadius_treeT3_zero {n : ℕ} (hn : 4 ≤ n) :
    (treeT3 0 (n - 4)).adjSpectralRadius =
      Real.sqrt (((n : ℝ) - 1 + Real.sqrt ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13)) / 2) := by
  rw [adjSpectralRadius_treeT3, treeT3AdjPosRoot1]
  have hnb : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub hn
  simp only [Nat.cast_zero, zero_add, hnb]
  congr 1; congr 1
  · ring_nf

private lemma adjSpectralRadius_treeT3_lt_zero {n a b : ℕ} (hab : a + b = n - 4)
    (ha : 1 ≤ a) (hle : a ≤ b) :
    (treeT3 a b).adjSpectralRadius < (treeT3 0 (n - 4)).adjSpectralRadius := by
  rw [adjSpectralRadius_treeT3, adjSpectralRadius_treeT3, treeT3AdjPosRoot1, treeT3AdjPosRoot1]
  simp only [Nat.cast_zero, zero_add]
  have hsum : (a : ℝ) + (b : ℝ) + 3 = ((n - 4 : ℕ) : ℝ) + 3 := by
    have : ((a + b + 3 : ℕ) : ℝ) = ((n - 4 + 3 : ℕ) : ℝ) := by
      exact_mod_cast congrArg (· + 3) hab
    push_cast at this; exact this
  have hprod : ((n - 4 : ℕ) : ℝ) + 1 < ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
    have hnat : n - 4 + 1 < (a + 1) * (b + 1) := by
      have : n - 4 + 1 = a + b + 1 := by omega
      rw [this]; nlinarith
    exact_mod_cast hnat
  have hdisc_lt :
      Real.sqrt (((a : ℝ) + (b : ℝ) + 3) ^ 2 - 4 * ((a : ℝ) + 1) * ((b : ℝ) + 1)) <
        Real.sqrt ((((n - 4 : ℕ) : ℝ) + 3) ^ 2 - 4 * 1 * (((n - 4 : ℕ) : ℝ) + 1)) := by
    refine Real.sqrt_lt_sqrt (treeT3Adj_disc_pos a b).le ?_
    rw [hsum]; linarith
  have hrad_nn :
      0 ≤ (((a : ℝ) + (b : ℝ) + 3) +
        Real.sqrt (((a : ℝ) + (b : ℝ) + 3) ^ 2 - 4 * ((a : ℝ) + 1) * ((b : ℝ) + 1))) / 2 := by
    have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb' : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hs := Real.sqrt_nonneg (((a : ℝ) + (b : ℝ) + 3) ^ 2 - 4 * ((a : ℝ) + 1) * ((b : ℝ) + 1))
    linarith
  exact Real.sqrt_lt_sqrt hrad_nn
    (div_lt_div_of_pos_right (add_lt_add_of_le_of_lt hsum.le hdisc_lt) zero_lt_two)

private lemma rotateEdges_isTree_of_adj {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (S : Set V) (hS : S ⊆ T.neighborSet v \ {u}) :
    (T.rotateEdges u v S).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  have hdisj : ∀ w ∈ S, w ≠ u ∧ ¬ T.Adj u w := by
    intro w hw
    have hw' := hS hw
    refine ⟨hw'.2, fun huw ↦ ?_⟩
    exact hT.isAcyclic.cliqueFree_three {u, v, w}
      (is3Clique_triple_iff.mpr ⟨huv, huw, hw'.1⟩)
  let H := T.rotateEdges u v S
  have huv_H : H.Adj u v := by
    rw [rotateEdges_adj]
    refine Or.inl ⟨huv, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, _, _, hne, _⟩)
    · exact huv.ne h1
    · exact hne rfl
  have hreach_uv : H.Reachable u v := huv_H.reachable
  have hconn : H.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hstep : ∀ {a b : V}, T.Adj a b → H.Reachable a b := by
      intro a b hab
      by_cases hdel : (a = v ∧ b ∈ S ∧ T.Adj v b ∧ b ≠ u ∧ ¬ T.Adj u b) ∨
          (b = v ∧ a ∈ S ∧ T.Adj v a ∧ a ≠ u ∧ ¬ T.Adj u a)
      · rcases hdel with ⟨rfl, hbS, hvb, hbu, hnub⟩ | ⟨rfl, haS, hva, hau, hnua⟩
        · have hub_H : H.Adj u b := by
            rw [rotateEdges_adj]; exact Or.inr (Or.inl ⟨rfl, hbS, hvb, hbu, hnub⟩)
          exact hreach_uv.symm.trans hub_H.reachable
        · have hua_H : H.Adj u a := by
            rw [rotateEdges_adj]; exact Or.inr (Or.inl ⟨rfl, haS, hva, hau, hnua⟩)
          exact hua_H.symm.reachable.trans hreach_uv
      · exact (rotateEdges_adj T u v S a b |>.mpr (Or.inl ⟨hab, hdel⟩)).reachable
    obtain ⟨w⟩ := hT.connected x y
    induction w with
    | nil => exact .refl _
    | cons hab _ ih => exact (hstep hab).trans ih
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcardT := (isTree_iff_connected_and_card.mp hT).2
  have hcardH := T.rotateEdges_card_edgeFinset u v S
  have heT : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [← T.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have heH : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [← H.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  change Nat.card H.edgeSet + 1 = Nat.card V
  rw [heH, hcardH, ← heT]
  exact hcardT

/-- Single-step strict adjacency-spectral-radius jump for any finite tree of diameter `≥ 4`:
there exists a tree `T'` on the same vertex set `V` with `3 ≤ T'.diam` and
`T.adjSpectralRadius < T'.adjSpectralRadius`. -/
private lemma exists_tree_three_le_diam_adjSpectralRadius_gt_of_four_le_diam
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧ 3 ≤ T'.diam ∧
      by classical exact T.adjSpectralRadius < T'.adjSpectralRadius := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨u₀, w₀, p, hp_len, hp_path⟩ := hT.connected.exists_walk_length_eq_diam
  let v₁ : V := p.getVert 1
  let v₂ : V := p.getVert 2
  let v₃ : V := p.getVert 3
  let v₄ : V := p.getVert 4
  have hnodup := hp_path.support_nodup
  have hne_vert : ∀ {i j : ℕ}, i ≤ 4 → j ≤ 4 → i ≠ j → p.getVert i ≠ p.getVert j := by
    intro i j hi hj hij heq
    have hi' : i < p.support.length := by rw [Walk.length_support, hp_len]; omega
    have hj' : j < p.support.length := by rw [Walk.length_support, hp_len]; omega
    have hget : p.support[i] = p.support[j] := by
      simpa [Walk.support_getElem_eq_getVert] using heq
    exact hij ((List.Nodup.getElem_inj_iff hnodup).mp hget)
  have h01 : T.Adj (p.getVert 0) v₁ := p.adj_getVert_succ (by omega : 0 < p.length)
  have h12 : T.Adj v₁ v₂ := p.adj_getVert_succ (by omega : 1 < p.length)
  have h23 : T.Adj v₂ v₃ := p.adj_getVert_succ (by omega : 2 < p.length)
  have h34 : T.Adj v₃ v₄ := p.adj_getVert_succ (by omega : 3 < p.length)
  obtain ⟨x, hx_pos, -, hx_eig⟩ := hT.connected.exists_pos_unit_eigenvector_adjSpectralRadius
  have hnot_adj_13 : ¬ T.Adj v₁ v₃ := fun h13 ↦
    hT.isAcyclic.cliqueFree_three {v₁, v₂, v₃} (is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩)
  have hcardV : 2 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  rcases le_total (x v₂) (x v₁) with h21 | h12_le
  · let S : Set V := {v₃}
    let T' := T.rotateEdges v₁ v₂ S
    have hS_sub : S ⊆ T.neighborSet v₂ \ {v₁} := by
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨h23, (hne_vert (by decide) (by decide) (by decide)).symm⟩
    have hS_rot : S ⊆ T.neighborSet v₂ \ insert v₁ (T.neighborSet v₁) := by
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨h23, fun h ↦ h.elim (hne_vert (by decide) (by decide) (by decide)).symm
        hnot_adj_13⟩
    have hT'_tree : T'.IsTree := rotateEdges_isTree_of_adj hT h12 S hS_sub
    have hlt := adjSpectralRadius_lt_rotateEdges hx_pos hx_eig h21 hS_rot ⟨v₃, rfl⟩
    have hd3 : 3 ≤ T'.diam := by
      rw [← compl_connected_iff_three_le_diam hT'_tree hcardV,
        compl_connected_iff_not_iso_starGraph hT'_tree hcardV]
      intro ⟨φ⟩
      have he1 : T'.Adj v₁ (p.getVert 0) := by
        rw [rotateEdges_adj]
        refine Or.inl ⟨h01.symm, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
        · exact hne_vert (by decide) (by decide) (by decide) h1
        · rw [Set.mem_singleton_iff] at h2
          exact hne_vert (by decide) (by decide) (by decide) h2.symm
      have he2 : T'.Adj v₁ v₃ := by
        rw [rotateEdges_adj]
        exact Or.inr (Or.inl ⟨rfl, rfl, h23,
          (hne_vert (by decide) (by decide) (by decide)).symm, hnot_adj_13⟩)
      have he3 : T'.Adj v₃ v₄ := by
        rw [rotateEdges_adj]
        refine Or.inl ⟨h34, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hne_vert (by decide) (by decide) (by decide) h1.symm
        · exact hne_vert (by decide) (by decide) (by decide) h1.symm
      have hstar : ∀ {a b : V}, T'.Adj a b → φ a = none ∨ φ b = none := by
        intro a b hab
        have h := φ.map_adj_iff.mpr hab
        change (starGraph (none : Option (Fin (Fintype.card V - 1)))).Adj (φ a) (φ b) at h
        rw [starGraph_adj] at h
        exact h.2
      rcases hstar he2 with hv1 | hv3
      · rcases hstar he3 with hv3' | hv4
        · exact (hne_vert (by decide) (by decide) (by decide)).symm
            (φ.injective (hv3'.trans hv1.symm))
        · exact (hne_vert (by decide) (by decide) (by decide)).symm
            (φ.injective (hv4.trans hv1.symm))
      · rcases hstar he1 with hv1' | hv0
        · exact hne_vert (by decide) (by decide) (by decide) (φ.injective (hv1'.trans hv3.symm))
        · exact hne_vert (by decide) (by decide) (by decide) (φ.injective (hv0.trans hv3.symm))
    exact ⟨T', hT'_tree, hd3, hlt⟩
  · have hnot_adj_20 : ¬ T.Adj v₂ (p.getVert 0) := fun h20 ↦
      hT.isAcyclic.cliqueFree_three {p.getVert 0, v₁, v₂}
        (is3Clique_triple_iff.mpr ⟨h01, h20.symm, h12⟩)
    let S : Set V := {p.getVert 0}
    let T' := T.rotateEdges v₂ v₁ S
    have hS_sub : S ⊆ T.neighborSet v₁ \ {v₂} := by
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨h01.symm, hne_vert (by decide) (by decide) (by decide)⟩
    have hS_rot : S ⊆ T.neighborSet v₁ \ insert v₂ (T.neighborSet v₂) := by
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨h01.symm, fun h ↦ h.elim (hne_vert (by decide) (by decide) (by decide))
        hnot_adj_20⟩
    have hT'_tree : T'.IsTree := rotateEdges_isTree_of_adj hT h12.symm S hS_sub
    have hlt := adjSpectralRadius_lt_rotateEdges hx_pos hx_eig h12_le hS_rot ⟨p.getVert 0, rfl⟩
    have hd3 : 3 ≤ T'.diam := by
      rw [← compl_connected_iff_three_le_diam hT'_tree hcardV,
        compl_connected_iff_not_iso_starGraph hT'_tree hcardV]
      intro ⟨φ⟩
      have he1 : T'.Adj v₂ (p.getVert 0) := by
        rw [rotateEdges_adj]
        exact Or.inr (Or.inl ⟨rfl, rfl, h01.symm,
          hne_vert (by decide) (by decide) (by decide), hnot_adj_20⟩)
      have he3 : T'.Adj v₃ v₄ := by
        rw [rotateEdges_adj]
        refine Or.inl ⟨h34, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hne_vert (by decide) (by decide) (by decide) h1.symm
        · exact hne_vert (by decide) (by decide) (by decide) h1.symm
      have hstar : ∀ {a b : V}, T'.Adj a b → φ a = none ∨ φ b = none := by
        intro a b hab
        have h := φ.map_adj_iff.mpr hab
        change (starGraph (none : Option (Fin (Fintype.card V - 1)))).Adj (φ a) (φ b) at h
        rw [starGraph_adj] at h
        exact h.2
      rcases hstar he1 with hv2 | hv0
      · rcases hstar he3 with hv3 | hv4
        · exact (hne_vert (by decide) (by decide) (by decide)).symm
            (φ.injective (hv3.trans hv2.symm))
        · exact (hne_vert (by decide) (by decide) (by decide)).symm
            (φ.injective (hv4.trans hv2.symm))
      · rcases hstar he3 with hv3 | hv4
        · exact (hne_vert (by decide) (by decide) (by decide)).symm
            (φ.injective (hv3.trans hv0.symm))
        · exact (hne_vert (by decide) (by decide) (by decide)).symm
            (φ.injective (hv4.trans hv0.symm))
    exact ⟨T', hT'_tree, hd3, hlt⟩

private lemma adjSpectralRadius_le_treeT3_zero_of_three_le_diam
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    T.adjSpectralRadius ≤ (treeT3 0 (Fintype.card V - 4)).adjSpectralRadius := by
  classical
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun G : SimpleGraph V ↦ G.IsTree ∧ 3 ≤ G.diam
  have hT_mem : T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hd⟩
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ := S.exists_max_image (fun G ↦ G.adjSpectralRadius) ⟨T, hT_mem⟩
  obtain ⟨hG₀_tree, hG₀_diam⟩ := (Finset.mem_filter.mp hG₀_mem).2
  have hle_G₀ : T.adjSpectralRadius ≤ G₀.adjSpectralRadius := by
    convert hG₀_max T hT_mem
  have hG₀_d3 : G₀.diam = 3 := by
    by_contra! hne3
    have hd4 : 4 ≤ G₀.diam := by omega
    obtain ⟨G₁, hG₁_tree, hG₁_diam, hlt⟩ :=
      exists_tree_three_le_diam_adjSpectralRadius_gt_of_four_le_diam hG₀_tree hd4
    have hG₁_mem : G₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₁_tree, hG₁_diam⟩
    have hle := hG₀_max G₁ hG₁_mem
    linarith
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hG₀_tree).mp hG₀_d3
  have hφ_eq : G₀.adjSpectralRadius = (treeT3 a b).adjSpectralRadius := by
    simpa [treeT3_def] using φ.adjSpectralRadius_eq
  rcases eq_or_ne a 0 with rfl | ha_ne
  · have hb : b = Fintype.card V - 4 := by omega
    subst hb
    linarith
  · have hlt := adjSpectralRadius_treeT3_lt_zero (by omega : a + b = Fintype.card V - 4)
      (by omega) hle_ab
    linarith

/-- **Hofmeister's second-maximum tree spectral radius bound**: for every finite tree `T` on
`4 ≤ Fintype.card V` vertices that is not isomorphic to `canonicalStarGraph (Fintype.card V - 1)`,
`T.adjSpectralRadius ≤ √((n - 1 + √(n^2 - 6n + 13)) / 2)` where `n = Fintype.card V`. -/
theorem adjSpectralRadius_le_hofmeister_of_not_iso_starGraph
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hnot : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1))) :
    T.adjSpectralRadius ≤
      Real.sqrt
        (((Fintype.card V : ℝ) - 1 +
            Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 6 * (Fintype.card V : ℝ) + 13)) / 2) := by
  have hd : 3 ≤ T.diam :=
    (compl_connected_iff_three_le_diam hT (by omega)).mp
      ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr hnot)
  rw [← adjSpectralRadius_treeT3_zero hV]
  exact adjSpectralRadius_le_treeT3_zero_of_three_le_diam hT hV hd

/-- **Hofmeister's equality characterization**: for every finite tree `T` on `4 ≤ Fintype.card V`
vertices not isomorphic to `canonicalStarGraph (Fintype.card V - 1)`, equality holds in
`adjSpectralRadius_le_hofmeister_of_not_iso_starGraph` if and only if
`Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem adjSpectralRadius_eq_hofmeister_iff_iso_treeT3_zero
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hnot : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1))) :
    T.adjSpectralRadius =
        Real.sqrt
          (((Fintype.card V : ℝ) - 1 +
              Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 6 * (Fintype.card V : ℝ) + 13)) / 2) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  rw [← adjSpectralRadius_treeT3_zero hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩
  have hd : 3 ≤ T.diam :=
    (compl_connected_iff_three_le_diam hT (by omega)).mp
      ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr hnot)
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    have hφ_eq : T.adjSpectralRadius = (treeT3 a b).adjSpectralRadius := by
      simpa [treeT3_def] using φ.adjSpectralRadius_eq
    rcases eq_or_ne a 0 with rfl | ha_ne
    · have hb : b = Fintype.card V - 4 := by omega
      subst hb
      exact ⟨φ⟩
    · exfalso
      have hlt := adjSpectralRadius_treeT3_lt_zero (by omega : a + b = Fintype.card V - 4)
        (by omega) hle_ab
      linarith
  · exfalso
    obtain ⟨T', hT'_tree, hT'_diam, hlt⟩ :=
      exists_tree_three_le_diam_adjSpectralRadius_gt_of_four_le_diam hT hd4
    classical
    have hle := adjSpectralRadius_le_treeT3_zero_of_three_le_diam hT'_tree hV hT'_diam
    have hlt' : T.adjSpectralRadius <
        @SimpleGraph.adjSpectralRadius V _ T' (Classical.decRel _) := hlt
    linarith

end HofmeisterTreeMax

/-! ### 2. Diameter-$3$ Ordering and Extremal Corollaries for $\xi_1(T^c)$ -/

section DiamThreeSpectralRadius

/-- **Strict decreasing ordering of $\xi_1((T_{n,3}^{a,b})^c)$ along $0 \le a \le
\lfloor (n - 4) / 2 \rfloor$**: if `a₁ + b₁ = n - 4`, `a₂ + b₂ = n - 4`, `a₁ ≤ b₁`, `a₂ ≤ b₂`,
and `a₁ < a₂`, then
`eccSpectralRadius (treeT3 a₂ b₂)ᶜ < eccSpectralRadius (treeT3 a₁ b₁)ᶜ`. -/
theorem eccSpectralRadius_compl_treeT3_strictAnti {n a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ + b₁ = n - 4) (hab₂ : a₂ + b₂ = n - 4)
    (hle₂ : a₂ ≤ b₂) (hlt : a₁ < a₂) :
    eccSpectralRadius (treeT3 a₂ b₂)ᶜ < eccSpectralRadius (treeT3 a₁ b₁)ᶜ := by
  rw [treeT3_def, eccSpectralRadius_compl_endStarTree_three,
    eccSpectralRadius_compl_endStarTree_three, treeT3PosRoot1_def, treeT3PosRoot1_def]
  have hsum : (a₂ + b₂ + 4 : ℝ) = (a₁ + b₁ + 4 : ℝ) := by
    have : a₂ + b₂ = a₁ + b₁ := hab₂.trans hab₁.symm
    exact_mod_cast congrArg (· + 4) this
  have hprod : (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ) < (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by
    have hnat : (a₁ + 1) * (b₁ + 1) < (a₂ + 1) * (b₂ + 1) := by
      have hsum_nat : a₁ + b₁ = a₂ + b₂ := hab₁.trans hab₂.symm
      nlinarith
    exact_mod_cast hnat
  have hdisc_pos :
      0 ≤ (4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by
    have ha : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg a₂
    have hb : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg b₂
    have hid :
        (4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) =
          16 * ((a₂ : ℝ) - (b₂ : ℝ)) ^ 2 + 72 * ((a₂ : ℝ) + (b₂ : ℝ)) + 225 := by ring
    rw [hid]; nlinarith [sq_nonneg ((a₂ : ℝ) - (b₂ : ℝ))]
  have hsqrt_lt :
      Real.sqrt ((4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ)) <
        Real.sqrt ((4 * (a₁ + b₁ + 4 : ℝ) + 1) ^ 2 - 64 * (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ)) := by
    refine Real.sqrt_lt_sqrt hdisc_pos ?_
    rw [hsum]; linarith
  have hrad_pos :
      0 ≤ ((4 * (a₂ + b₂ + 4 : ℝ) + 1) +
        Real.sqrt ((4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ))) / 2 := by
    have ha : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg a₂
    have hb : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg b₂
    have hs := Real.sqrt_nonneg
      ((4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ))
    linarith
  exact Real.sqrt_lt_sqrt hrad_pos
    (div_lt_div_of_pos_right (add_lt_add_of_le_of_lt (by linarith) hsqrt_lt) zero_lt_two)

/-- Explicit closed form for `eccSpectralRadius (treeT3 0 (n - 4))ᶜ` when `4 ≤ n`. -/
theorem eccSpectralRadius_compl_treeT3_zero_eq {n : ℕ} (hn : 4 ≤ n) :
    eccSpectralRadius (treeT3 0 (n - 4))ᶜ =
      Real.sqrt
        (((4 * (n : ℝ) + 1) + Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * ((n : ℝ) - 3))) / 2) := by
  rw [treeT3_def, eccSpectralRadius_compl_endStarTree_three, treeT3PosRoot1_def]
  have hnb : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub hn
  simp only [Nat.cast_zero, zero_add, hnb]
  congr 1; congr 1
  · ring_nf

/-- Explicit parity closed form for
`eccSpectralRadius (treeT3 ((n - 4) / 2) ((n - 3) / 2))ᶜ` when `4 ≤ n`
(note `(n - 3) / 2 = ⌈(n - 4) / 2⌉` for all `n ≥ 4`). -/
theorem eccSpectralRadius_compl_treeT3_balanced_eq {n : ℕ} (hn : 4 ≤ n) :
    eccSpectralRadius (treeT3 ((n - 4) / 2) ((n - 3) / 2))ᶜ =
      if Even n then
        Real.sqrt (((4 * (n : ℝ) + 1) + Real.sqrt (72 * (n : ℝ) - 63)) / 2)
      else
        Real.sqrt (((4 * (n : ℝ) + 1) + Real.sqrt (72 * (n : ℝ) - 47)) / 2) := by
  rw [treeT3_def, eccSpectralRadius_compl_endStarTree_three, treeT3PosRoot1_def]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hev : Even n := ⟨k, hk⟩
    simp only [hev, ↓reduceIte]
    have ha : (n - 4) / 2 = k - 2 := by omega
    have hb : (n - 3) / 2 = k - 2 := by omega
    have hk2 : 2 ≤ k := by omega
    have hnk : (n : ℝ) = 2 * (k : ℝ) := by
      have : n = 2 * k := by omega
      exact_mod_cast this
    have hak : (((n - 4) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [ha, Nat.cast_sub hk2]; norm_num
    have hbk : (((n - 3) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [hb, Nat.cast_sub hk2]; norm_num
    rw [hak, hbk, hnk]
    congr 1; congr 1
    · ring_nf
  · have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
    simp only [hnev, ↓reduceIte]
    have ha : (n - 4) / 2 = k - 2 := by omega
    have hb : (n - 3) / 2 = k - 1 := by omega
    have hk2 : 2 ≤ k := by omega
    have hnk : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have hak : (((n - 4) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [ha, Nat.cast_sub hk2]; norm_num
    have hbk : (((n - 3) / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [hb, Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    rw [hak, hbk, hnk]
    congr 1; congr 1
    · ring_nf

private def complIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by simp [compl_adj, φ.map_adj_iff, φ.injective.eq_iff]

/-- **Maximum $\mathcal{E}$-spectral radius among complements of diameter-$3$ trees**: for any
finite tree `T` with `T.diam = 3`,
`eccSpectralRadius Tᶜ ≤ √((4n + 1 + √((4n + 1)^2 - 64(n - 3))) / 2)`. -/
theorem eccSpectralRadius_compl_le_of_diam_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    have : Nonempty V := hT.connected.nonempty
    eccSpectralRadius Tᶜ ≤
      Real.sqrt
        (((4 * (Fintype.card V : ℝ) + 1) +
            Real.sqrt ((4 * (Fintype.card V : ℝ) + 1) ^ 2 - 64 * ((Fintype.card V : ℝ) - 3))) /
          2) := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  change _ ≤ _
  rw [← eccSpectralRadius_compl_treeT3_zero_eq hV]
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have hφ : eccSpectralRadius Tᶜ = eccSpectralRadius (treeT3 a b)ᶜ :=
    eccSpectralRadius_iso (complIsoOfIso φ)
  rw [hφ]
  rcases eq_or_ne a 0 with rfl | ha_ne
  · have hb : b = Fintype.card V - 4 := by omega
    subst hb; exact le_rfl
  · exact (eccSpectralRadius_compl_treeT3_strictAnti (n := Fintype.card V)
      (by omega) (by omega) hle_ab (by omega)).le

/-- Equality characterization for `eccSpectralRadius_compl_le_of_diam_eq_three`: equality holds iff
`Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccSpectralRadius_compl_eq_max_diam_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    have : Nonempty V := hT.connected.nonempty
    eccSpectralRadius Tᶜ =
        Real.sqrt
          (((4 * (Fintype.card V : ℝ) + 1) +
              Real.sqrt ((4 * (Fintype.card V : ℝ) + 1) ^ 2 - 64 * ((Fintype.card V : ℝ) - 3))) /
            2) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  change _ ↔ _
  rw [← eccSpectralRadius_compl_treeT3_zero_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSpectralRadius_iso (complIsoOfIso φ)⟩
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have hφ : eccSpectralRadius Tᶜ = eccSpectralRadius (treeT3 a b)ᶜ :=
    eccSpectralRadius_iso (complIsoOfIso φ)
  rcases eq_or_ne a 0 with rfl | ha_ne
  · have hb : b = Fintype.card V - 4 := by omega
    subst hb; exact ⟨φ⟩
  · exfalso
    have hlt := eccSpectralRadius_compl_treeT3_strictAnti (n := Fintype.card V)
      (a₁ := 0) (b₁ := Fintype.card V - 4) (a₂ := a) (b₂ := b)
      (by omega) (by omega) hle_ab (by omega)
    linarith

/-- **Minimum $\mathcal{E}$-spectral radius among complements of diameter-$3$ trees**: for any
finite tree `T` with `T.diam = 3` and `n = Fintype.card V`,
`eccSpectralRadius Tᶜ ≥ √((4n + 1 + √(72n - 63)) / 2)` if `n` is even, and
`eccSpectralRadius Tᶜ ≥ √((4n + 1 + √(72n - 47)) / 2)` if `n` is odd. -/
theorem eccSpectralRadius_compl_ge_of_diam_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    have : Nonempty V := hT.connected.nonempty
    (if Even (Fintype.card V) then
        Real.sqrt
          (((4 * (Fintype.card V : ℝ) + 1) + Real.sqrt (72 * (Fintype.card V : ℝ) - 63)) / 2)
      else
        Real.sqrt
          (((4 * (Fintype.card V : ℝ) + 1) + Real.sqrt (72 * (Fintype.card V : ℝ) - 47)) / 2)) ≤
      eccSpectralRadius Tᶜ := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  change _ ≤ _
  rw [← eccSpectralRadius_compl_treeT3_balanced_eq hV]
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have hφ : eccSpectralRadius Tᶜ = eccSpectralRadius (treeT3 a b)ᶜ :=
    eccSpectralRadius_iso (complIsoOfIso φ)
  rw [hφ]
  have ha_le : a ≤ (Fintype.card V - 4) / 2 := by omega
  rcases eq_or_lt_of_le ha_le with rfl | hlt
  · have hb : b = (Fintype.card V - 3) / 2 := by omega
    subst hb; exact le_rfl
  · exact (eccSpectralRadius_compl_treeT3_strictAnti (n := Fintype.card V)
      (a₁ := a) (b₁ := b) (a₂ := (Fintype.card V - 4) / 2) (b₂ := (Fintype.card V - 3) / 2)
      (by omega) (by omega) (by omega) hlt).le

/-- Equality characterization for `eccSpectralRadius_compl_ge_of_diam_eq_three`: equality holds iff
`Nonempty (T ≃g treeT3 ((Fintype.card V - 4) / 2) ((Fintype.card V - 3) / 2))`. -/
theorem eccSpectralRadius_compl_eq_min_diam_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    have : Nonempty V := hT.connected.nonempty
    eccSpectralRadius Tᶜ =
        (if Even (Fintype.card V) then
          Real.sqrt
            (((4 * (Fintype.card V : ℝ) + 1) + Real.sqrt (72 * (Fintype.card V : ℝ) - 63)) / 2)
        else
          Real.sqrt
            (((4 * (Fintype.card V : ℝ) + 1) + Real.sqrt (72 * (Fintype.card V : ℝ) - 47)) /
              2)) ↔
      Nonempty (T ≃g treeT3 ((Fintype.card V - 4) / 2) ((Fintype.card V - 3) / 2)) := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  change _ ↔ _
  rw [← eccSpectralRadius_compl_treeT3_balanced_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSpectralRadius_iso (complIsoOfIso φ)⟩
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have hφ : eccSpectralRadius Tᶜ = eccSpectralRadius (treeT3 a b)ᶜ :=
    eccSpectralRadius_iso (complIsoOfIso φ)
  have ha_le : a ≤ (Fintype.card V - 4) / 2 := by omega
  rcases eq_or_lt_of_le ha_le with rfl | hlt
  · have hb : b = (Fintype.card V - 3) / 2 := by omega
    subst hb; exact ⟨φ⟩
  · exfalso
    have hlt' := eccSpectralRadius_compl_treeT3_strictAnti (n := Fintype.card V)
      (a₁ := a) (b₁ := b) (a₂ := (Fintype.card V - 4) / 2) (b₂ := (Fintype.card V - 3) / 2)
      (by omega) (by omega) (by omega) hlt
    linarith

end DiamThreeSpectralRadius

/-! ### 3. Global Minimum and Maximum $\mathcal{E}$-Spectral Radius in $\mathcal{T}_n^c$ -/

section GlobalExtremalSpectralRadius

private lemma four_lt_eccSpectralRadius_compl_diam_three {n : ℕ} (hn : 5 ≤ n) :
    4 < if Even n then
        Real.sqrt (((4 * (n : ℝ) + 1) + Real.sqrt (72 * (n : ℝ) - 63)) / 2)
      else
        Real.sqrt (((4 * (n : ℝ) + 1) + Real.sqrt (72 * (n : ℝ) - 47)) / 2) := by
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h63 : 11 < Real.sqrt (72 * (n : ℝ) - 63) := by
    refine (Real.lt_sqrt (by positivity)).mpr ?_
    linarith
  have h47 : 11 < Real.sqrt (72 * (n : ℝ) - 47) := by
    refine (Real.lt_sqrt (by positivity)).mpr ?_
    linarith
  split_ifs
  · refine (Real.lt_sqrt (by positivity)).mpr ?_
    linarith
  · refine (Real.lt_sqrt (by positivity)).mpr ?_
    linarith

private lemma isTree_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).IsTree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isTree_pathGraph_add_one m

private lemma diam_pathGraph_ge_four {n : ℕ} (hn : 5 ≤ n) : 4 ≤ (pathGraph n).diam := by
  rw [diam_pathGraph]
  omega

private def pathGraphCongr {n m : ℕ} (h : n = m) : pathGraph n ≃g pathGraph m where
  toEquiv := finCongr h
  map_rel_iff' := by subst h; intro a b; rfl

/-- **Global minimum of $\xi_1(T^c)$ in $\mathcal{T}_n^c$**: for every finite tree `T` on
`4 ≤ Fintype.card V` vertices with connected complement (`3 ≤ T.diam`),
`eccSpectralRadius (pathGraph (Fintype.card V))ᶜ ≤ eccSpectralRadius Tᶜ`. -/
theorem eccSpectralRadius_compl_pathGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    eccSpectralRadius (pathGraph (Fintype.card V))ᶜ ≤ eccSpectralRadius Tᶜ := by
  classical
  have : Nonempty V := hT.connected.nonempty
  change _ ≤ _
  set n := Fintype.card V
  rcases (show n = 4 ∨ 5 ≤ n by omega) with hn4 | hn5
  · have hd_le : T.diam ≤ 3 := by have := hT.connected.diam_le_card_sub_one; omega
    have hd3 : T.diam = 3 := by omega
    obtain ⟨a, b, -, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    have hiso : T ≃g pathGraph 4 := φ.trans (endStarTreeZeroZeroIsoPathGraph 3)
    have hiso' : T ≃g pathGraph n := hiso.trans (pathGraphCongr hn4).symm
    rw [eccSpectralRadius_iso (complIsoOfIso hiso')]
  · have hne_n : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hpath_rad : eccSpectralRadius (pathGraph n)ᶜ = 2 * (pathGraph n).adjSpectralRadius :=
      eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius (isTree_pathGraph (by omega))
        (diam_pathGraph_ge_four hn5)
    rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
    · have hpath_lt_four : eccSpectralRadius (pathGraph n)ᶜ < 4 := by
        rw [hpath_rad, adjSpectralRadius_pathGraph (by omega)]
        have hpos_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle_pi : Real.pi / ((n : ℝ) + 1) ≤ Real.pi :=
          div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n + 1))
        have hpos_ang : 0 < Real.pi / ((n : ℝ) + 1) := div_pos Real.pi_pos hpos_den
        have hcos : Real.cos (Real.pi / ((n : ℝ) + 1)) < 1 := by
          simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle_pi hpos_ang
        linarith
      have hge := eccSpectralRadius_compl_ge_of_diam_eq_three hT hd3
      have hgt4 := four_lt_eccSpectralRadius_compl_diam_three hn5
      change _ ≤ eccSpectralRadius Tᶜ at hge
      linarith
    · rw [hpath_rad, eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius hT hd4]
      exact mul_le_mul_of_nonneg_left hT.adjSpectralRadius_pathGraph_le zero_le_two

/-- **Equality characterization for minimum $\xi_1(T^c)$ in $\mathcal{T}_n^c$**: for every finite
tree `T` on `4 ≤ Fintype.card V` vertices with `3 ≤ T.diam`,
`eccSpectralRadius Tᶜ = eccSpectralRadius (pathGraph (Fintype.card V))ᶜ` iff
`Nonempty (T ≃g pathGraph (Fintype.card V))`. -/
theorem eccSpectralRadius_compl_eq_pathGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    eccSpectralRadius Tᶜ = eccSpectralRadius (pathGraph (Fintype.card V))ᶜ ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  change _ ↔ _
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSpectralRadius_iso (complIsoOfIso φ)⟩
  set n := Fintype.card V
  rcases (show n = 4 ∨ 5 ≤ n by omega) with hn4 | hn5
  · have hd_le : T.diam ≤ 3 := by have := hT.connected.diam_le_card_sub_one; omega
    have hd3 : T.diam = 3 := by omega
    obtain ⟨a, b, -, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    have hiso : T ≃g pathGraph 4 := φ.trans (endStarTreeZeroZeroIsoPathGraph 3)
    exact ⟨hiso.trans (pathGraphCongr hn4).symm⟩
  · have hne_n : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hpath_rad : eccSpectralRadius (pathGraph n)ᶜ = 2 * (pathGraph n).adjSpectralRadius :=
      eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius (isTree_pathGraph (by omega))
        (diam_pathGraph_ge_four hn5)
    rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
    · exfalso
      have hpath_lt_four : eccSpectralRadius (pathGraph n)ᶜ < 4 := by
        rw [hpath_rad, adjSpectralRadius_pathGraph (by omega)]
        have hpos_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle_pi : Real.pi / ((n : ℝ) + 1) ≤ Real.pi :=
          div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n + 1))
        have hpos_ang : 0 < Real.pi / ((n : ℝ) + 1) := div_pos Real.pi_pos hpos_den
        have hcos : Real.cos (Real.pi / ((n : ℝ) + 1)) < 1 := by
          simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle_pi hpos_ang
        linarith
      have hge := eccSpectralRadius_compl_ge_of_diam_eq_three hT hd3
      have hgt4 := four_lt_eccSpectralRadius_compl_diam_three hn5
      change _ ≤ eccSpectralRadius Tᶜ at hge
      linarith
    · rw [hpath_rad, eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius hT hd4] at heq
      have hadj_eq : T.adjSpectralRadius = (pathGraph n).adjSpectralRadius := by linarith
      exact hT.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso.mp hadj_eq

private lemma two_mul_hofmeister_lt_eccSpectralRadius_treeT3_zero {n : ℕ} (hn : 4 ≤ n) :
    2 * Real.sqrt (((n : ℝ) - 1 + Real.sqrt ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13)) / 2) <
      eccSpectralRadius (treeT3 0 (n - 4))ᶜ := by
  rw [eccSpectralRadius_compl_treeT3_zero_eq hn]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h1 : 0 ≤ (n : ℝ) ^ 2 - 6 * (n : ℝ) + 13 := by nlinarith
  have h2 : 0 ≤ ((n : ℝ) - 1 + Real.sqrt ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13)) / 2 := by
    have := Real.sqrt_nonneg ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13); linarith
  have hrew :
      2 * Real.sqrt (((n : ℝ) - 1 + Real.sqrt ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13)) / 2) =
        Real.sqrt
          (((4 * (n : ℝ) - 4) + Real.sqrt (16 * ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13))) / 2) := by
    have hlhs_nn :
        0 ≤ 2 * Real.sqrt (((n : ℝ) - 1 + Real.sqrt ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13)) / 2) := by
      positivity
    rw [← Real.sqrt_sq hlhs_nn]
    congr 1
    rw [mul_pow, Real.sq_sqrt h2]
    have h16 : 4 * Real.sqrt ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13) =
        Real.sqrt (16 * ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]
      norm_num
    linarith
  rw [hrew]
  have hdisc_lt :
      Real.sqrt (16 * ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13)) <
        Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * ((n : ℝ) - 3)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  have hrad_nn :
      0 ≤ ((4 * (n : ℝ) - 4) + Real.sqrt (16 * ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13))) / 2 := by
    have := Real.sqrt_nonneg (16 * ((n : ℝ) ^ 2 - 6 * (n : ℝ) + 13))
    linarith
  refine Real.sqrt_lt_sqrt hrad_nn ?_
  linarith

/-- **Global maximum of $\xi_1(T^c)$ in $\mathcal{T}_n^c$**: for every finite tree `T` on
`4 ≤ Fintype.card V` vertices with connected complement (`3 ≤ T.diam`),
`eccSpectralRadius Tᶜ ≤ eccSpectralRadius (treeT3 0 (Fintype.card V - 4))ᶜ`. -/
theorem eccSpectralRadius_compl_le_treeT3_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    eccSpectralRadius Tᶜ ≤ eccSpectralRadius (treeT3 0 (Fintype.card V - 4))ᶜ := by
  classical
  have : Nonempty V := hT.connected.nonempty
  change _ ≤ _
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · rw [eccSpectralRadius_compl_treeT3_zero_eq hV]
    exact eccSpectralRadius_compl_le_of_diam_eq_three hT hd3
  · rw [eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius hT hd4]
    have hnot : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)) :=
      (compl_connected_iff_not_iso_starGraph hT (by omega)).mp
        ((compl_connected_iff_three_le_diam hT (by omega)).mpr hd)
    have hhof := adjSpectralRadius_le_hofmeister_of_not_iso_starGraph hT hV hnot
    have hlt := two_mul_hofmeister_lt_eccSpectralRadius_treeT3_zero hV
    linarith

/-- **Equality characterization for maximum $\xi_1(T^c)$ in $\mathcal{T}_n^c$**: for every finite
tree `T` on `4 ≤ Fintype.card V` vertices with `3 ≤ T.diam`,
`eccSpectralRadius Tᶜ = eccSpectralRadius (treeT3 0 (Fintype.card V - 4))ᶜ` iff
`Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccSpectralRadius_compl_eq_treeT3_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    eccSpectralRadius Tᶜ = eccSpectralRadius (treeT3 0 (Fintype.card V - 4))ᶜ ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  change _ ↔ _
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSpectralRadius_iso (complIsoOfIso φ)⟩
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · rw [eccSpectralRadius_compl_treeT3_zero_eq hV] at heq
    exact (eccSpectralRadius_compl_eq_max_diam_three_iff hT hd3).mp heq
  · exfalso
    rw [eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius hT hd4] at heq
    have hnot : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)) :=
      (compl_connected_iff_not_iso_starGraph hT (by omega)).mp
        ((compl_connected_iff_three_le_diam hT (by omega)).mpr hd)
    have hhof := adjSpectralRadius_le_hofmeister_of_not_iso_starGraph hT hV hnot
    have hlt := two_mul_hofmeister_lt_eccSpectralRadius_treeT3_zero hV
    linarith

end GlobalExtremalSpectralRadius

/-! ### 4. Origin Symmetry of $\mathcal{E}(T^c)$ and Extremal Least $\mathcal{E}$-Eigenvalue -/

section LeastEigenvalue

/-- **Origin symmetry of the $\mathcal{E}$-spectrum multiset of $T^c$**: for any finite tree `T`
with `3 ≤ T.diam`, `(eccSpectrumMultiset Tᶜ).map Neg.neg = eccSpectrumMultiset Tᶜ`. -/
theorem eccSpectrumMultiset_compl_neg_eq_self {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) :
    (eccSpectrumMultiset Tᶜ).map Neg.neg = eccSpectrumMultiset Tᶜ := by
  rw [eccSpectrumMultiset_eq_map_eccEigenvalues, Multiset.map_map]
  have hfun : (Neg.neg ∘ eccEigenvalues Tᶜ) = eccEigenvalues Tᶜ ∘ Fin.rev := by
    ext i
    simp [eccEigenvalues_compl_rev_of_three_le_diam hT hd]
  rw [hfun, ← Multiset.map_map]
  congr 1
  have heq : (Finset.univ : Finset (Fin (Fintype.card V))).map Fin.revPerm.toEmbedding =
      Finset.univ := Finset.univ_map_equiv_to_embedding Fin.revPerm
  calc
    Finset.univ.val.map Fin.rev = (Finset.univ.map Fin.revPerm.toEmbedding).val := by
      rw [Finset.map_val]; rfl
    _ = Finset.univ.val := congrArg Finset.val heq

/-- **Multiplicity symmetry of $\mathcal{E}(T^c)$ about the origin**: for any finite tree `T` with
`3 ≤ T.diam` and any `μ : ℝ`, the multiplicity of `-μ` in `eccSpectrumMultiset Tᶜ` equals the
multiplicity of `μ`. -/
theorem count_eccSpectrumMultiset_compl_neg {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) (μ : ℝ) :
    (eccSpectrumMultiset Tᶜ).count (-μ) = (eccSpectrumMultiset Tᶜ).count μ := by
  conv_lhs => rw [← eccSpectrumMultiset_compl_neg_eq_self hT hd]
  exact Multiset.count_map_eq_count' Neg.neg _ neg_injective μ

/-- **Global minimum of the least $\mathcal{E}$-eigenvalue $\xi_n(T^c)$ in $\mathcal{T}_n^c$**:
for every finite tree `T` on `4 ≤ Fintype.card V` vertices with `3 ≤ T.diam`,
`eccLeastEigenvalue (treeT3 0 (Fintype.card V - 4))ᶜ ≤ eccLeastEigenvalue Tᶜ`. -/
theorem eccLeastEigenvalue_compl_ge_treeT3_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    eccLeastEigenvalue (treeT3 0 (Fintype.card V - 4))ᶜ ≤ eccLeastEigenvalue Tᶜ := by
  have : Nonempty V := hT.connected.nonempty
  change _ ≤ _
  have hd_t3 : 3 ≤ (treeT3 0 (Fintype.card V - 4)).diam := by
    rw [treeT3_def, diam_endStarTree (by omega) 0 _]
  rw [eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius hT hd,
    eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius (isTree_endStarTree _ _ _) hd_t3]
  exact neg_le_neg (eccSpectralRadius_compl_le_treeT3_zero hT hV hd)

/-- **Equality characterization for minimum $\xi_n(T^c)$ in $\mathcal{T}_n^c$**: equality holds in
`eccLeastEigenvalue_compl_ge_treeT3_zero` iff
`Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccLeastEigenvalue_compl_eq_treeT3_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    eccLeastEigenvalue Tᶜ = eccLeastEigenvalue (treeT3 0 (Fintype.card V - 4))ᶜ ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  have : Nonempty V := hT.connected.nonempty
  change _ ↔ _
  have hd_t3 : 3 ≤ (treeT3 0 (Fintype.card V - 4)).diam := by
    rw [treeT3_def, diam_endStarTree (by omega) 0 _]
  rw [eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius hT hd,
    eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius (isTree_endStarTree _ _ _) hd_t3, neg_inj]
  exact eccSpectralRadius_compl_eq_treeT3_zero_iff hT hV hd

/-- **Global maximum of the least $\mathcal{E}$-eigenvalue $\xi_n(T^c)$ in $\mathcal{T}_n^c$**:
for every finite tree `T` on `4 ≤ Fintype.card V` vertices with `3 ≤ T.diam`,
`eccLeastEigenvalue Tᶜ ≤ eccLeastEigenvalue (pathGraph (Fintype.card V))ᶜ`. -/
theorem eccLeastEigenvalue_compl_le_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    eccLeastEigenvalue Tᶜ ≤ eccLeastEigenvalue (pathGraph (Fintype.card V))ᶜ := by
  have : Nonempty V := hT.connected.nonempty
  change _ ≤ _
  have hne_n : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  have hd_p : 3 ≤ (pathGraph (Fintype.card V)).diam := by
    rw [diam_pathGraph]; omega
  rw [eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius hT hd,
    eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius (isTree_pathGraph (by omega)) hd_p]
  exact neg_le_neg (eccSpectralRadius_compl_pathGraph_le hT hV hd)

/-- **Equality characterization for maximum $\xi_n(T^c)$ in $\mathcal{T}_n^c$**: equality holds in
`eccLeastEigenvalue_compl_le_pathGraph` iff
`Nonempty (T ≃g pathGraph (Fintype.card V))`. -/
theorem eccLeastEigenvalue_compl_eq_pathGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    have : Nonempty V := hT.connected.nonempty
    have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    eccLeastEigenvalue Tᶜ = eccLeastEigenvalue (pathGraph (Fintype.card V))ᶜ ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hT.connected.nonempty
  change _ ↔ _
  have hne_n : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  have hd_p : 3 ≤ (pathGraph (Fintype.card V)).diam := by
    rw [diam_pathGraph]; omega
  rw [eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius hT hd,
    eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius (isTree_pathGraph (by omega)) hd_p, neg_inj]
  exact eccSpectralRadius_compl_eq_pathGraph_iff hT hV hd

end LeastEigenvalue

end Papers.arxiv_2301_01708
