module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.Operators
public import Papers.arxiv_2305_09170.UnivariateHahn

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Type-One Multivariate Hahn Eigenpolynomials

This module formalizes Section 3.2 (`\label{sec:typeone}`, and
`Proposition \ref{prop:single}`) of Ryu Sasaki, "Multivariate Hahn polynomials and
difference equations", `arXiv:2305.09170v3`, under standard Lean axioms:

1. **Subset parameter sum and type-one Hahn eigenpolynomials**: `subsetParamSum`,
   `typeOneHahnPoly`, pointwise evaluation `eval_typeOneHahnPoly`, total degree bound
   `totalDegree_typeOneHahnPoly_le`, membership in `MvPolynomial.restrictTotalDegree (Fin n) ℝ M`,
   and subset distinctness `typeOneHahnPoly_injective_of_pos`.
2. **Action of `hahnTotalDiffOp` on univariate polynomials in `x_J`**: shift identities for
   `coordShiftPos`, `coordShiftNeg`, and `coordShiftExch` applied to
   `Polynomial.aeval (subsetCoordPoly J) p`, together with the reduction identity
   `hahnTotalDiffOp_aeval_subsetCoordPoly`.
3. **Eigenvalue equation (`Proposition \ref{prop:single}`) and specializations**:
   `hahnTotalDiffOp_typeOneHahnPoly`, the positive-parameter specialization
   `hahnTotalDiffOp_typeOneHahnPoly_of_pos`, the single-coordinate specialization `J = {i}`
   (`hahnTotalDiffOp_typeOneHahnPoly_singleton`), and the total radial sum specialization
   `J = Finset.univ` (`hahnTotalDiffOp_typeOneHahnPoly_univ` and
   `hahnMinorDiffOp_typeOneHahnPoly_univ_eq_zero`).

## Main declarations

* Definitions & degree bounds: `Papers.arxiv_2305_09170.subsetParamSum`,
  `Papers.arxiv_2305_09170.subsetParamSum_def`,
  `Papers.arxiv_2305_09170.subsetParamSum_singleton`,
  `Papers.arxiv_2305_09170.subsetParamSum_univ`,
  `Papers.arxiv_2305_09170.typeOneHahnPoly`,
  `Papers.arxiv_2305_09170.typeOneHahnPoly_def`,
  `Papers.arxiv_2305_09170.eval_typeOneHahnPoly`,
  `Papers.arxiv_2305_09170.totalDegree_typeOneHahnPoly_le`,
  `Papers.arxiv_2305_09170.typeOneHahnPoly_mem_restrictTotalDegree`,
  `Papers.arxiv_2305_09170.typeOneHahnPoly_injective_of_pos`.
* Operator reduction on `x_J`:
  `Papers.arxiv_2305_09170.coordShiftPos_aeval_subsetCoordPoly_of_mem`,
  `Papers.arxiv_2305_09170.coordShiftPos_aeval_subsetCoordPoly_of_notMem`,
  `Papers.arxiv_2305_09170.coordShiftNeg_aeval_subsetCoordPoly_of_mem`,
  `Papers.arxiv_2305_09170.coordShiftNeg_aeval_subsetCoordPoly_of_notMem`,
  `Papers.arxiv_2305_09170.coordShiftExch_aeval_subsetCoordPoly_of_mem`,
  `Papers.arxiv_2305_09170.coordShiftExch_aeval_subsetCoordPoly_of_notMem`,
  `Papers.arxiv_2305_09170.coordShiftExch_aeval_subsetCoordPoly_of_mem_notMem`,
  `Papers.arxiv_2305_09170.coordShiftExch_aeval_subsetCoordPoly_of_notMem_mem`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_aeval_subsetCoordPoly`.
* Eigenvalue theorems: `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly_of_pos`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly_singleton`,
  `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly_univ`,
  `Papers.arxiv_2305_09170.hahnMinorDiffOp_typeOneHahnPoly_univ_eq_zero`.

## Source correspondence

* Ryu Sasaki, "Multivariate Hahn polynomials and difference equations", arXiv:2305.09170v3:
  * `\label{sec:typeone}` (single-coordinate & total radial cases):
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly_singleton`,
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly_univ`,
    `Papers.arxiv_2305_09170.hahnMinorDiffOp_typeOneHahnPoly_univ_eq_zero`
  * `\label{xjdef}`: `Papers.arxiv_2305_09170.subsetParamSum`,
    `Papers.arxiv_2305_09170.typeOneHahnPoly`
  * `Proposition \ref{prop:single}`, `\label{HxJ}`:
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly`,
    `Papers.arxiv_2305_09170.hahnTotalDiffOp_typeOneHahnPoly_of_pos`,
    `Papers.arxiv_2305_09170.typeOneHahnPoly_injective_of_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset
open scoped Polynomial

section Helpers

private lemma eval_aeval_mvPoly {n : ℕ} (x : Fin n → ℝ) (q : MvPolynomial (Fin n) ℝ) (p : ℝ[X]) :
    MvPolynomial.eval x (Polynomial.aeval q p) = p.eval (MvPolynomial.eval x q) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval x).comp (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) =
      RingHom.id ℝ := RingHom.ext fun r ↦ MvPolynomial.eval_C r
  rw [hcomp]
  rfl

private lemma algEquiv_aeval_mvPoly {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) (p : ℝ[X]) :
    φ (Polynomial.aeval q p) = Polynomial.aeval (φ q) p := by
  refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun k c ↦ ?_)
  · simp [hp₁, hp₂]
  · simp only [Polynomial.aeval_monomial, map_mul, map_pow, mul_eq_mul_right_iff]
    exact Or.inl (AlgEquiv.commutes φ c)

private lemma aeval_comp_mvPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (r p : ℝ[X]) :
    Polynomial.aeval q (p.comp r) = Polynomial.aeval (Polynomial.aeval q r) p :=
  Polynomial.aeval_comp q

private lemma totalDegree_subsetCoordPoly_le {n : ℕ} (J : Finset (Fin n)) :
    (subsetCoordPoly J).totalDegree ≤ 1 := by
  rw [subsetCoordPoly_def]
  exact totalDegree_finsetSum_le fun k _ ↦ by simp [totalDegree_X]

private lemma totalDegree_aeval_le {n : ℕ} {q : MvPolynomial (Fin n) ℝ} (hq : q.totalDegree ≤ 1)
    (p : ℝ[X]) : (Polynomial.aeval q p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  have hkdeg : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  calc
    (C (p.coeff k) * q ^ k).totalDegree
        ≤ (C (p.coeff k)).totalDegree + (q ^ k).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + k * q.totalDegree := add_le_add (by simp) (totalDegree_pow q k)
    _ ≤ k * 1 := by simpa using Nat.mul_le_mul_left k hq
    _ ≤ p.natDegree := by simpa using hkdeg

private lemma eval_one_hahnPoly (a b N : ℝ) (m : ℕ) :
    (hahnPoly a b N m).eval 1 = 1 - (m : ℝ) * ((m : ℝ) + a + b - 1) / (a * N) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [eval_hahnPoly, sum_range_succ', sum_range_succ']
    have hrest :
        ∑ j ∈ range m,
          ((ascPochhammer ℝ (j + 2)).eval (-((m + 1 : ℕ) : ℝ)) *
            (ascPochhammer ℝ (j + 2)).eval (((m + 1 : ℕ) : ℝ) + a + b - 1) *
            (ascPochhammer ℝ (j + 2)).eval (-1)) /
            ((ascPochhammer ℝ (j + 2)).eval a * (ascPochhammer ℝ (j + 2)).eval (-N) *
              ((j + 2).factorial : ℝ)) = 0 := by
      refine sum_eq_zero fun j _ ↦ ?_
      have hpoch : (ascPochhammer ℝ (j + 2)).eval (-1 : ℝ) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        exact ⟨1, by omega, by norm_num⟩
      simp [hpoch]
    rw [hrest]
    simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, zero_add]
    ring

end Helpers

/-! ### 1. Subset Parameter Sum and Type-One Hahn Eigenpolynomials -/

section TypeOneDefinition

/-- The subset parameter sum `a_J = ∑ j ∈ J, a j` over a coordinate subset `J`. -/
def subsetParamSum {n : ℕ} (a : Fin n → ℝ) (J : Finset (Fin n)) : ℝ := ∑ j ∈ J, a j

theorem subsetParamSum_def {n : ℕ} (a : Fin n → ℝ) (J : Finset (Fin n)) :
    subsetParamSum a J = ∑ j ∈ J, a j := rfl

@[simp, grind =]
theorem subsetParamSum_singleton {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    subsetParamSum a {i} = a i := by simp [subsetParamSum_def]

@[simp, grind =]
theorem subsetParamSum_univ {n : ℕ} (a : Fin n → ℝ) :
    subsetParamSum a Finset.univ = ∑ i : Fin n, a i := rfl

@[simp]
theorem subsetParamSum_empty {n : ℕ} (a : Fin n → ℝ) :
    subsetParamSum a ∅ = 0 := by simp [subsetParamSum_def]

/-- The type-one multivariate Hahn eigenpolynomial `H_m(x_J; a_J, |a| + b - a_J, N)` associated
with a coordinate index subset `J : Finset (Fin n)`. -/
noncomputable def typeOneHahnPoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (J : Finset (Fin n))
    (m : ℕ) : MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (subsetCoordPoly J)
    (hahnPoly (subsetParamSum a J) (∑ i : Fin n, a i + b - subsetParamSum a J) N m)

theorem typeOneHahnPoly_def {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (J : Finset (Fin n)) (m : ℕ) :
    typeOneHahnPoly a b N J m =
      Polynomial.aeval (subsetCoordPoly J)
        (hahnPoly (subsetParamSum a J) (∑ i : Fin n, a i + b - subsetParamSum a J) N m) := rfl

@[simp, grind =]
theorem typeOneHahnPoly_zero {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (J : Finset (Fin n)) :
    typeOneHahnPoly a b N J 0 = 1 := by simp [typeOneHahnPoly_def]

/-- Single-coordinate form `H_m(x_i; a_i, |a| + b - a_i, N)` of `typeOneHahnPoly a b N {i} m`. -/
theorem typeOneHahnPoly_singleton {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (i : Fin n) (m : ℕ) :
    typeOneHahnPoly a b N {i} m =
      Polynomial.aeval (X i) (hahnPoly (a i) (∑ r : Fin n, a r + b - a i) N m) := by
  simp [typeOneHahnPoly_def, subsetCoordPoly_def]

/-- Total-coordinate form `H_m(|x|; |a|, b, N)` of `typeOneHahnPoly a b N Finset.univ m`. -/
theorem typeOneHahnPoly_univ {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (m : ℕ) :
    typeOneHahnPoly a b N Finset.univ m =
      Polynomial.aeval (totalCoordPoly n) (hahnPoly (∑ i : Fin n, a i) b N m) := by
  simp [typeOneHahnPoly_def]

/-- Pointwise evaluation of `typeOneHahnPoly a b N J m` at `x : Fin n → ℝ`. -/
@[simp, grind =]
theorem eval_typeOneHahnPoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (J : Finset (Fin n))
    (m : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (typeOneHahnPoly a b N J m) =
      (hahnPoly (subsetParamSum a J) (∑ i : Fin n, a i + b - subsetParamSum a J) N m).eval
        (∑ j ∈ J, x j) := by
  rw [typeOneHahnPoly_def, eval_aeval_mvPoly, eval_subsetCoordPoly]

/-- Total-degree upper bound `(typeOneHahnPoly a b N J m).totalDegree ≤ m`. -/
theorem totalDegree_typeOneHahnPoly_le {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (J : Finset (Fin n)) (m : ℕ) :
    (typeOneHahnPoly a b N J m).totalDegree ≤ m := by
  rw [typeOneHahnPoly_def]
  exact (totalDegree_aeval_le (totalDegree_subsetCoordPoly_le J) _).trans
    (natDegree_hahnPoly_le _ _ _ m)

/-- Every type-one Hahn eigenpolynomial of degree `m ≤ M` lies in
`restrictTotalDegree (Fin n) ℝ M`. -/
theorem typeOneHahnPoly_mem_restrictTotalDegree {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (J : Finset (Fin n)) {m M : ℕ} (hmM : m ≤ M) :
    typeOneHahnPoly a b N J m ∈ restrictTotalDegree (Fin n) ℝ M :=
  (mem_restrictTotalDegree (Fin n) M _).mpr
    ((totalDegree_typeOneHahnPoly_le a b N J m).trans hmM)

/-- For `a i > 0`, `b ≥ 0`, and `1 ≤ m ≤ N`, distinct nonempty subsets `J : Finset (Fin n)` yield
distinct type-one Hahn eigenpolynomials (giving `2^n - 1` distinct eigenpolynomials of degree
`m`). -/
theorem typeOneHahnPoly_injective_of_pos {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {N m : ℕ}
    (ha : ∀ i, 0 < a i) (hb : 0 ≤ b) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Set.InjOn (fun J : Finset (Fin n) ↦ typeOneHahnPoly a b (N : ℝ) J m)
      { J : Finset (Fin n) | J.Nonempty } := by
  intro J₁ hJ₁ J₂ hJ₂ heq
  dsimp only at heq
  have hmem : ∀ (J : Finset (Fin n)), J.Nonempty → ∀ i : Fin n,
      i ∈ J ↔ MvPolynomial.eval (Pi.single i 1) (typeOneHahnPoly a b (N : ℝ) J m) ≠ 1 := by
    intro J hJ i
    rw [eval_typeOneHahnPoly, Finset.sum_pi_single']
    by_cases hi : i ∈ J
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, eval_one_hahnPoly, ne_eq, sub_eq_self]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have ha_sum_pos : 0 < ∑ r : Fin n, a r :=
        Finset.sum_pos (fun r _ ↦ ha r) ⟨i, Finset.mem_univ i⟩
      have haJ_pos : 0 < subsetParamSum a J := Finset.sum_pos (fun j _ ↦ ha j) hJ
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      simpa [hi] using (div_pos (mul_pos hm_pos (by linarith)) (mul_pos haJ_pos hN_pos)).ne'
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      simp [hi]
  ext i
  rw [hmem J₁ hJ₁ i, hmem J₂ hJ₂ i, heq]

end TypeOneDefinition

/-! ### 2. Shift Actions and Operator Reduction on Univariate Polynomials in `x_J` -/

section OperatorReduction

theorem coordShiftPos_aeval_subsetCoordPoly_of_mem {n : ℕ} {J : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ J) (p : ℝ[X]) :
    coordShiftPos j (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) (p.comp (Polynomial.X + 1)) := by
  rw [algEquiv_aeval_mvPoly, coordShiftPos_subsetCoordPoly_of_mem hj, aeval_comp_mvPoly]
  simp

theorem coordShiftPos_aeval_subsetCoordPoly_of_notMem {n : ℕ} {J : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ J) (p : ℝ[X]) :
    coordShiftPos j (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) p := by
  rw [algEquiv_aeval_mvPoly, coordShiftPos_subsetCoordPoly_of_notMem hj]

theorem coordShiftNeg_aeval_subsetCoordPoly_of_mem {n : ℕ} {J : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ J) (p : ℝ[X]) :
    coordShiftNeg j (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) (p.comp (Polynomial.X - 1)) := by
  rw [algEquiv_aeval_mvPoly, coordShiftNeg_subsetCoordPoly_of_mem hj, aeval_comp_mvPoly]
  simp

theorem coordShiftNeg_aeval_subsetCoordPoly_of_notMem {n : ℕ} {J : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ J) (p : ℝ[X]) :
    coordShiftNeg j (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) p := by
  rw [algEquiv_aeval_mvPoly, coordShiftNeg_subsetCoordPoly_of_notMem hj]

theorem coordShiftExch_aeval_subsetCoordPoly_of_mem {n : ℕ} {J : Finset (Fin n)} {j k : Fin n}
    (hj : j ∈ J) (hk : k ∈ J) (p : ℝ[X]) :
    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) p := by
  rw [algEquiv_aeval_mvPoly, coordShiftExch_subsetCoordPoly_of_mem hj hk]

theorem coordShiftExch_aeval_subsetCoordPoly_of_notMem {n : ℕ} {J : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ J) (hk : k ∉ J) (p : ℝ[X]) :
    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) p := by
  rw [algEquiv_aeval_mvPoly, coordShiftExch_subsetCoordPoly_of_notMem hj hk]

theorem coordShiftExch_aeval_subsetCoordPoly_of_mem_notMem {n : ℕ} {J : Finset (Fin n)}
    {j k : Fin n} (hj : j ∈ J) (hk : k ∉ J) (p : ℝ[X]) :
    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) (p.comp (Polynomial.X - 1)) := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_aeval_subsetCoordPoly_of_mem hj,
    coordShiftPos_aeval_subsetCoordPoly_of_notMem hk]

theorem coordShiftExch_aeval_subsetCoordPoly_of_notMem_mem {n : ℕ} {J : Finset (Fin n)}
    {j k : Fin n} (hj : j ∉ J) (hk : k ∈ J) (p : ℝ[X]) :
    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J) (p.comp (Polynomial.X + 1)) := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_aeval_subsetCoordPoly_of_notMem hj,
    coordShiftPos_aeval_subsetCoordPoly_of_mem hk]

private lemma birth_sum_aeval_subsetCoordPoly {n : ℕ} (a : Fin n → ℝ) (N : ℝ)
    (J : Finset (Fin n)) (p : ℝ[X]) :
    ∑ j : Fin n, (C N - totalCoordPoly n) * (X j + C (a j)) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftPos j (Polynomial.aeval (subsetCoordPoly J) p)) =
      (C N - totalCoordPoly n) * (subsetCoordPoly J + C (subsetParamSum a J)) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
  have hnot :
      ∑ j ∈ Finset.univ.filter (· ∉ J), (C N - totalCoordPoly n) * (X j + C (a j)) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftPos j (Polynomial.aeval (subsetCoordPoly J) p)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [coordShiftPos_aeval_subsetCoordPoly_of_notMem (Finset.mem_filter.mp hj).2, sub_self,
      mul_zero]
  have hmem :
      ∑ j ∈ Finset.univ.filter (· ∈ J), (C N - totalCoordPoly n) * (X j + C (a j)) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftPos j (Polynomial.aeval (subsetCoordPoly J) p)) =
      (C N - totalCoordPoly n) * (subsetCoordPoly J + C (subsetParamSum a J)) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) := by
    have hf : Finset.univ.filter (· ∈ J) = J := by ext j; simp
    rw [hf]
    have hterm : ∀ j ∈ J,
        (C N - totalCoordPoly n) * (X j + C (a j)) *
          (Polynomial.aeval (subsetCoordPoly J) p -
            coordShiftPos j (Polynomial.aeval (subsetCoordPoly J) p)) =
        (C N - totalCoordPoly n) * (X j + C (a j)) *
          Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) := by
      intro j hj
      rw [coordShiftPos_aeval_subsetCoordPoly_of_mem hj, map_sub]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← subsetCoordPoly_def, ← map_sum, ← subsetParamSum_def]
  rw [hmem, hnot, add_zero]

private lemma death_sum_aeval_subsetCoordPoly {n : ℕ} (b N : ℝ) (J : Finset (Fin n)) (p : ℝ[X]) :
    ∑ j : Fin n, X j * (C N - totalCoordPoly n + C b) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftNeg j (Polynomial.aeval (subsetCoordPoly J) p)) =
      subsetCoordPoly J * (C N - totalCoordPoly n + C b) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
  have hnot :
      ∑ j ∈ Finset.univ.filter (· ∉ J), X j * (C N - totalCoordPoly n + C b) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftNeg j (Polynomial.aeval (subsetCoordPoly J) p)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [coordShiftNeg_aeval_subsetCoordPoly_of_notMem (Finset.mem_filter.mp hj).2, sub_self,
      mul_zero]
  have hmem :
      ∑ j ∈ Finset.univ.filter (· ∈ J), X j * (C N - totalCoordPoly n + C b) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftNeg j (Polynomial.aeval (subsetCoordPoly J) p)) =
      subsetCoordPoly J * (C N - totalCoordPoly n + C b) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1)) := by
    have hf : Finset.univ.filter (· ∈ J) = J := by ext j; simp
    rw [hf]
    have hterm : ∀ j ∈ J,
        X j * (C N - totalCoordPoly n + C b) *
          (Polynomial.aeval (subsetCoordPoly J) p -
            coordShiftNeg j (Polynomial.aeval (subsetCoordPoly J) p)) =
        X j * ((C N - totalCoordPoly n + C b) *
          Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1))) := by
      intro j hj
      rw [coordShiftNeg_aeval_subsetCoordPoly_of_mem hj, map_sub, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← subsetCoordPoly_def, mul_assoc]
  rw [hmem, hnot, add_zero]

private lemma exch_sum_aeval_subsetCoordPoly {n : ℕ} (a : Fin n → ℝ) (J : Finset (Fin n))
    (p : ℝ[X]) :
    ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, X j * (X k + C (a k)) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p)) =
      subsetCoordPoly Jᶜ * (subsetCoordPoly J + C (subsetParamSum a J)) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) +
      subsetCoordPoly J * (subsetCoordPoly Jᶜ + C (subsetParamSum a Jᶜ)) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
  have hfJ : Finset.univ.filter (· ∈ J) = J := by ext j; simp
  have hfJc : Finset.univ.filter (· ∉ J) = Jᶜ := by ext j; simp
  rw [hfJ, hfJc]
  have h1 :
      ∑ j ∈ J, ∑ k ∈ Finset.univ.erase j, X j * (X k + C (a k)) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p)) =
      subsetCoordPoly J * (subsetCoordPoly Jᶜ + C (subsetParamSum a Jᶜ)) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1)) := by
    calc
      ∑ j ∈ J, ∑ k ∈ Finset.univ.erase j, X j * (X k + C (a k)) *
          (Polynomial.aeval (subsetCoordPoly J) p -
            coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p))
          = ∑ j ∈ J, X j * ((subsetCoordPoly Jᶜ + C (subsetParamSum a Jᶜ)) *
              Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1))) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (· ∈ J)]
            have hsame :
                ∑ k ∈ (Finset.univ.erase j).filter (· ∈ J), X j * (X k + C (a k)) *
                  (Polynomial.aeval (subsetCoordPoly J) p -
                    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p)) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              rw [coordShiftExch_aeval_subsetCoordPoly_of_mem hj (Finset.mem_filter.mp hk).2,
                sub_self, mul_zero]
            have hdiff : (Finset.univ.erase j).filter (· ∉ J) = Jᶜ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_compl]
              exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun hkj ↦ hk (hkj ▸ hj), hk⟩⟩
            rw [hsame, zero_add, hdiff]
            have hinner : ∀ k ∈ Jᶜ,
                X j * (X k + C (a k)) *
                  (Polynomial.aeval (subsetCoordPoly J) p -
                    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p)) =
                X j * ((X k + C (a k)) *
                  Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1))) := by
              intro k hk
              rw [coordShiftExch_aeval_subsetCoordPoly_of_mem_notMem hj (Finset.mem_compl.mp hk),
                map_sub, mul_assoc]
            rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul,
              Finset.sum_add_distrib, ← subsetCoordPoly_def, ← map_sum, ← subsetParamSum_def]
      _ = subsetCoordPoly J * (subsetCoordPoly Jᶜ + C (subsetParamSum a Jᶜ)) *
            Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1)) := by
          rw [← Finset.sum_mul, ← subsetCoordPoly_def, mul_assoc]
  have h2 :
      ∑ j ∈ Jᶜ, ∑ k ∈ Finset.univ.erase j, X j * (X k + C (a k)) *
        (Polynomial.aeval (subsetCoordPoly J) p -
          coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p)) =
      subsetCoordPoly Jᶜ * (subsetCoordPoly J + C (subsetParamSum a J)) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) := by
    calc
      ∑ j ∈ Jᶜ, ∑ k ∈ Finset.univ.erase j, X j * (X k + C (a k)) *
          (Polynomial.aeval (subsetCoordPoly J) p -
            coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p))
          = ∑ j ∈ Jᶜ, X j * ((subsetCoordPoly J + C (subsetParamSum a J)) *
              Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1))) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (· ∈ J)]
            have hj' : j ∉ J := Finset.mem_compl.mp hj
            have hsame :
                ∑ k ∈ (Finset.univ.erase j).filter (· ∉ J), X j * (X k + C (a k)) *
                  (Polynomial.aeval (subsetCoordPoly J) p -
                    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p)) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              rw [coordShiftExch_aeval_subsetCoordPoly_of_notMem hj' (Finset.mem_filter.mp hk).2,
                sub_self, mul_zero]
            have hdiff : (Finset.univ.erase j).filter (· ∈ J) = J := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
              exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun hkj ↦ hj' (hkj ▸ hk), hk⟩⟩
            rw [hsame, add_zero, hdiff]
            have hinner : ∀ k ∈ J,
                X j * (X k + C (a k)) *
                  (Polynomial.aeval (subsetCoordPoly J) p -
                    coordShiftExch j k (Polynomial.aeval (subsetCoordPoly J) p)) =
                X j * ((X k + C (a k)) *
                  Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1))) := by
              intro k hk
              rw [coordShiftExch_aeval_subsetCoordPoly_of_notMem_mem hj' hk, map_sub, mul_assoc]
            rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul,
              Finset.sum_add_distrib, ← subsetCoordPoly_def, ← map_sum, ← subsetParamSum_def]
      _ = subsetCoordPoly Jᶜ * (subsetCoordPoly J + C (subsetParamSum a J)) *
            Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) := by
          rw [← Finset.sum_mul, ← subsetCoordPoly_def, mul_assoc]
  rw [h1, h2, add_comm]

/-- Action of the total multivariate Hahn difference operator `hahnTotalDiffOp a b N` on any
univariate polynomial `p(x_J)` in the subset coordinate sum `x_J = subsetCoordPoly J`: it reduces
identically to the single-variable Hahn difference operator with parameters `a_J` and
`|a| + b - a_J`. -/
theorem hahnTotalDiffOp_aeval_subsetCoordPoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (J : Finset (Fin n)) (p : ℝ[X]) :
    hahnTotalDiffOp a b N (Polynomial.aeval (subsetCoordPoly J) p) =
      Polynomial.aeval (subsetCoordPoly J)
        (univariateHahnDiffOp (subsetParamSum a J) (∑ i : Fin n, a i + b - subsetParamSum a J) N
          p) := by
  rw [hahnTotalDiffOp_apply_expanded, birth_sum_aeval_subsetCoordPoly,
    death_sum_aeval_subsetCoordPoly, exch_sum_aeval_subsetCoordPoly, univariateHahnDiffOp_apply]
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hcoord : subsetCoordPoly J + subsetCoordPoly Jᶜ = totalCoordPoly n := by
    rw [subsetCoordPoly_def, subsetCoordPoly_def, totalCoordPoly_def, Finset.sum_add_sum_compl]
  have hparam : subsetParamSum a J + subsetParamSum a Jᶜ = ∑ i : Fin n, a i := by
    rw [subsetParamSum_def, subsetParamSum_def, Finset.sum_add_sum_compl]
  rw [← hcoord, ← hparam]
  simp only [map_add, ← MvPolynomial.algebraMap_eq]
  ring

end OperatorReduction

/-! ### 3. Type-One Eigenvalue Equation and Specializations -/

section TypeOneEigenvalue

/-- **Proposition `prop:single`**: for every coordinate subset `J : Finset (Fin n)`,
`typeOneHahnPoly a b N J m` is an eigenpolynomial of `hahnTotalDiffOp a b N` with eigenvalue
`m (m + |a| + b - 1)` whenever `(a_J)_m ≠ 0` and `(-N)_m ≠ 0`. -/
theorem hahnTotalDiffOp_typeOneHahnPoly {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (J : Finset (Fin n)) (m : ℕ)
    (haJ : (ascPochhammer ℝ m).eval (subsetParamSum a J) ≠ 0)
    (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    hahnTotalDiffOp a b N (typeOneHahnPoly a b N J m) =
      ((m : ℝ) * ((m : ℝ) + ∑ i : Fin n, a i + b - 1)) • typeOneHahnPoly a b N J m := by
  rw [typeOneHahnPoly_def, hahnTotalDiffOp_aeval_subsetCoordPoly,
    univariateHahnDiffOp_hahnPoly _ _ N m haJ hN, map_mul, Polynomial.aeval_C, ← Algebra.smul_def]
  have heig :
      (m : ℝ) * ((m : ℝ) + subsetParamSum a J + (∑ i : Fin n, a i + b - subsetParamSum a J) - 1) =
        (m : ℝ) * ((m : ℝ) + ∑ i : Fin n, a i + b - 1) := by ring
  rw [heig]

/-- Positive-parameter specialization of `hahnTotalDiffOp_typeOneHahnPoly` for `N : ℕ`,
`∀ i, 0 < a i`, nonempty `J`, and `m ≤ N`. -/
theorem hahnTotalDiffOp_typeOneHahnPoly_of_pos {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {J : Finset (Fin n)} {N m : ℕ} (ha : ∀ i, 0 < a i) (hJ : J.Nonempty) (hm : m ≤ N) :
    hahnTotalDiffOp a b (N : ℝ) (typeOneHahnPoly a b (N : ℝ) J m) =
      ((m : ℝ) * ((m : ℝ) + ∑ i : Fin n, a i + b - 1)) • typeOneHahnPoly a b (N : ℝ) J m := by
  have haJ : 0 < subsetParamSum a J := Finset.sum_pos (fun j _ ↦ ha j) hJ
  rw [typeOneHahnPoly_def, hahnTotalDiffOp_aeval_subsetCoordPoly,
    univariateHahnDiffOp_hahnPoly_of_pos _ haJ hm, map_mul, Polynomial.aeval_C, ← Algebra.smul_def]
  have heig :
      (m : ℝ) * ((m : ℝ) + subsetParamSum a J + (∑ i : Fin n, a i + b - subsetParamSum a J) - 1) =
        (m : ℝ) * ((m : ℝ) + ∑ i : Fin n, a i + b - 1) := by ring
  rw [heig]

/-- Single-coordinate specialization `J = {i}` of `Proposition \ref{prop:single}`:
`H_m(x_i; a_i, |a| + b - a_i, N)` is an eigenpolynomial of `hahnTotalDiffOp a b N` with eigenvalue
`m (m + |a| + b - 1)`. -/
theorem hahnTotalDiffOp_typeOneHahnPoly_singleton {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (i : Fin n) (m : ℕ)
    (hai : (ascPochhammer ℝ m).eval (a i) ≠ 0)
    (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    hahnTotalDiffOp a b N (typeOneHahnPoly a b N {i} m) =
      ((m : ℝ) * ((m : ℝ) + ∑ r : Fin n, a r + b - 1)) • typeOneHahnPoly a b N {i} m :=
  hahnTotalDiffOp_typeOneHahnPoly a b N {i} m (by simpa using hai) hN

/-- Total radial sum specialization `J = Finset.univ` of `Proposition \ref{prop:single}`:
`H_m(|x|; |a|, b, N)` is an eigenpolynomial of `hahnTotalDiffOp a b N` with eigenvalue
`m (m + |a| + b - 1)`. -/
theorem hahnTotalDiffOp_typeOneHahnPoly_univ {n : ℕ} (a : Fin n → ℝ) (b N : ℝ) (m : ℕ)
    (ha : (ascPochhammer ℝ m).eval (∑ i : Fin n, a i) ≠ 0)
    (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    hahnTotalDiffOp a b N (typeOneHahnPoly a b N Finset.univ m) =
      ((m : ℝ) * ((m : ℝ) + ∑ i : Fin n, a i + b - 1)) •
        typeOneHahnPoly a b N Finset.univ m :=
  hahnTotalDiffOp_typeOneHahnPoly a b N Finset.univ m (by simpa using ha) hN

/-- Every nested exchange difference operator `hahnMinorDiffOp a r` annihilates any polynomial in
the total coordinate sum `|x| = totalCoordPoly n`. -/
theorem hahnMinorDiffOp_aeval_totalCoordPoly {n : ℕ} (a : Fin n → ℝ) (r : ℕ) (p : ℝ[X]) :
    hahnMinorDiffOp a r (Polynomial.aeval (totalCoordPoly n) p) = 0 := by
  rw [hahnMinorDiffOp_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← subsetCoordPoly_univ,
    coordShiftExch_aeval_subsetCoordPoly_of_mem (Finset.mem_univ j) (Finset.mem_univ k),
    sub_self, mul_zero]

/-- In particular, `hahnMinorDiffOp a r` annihilates the total radial type-one eigenpolynomial
`typeOneHahnPoly a b N Finset.univ m` (so `H̃_T` reduces to `H̃_0` on `H_m(|x|; |a|, b, N)`). -/
theorem hahnMinorDiffOp_typeOneHahnPoly_univ_eq_zero {n : ℕ} (a : Fin n → ℝ) (r : ℕ)
    (b N : ℝ) (m : ℕ) :
    hahnMinorDiffOp a r (typeOneHahnPoly a b N Finset.univ m) = 0 := by
  rw [typeOneHahnPoly_univ]
  exact hahnMinorDiffOp_aeval_totalCoordPoly a r _

end TypeOneEigenvalue

end Papers.arxiv_2305_09170
