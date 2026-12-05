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

public import Papers.arxiv_2305_09170.MultivariateTypeTwo
public import Papers.arxiv_2305_09170.TypeOneEigenpoly

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# General Multivariate Hahn Eigenpolynomials and Eigenrelations

Formalizes Section 4 (`\label{sec:geneig}`, `Theorem \ref{theo:ii-1}`,
`Theorem \ref{theo:genfb}`, `Theorem \ref{theo:eigensR}`, and `\label{sol1}`, `\label{Htieq}` of
`Theorem \ref{theo:main}`) of Ryu Sasaki, "Multivariate Hahn
polynomials and difference equations", `arXiv:2305.09170v3`, under standard Lean axioms.

## Source correspondence

* `Theorem \ref{theo:ii-1}`, `\label{sumii-1}`: `hahnMinorDiffOp_adjacent_typeTwoHahnPoly`
* `\label{Ridef}`, `\label{Rieig}`: `hahnTypeTwoProd`, `hahnMinorDiffOp_hahnTypeTwoProd_self`
* `Theorem \ref{theo:genfb}`, `\label{gback}`:
  `hahnTypeTwoProd_forward_recursion`, `hahnTypeTwoProd_backward_recursion`
* `Theorem \ref{theo:eigensR}`, `\label{eig0G}`:
  `hahnTotalDiffOp_hahnTypeTwoProd`, `hahnMinorDiffOp_hahnTypeTwoProd_of_le`,
  `hahnMinorDiffOp_hahnTypeTwoProd_self`, `hahnMinorDiffOp_hahnTypeTwoProd_of_le_op`
* `Theorem \ref{theo:main}`, `\label{Htieq}`:
  `multivariateHahnPoly`, `eval_multivariateHahnPoly`,
  `hahnTotalDiffOp_multivariateHahnPoly`, `hahnMinorDiffOp_multivariateHahnPoly`.

## Formalization Notes

* In `arXiv:2305.09170v3`, eq. `\label{eig0G}` (`Theorem \ref{theo:eigensR}`) states
  `\widetilde{\mathcal{H}}_j \mathcal{R}^{(i)} = 0` for `j > i`, and eq. `\label{Htieq}`
  (`Theorem \ref{theo:main}`) states `\widetilde{\mathcal{H}}_i \mathcal{P}_{\bm m} =
  |m|(|m| + \sum_{j=i}^n a_j - 1)\mathcal{P}_{\bm m}` for `i = 1, \ldots, n - 1`. Because
  `\mathcal{R}^{(i)}` contains factors `\mathcal{P}^{(j)}, \ldots, \mathcal{P}^{(n-1)}` and
  `H_{m_0}` depends only on `|x|`, the actual eigenvalue of `\widetilde{\mathcal{H}}_i` on both
  `\mathcal{R}^{(1)}` and `\mathcal{P}_{\bm m}` is
  `(\sum_{k=i}^{n-1} m_k)(\sum_{k=i}^{n-1} m_k + \sum_{j=i}^n a_j - 1)`; see
  `hahnMinorDiffOp_hahnTypeTwoProd_paper_disproof` and
  `hahnMinorDiffOp_multivariateHahnPoly_paper_disproof`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset
open scoped Polynomial

/-! ### 1. Degree Sums and Shifted Bivariate Embedding Helpers -/

section Helpers

/-- Sum of higher angular degrees `∑_{j=1}^{n-1} m_j` in 0-based `Fin n` indexing. -/
def higherDegSum {n : ℕ} (m : Fin n → ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ)

theorem higherDegSum_def {n : ℕ} (m : Fin n → ℕ) :
    higherDegSum m = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ) := rfl

/-- Tail sum `∑_{k=r+2}^{n-1} m_k` above variable index `r` in 0-based `Fin n`. -/
def tailDegSum {n : ℕ} (m : Fin n → ℕ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r + 1 < (k : ℕ)), (m k : ℝ)

theorem tailDegSum_def {n : ℕ} (m : Fin n → ℕ) (r : ℕ) :
    tailDegSum m r = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r + 1 < (k : ℕ)), (m k : ℝ) := rfl

private lemma filter_lt_eq_filter_le_succ {n : ℕ} (r : ℕ) :
    (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ) := by
  ext k; simp only [mem_filter, mem_univ, true_and]; omega

private lemma filter_succ_le_eq_gt {n r : ℕ} (hr : r < n) :
    (univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ)) =
      univ.filter fun k : Fin n ↦ (⟨r, hr⟩ : Fin n) < k := by
  ext k; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega

private lemma sum_filter_le_split {n : ℕ} (f : Fin n → ℝ) {r : ℕ} (hr : r + 1 ≤ n) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), f k =
      f ⟨r, by omega⟩ + ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)), f k := by
  set S := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ); set j₀ : Fin n := ⟨r, by omega⟩
  have herase : S.erase j₀ = univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ) := by
    ext ⟨k, hk⟩; simp only [S, j₀, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.mk.injEq]
    omega
  rw [← Finset.add_sum_erase S f (mem_filter.mpr ⟨mem_univ j₀, le_rfl⟩), herase]

private lemma sum_filter_lt_eq_succ_add_tailDegSum {n : ℕ} (m : Fin n → ℕ) {r : ℕ}
    (hr : r + 1 < n) :
    (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) =
      (m ⟨r + 1, hr⟩ : ℝ) + tailDegSum m r := by
  rw [filter_lt_eq_filter_le_succ, sum_filter_le_split (fun k : Fin n ↦ (m k : ℝ)) hr,
    ← filter_lt_eq_filter_le_succ, ← tailDegSum_def]

private lemma erase_zero_eq_filter_pos {n : ℕ} [NeZero n] :
    (univ : Finset (Fin n)).erase 0 = univ.filter fun k : Fin n ↦ 0 < (k : ℕ) := by
  ext k; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq, Fin.ext_iff,
    Fin.val_zero]; omega

private lemma sum_univ_nat_eq_zero_add_filter {n : ℕ} [NeZero n] (m : Fin n → ℕ) :
    (∑ i : Fin n, m i) = m 0 + ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k := by
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin n)), erase_zero_eq_filter_pos]

private lemma sum_bilinear_diff {ι : Type*} (s : Finset ι) (a c c' : ℝ) (u v v' : ι → ℝ) :
    ∑ k ∈ s, a * u k * (v k * c - v' k * c') =
      a * c * (∑ k ∈ s, u k * v k) - a * c' * (∑ k ∈ s, u k * v' k) := by
  have h : ∀ k ∈ s, a * u k * (v k * c - v' k * c') =
      a * c * (u k * v k) - a * c' * (u k * v' k) := fun k _ ↦ by ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private noncomputable def shiftedEmbedBivPoly {n : ℕ} (j : Fin n) (d : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval ![X j, tailCoordPoly j - C d] p

private noncomputable def shiftedTypeTwoBivFactor {n : ℕ} (a : Fin n → ℝ) (j : Fin n)
    (d : ℝ) (deg : ℕ) : MvPolynomial (Fin n) ℝ :=
  shiftedEmbedBivPoly j d (hahnTypeTwoBivPoly (a j) (tailParamSum a j + 2 * d) deg)

private lemma eval_shiftedEmbedBivPoly {n : ℕ} (j : Fin n) (d : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    eval x (shiftedEmbedBivPoly j d p) = eval ![x j, eval x (tailCoordPoly j) - d] p := by
  have hcomp : (MvPolynomial.aeval x).comp (MvPolynomial.aeval ![X j, tailCoordPoly j - C d]) =
      MvPolynomial.aeval ![x j, eval x (tailCoordPoly j) - d] := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_; fin_cases k <;> simp
  exact DFunLike.congr_fun hcomp p

private lemma eval_tailCoordPoly_pos_self {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    eval (x + Pi.single j 1) (tailCoordPoly j) = eval x (tailCoordPoly j) := by
  have h := congrArg (eval x) (coordShiftPos_subsetCoordPoly_of_notMem
    (show j ∉ univ.filter fun r : Fin n ↦ j < r by simp))
  simpa [eval_coordShiftPos, tailCoordPoly_def, subsetCoordPoly_def] using h

private lemma eval_tailCoordPoly_neg_self {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    eval (x - Pi.single j 1) (tailCoordPoly j) = eval x (tailCoordPoly j) := by
  have h := congrArg (eval x) (coordShiftNeg_subsetCoordPoly_of_notMem
    (show j ∉ univ.filter fun r : Fin n ↦ j < r by simp))
  rw [eval_coordShiftNeg] at h; simp [tailCoordPoly_def]

private lemma eval_shiftedEmbedBivPoly_pos_self {n : ℕ} (j : Fin n) (d : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    eval (x + Pi.single j 1) (shiftedEmbedBivPoly j d p) =
      eval ![x j + 1, eval x (tailCoordPoly j) - d] p := by
  rw [eval_shiftedEmbedBivPoly, eval_tailCoordPoly_pos_self]; simp

private lemma eval_shiftedEmbedBivPoly_pos_gt {n : ℕ} {j k : Fin n} (hjk : j < k) (d : ℝ)
    (x : Fin n → ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    eval (x + Pi.single k 1) (shiftedEmbedBivPoly j d p) =
      eval ![x j, eval x (tailCoordPoly j) - d + 1] p := by
  have ht : eval (x + Pi.single k 1) (tailCoordPoly j) = eval x (tailCoordPoly j) + 1 := by
    have h := congrArg (eval x)
      (coordShiftPos_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ k, hjk⟩))
    simpa [eval_coordShiftPos, tailCoordPoly_def, subsetCoordPoly_def] using h
  have hv : (![(x + Pi.single (M := fun _ ↦ ℝ) k 1) j, eval x (tailCoordPoly j) + 1 - d] :
      Fin 2 → ℝ) = ![x j, eval x (tailCoordPoly j) - d + 1] := by
    ext idx; fin_cases idx <;> simp [ne_of_lt hjk]; ring
  rw [eval_shiftedEmbedBivPoly, ht, hv]

private lemma eval_shiftedEmbedBivPoly_neg_self {n : ℕ} (j : Fin n) (d : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    eval (x - Pi.single j 1) (shiftedEmbedBivPoly j d p) =
      eval ![x j - 1, eval x (tailCoordPoly j) - d] p := by
  rw [eval_shiftedEmbedBivPoly, eval_tailCoordPoly_neg_self]; simp

private lemma eval_shiftedEmbedBivPoly_neg_gt {n : ℕ} {j k : Fin n} (hjk : j < k) (d : ℝ)
    (x : Fin n → ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    eval (x - Pi.single k 1) (shiftedEmbedBivPoly j d p) =
      eval ![x j, eval x (tailCoordPoly j) - d - 1] p := by
  have ht : eval (x - Pi.single k 1) (tailCoordPoly j) = eval x (tailCoordPoly j) - 1 := by
    have h := congrArg (eval x)
      (coordShiftNeg_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ k, hjk⟩))
    rw [eval_coordShiftNeg] at h; simpa [tailCoordPoly_def, subsetCoordPoly_def] using h
  have hv : (![(x - Pi.single (M := fun _ ↦ ℝ) k 1) j, eval x (tailCoordPoly j) - 1 - d] :
      Fin 2 → ℝ) = ![x j, eval x (tailCoordPoly j) - d - 1] := by
    ext idx; fin_cases idx <;> simp [ne_of_lt hjk]; ring
  rw [eval_shiftedEmbedBivPoly, ht, hv]

private lemma totalDegree_tailCoordPoly_sub_C_le {n : ℕ} (j : Fin n) (d : ℝ) :
    (tailCoordPoly j - C d).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [tailCoordPoly_def]; exact totalDegree_finsetSum_le fun r _ ↦ (totalDegree_X (R := ℝ) r).le
  · rw [← map_neg C, totalDegree_C]; exact Nat.zero_le 1

private lemma totalDegree_shiftedEmbedBivPoly_le {n : ℕ} (j : Fin n) (d : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : (shiftedEmbedBivPoly j d p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, shiftedEmbedBivPoly, map_sum]
  refine totalDegree_finsetSum_le fun e he ↦ ?_
  let f : Fin 2 → MvPolynomial (Fin n) ℝ := ![X j, tailCoordPoly j - C d]
  have hmp := map_prod (MvPolynomial.aeval f)
    (fun k : Fin 2 ↦ (X k : MvPolynomial (Fin 2) ℝ) ^ e k) univ
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, hmp, aeval_C, algebraMap_eq]
  set q : MvPolynomial (Fin n) ℝ := ∏ k : Fin 2, aeval f ((X k : MvPolynomial (Fin 2) ℝ) ^ e k)
  have hk_le : ∀ k : Fin 2, (aeval f (X k : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 := by
    intro k; fin_cases k
    · simp only [aeval_X, f]; exact (totalDegree_X (R := ℝ) j).le
    · simp only [aeval_X, f]; exact totalDegree_tailCoordPoly_sub_C_le j d
  have hprod : q.totalDegree ≤ e.sum fun _ c ↦ c := by
    refine (totalDegree_finsetProd univ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [map_pow]; exact (totalDegree_pow _ _).trans (by nlinarith [hk_le k])
  exact ((by simpa [Algebra.smul_def] using totalDegree_smul_le (p.coeff e) q :
    (C (p.coeff e) * q).totalDegree ≤ q.totalDegree).trans hprod).trans (le_totalDegree he)

private lemma vars_shiftedEmbedBivPoly_subset {n : ℕ} (j : Fin n) (d : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    (shiftedEmbedBivPoly j d p).vars ⊆ univ.filter (fun k : Fin n ↦ j ≤ k) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [shiftedEmbedBivPoly, aeval_monomial, algebraMap_eq]
    refine (vars_mul _ _).trans (union_subset (by simp) ?_)
    refine (vars_prod _).trans (biUnion_subset.mpr fun k _ ↦ (vars_pow _ _).trans ?_)
    fin_cases k
    · simp
    · change (tailCoordPoly j - C d).vars ⊆ univ.filter (fun k : Fin n ↦ j ≤ k)
      have hneg : (-C d : MvPolynomial (Fin n) ℝ).vars = ∅ := by rw [← map_neg C, vars_C]
      rw [sub_eq_add_neg]
      refine (vars_add_subset _ _).trans (union_subset ?_ (by rw [hneg]; exact empty_subset _))
      rw [tailCoordPoly_def]
      refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun r hr v hv ↦ ?_)
      rw [vars_X, mem_singleton] at hv; subst hv
      simp only [mem_filter, mem_univ, true_and] at hr ⊢; exact le_of_lt hr
  | add p q hp hq =>
    rw [shiftedEmbedBivPoly, map_add]; exact (vars_add_subset _ _).trans (union_subset hp hq)

private lemma coordShiftExch_shiftedEmbedBivPoly_of_lt_lt {n : ℕ} {j k l : Fin n}
    (hjk : j < k) (hjl : j < l) (d : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch k l (shiftedEmbedBivPoly j d p) = shiftedEmbedBivPoly j d p := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_coordShiftExch, eval_shiftedEmbedBivPoly, eval_shiftedEmbedBivPoly]
  have h0 : (x - Pi.single (M := fun _ ↦ ℝ) k 1 + Pi.single (M := fun _ ↦ ℝ) l 1) j = x j := by
    simp [ne_of_gt hjk, ne_of_gt hjl]
  have hshift : x - Pi.single (M := fun _ ↦ ℝ) k 1 + Pi.single (M := fun _ ↦ ℝ) l 1 =
      x + (Pi.single (M := fun _ ↦ ℝ) l 1 - Pi.single (M := fun _ ↦ ℝ) k 1) := by abel
  have h1 : eval (x - Pi.single (M := fun _ ↦ ℝ) k 1 + Pi.single (M := fun _ ↦ ℝ) l 1)
      (tailCoordPoly j) = eval x (tailCoordPoly j) := by
    have heq := congrArg (eval x) (coordShiftExch_subsetCoordPoly_of_mem
      (mem_filter.mpr ⟨mem_univ k, hjk⟩) (mem_filter.mpr ⟨mem_univ l, hjl⟩))
    rw [hshift]; simpa [eval_coordShiftExch, tailCoordPoly_def, subsetCoordPoly_def] using heq
  rw [h0, h1]

end Helpers

/-! ### 2. Adjacent Product Eigenrelation (`Theorem \ref{theo:ii-1}`) -/

section AdjacentEigenrelation

private lemma hahnMinorDiffOp_pred_mul_of_rec {n : ℕ} (a : Fin n → ℝ) {r : ℕ} (hr : r + 1 < n)
    (R : MvPolynomial (Fin n) ℝ) (d : ℝ) (m_lo : ℕ)
    (hvars : ∀ k ∈ R.vars, r + 1 ≤ (k : ℕ))
    (heig : hahnMinorDiffOp a (r + 1) R =
      (d * (d + ∑ j ∈ univ.filter (fun j : Fin n ↦ r + 1 ≤ (j : ℕ)), a j - 1)) • R)
    (hfor : ∀ x : Fin n → ℝ,
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
        (x k + a k) * eval (x + Pi.single k 1) R =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)), (x k + a k)) + d) * eval x R)
    (hback : ∀ x : Fin n → ℝ,
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
        x k * eval (x - Pi.single k 1) R =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)), x k) - d) * eval x R) :
    let iPrev : Fin n := ⟨r, by omega⟩
    let P_lo := shiftedTypeTwoBivFactor a iPrev d m_lo
    hahnMinorDiffOp a r (R * P_lo) =
      (((m_lo : ℝ) + d) * (((m_lo : ℝ) + d) +
        ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j - 1)) • (R * P_lo) := by
  intro iPrev P_lo
  set S_r := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)
  set S_hi := univ.filter fun j : Fin n ↦ r + 1 ≤ (j : ℕ)
  have hiPrev_mem : iPrev ∈ S_r := by simp [S_r, iPrev]
  have hSr_erase : S_r.erase iPrev = S_hi := by
    ext ⟨k, hk⟩; simp only [S_r, S_hi, iPrev, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
      Fin.mk.injEq]; omega
  have hiPrev_not_R : iPrev ∉ R.vars := fun hv ↦ by
    have hvr := hvars iPrev hv; dsimp [iPrev] at hvr; omega
  have hsplit_op :
      hahnMinorDiffOp a r (R * P_lo) =
        hahnMinorDiffOp a (r + 1) R * P_lo +
          ∑ k ∈ S_hi, X iPrev * (X k + C (a k)) *
            (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo) +
          ∑ j ∈ S_hi, X j * (X iPrev + C (a iPrev)) *
            (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo) := by
    rw [hahnMinorDiffOp_def, subsetExchangeOp_apply, ← Finset.add_sum_erase S_r _ hiPrev_mem,
      hSr_erase, hahnMinorDiffOp_def, subsetExchangeOp_apply]
    have hhi_sum :
        ∑ j ∈ S_hi, ∑ k ∈ S_r.erase j,
            X j * (X k + C (a k)) * (R * P_lo - coordShiftExch j k (R * P_lo)) =
          (∑ j ∈ S_hi, ∑ k ∈ S_hi.erase j,
              X j * (X k + C (a k)) * (R - coordShiftExch j k R)) * P_lo +
            ∑ j ∈ S_hi, X j * (X iPrev + C (a iPrev)) *
              (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : iPrev ≠ j := fun h ↦ by
        have hjr := (mem_filter.mp hj).2; rw [← h] at hjr; dsimp [iPrev] at hjr; omega
      have herase2 : (S_r.erase j).erase iPrev = S_hi.erase j := by
        ext ⟨k, hk⟩; simp only [S_r, S_hi, iPrev, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
          Fin.mk.injEq]; omega
      rw [← Finset.add_sum_erase (S_r.erase j) _
        (mem_erase.mpr ⟨hj_ne, mem_filter.mpr ⟨mem_univ iPrev, le_rfl⟩⟩), herase2, add_comm,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hj' : iPrev < j := Nat.lt_of_succ_le (mem_filter.mp hj).2
        have hk' : iPrev < k := Nat.lt_of_succ_le (mem_filter.mp (mem_erase.mp hk).2).2
        dsimp only [P_lo, shiftedTypeTwoBivFactor]
        rw [map_mul, coordShiftExch_shiftedEmbedBivPoly_of_lt_lt hj' hk' d _]; ring
      · rw [map_mul, coordShiftExch_eq_comp', coordShiftPos_of_notMem_vars hiPrev_not_R]
    rw [hhi_sum]
    have hprev_sum :
        ∑ k ∈ S_hi, X iPrev * (X k + C (a k)) * (R * P_lo - coordShiftExch iPrev k (R * P_lo)) =
          ∑ k ∈ S_hi, X iPrev * (X k + C (a k)) *
            (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, coordShiftExch_eq_comp, coordShiftNeg_of_notMem_vars hiPrev_not_R]
    rw [hprev_sum]; ring
  refine MvPolynomial.funext fun x ↦ ?_
  rw [hsplit_op, heig]
  set Q := hahnTypeTwoBivPoly (a iPrev) (tailParamSum a iPrev + 2 * d) m_lo
  set x0 := x iPrev; set a0 := a iPrev
  set y := eval x (tailCoordPoly iPrev); set β0 := tailParamSum a iPrev
  have hfilt : S_hi = univ.filter fun k : Fin n ↦ iPrev < k := filter_succ_le_eq_gt (by omega)
  have hy_eq : ∑ k ∈ S_hi, x k = y := by dsimp only [y]; rw [hfilt, eval_tailCoordPoly]
  have hβ_eq : ∑ k ∈ S_hi, a k = β0 := by dsimp only [β0]; rw [hfilt, tailParamSum_def]
  have hPlo_x : eval x P_lo = eval ![x0, y - d] Q := eval_shiftedEmbedBivPoly iPrev d x Q
  have hPlo_prev_hi : ∀ k ∈ S_hi,
      eval x (coordShiftExch iPrev k P_lo) = eval ![x0 - 1, y - d + 1] Q := fun k hk ↦ by
    have hik : iPrev < k := Nat.lt_of_succ_le (mem_filter.mp hk).2
    rw [coordShiftExch_eq_comp', eval_coordShiftNeg, eval_coordShiftPos]
    dsimp only [P_lo, shiftedTypeTwoBivFactor]
    rw [eval_shiftedEmbedBivPoly_pos_gt hik, eval_tailCoordPoly_neg_self]
    dsimp only [y, Q]; simp [x0]
  have hPlo_hi_prev : ∀ j ∈ S_hi,
      eval x (coordShiftExch j iPrev P_lo) = eval ![x0 + 1, y - d - 1] Q := fun j hj ↦ by
    have hij : iPrev < j := Nat.lt_of_succ_le (mem_filter.mp hj).2
    rw [coordShiftExch_eq_comp, eval_coordShiftPos, eval_coordShiftNeg]
    dsimp only [P_lo, shiftedTypeTwoBivFactor]
    rw [eval_shiftedEmbedBivPoly_neg_gt hij, eval_tailCoordPoly_pos_self]
    dsimp only [y, Q]; simp [x0]
  have hsum1 :
      eval x (∑ k ∈ S_hi, X iPrev * (X k + C (a k)) *
        (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo)) =
      eval x R * (x0 * (y + β0) * eval ![x0, y - d] Q -
        x0 * (y + β0 + d) * eval ![x0 - 1, y - d + 1] Q) := by
    rw [map_sum]
    have ht : ∀ k ∈ S_hi,
        eval x (X iPrev * (X k + C (a k)) *
          (R * P_lo - coordShiftPos k R * coordShiftExch iPrev k P_lo)) =
        x0 * eval ![x0, y - d] Q * ((x k + a k) * eval x R) -
          x0 * eval ![x0 - 1, y - d + 1] Q * ((x k + a k) * eval (x + Pi.single k 1) R) :=
      fun k hk ↦ by
        simp only [map_mul, map_add, map_sub, eval_X, eval_C, eval_coordShiftPos, hPlo_x,
          hPlo_prev_hi k hk]; dsimp only [x0]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, hfor x, Finset.sum_add_distrib, hy_eq, hβ_eq]; ring
  have hsum2 :
      eval x (∑ j ∈ S_hi, X j * (X iPrev + C a0) *
        (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo)) =
      eval x R * (y * (x0 + a0) * eval ![x0, y - d] Q -
        (y - d) * (x0 + a0) * eval ![x0 + 1, y - d - 1] Q) := by
    rw [map_sum]
    have ht : ∀ j ∈ S_hi,
        eval x (X j * (X iPrev + C a0) *
          (R * P_lo - coordShiftNeg j R * coordShiftExch j iPrev P_lo)) =
        (x0 + a0) * eval ![x0, y - d] Q * (x j * eval x R) -
          (x0 + a0) * eval ![x0 + 1, y - d - 1] Q * (x j * eval (x - Pi.single j 1) R) :=
      fun j hj ↦ by
        simp only [map_mul, map_add, map_sub, eval_X, eval_C, eval_coordShiftNeg, hPlo_x,
          hPlo_hi_prev j hj]; dsimp only [x0, a0]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, hy_eq, hback x, hy_eq]; ring
  have hbiv_eig :
      x0 * (y - d + (β0 + 2 * d)) * (eval ![x0, y - d] Q - eval ![x0 - 1, y - d + 1] Q) +
        (y - d) * (x0 + a0) * (eval ![x0, y - d] Q - eval ![x0 + 1, y - d - 1] Q) =
      ((m_lo : ℝ) * ((m_lo : ℝ) + a0 + (β0 + 2 * d) - 1)) * eval ![x0, y - d] Q := by
    have h := congrArg (eval ![x0, y - d])
      (hahnReducedBivDiffOp_hahnTypeTwoBivPoly a0 (β0 + 2 * d) m_lo)
    simp only [hahnReducedBivDiffOp_apply, map_add, map_mul, map_sub, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_bivShift, Algebra.smul_def,
      algebraMap_eq] at h
    convert h using 2
  have hSr_sum : ∑ j ∈ S_r, a j = a0 + β0 := by
    rw [← Finset.add_sum_erase S_r a hiPrev_mem, hSr_erase, hβ_eq]
  simp only [map_add, map_mul, Algebra.smul_def, algebraMap_eq, eval_C, hsum1, hsum2, hPlo_x,
    hβ_eq, hSr_sum]
  linear_combination eval x R * hbiv_eig

/-- **Theorem `theo:ii-1`**: product of two adjacent type-two Hahn
eigenpolynomials with shifted lower argument and parameter is an eigenpolynomial of
`hahnMinorDiffOp a iPrev.1` with eigenvalue `(m_hi + m_lo)(m_hi + m_lo + a_{i-1} + … + a_n - 1)`. -/
theorem hahnMinorDiffOp_adjacent_typeTwoHahnPoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (hi : 0 < (i : ℕ)) (m_hi m_lo : ℕ) :
    let iPrev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    let P_hi := typeTwoHahnPoly a i m_hi
    let P_lo := MvPolynomial.aeval ![X iPrev, tailCoordPoly iPrev - C (m_hi : ℝ)]
      (hahnTypeTwoBivPoly (a iPrev) (tailParamSum a iPrev + 2 * (m_hi : ℝ)) m_lo)
    hahnMinorDiffOp a iPrev.1 (P_hi * P_lo) =
      (((m_hi + m_lo : ℕ) : ℝ) * (((m_hi + m_lo : ℕ) : ℝ) +
        ∑ j ∈ univ.filter (fun j : Fin n ↦ iPrev.1 ≤ (j : ℕ)), a j - 1)) • (P_hi * P_lo) := by
  intro iPrev P_hi P_lo
  have hri : iPrev.1 + 1 = (i : ℕ) := by dsimp [iPrev]; omega
  set S_i := univ.filter fun k : Fin n ↦ iPrev.1 + 1 ≤ (k : ℕ)
  have hi_mem : i ∈ S_i := by simp [S_i, hri]
  have herase : S_i.erase i = univ.filter fun k : Fin n ↦ i < k := by
    ext k; simp only [S_i, hri, mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
  have hvars : ∀ k ∈ P_hi.vars, iPrev.1 + 1 ≤ (k : ℕ) := fun k hk ↦ by
    rw [hri]; exact (mem_filter.mp (vars_embedBivPoly_subset i _ hk)).2
  have heig : hahnMinorDiffOp a (iPrev.1 + 1) P_hi =
      ((m_hi : ℝ) * ((m_hi : ℝ) + ∑ j ∈ S_i, a j - 1)) • P_hi := by
    have hsplit := sum_filter_le_split a (show (i : ℕ) + 1 ≤ n from i.2)
    rw [hri, hahnMinorDiffOp_typeTwoHahnPoly_self, tailParamSum_def]
    simp only [S_i, hri, hsplit, filter_succ_le_eq_gt i.2, Fin.eta]; congr 1; ring
  have hPhi_eq :
      P_hi = shiftedEmbedBivPoly i 0 (hahnTypeTwoBivPoly (a i) (tailParamSum a i) m_hi) := by
    simp [P_hi, typeTwoHahnPoly_def, embedBivPoly_def, shiftedEmbedBivPoly]
  have hfor : ∀ x : Fin n → ℝ,
      ∑ k ∈ S_i, (x k + a k) * eval (x + Pi.single k 1) P_hi =
      ((∑ k ∈ S_i, (x k + a k)) + (m_hi : ℝ)) * eval x P_hi := fun x ↦ by
    rw [← Finset.add_sum_erase S_i _ hi_mem, herase, hPhi_eq, eval_shiftedEmbedBivPoly_pos_self,
      Finset.sum_congr rfl fun k hk ↦ by rw [eval_shiftedEmbedBivPoly_pos_gt (mem_filter.mp hk).2],
      ← Finset.sum_mul, Finset.sum_add_distrib, ← eval_tailCoordPoly, ← tailParamSum_def]
    have hbiv := eval_hahnTypeTwoBivPoly_forward_recursion (a i) (tailParamSum a i)
      (x i) (eval x (tailCoordPoly i)) m_hi
    rw [← Finset.add_sum_erase S_i _ hi_mem, herase, Finset.sum_add_distrib,
      ← eval_tailCoordPoly, ← tailParamSum_def, eval_shiftedEmbedBivPoly]
    simpa [sub_zero, add_assoc, add_left_comm, add_comm] using hbiv
  have hback : ∀ x : Fin n → ℝ,
      ∑ k ∈ S_i, x k * eval (x - Pi.single k 1) P_hi =
      ((∑ k ∈ S_i, x k) - (m_hi : ℝ)) * eval x P_hi := fun x ↦ by
    rw [← Finset.add_sum_erase S_i _ hi_mem, herase, hPhi_eq, eval_shiftedEmbedBivPoly_neg_self,
      Finset.sum_congr rfl fun k hk ↦ by rw [eval_shiftedEmbedBivPoly_neg_gt (mem_filter.mp hk).2],
      ← Finset.sum_mul, ← eval_tailCoordPoly]
    have hbiv := eval_hahnTypeTwoBivPoly_backward_recursion (a i) (tailParamSum a i)
      (x i) (eval x (tailCoordPoly i)) m_hi
    rw [← Finset.add_sum_erase S_i _ hi_mem, herase, ← eval_tailCoordPoly, eval_shiftedEmbedBivPoly]
    simpa [sub_zero, add_assoc, add_left_comm, add_comm] using hbiv
  have hmain := hahnMinorDiffOp_pred_mul_of_rec a (show iPrev.1 + 1 < n by omega)
    P_hi (m_hi : ℝ) m_lo hvars heig hfor hback
  rw [Nat.cast_add, add_comm (m_hi : ℝ) (m_lo : ℝ)]; exact hmain

end AdjacentEigenrelation

/-! ### 3. Hierarchical Product `R^{(r)}`, Generalized Recursions, and Eigenvalues -/

section HierarchicalProduct

/-- Hierarchical product `R^{(r)}(x; a)` of shifted type-two Hahn
eigenpolynomials over indices `r ≤ j` with `j + 1 < n`. -/
noncomputable def hahnTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
    MvPolynomial.aeval ![X j.1, tailCoordPoly j.1 - C (tailDegSum m (j.1 : ℕ))]
      (hahnTypeTwoBivPoly (a j.1) (tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ))
        (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩))

theorem hahnTypeTwoProd_def {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    hahnTypeTwoProd a m r =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
        MvPolynomial.aeval ![X j.1, tailCoordPoly j.1 - C (tailDegSum m (j.1 : ℕ))]
          (hahnTypeTwoBivPoly (a j.1) (tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ))
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩)) := rfl

private noncomputable def prodFactor {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (j : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  if hj : (j : ℕ) + 1 < n then
    shiftedTypeTwoBivFactor a j (tailDegSum m (j : ℕ)) (m ⟨(j : ℕ) + 1, hj⟩)
  else 1

private lemma hahnTypeTwoProd_eq_prod {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    hahnTypeTwoProd a m r =
      ∏ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n), prodFactor a m j := by
  rw [hahnTypeTwoProd_def, ← Finset.prod_attach (univ.filter _) (prodFactor a m)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp [prodFactor, (mem_filter.mp j.2).2.2, shiftedTypeTwoBivFactor, shiftedEmbedBivPoly]

/-- Above the top angular index (`n ≤ r + 1`), `hahnTypeTwoProd a m r` reduces to `1`. -/
theorem hahnTypeTwoProd_of_ge {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) {r : ℕ}
    (hr : n ≤ r + 1) : hahnTypeTwoProd a m r = 1 := by
  rw [hahnTypeTwoProd_eq_prod]
  exact Finset.prod_eq_one fun j hj ↦ by have h := (mem_filter.mp hj).2; omega

/-- Downward recurrence `R^{(r)} = P_{m_{r+1}}^{(r)} R^{(r+1)}` for `r + 1 < n`. -/
theorem hahnTypeTwoProd_eq_mul_succ {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) {r : ℕ}
    (hr : r + 1 < n) :
    hahnTypeTwoProd a m r =
      MvPolynomial.aeval ![X ⟨r, by omega⟩, tailCoordPoly ⟨r, by omega⟩ - C (tailDegSum m r)]
          (hahnTypeTwoBivPoly (a ⟨r, by omega⟩)
            (tailParamSum a ⟨r, by omega⟩ + 2 * tailDegSum m r) (m ⟨r + 1, hr⟩)) *
        hahnTypeTwoProd a m (r + 1) := by
  rw [hahnTypeTwoProd_eq_prod, hahnTypeTwoProd_eq_prod]
  set S_r := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n
  set j₀ : Fin n := ⟨r, by omega⟩
  have herase : S_r.erase j₀ = univ.filter fun j : Fin n ↦ r + 1 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n := by
    ext ⟨k, hk⟩; simp only [S_r, j₀, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
      Fin.mk.injEq]; omega
  rw [← Finset.mul_prod_erase S_r (prodFactor a m) (mem_filter.mpr ⟨mem_univ j₀, le_rfl, hr⟩),
    herase]
  dsimp only [j₀]; simp [prodFactor, hr, shiftedTypeTwoBivFactor, shiftedEmbedBivPoly]

private lemma hahnTypeTwoProd_induction {n : ℕ} (P : ℕ → Prop)
    (hbase : ∀ r : ℕ, n ≤ r + 1 → P r)
    (hstep : ∀ r : ℕ, r + 1 < n → P (r + 1) → P r) (r : ℕ) : P r := by
  obtain ⟨k, hk⟩ : ∃ k, n ≤ r + k := ⟨n, by omega⟩
  induction k generalizing r with
  | zero => exact hbase r (by omega)
  | succ k ih =>
    by_cases hr : r + 1 < n
    · exact hstep r hr (ih (r + 1) (by omega))
    · exact hbase r (by omega)

/-- Pointwise evaluation of `hahnTypeTwoProd a m r` at `x : Fin n → ℝ`. -/
theorem eval_hahnTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) (x : Fin n → ℝ) :
    eval x (hahnTypeTwoProd a m r) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)).attach,
        eval ![x j.1, eval x (tailCoordPoly j.1) - tailDegSum m (j.1 : ℕ)]
          (hahnTypeTwoBivPoly (a j.1) (tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ))
            (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2.2⟩)) := by
  rw [hahnTypeTwoProd_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ eval_shiftedEmbedBivPoly j.1 (tailDegSum m (j.1 : ℕ)) x _

/-- Every variable appearing in `hahnTypeTwoProd a m r` has index at least `r`. -/
theorem vars_hahnTypeTwoProd_subset {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    (hahnTypeTwoProd a m r).vars ⊆ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)) := by
  induction r using hahnTypeTwoProd_induction with
  | hbase r hr => rw [hahnTypeTwoProd_of_ge a m hr]; simp
  | hstep r hr ih =>
    rw [hahnTypeTwoProd_eq_mul_succ a m hr]
    refine (vars_mul _ _).trans (union_subset ?_ ?_)
    · exact (vars_shiftedEmbedBivPoly_subset ⟨r, by omega⟩ _ _).trans (fun k hk ↦ by
        simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hk ⊢; exact hk)
    · exact ih.trans (fun k hk ↦ by simp only [mem_filter, mem_univ, true_and] at hk ⊢; omega)

private lemma eval_hahnTypeTwoProd_add_single_of_lt {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    {r : ℕ} {i : Fin n} (hir : (i : ℕ) < r) (x : Fin n → ℝ) :
    eval (x + Pi.single i 1) (hahnTypeTwoProd a m r) = eval x (hahnTypeTwoProd a m r) := by
  rw [← eval_coordShiftPos, coordShiftPos_of_notMem_vars]
  intro hv; have := (mem_filter.mp (vars_hahnTypeTwoProd_subset a m r hv)).2; omega

private lemma eval_hahnTypeTwoProd_sub_single_of_lt {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    {r : ℕ} {i : Fin n} (hir : (i : ℕ) < r) (x : Fin n → ℝ) :
    eval (x - Pi.single i 1) (hahnTypeTwoProd a m r) = eval x (hahnTypeTwoProd a m r) := by
  rw [← eval_coordShiftNeg, coordShiftNeg_of_notMem_vars]
  intro hv; have := (mem_filter.mp (vars_hahnTypeTwoProd_subset a m r hv)).2; omega

/-- Total-degree upper bound for `hahnTypeTwoProd a m r`. -/
theorem totalDegree_hahnTypeTwoProd_le {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (r : ℕ) :
    (hahnTypeTwoProd a m r).totalDegree ≤
      ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), m k := by
  induction r using hahnTypeTwoProd_induction with
  | hbase r hr => rw [hahnTypeTwoProd_of_ge a m hr]; simp
  | hstep r hr ih =>
    rw [hahnTypeTwoProd_eq_mul_succ a m hr]
    have h1 :
        (shiftedTypeTwoBivFactor a ⟨r, by omega⟩ (tailDegSum m r) (m ⟨r + 1, hr⟩)).totalDegree ≤
          m ⟨r + 1, hr⟩ :=
      (totalDegree_shiftedEmbedBivPoly_le _ _ _).trans (totalDegree_hahnTypeTwoBivPoly_le _ _ _)
    have hsum :
        (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), m k) =
          m ⟨r + 1, hr⟩ + ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 < (k : ℕ)), m k := by
      rw [filter_lt_eq_filter_le_succ, filter_lt_eq_filter_le_succ]
      set S := univ.filter fun k : Fin n ↦ r + 1 ≤ (k : ℕ); set j₁ : Fin n := ⟨r + 1, hr⟩
      have herase : S.erase j₁ = univ.filter fun k : Fin n ↦ r + 2 ≤ (k : ℕ) := by
        ext ⟨k, hk⟩; simp only [S, j₁, mem_erase, mem_filter, mem_univ, true_and, ne_eq,
          Fin.mk.injEq]; omega
      rw [← Finset.add_sum_erase S m (mem_filter.mpr ⟨mem_univ j₁, le_rfl⟩), herase]
    rw [hsum]; exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 ih)

/-- **Theorem `theo:genfb`**: generalized forward recursion for `R^{(r)}`. -/
theorem hahnTypeTwoProd_forward_recursion {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        (x k + a k) * eval (x + Pi.single k 1) (hahnTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), (x k + a k)) +
          ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
        eval x (hahnTypeTwoProd a m r) := by
  induction r using hahnTypeTwoProd_induction generalizing x with
  | hbase r hr =>
    rw [hahnTypeTwoProd_of_ge a m hr]
    have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    simp [hemp]
  | hstep r hr ih =>
    set i₀ : Fin n := ⟨r, by omega⟩; set d := tailDegSum m r; set m_lo := m ⟨r + 1, hr⟩
    set P_lo := shiftedTypeTwoBivFactor a i₀ d m_lo; set R_hi := hahnTypeTwoProd a m (r + 1)
    have hfilt := filter_succ_le_eq_gt (show r < n by omega)
    have hsum_hi :
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
            (x k + a k) * eval (x + Pi.single k 1) (P_lo * R_hi) =
          eval ![x i₀, eval x (tailCoordPoly i₀) - d + 1]
              (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) *
            ((eval x (tailCoordPoly i₀) + tailParamSum a i₀ + d) * eval x R_hi) := by
      have hterm : ∀ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
          (x k + a k) * eval (x + Pi.single k 1) (P_lo * R_hi) =
            eval ![x i₀, eval x (tailCoordPoly i₀) - d + 1]
                (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) *
              ((x k + a k) * eval (x + Pi.single k 1) R_hi) := fun k hk ↦ by
        dsimp only [P_lo, shiftedTypeTwoBivFactor]
        rw [map_mul, eval_shiftedEmbedBivPoly_pos_gt (hfilt ▸ hk |> mem_filter.mp).2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih x]; congr 2; dsimp only [d]
      rw [hfilt, Finset.sum_add_distrib, ← eval_tailCoordPoly, ← tailParamSum_def,
        tailDegSum_def, filter_lt_eq_filter_le_succ]
    have hbiv := eval_hahnTypeTwoBivPoly_forward_recursion (a i₀) (tailParamSum a i₀ + 2 * d)
      (x i₀) (eval x (tailCoordPoly i₀) - d) m_lo
    have hxa_split : (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), (x k + a k)) =
        x i₀ + a i₀ + (eval x (tailCoordPoly i₀) + tailParamSum a i₀) := by
      rw [sum_filter_le_split (fun k : Fin n ↦ x k + a k) (by omega)]
      dsimp only [i₀]; rw [Finset.sum_add_distrib, hfilt, ← eval_tailCoordPoly, ← tailParamSum_def]
    rw [hahnTypeTwoProd_eq_mul_succ a m hr]
    change ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        (x k + a k) * eval (x + Pi.single k 1) (P_lo * R_hi) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), (x k + a k)) +
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) * eval x (P_lo * R_hi)
    rw [sum_filter_le_split _ (by omega), map_mul, map_mul,
      eval_hahnTypeTwoProd_add_single_of_lt a m (show (i₀ : ℕ) < r + 1 by dsimp [i₀]; omega),
      hsum_hi, sum_filter_lt_eq_succ_add_tailDegSum m hr, hxa_split]
    dsimp only [P_lo, shiftedTypeTwoBivFactor]
    rw [eval_shiftedEmbedBivPoly_pos_self, eval_shiftedEmbedBivPoly]
    have hbiv' :
        (x i₀ + a i₀) * eval ![x i₀ + 1, eval x (tailCoordPoly i₀) - d]
              (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) +
          (eval x (tailCoordPoly i₀) + tailParamSum a i₀ + d) *
            eval ![x i₀, eval x (tailCoordPoly i₀) - d + 1]
              (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) =
        (x i₀ + eval x (tailCoordPoly i₀) + a i₀ + tailParamSum a i₀ + d + (m_lo : ℝ)) *
          eval ![x i₀, eval x (tailCoordPoly i₀) - d]
            (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) := by
      convert hbiv using 2 <;> ring
    linear_combination eval x R_hi * hbiv'

/-- **Theorem `theo:genfb`**: generalized backward recursion for `R^{(r)}`. -/
theorem hahnTypeTwoProd_backward_recursion {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        x k * eval (x - Pi.single k 1) (hahnTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) -
          ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
        eval x (hahnTypeTwoProd a m r) := by
  induction r using hahnTypeTwoProd_induction generalizing x with
  | hbase r hr =>
    rw [hahnTypeTwoProd_of_ge a m hr]
    have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    simp [hemp]
  | hstep r hr ih =>
    set i₀ : Fin n := ⟨r, by omega⟩; set d := tailDegSum m r; set m_lo := m ⟨r + 1, hr⟩
    set P_lo := shiftedTypeTwoBivFactor a i₀ d m_lo; set R_hi := hahnTypeTwoProd a m (r + 1)
    have hfilt := filter_succ_le_eq_gt (show r < n by omega)
    have hsum_hi :
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
            x k * eval (x - Pi.single k 1) (P_lo * R_hi) =
          eval ![x i₀, eval x (tailCoordPoly i₀) - d - 1]
              (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) *
            ((eval x (tailCoordPoly i₀) - d) * eval x R_hi) := by
      have hterm : ∀ k ∈ univ.filter (fun k : Fin n ↦ r + 1 ≤ (k : ℕ)),
          x k * eval (x - Pi.single k 1) (P_lo * R_hi) =
            eval ![x i₀, eval x (tailCoordPoly i₀) - d - 1]
                (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) *
              (x k * eval (x - Pi.single k 1) R_hi) := fun k hk ↦ by
        dsimp only [P_lo, shiftedTypeTwoBivFactor]
        rw [map_mul, eval_shiftedEmbedBivPoly_neg_gt (hfilt ▸ hk |> mem_filter.mp).2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih x]; congr 2; dsimp only [d]
      rw [hfilt, ← eval_tailCoordPoly, tailDegSum_def, filter_lt_eq_filter_le_succ]
    have hbiv := eval_hahnTypeTwoBivPoly_backward_recursion (a i₀) (tailParamSum a i₀ + 2 * d)
      (x i₀) (eval x (tailCoordPoly i₀) - d) m_lo
    have hx_split : (∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) =
        x i₀ + eval x (tailCoordPoly i₀) := by
      rw [sum_filter_le_split x (by omega)]; dsimp only [i₀]; rw [hfilt, ← eval_tailCoordPoly]
    rw [hahnTypeTwoProd_eq_mul_succ a m hr]
    change ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        x k * eval (x - Pi.single k 1) (P_lo * R_hi) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)), x k) -
        ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) * eval x (P_lo * R_hi)
    rw [sum_filter_le_split _ (by omega), map_mul, map_mul,
      eval_hahnTypeTwoProd_sub_single_of_lt a m (show (i₀ : ℕ) < r + 1 by dsimp [i₀]; omega),
      hsum_hi, sum_filter_lt_eq_succ_add_tailDegSum m hr, hx_split]
    dsimp only [P_lo, shiftedTypeTwoBivFactor]
    rw [eval_shiftedEmbedBivPoly_neg_self, eval_shiftedEmbedBivPoly]
    have hbiv' :
        x i₀ * eval ![x i₀ - 1, eval x (tailCoordPoly i₀) - d]
              (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) +
          (eval x (tailCoordPoly i₀) - d) *
            eval ![x i₀, eval x (tailCoordPoly i₀) - d - 1]
              (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) =
        (x i₀ + eval x (tailCoordPoly i₀) - d - (m_lo : ℝ)) *
          eval ![x i₀, eval x (tailCoordPoly i₀) - d]
            (hahnTypeTwoBivPoly (a i₀) (tailParamSum a i₀ + 2 * d) m_lo) := by
      convert hbiv using 2; ring
    linear_combination eval x R_hi * hbiv'

private lemma sum_forward_diff_hahnTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        (x k + a k) * (eval x (hahnTypeTwoProd a m r) -
          eval (x + Pi.single k 1) (hahnTypeTwoProd a m r)) =
      -(∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
        eval x (hahnTypeTwoProd a m r) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hahnTypeTwoProd_forward_recursion]; ring

private lemma sum_backward_diff_hahnTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (r : ℕ) (x : Fin n → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ)),
        x k * (eval x (hahnTypeTwoProd a m r) -
          eval (x - Pi.single k 1) (hahnTypeTwoProd a m r)) =
      (∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
        eval x (hahnTypeTwoProd a m r) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hahnTypeTwoProd_backward_recursion]; ring

/-- **Theorem `theo:eigensR`**: eigenrelation for
`hahnMinorDiffOp a r` acting on `hahnTypeTwoProd a m r`. -/
theorem hahnMinorDiffOp_hahnTypeTwoProd_self {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    (r : ℕ) :
    hahnMinorDiffOp a r (hahnTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) +
            ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j - 1)) •
        hahnTypeTwoProd a m r := by
  induction r using hahnTypeTwoProd_induction with
  | hbase r hr =>
    rw [hahnTypeTwoProd_of_ge a m hr, ← C.map_one, hahnMinorDiffOp_C]
    have hemp : (univ.filter fun k : Fin n ↦ r < (k : ℕ)) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    simp [hemp]
  | hstep r hr ih =>
    have hd : tailDegSum m r = ∑ k ∈ univ.filter (fun k : Fin n ↦ r + 1 < (k : ℕ)), (m k : ℝ) :=
      rfl
    have hvars : ∀ k ∈ (hahnTypeTwoProd a m (r + 1)).vars, r + 1 ≤ (k : ℕ) := fun k hk ↦
      (mem_filter.mp (vars_hahnTypeTwoProd_subset a m (r + 1) hk)).2
    have hmain := hahnMinorDiffOp_pred_mul_of_rec a hr (hahnTypeTwoProd a m (r + 1))
      (tailDegSum m r) (m ⟨r + 1, hr⟩) hvars (hd ▸ ih)
      (hd ▸ hahnTypeTwoProd_forward_recursion a m (r + 1))
      (hd ▸ hahnTypeTwoProd_backward_recursion a m (r + 1))
    have hprod : hahnTypeTwoProd a m r =
        hahnTypeTwoProd a m (r + 1) *
          shiftedTypeTwoBivFactor a ⟨r, by omega⟩ (tailDegSum m r) (m ⟨r + 1, hr⟩) := by
      rw [hahnTypeTwoProd_eq_mul_succ a m hr, mul_comm]; rfl
    rw [hprod, sum_filter_lt_eq_succ_add_tailDegSum m hr]; exact hmain

/-- **Theorem `theo:eigensR`**: eigenrelation for `hahnMinorDiffOp a s` acting
on `hahnTypeTwoProd a m r` when `s ≤ r`. -/
theorem hahnMinorDiffOp_hahnTypeTwoProd_of_le {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    {r s : ℕ} (hsr : s ≤ r) :
    hahnMinorDiffOp a s (hahnTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) +
            ∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)), a j - 1)) •
        hahnTypeTwoProd a m r := by
  set R := hahnTypeTwoProd a m r
  set M := univ.filter fun k : Fin n ↦ s ≤ (k : ℕ) ∧ (k : ℕ) < r
  set S_r := univ.filter fun k : Fin n ↦ r ≤ (k : ℕ)
  set D := ∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)
  have hdisj : Disjoint M S_r := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
  have hunion : M ∪ S_r = univ.filter fun k : Fin n ↦ s ≤ (k : ℕ) := by
    ext k; simp only [M, S_r, mem_union, mem_filter, mem_univ, true_and]; omega
  have hnotM : ∀ k ∈ M, k ∉ R.vars := fun k hk hv ↦ by
    have h1 := (mem_filter.mp (vars_hahnTypeTwoProd_subset a m r hv)).2
    have h2 := (mem_filter.mp hk).2.2; omega
  have hdiff : hahnMinorDiffOp a s R - hahnMinorDiffOp a r R = (D * ∑ k ∈ M, a k) • R := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_sub, hahnMinorDiffOp_def, subsetExchangeOp_apply, hahnMinorDiffOp_def,
      subsetExchangeOp_apply, ← hunion, Finset.sum_union hdisj]
    have hM_sum :
        ∑ j ∈ M, ∑ k ∈ (M ∪ S_r).erase j, X j * (X k + C (a k)) * (R - coordShiftExch j k R) =
          ∑ j ∈ M, ∑ k ∈ S_r, X j * (X k + C (a k)) * (R - coordShiftPos k R) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjS : j ∉ S_r := Finset.disjoint_left.mp hdisj hj
      have herase : (M ∪ S_r).erase j = M.erase j ∪ S_r := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjS]
      rw [herase, Finset.sum_union (hdisj.mono_left (Finset.erase_subset ..))]
      have hMM : ∑ k ∈ M.erase j, X j * (X k + C (a k)) * (R - coordShiftExch j k R) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [coordShiftExch_of_notMem_vars (hnotM j hj) (hnotM k (mem_of_mem_erase hk)),
            sub_self, mul_zero]
      rw [hMM, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [coordShiftExch_eq_comp, coordShiftNeg_of_notMem_vars (hnotM j hj)]
    have hS_sum :
        ∑ j ∈ S_r, ∑ k ∈ (M ∪ S_r).erase j, X j * (X k + C (a k)) * (R - coordShiftExch j k R) =
          (∑ j ∈ S_r, ∑ k ∈ S_r.erase j, X j * (X k + C (a k)) * (R - coordShiftExch j k R)) +
            ∑ j ∈ S_r, ∑ k ∈ M, X j * (X k + C (a k)) * (R - coordShiftNeg j R) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j ∉ M := Finset.disjoint_right.mp hdisj hj
      have herase : (M ∪ S_r).erase j = M ∪ S_r.erase j := by
        ext k; by_cases hkj : k = j <;> simp [hkj, hjM]
      rw [herase, Finset.sum_union (hdisj.mono_right (Finset.erase_subset ..)), add_comm]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [coordShiftExch_eq_comp', coordShiftPos_of_notMem_vars (hnotM k hk)]
    rw [hM_sum, hS_sum]
    simp only [map_add, map_sub, map_sum, map_mul, eval_X, eval_C, eval_coordShiftPos,
      eval_coordShiftNeg, Algebra.smul_def, algebraMap_eq]
    have h1 :
        ∑ j ∈ M, ∑ k ∈ S_r, x j * (x k + a k) * (eval x R - eval (x + Pi.single k 1) R) =
          (∑ j ∈ M, x j) * (-D * eval x R) := by
      have hf : ∀ j ∈ M, ∑ k ∈ S_r, x j * (x k + a k) * (eval x R - eval (x + Pi.single k 1) R) =
          x j * (-D * eval x R) := fun j _ ↦ by
        simp only [mul_assoc, ← Finset.mul_sum]; rw [sum_forward_diff_hahnTypeTwoProd]
      rw [Finset.sum_congr rfl hf, ← Finset.sum_mul]
    have h2 :
        ∑ j ∈ S_r, ∑ k ∈ M, x j * (x k + a k) * (eval x R - eval (x - Pi.single j 1) R) =
          (∑ k ∈ M, (x k + a k)) * (D * eval x R) := by
      rw [Finset.sum_comm]
      have hb : ∀ k ∈ M, ∑ j ∈ S_r, x j * (x k + a k) * (eval x R - eval (x - Pi.single j 1) R) =
          (x k + a k) * (D * eval x R) := fun k _ ↦ by
        have hc : ∀ j ∈ S_r, x j * (x k + a k) * (eval x R - eval (x - Pi.single j 1) R) =
            (x k + a k) * (x j * (eval x R - eval (x - Pi.single j 1) R)) := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_backward_diff_hahnTypeTwoProd]
      rw [Finset.sum_congr rfl hb, ← Finset.sum_mul]
    rw [h1, h2, Finset.sum_add_distrib]; ring
  rw [eq_add_of_sub_eq hdiff, hahnMinorDiffOp_hahnTypeTwoProd_self, ← add_smul]
  congr 1
  have ha_split : (∑ k ∈ M, a k) + (∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j) =
      ∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)), a j := by
    rw [← hunion, Finset.sum_union hdisj]
  linear_combination D * ha_split

/-- **Theorem `theo:eigensR` (sharp form of `\label{eig0G}`)**: for `r ≤ s`, `hahnMinorDiffOp a s`
leaves the prefix factors `r ≤ j < s` invariant and acts on `hahnTypeTwoProd a m r` with the
same eigenvalue as on `hahnTypeTwoProd a m s`. -/
theorem hahnMinorDiffOp_hahnTypeTwoProd_of_le_op {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ)
    {r s : ℕ} (hrs : r ≤ s) :
    hahnMinorDiffOp a s (hahnTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ s < (k : ℕ)), (m k : ℝ)) *
          ((∑ k ∈ univ.filter (fun k : Fin n ↦ s < (k : ℕ)), (m k : ℝ)) +
            ∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)), a j - 1)) •
        hahnTypeTwoProd a m r := by
  have hfac : ∃ Q : MvPolynomial (Fin n) ℝ,
      hahnTypeTwoProd a m r = Q * hahnTypeTwoProd a m s ∧
        ∀ u v : Fin n, s ≤ (u : ℕ) → s ≤ (v : ℕ) → coordShiftExch u v Q = Q := by
    induction s, hrs using Nat.le_induction with
    | base => exact ⟨1, by simp, fun _ _ _ _ ↦ map_one _⟩
    | succ s hrs ih =>
      rcases ih with ⟨Q, hQ_eq, hQ_inv⟩
      by_cases hs : s + 1 < n
      · refine ⟨Q * shiftedTypeTwoBivFactor a ⟨s, by omega⟩
            (tailDegSum m s) (m ⟨s + 1, hs⟩), ?_, ?_⟩
        · rw [hQ_eq, hahnTypeTwoProd_eq_mul_succ a m hs, mul_assoc]; rfl
        · intro u v hu hv
          dsimp only [shiftedTypeTwoBivFactor]
          rw [map_mul, hQ_inv u v (by omega) (by omega),
            coordShiftExch_shiftedEmbedBivPoly_of_lt_lt
              (show (⟨s, by omega⟩ : Fin n) < u by simp only [Fin.lt_def]; omega)
              (show (⟨s, by omega⟩ : Fin n) < v by simp only [Fin.lt_def]; omega)]
      · refine ⟨Q, ?_, fun u v hu hv ↦ hQ_inv u v (by omega) (by omega)⟩
        rw [hQ_eq, hahnTypeTwoProd_of_ge a m (by omega), hahnTypeTwoProd_of_ge a m (by omega)]
  rcases hfac with ⟨Q, hQ_eq, hQ_inv⟩
  conv_lhs => rw [hQ_eq, hahnMinorDiffOp_apply]
  have hop :
      (∑ j ∈ univ.filter (fun j : Fin n ↦ s ≤ (j : ℕ)),
        ∑ k ∈ univ.filter (fun k : Fin n ↦ s ≤ (k : ℕ) ∧ k ≠ j),
          X j * (X k + C (a k)) * (Q * hahnTypeTwoProd a m s -
            coordShiftExch j k (Q * hahnTypeTwoProd a m s))) =
      Q * hahnMinorDiffOp a s (hahnTypeTwoProd a m s) := by
    rw [hahnMinorDiffOp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_mul, hQ_inv j k (mem_filter.mp hj).2 (mem_filter.mp hk).2.1]; ring
  rw [hop, hahnMinorDiffOp_hahnTypeTwoProd_self, mul_smul_comm, ← hQ_eq]

/-- Concrete counterexample showing that the literal zero eigenvalue `\widetilde{\mathcal{H}}_j
\mathcal{R}^{(i)} = 0` (`j > i`) written in eq. `\label{eig0G}` of `arXiv:2305.09170v3` fails
for `n = 3`, `a = ![1, 1, 1]`, `m = ![0, 0, 1]`, `r = 0`, `s = 1`. -/
theorem hahnMinorDiffOp_hahnTypeTwoProd_paper_disproof :
    let a : Fin 3 → ℝ := ![1, 1, 1]
    let m : Fin 3 → ℕ := ![0, 0, 1]
    hahnMinorDiffOp a 1 (hahnTypeTwoProd a m 0) ≠ 0 := by
  intro a m heq
  rw [hahnMinorDiffOp_hahnTypeTwoProd_of_le_op a m (Nat.zero_le 1)] at heq
  have heval := congrArg (eval ![0, 0, 1]) heq
  rw [map_zero] at heval
  have hR0 : eval (![0, 0, 1] : Fin 3 → ℝ) (hahnTypeTwoProd a m 0) = 1 := by
    rw [hahnTypeTwoProd_eq_mul_succ a m (by decide), map_mul,
      hahnTypeTwoProd_eq_mul_succ a m (by decide), map_mul,
      hahnTypeTwoProd_of_ge a m (by decide), map_one, mul_one]
    have ht0 : tailDegSum m 0 = 1 := by
      rw [tailDegSum_def, Finset.sum_filter, Fin.sum_univ_three]; simp [m]
    have ht1 : tailDegSum m 1 = 0 := by
      rw [tailDegSum_def, Finset.sum_filter, Fin.sum_univ_three]; simp
    have tp0 : tailParamSum a ⟨0, by decide⟩ = 2 := by
      rw [tailParamSum_def, Finset.sum_filter, Fin.sum_univ_three]; simp [a]; norm_num
    have tp1 : tailParamSum a ⟨1, by decide⟩ = 1 := by
      rw [tailParamSum_def, Finset.sum_filter, Fin.sum_univ_three]; simp [a]
    have tc0 : eval (![0, 0, 1] : Fin 3 → ℝ) (tailCoordPoly ⟨0, by decide⟩) = 1 := by
      rw [eval_tailCoordPoly, Finset.sum_filter, Fin.sum_univ_three]; simp
    have tc1 : eval (![0, 0, 1] : Fin 3 → ℝ) (tailCoordPoly ⟨1, by decide⟩) = 1 := by
      rw [eval_tailCoordPoly, Finset.sum_filter, Fin.sum_univ_three]; simp
    change eval (![0, 0, 1] : Fin 3 → ℝ) (shiftedEmbedBivPoly ⟨0, by decide⟩ _ _) *
      eval (![0, 0, 1] : Fin 3 → ℝ) (shiftedEmbedBivPoly ⟨1, by decide⟩ _ _) = 1
    rw [eval_shiftedEmbedBivPoly, eval_shiftedEmbedBivPoly, ht0, ht1, tp0, tp1, tc0, tc1,
      show m ⟨1, by decide⟩ = 0 from rfl, hahnTypeTwoBivPoly_zero, map_one, one_mul,
      show m ⟨2, by decide⟩ = 1 from rfl, hahnTypeTwoBivPoly_one]
    simp [a]
  have hsum_m : (∑ k ∈ univ.filter (fun k : Fin 3 ↦ 1 < (k : ℕ)), (m k : ℝ)) = 1 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]; simp [m]
  have hsum_a : (∑ j ∈ univ.filter (fun j : Fin 3 ↦ 1 ≤ (j : ℕ)), a j) = 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]; simp [a]; norm_num
  simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, hR0, hsum_m, hsum_a] at heval
  norm_num at heval

/-- Action of the birth-death difference operator `hahnBirthDeathDiffOp` on
`hahnTypeTwoProd a m r`. -/
theorem hahnBirthDeathDiffOp_hahnTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (m : Fin n → ℕ) (r : ℕ) :
    hahnBirthDeathDiffOp a b N (hahnTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) * b) •
        hahnTypeTwoProd a m r := by
  set R := hahnTypeTwoProd a m r
  set L := univ.filter fun j : Fin n ↦ (j : ℕ) < r
  set S_r := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)
  have hdisj : Disjoint L S_r := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
  have hunion : L ∪ S_r = univ := by
    ext j; simp only [L, S_r, mem_union, mem_filter, mem_univ, true_and]
    exact iff_true_intro (lt_or_ge (j : ℕ) r)
  refine MvPolynomial.funext fun x ↦ ?_
  rw [hahnBirthDeathDiffOp_apply, ← hunion, Finset.sum_union hdisj]
  have hL :
      ∑ j ∈ L, (hahnBirthPoly a N j * (R - coordShiftPos j R) +
        hahnDeathPoly b N j * (R - coordShiftNeg j R)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_not : j ∉ R.vars := fun hv ↦ by
        have h1 := (mem_filter.mp (vars_hahnTypeTwoProd_subset a m r hv)).2
        have h2 := (mem_filter.mp hj).2; omega
      rw [coordShiftPos_of_notMem_vars hj_not, coordShiftNeg_of_notMem_vars hj_not]; ring
  rw [hL, zero_add]
  simp only [map_sum, map_add, map_mul, map_sub, eval_hahnBirthPoly, eval_hahnDeathPoly,
    eval_coordShiftPos, eval_coordShiftNeg, Algebra.smul_def, algebraMap_eq, eval_C,
    Finset.sum_add_distrib]
  have h1 :
      ∑ j ∈ S_r, (N - ∑ i : Fin n, x i) * (x j + a j) *
          (eval x R - eval (x + Pi.single j 1) R) =
        (N - ∑ i : Fin n, x i) *
          (-(∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) * eval x R) := by
    simp only [mul_assoc, ← Finset.mul_sum]; rw [sum_forward_diff_hahnTypeTwoProd]
  have h2 :
      ∑ j ∈ S_r, x j * (N - ∑ i : Fin n, x i + b) *
          (eval x R - eval (x - Pi.single j 1) R) =
        (N - ∑ i : Fin n, x i + b) *
          ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) * eval x R) := by
    have hc : ∀ j ∈ S_r, x j * (N - ∑ i : Fin n, x i + b) *
        (eval x R - eval (x - Pi.single j 1) R) =
        (N - ∑ i : Fin n, x i + b) * (x j * (eval x R - eval (x - Pi.single j 1) R)) :=
      fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_backward_diff_hahnTypeTwoProd]
  rw [h1, h2, hunion]; dsimp only [R]; ring

/-- **Theorem `theo:eigensR`**: eigenrelation for `hahnTotalDiffOp a b N`
acting on `hahnTypeTwoProd a m r`. -/
theorem hahnTotalDiffOp_hahnTypeTwoProd {n : ℕ} (a : Fin n → ℝ) (b N : ℝ)
    (m : Fin n → ℕ) (r : ℕ) :
    hahnTotalDiffOp a b N (hahnTypeTwoProd a m r) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) +
            ∑ j : Fin n, a j + b - 1)) •
        hahnTypeTwoProd a m r := by
  rw [hahnTotalDiffOp_apply, hahnBirthDeathDiffOp_hahnTypeTwoProd,
    hahnMinorDiffOp_hahnTypeTwoProd_of_le a m (Nat.zero_le r), ← add_smul]
  have huniv : (univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = univ := by ext j; simp
  rw [huniv]; congr 1; ring

end HierarchicalProduct

/-! ### 4. General Multivariate Hahn Polynomials and Eigenrelations (`Theorem \ref{theo:main}`) -/

section MainTheorem

/-- **Main Theorem**: the general multivariate Hahn eigenpolynomial
`\mathcal{P}_{\bm m}(\bm x; \bm a, b, N)` combining the hierarchical type-two product
`R^{(1)}` with the shifted radial single-variable Hahn polynomial `H_{m_0}`. -/
noncomputable def multivariateHahnPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b N : ℝ)
    (m : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  hahnTypeTwoProd a m 0 *
    Polynomial.aeval (totalCoordPoly n - C (higherDegSum m))
      (hahnPoly (∑ i : Fin n, a i + 2 * higherDegSum m) b (N - higherDegSum m) (m 0))

theorem multivariateHahnPoly_def {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b N : ℝ)
    (m : Fin n → ℕ) :
    multivariateHahnPoly a b N m =
      hahnTypeTwoProd a m 0 *
        Polynomial.aeval (totalCoordPoly n - C (higherDegSum m))
          (hahnPoly (∑ i : Fin n, a i + 2 * higherDegSum m) b (N - higherDegSum m) (m 0)) := rfl

private lemma algHom_radial_factor {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) (d : ℝ) (p : ℝ[X])
    (hq : φ (totalCoordPoly n - C d) = q) :
    φ (Polynomial.aeval (totalCoordPoly n - C d) p) = Polynomial.aeval q p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [map_mul, map_pow, AlgHom.commutes, hq]

private lemma eval_radial_factor {n : ℕ} (d : ℝ) (p : ℝ[X]) (x : Fin n → ℝ) :
    eval x (Polynomial.aeval (totalCoordPoly n - C d) p) = p.eval (∑ i : Fin n, x i - d) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (eval x).comp (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ :=
    RingHom.ext fun r ↦ eval_C r
  rw [hcomp]; simp [eval_totalCoordPoly]

private lemma hahnMinorDiffOp_mul_radial {n : ℕ} (a : Fin n → ℝ) (r : ℕ)
    (R : MvPolynomial (Fin n) ℝ) (d : ℝ) (p : ℝ[X]) :
    hahnMinorDiffOp a r (R * Polynomial.aeval (totalCoordPoly n - C d) p) =
      hahnMinorDiffOp a r R * Polynomial.aeval (totalCoordPoly n - C d) p := by
  rw [hahnMinorDiffOp_apply, hahnMinorDiffOp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinv :
      coordShiftExch j k (Polynomial.aeval (totalCoordPoly n - C d) p) =
        Polynomial.aeval (totalCoordPoly n - C d) p :=
    algHom_radial_factor (coordShiftExch j k).toAlgHom _ d p (by simp)
  rw [map_mul, hinv]; ring

/-- **Main Theorem**: explicit pointwise hypergeometric expansion of
`multivariateHahnPoly a b N m` as a product of terminating bivariate Pochhammer sums and the
terminating `₃F₂(1)` radial Hahn sum. -/
theorem eval_multivariateHahnPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b N : ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) :
    eval x (multivariateHahnPoly a b N m) =
      (∏ j ∈ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) + 1 < n)).attach,
        ∑ k ∈ range (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ + 1),
          (-1 : ℝ) ^ k * ((m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩).choose k : ℝ) *
            (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ - k)).eval
              (tailParamSum a j.1 + 2 * tailDegSum m (j.1 : ℕ) + (k : ℝ)) *
            (ascPochhammer ℝ k).eval
              (a j.1 + (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (m ⟨(j.1 : ℕ) + 1, (Finset.mem_filter.mp j.2).2⟩ - k)).eval (-x j.1) *
            (ascPochhammer ℝ k).eval
              (-(∑ r ∈ univ.filter (fun r : Fin n ↦ j.1 < r), x r - tailDegSum m (j.1 : ℕ)))) *
        Hypergeometric.terminatingGeneralized (m 0)
          ![-(m 0 : ℝ), (m 0 : ℝ) + (∑ i : Fin n, a i + 2 * higherDegSum m) + b - 1,
            -(∑ i : Fin n, x i - higherDegSum m)]
          ![∑ i : Fin n, a i + 2 * higherDegSum m, -(N - higherDegSum m)] 1 := by
  rw [multivariateHahnPoly_def, map_mul, eval_hahnTypeTwoProd, eval_radial_factor,
    eval_hahnPoly_eq_terminatingGeneralized]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ j.1, (mem_filter.mp j.2).2.2⟩⟩)
    (fun _ _ ↦ mem_attach _ _) (fun j₁ _ j₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun j _ ↦ ⟨⟨j.1, mem_filter.mpr ⟨mem_univ j.1, Nat.zero_le _, (mem_filter.mp j.2).2⟩⟩,
      mem_attach _ _, rfl⟩) fun j _ ↦ ?_
  rw [eval_hahnTypeTwoBivPoly, eval_tailCoordPoly]

/-- Total-degree upper bound `(multivariateHahnPoly a b N m).totalDegree ≤ ∑ i : Fin n, m i`. -/
theorem totalDegree_multivariateHahnPoly_le {n : ℕ} [NeZero n] (a : Fin n → ℝ) (b N : ℝ)
    (m : Fin n → ℕ) :
    (multivariateHahnPoly a b N m).totalDegree ≤ ∑ i : Fin n, m i := by
  rw [multivariateHahnPoly_def, sum_univ_nat_eq_zero_add_filter, Nat.add_comm (m 0)]
  set p := hahnPoly (∑ i : Fin n, a i + 2 * higherDegSum m) b (N - higherDegSum m) (m 0)
  have hlin : (totalCoordPoly n - C (higherDegSum m)).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalCoordPoly_def]
      exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X (R := ℝ) i).le
    · rw [← map_neg C, totalDegree_C]; exact Nat.zero_le 1
  have h2 : (Polynomial.aeval (totalCoordPoly n - C (higherDegSum m)) p).totalDegree ≤ m 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (totalDegree_finsetSum_le (d := p.natDegree) fun k hk ↦ ?_).trans
      (natDegree_hahnPoly_le _ _ _ (m 0))
    calc
      (C (p.coeff k) * (totalCoordPoly n - C (higherDegSum m)) ^ k).totalDegree
          ≤ 0 + k * (totalCoordPoly n - C (higherDegSum m)).totalDegree :=
            (totalDegree_mul _ _).trans (add_le_add (by simp) (totalDegree_pow _ k))
      _ ≤ p.natDegree := by nlinarith [Polynomial.le_natDegree_of_mem_supp k hk]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_hahnTypeTwoProd_le a m 0) h2)

/-- Every general multivariate Hahn polynomial with `m ∈ simplexLattice n M` lies in
`MvPolynomial.restrictTotalDegree (Fin n) ℝ M`. -/
theorem multivariateHahnPoly_mem_restrictTotalDegree {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (b N : ℝ) {m : Fin n → ℕ} {M : ℕ} (hm : m ∈ simplexLattice n M) :
    multivariateHahnPoly a b N m ∈ restrictTotalDegree (Fin n) ℝ M :=
  (mem_restrictTotalDegree (Fin n) M _).mpr
    ((totalDegree_multivariateHahnPoly_le a b N m).trans (mem_simplexLattice.mp hm))

/-- **Main Theorem** under Pochhammer nonvanishing: `multivariateHahnPoly` is an
eigenpolynomial of `hahnTotalDiffOp a b N` with eigenvalue `|m|(|m| + |a| + b - 1)`. -/
theorem hahnTotalDiffOp_multivariateHahnPoly_of_ne_zero {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (b N : ℝ) (m : Fin n → ℕ)
    (ha : (ascPochhammer ℝ (m 0)).eval (∑ i : Fin n, a i + 2 * higherDegSum m) ≠ 0)
    (hN : (ascPochhammer ℝ (m 0)).eval (-(N - higherDegSum m)) ≠ 0) :
    hahnTotalDiffOp a b N (multivariateHahnPoly a b N m) =
      (((∑ i : Fin n, m i : ℕ) : ℝ) *
          (((∑ i : Fin n, m i : ℕ) : ℝ) + ∑ i : Fin n, a i + b - 1)) •
        multivariateHahnPoly a b N m := by
  set R := hahnTypeTwoProd a m 0; set d := higherDegSum m
  set p := hahnPoly (∑ i : Fin n, a i + 2 * d) b (N - d) (m 0)
  set ψ := Polynomial.aeval (totalCoordPoly n - C d) p
  have hminor : hahnMinorDiffOp a 0 (R * ψ) = (d * (d + ∑ i : Fin n, a i - 1)) • (R * ψ) := by
    rw [hahnMinorDiffOp_mul_radial, hahnMinorDiffOp_hahnTypeTwoProd_self, smul_mul_assoc]
    have huniv : (univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = univ := by ext j; simp
    rw [show (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ)) = d from rfl, huniv]
  have hbd : hahnBirthDeathDiffOp a b N (R * ψ) =
      ((m 0 : ℝ) * ((m 0 : ℝ) + (∑ i : Fin n, a i + 2 * d) + b - 1) + d * b) • (R * ψ) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [hahnBirthDeathDiffOp_apply, map_sum]
    set S := ∑ i : Fin n, x i
    have hψ_x : eval x ψ = p.eval (S - d) := eval_radial_factor d p x
    have hψ_pos : ∀ j : Fin n, eval (x + Pi.single j 1) ψ = p.eval (S - d + 1) := fun j ↦ by
      rw [← eval_coordShiftPos]
      have halg := algHom_radial_factor (coordShiftPos j).toAlgHom
        (totalCoordPoly n - C (d - 1)) d p (by simp [map_sub]; ring)
      change eval x ((coordShiftPos j).toAlgHom (Polynomial.aeval (totalCoordPoly n - C d) p)) = _
      rw [halg, eval_radial_factor]; congr 1; ring
    have hψ_neg : ∀ j : Fin n, eval (x - Pi.single j 1) ψ = p.eval (S - d - 1) := fun j ↦ by
      rw [← eval_coordShiftNeg]
      have halg := algHom_radial_factor (coordShiftNeg j).toAlgHom
        (totalCoordPoly n - C (d + 1)) d p (by simp [map_add]; ring)
      change eval x ((coordShiftNeg j).toAlgHom (Polynomial.aeval (totalCoordPoly n - C d) p)) = _
      rw [halg, eval_radial_factor]; congr 1; ring
    have hfor0 := hahnTypeTwoProd_forward_recursion a m 0 x
    have hback0 := hahnTypeTwoProd_backward_recursion a m 0 x
    have huniv0 : (univ.filter fun k : Fin n ↦ 0 ≤ (k : ℕ)) = univ := by ext k; simp
    have hd0 : (∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), (m k : ℝ)) = d := rfl
    rw [huniv0, hd0, Finset.sum_add_distrib] at hfor0
    rw [huniv0, hd0] at hback0
    have hsum_birth :
        ∑ j : Fin n, (N - S) * (x j + a j) *
            (eval x R * p.eval (S - d) - eval (x + Pi.single j 1) R * p.eval (S - d + 1)) =
          (N - S) * ((S + ∑ i : Fin n, a i) * p.eval (S - d) -
            (S + ∑ i : Fin n, a i + d) * p.eval (S - d + 1)) * eval x R := by
      have h := sum_bilinear_diff (univ : Finset (Fin n)) (N - S) (p.eval (S - d))
        (p.eval (S - d + 1)) (fun j ↦ x j + a j) (fun _ ↦ eval x R)
        (fun j ↦ eval (x + Pi.single j 1) R)
      rw [h, ← Finset.sum_mul, Finset.sum_add_distrib, hfor0]; dsimp only [S, R]; ring
    have hsum_death :
        ∑ j : Fin n, x j * (N - S + b) *
            (eval x R * p.eval (S - d) - eval (x - Pi.single j 1) R * p.eval (S - d - 1)) =
          (N - S + b) * (S * p.eval (S - d) - (S - d) * p.eval (S - d - 1)) * eval x R := by
      have hstep : ∀ j ∈ (univ : Finset (Fin n)),
          x j * (N - S + b) *
              (eval x R * p.eval (S - d) - eval (x - Pi.single j 1) R * p.eval (S - d - 1)) =
            (N - S + b) * x j *
              (eval x R * p.eval (S - d) - eval (x - Pi.single j 1) R * p.eval (S - d - 1)) :=
        fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hstep, sum_bilinear_diff, hback0, ← Finset.sum_mul]
      dsimp only [S, R]; ring
    have huni := eval_univariateHahnDiffOp_hahnPoly (∑ i : Fin n, a i + 2 * d) b (N - d)
      (S - d) (m 0) ha hN
    simp only [map_sub, map_add, map_mul, eval_hahnBirthPoly, eval_hahnDeathPoly,
      eval_coordShiftPos, eval_coordShiftNeg, hψ_x, hψ_pos, hψ_neg, Finset.sum_add_distrib,
      Algebra.smul_def, algebraMap_eq, eval_C]
    rw [show (∑ r : Fin n, x r) = S from rfl, hsum_birth, hsum_death]
    linear_combination eval x R * huni
  rw [multivariateHahnPoly_def, hahnTotalDiffOp_apply, hbd, hminor, ← add_smul]
  congr 1
  have hm_sum : ((∑ i : Fin n, m i : ℕ) : ℝ) = (m 0 : ℝ) + d := by
    dsimp only [d]; rw [Nat.cast_sum, ← Finset.add_sum_erase univ _ (mem_univ (0 : Fin n)),
      erase_zero_eq_filter_pos, higherDegSum_def]
  rw [hm_sum]; ring

/-- **Main Theorem**: for positive parameters `∀ i, 0 < a i` and
`m ∈ simplexLattice n N_nat`, `multivariateHahnPoly a b (N_nat : ℝ) m` is an eigenpolynomial of
`hahnTotalDiffOp a b (N_nat : ℝ)` with eigenvalue `|m|(|m| + |a| + b - 1)`. -/
theorem hahnTotalDiffOp_multivariateHahnPoly {n : ℕ} [NeZero n] {a : Fin n → ℝ} (b : ℝ)
    {N_nat : ℕ} {m : Fin n → ℕ} (ha : ∀ i, 0 < a i) (hm : m ∈ simplexLattice n N_nat) :
    hahnTotalDiffOp a b (N_nat : ℝ) (multivariateHahnPoly a b (N_nat : ℝ) m) =
      (((∑ i : Fin n, m i : ℕ) : ℝ) *
          (((∑ i : Fin n, m i : ℕ) : ℝ) + ∑ i : Fin n, a i + b - 1)) •
        multivariateHahnPoly a b (N_nat : ℝ) m := by
  have hd_nonneg : 0 ≤ higherDegSum m := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg (m k)
  have ha_sum_pos : 0 < ∑ i : Fin n, a i := Finset.sum_pos (fun i _ ↦ ha i) ⟨0, mem_univ 0⟩
  have ha_poch : (ascPochhammer ℝ (m 0)).eval (∑ i : Fin n, a i + 2 * higherDegSum m) ≠ 0 :=
    (ascPochhammer_pos (m 0) _ (by linarith)).ne'
  set k_hi := ∑ k ∈ univ.filter (fun k : Fin n ↦ 0 < (k : ℕ)), m k
  have hk_cast : higherDegSum m = (k_hi : ℝ) := by rw [higherDegSum_def, Nat.cast_sum]
  have hm_le : m 0 + k_hi ≤ N_nat := by
    rw [← sum_univ_nat_eq_zero_add_filter]; exact mem_simplexLattice.mp hm
  have hN_sub : (N_nat : ℝ) - higherDegSum m = ((N_nat - k_hi : ℕ) : ℝ) := by
    rw [hk_cast, Nat.cast_sub (by omega)]
  have hN_poch : (ascPochhammer ℝ (m 0)).eval (-((N_nat : ℝ) - higherDegSum m)) ≠ 0 := by
    rw [hN_sub]; intro h0; rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, hjm, hj⟩
    have h2 : N_nat - k_hi = j := Nat.cast_injective (by linarith : ((N_nat - k_hi : ℕ) : ℝ) = j)
    omega
  exact hahnTotalDiffOp_multivariateHahnPoly_of_ne_zero a b (N_nat : ℝ) m ha_poch hN_poch

/-- **Main Theorem (sharp form of `\label{Htieq}`)**: for every nested exchange operator
`hahnMinorDiffOp a r` (`r = i - 1` for `i = 1, \ldots, n - 1`), `multivariateHahnPoly a b N m`
has eigenvalue `(\sum_{k > r} m_k)(\sum_{k > r} m_k + \sum_{j \ge r} a_j - 1)`. -/
theorem hahnMinorDiffOp_multivariateHahnPoly {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (b N : ℝ) (m : Fin n → ℕ) (r : ℕ) :
    hahnMinorDiffOp a r (multivariateHahnPoly a b N m) =
      ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) *
          ((∑ k ∈ univ.filter (fun k : Fin n ↦ r < (k : ℕ)), (m k : ℝ)) +
            ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j - 1)) •
        multivariateHahnPoly a b N m := by
  rw [multivariateHahnPoly_def, hahnMinorDiffOp_mul_radial,
    hahnMinorDiffOp_hahnTypeTwoProd_of_le_op a m (Nat.zero_le r), smul_mul_assoc]

/-- Concrete counterexample showing that the literal eigenvalue formula
`|m|(|m| + \sum_{j=i}^n a_j - 1)` written in eq. `\label{Htieq}` of `arXiv:2305.09170v3` fails
for `n = 2`, `a = ![1, 1]`, `b = 1`, `N = 2`, `m = ![1, 0]` (`r = 0`, i.e. `i = 1`). -/
theorem hahnMinorDiffOp_multivariateHahnPoly_paper_disproof :
    let a : Fin 2 → ℝ := ![1, 1]
    let m : Fin 2 → ℕ := ![1, 0]
    hahnMinorDiffOp a 0 (multivariateHahnPoly a 1 2 m) ≠
      (((∑ i : Fin 2, m i : ℕ) : ℝ) *
          (((∑ i : Fin 2, m i : ℕ) : ℝ) +
            ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1), a j - 1)) •
        multivariateHahnPoly a 1 2 m := by
  intro a m heq
  have hd : higherDegSum m = 0 := by
    rw [higherDegSum_def, Finset.sum_filter, Fin.sum_univ_two]; simp [m]
  have hzero : hahnMinorDiffOp a 0 (multivariateHahnPoly a 1 2 m) = 0 := by
    rw [hahnMinorDiffOp_multivariateHahnPoly,
      show (∑ k ∈ univ.filter (fun k : Fin 2 ↦ 0 < (k : ℕ)), (m k : ℝ)) = higherDegSum m from rfl,
      hd, zero_mul, zero_smul]
  have heval := congrArg (eval ![0, 0]) (hzero.symm.trans heq)
  rw [map_zero] at heval
  have hP0 : eval (![0, 0] : Fin 2 → ℝ) (multivariateHahnPoly a 1 2 m) = 1 := by
    rw [multivariateHahnPoly_def, map_mul, eval_radial_factor]
    have hR0 : eval (![0, 0] : Fin 2 → ℝ) (hahnTypeTwoProd a m 0) = 1 := by
      rw [hahnTypeTwoProd_eq_mul_succ a m (by decide), map_mul,
        hahnTypeTwoProd_of_ge a m (by decide), map_one, mul_one]
      have htd : tailDegSum m 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have := (mem_filter.mp hk).2; omega
      simp only [htd, mul_zero, add_zero]
      rw [show m ⟨1, by decide⟩ = 0 from rfl, hahnTypeTwoBivPoly_zero, map_one, map_one]
    rw [hR0, one_mul]; simp [hd]
  have hsum_m : ((∑ i : Fin 2, m i : ℕ) : ℝ) = 1 := by rw [Fin.sum_univ_two]; simp [m]
  have hsum_a : ∑ j ∈ univ.filter (fun j : Fin 2 ↦ 0 ≤ j.1), a j = 2 := by
    have huniv : (univ.filter fun j : Fin 2 ↦ 0 ≤ j.1) = univ := by ext j; simp
    rw [huniv, Fin.sum_univ_two]; simp [a]; norm_num
  simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, hP0, hsum_m, hsum_a] at heval
  norm_num at heval

end MainTheorem

end Papers.arxiv_2305_09170
