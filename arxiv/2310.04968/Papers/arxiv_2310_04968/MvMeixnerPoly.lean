module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Meixner
public import Papers.arxiv_2310_04968.IlievCompletion
public import Papers.arxiv_2310_04968.MeixnerWeight

import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Multivariate Meixner Polynomials, Dual Weight, and Generating Function

Lean 4 formalization of the dual normalization weight $\bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m})$
(`\eqref{barWdef}`, `\eqref{baretaW}`), the generating function
$G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t})$ (`\label{ngenfundef}`, `\eqref{nGdef}`), and the
explicit multivariate Meixner polynomials $P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{X}) \in
\mathrm{MvPolynomial}\,(\mathrm{Fin}\,n)\,K$ (`\label{nPform}`, `\eqref{Pm}`) over any field `K`
as truncated $(n + 1, 2n + 2)$ Aomoto-Gelfand hypergeometric sums over $\mathbb{N}_0^{n \times n}$,
from Section 4 (`\label{sec:frame}`, `main.tex` lines 273–328) and Section 5.3 (`\eqref{udef}`,
`main.tex` lines 593–597) of Ryu Sasaki, *Multivariate Meixner polynomials as Birth and Death
polynomials* (`arXiv:2310.04968v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.mvMeixnerDualWeight`,
  `Papers.arxiv_2310_04968.mvMeixnerDualWeight_def`,
  `Papers.arxiv_2310_04968.mvMeixnerDualWeight_zero`,
  `Papers.arxiv_2310_04968.mvMeixnerDualWeight_pos`,
  `Papers.arxiv_2310_04968.hasSum_mvMeixnerDualWeight`: dual normalization weight
  $\bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m})$ and its summation formula `\eqref{baretaW}`.
* `Papers.arxiv_2310_04968.mvMeixnerGenFun`, `Papers.arxiv_2310_04968.mvMeixnerGenFun_def`,
  `Papers.arxiv_2310_04968.mvMeixnerGenFun_zero`: generating function
  $G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t})$ (`\eqref{nGdef}`).
* `Papers.arxiv_2310_04968.mvMeixnerIndexBox`, `Papers.arxiv_2310_04968.mvMeixnerTerm`,
  `Papers.arxiv_2310_04968.mvMeixnerPoly`, `Papers.arxiv_2310_04968.mvMeixnerPoly_def`,
  `Papers.arxiv_2310_04968.mvMeixnerPoly_eq_sum_of_subset`,
  `Papers.arxiv_2310_04968.totalDegree_mvMeixnerPoly_le`,
  `Papers.arxiv_2310_04968.mvMeixnerPoly_zero`, `Papers.arxiv_2310_04968.mvMeixnerPoly_single`,
  `Papers.arxiv_2310_04968.eval_mvMeixnerPoly`,
  `Papers.arxiv_2310_04968.eval_zero_mvMeixnerPoly`,
  `Papers.arxiv_2310_04968.mvMeixnerPoly_ne_zero`,
  `Papers.arxiv_2310_04968.eval_natCast_mvMeixnerPoly_symm`,
  `Papers.arxiv_2310_04968.map_mvMeixnerPoly`,
  `Papers.arxiv_2310_04968.mvMeixnerPoly_fin_one`: explicit hypergeometric polynomials
* `Papers.arxiv_2310_04968.mvMeixnerDiffOpPoly_mvMeixnerPoly_single`,
  `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_zero`,
  `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_ne`,
  `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_sq`: Section 5.3
  degree-1 eigenpolynomials (`\eqref{e_jsol}`) and orthogonality/norm relations (`\eqref{0jort}`,
  `\eqref{jkort}`, `\eqref{barcdef}`).

## Source correspondence

* `\label{ngenfundef}`, `\eqref{nGdef}`: `mvMeixnerGenFun`, `mvMeixnerGenFun_zero`.
* `\eqref{barWdef}`, `\eqref{baretaW}`: `mvMeixnerDualWeight`, `hasSum_mvMeixnerDualWeight`.
* `\label{nPform}`, `\eqref{Pm}`, `\eqref{udef}`, `\eqref{sMeiform}`: `mvMeixnerPoly`,
  `mvMeixnerPoly_zero`, `mvMeixnerPoly_single`, `totalDegree_mvMeixnerPoly_le`,
  `eval_zero_mvMeixnerPoly`, `eval_natCast_mvMeixnerPoly_symm`, `map_mvMeixnerPoly`,
  `mvMeixnerPoly_fin_one`.
* `\eqref{e_jsol}`, `\eqref{0jort}`, `\eqref{jkort}`, `\eqref{barcdef}`:
  `mvMeixnerDiffOpPoly_mvMeixnerPoly_single`,
  `tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_zero`,
  `tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_ne`,
  `tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_04968

open scoped Nat
open Finset Matrix MvPolynomial Polynomial

/-! ### Dual Weight and Multivariate Meixner Generating Function -/

section DualWeightAndGenFun

variable {n : ℕ}

/-- Dual normalization weight
$\bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m}) =
\frac{(\beta)_{|\mathbf{m}|} \bar{\mathbf{c}}^{\mathbf{m}}}{\mathbf{m}!}$ (`\eqref{barWdef}`). -/
noncomputable def mvMeixnerDualWeight (β : ℝ) (cbar : Fin n → ℝ) (m : Fin n → ℕ) : ℝ :=
  (ascPochhammer ℝ (∑ i : Fin n, m i)).eval β * (∏ i : Fin n, cbar i ^ m i) /
    (∏ i : Fin n, ((m i)! : ℝ))

/-- Defining formula for `mvMeixnerDualWeight`. -/
theorem mvMeixnerDualWeight_def (β : ℝ) (cbar : Fin n → ℝ) (m : Fin n → ℕ) :
    mvMeixnerDualWeight β cbar m =
      (ascPochhammer ℝ (∑ i : Fin n, m i)).eval β * (∏ i : Fin n, cbar i ^ m i) /
        (∏ i : Fin n, ((m i)! : ℝ)) :=
  rfl

@[simp]
theorem mvMeixnerDualWeight_zero (β : ℝ) (cbar : Fin n → ℝ) :
    mvMeixnerDualWeight β cbar 0 = 1 := by
  simp [mvMeixnerDualWeight]

/-- Strict positivity of `mvMeixnerDualWeight β cbar m` for `0 < β` and `0 < cbar i`. -/
theorem mvMeixnerDualWeight_pos {β : ℝ} (hβ : 0 < β) {cbar : Fin n → ℝ}
    (hc : ∀ i : Fin n, 0 < cbar i) (m : Fin n → ℕ) :
    0 < mvMeixnerDualWeight β cbar m := by
  rw [mvMeixnerDualWeight_def]
  have hpoch : 0 < (ascPochhammer ℝ (∑ i : Fin n, m i)).eval β := ascPochhammer_pos _ β hβ
  have hprod : 0 < ∏ i : Fin n, cbar i ^ m i := Finset.prod_pos fun i _ ↦ pow_pos (hc i) (m i)
  have hfac : 0 < ∏ i : Fin n, ((m i)! : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Summation formula `\eqref{baretaW}`: for `0 < β`, `0 ≤ cbar i`, and `∑ i, cbar i < 1`,
$\sum_{\mathbf{m} \in \mathbb{N}_0^n} \bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m}) =
(1 - |\bar{\mathbf{c}}|)^{-\beta}$. -/
theorem hasSum_mvMeixnerDualWeight {β : ℝ} (hβ : 0 < β) {cbar : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ cbar i) (hc_sum : ∑ i : Fin n, cbar i < 1) :
    HasSum (mvMeixnerDualWeight β cbar) ((1 - ∑ i : Fin n, cbar i) ^ (-β)) := by
  have hp₀ : 0 < 1 - ∑ i : Fin n, cbar i := sub_pos.mpr hc_sum
  have hw := (hasSum_mvMeixnerWeight hβ hc0 hc_sum).mul_right ((1 - ∑ i : Fin n, cbar i) ^ (-β))
  rw [one_mul] at hw
  refine hw.congr_fun fun m ↦ ?_
  rw [mvMeixnerWeight_def, mvMeixnerDualWeight_def, mul_assoc,
    ← Real.rpow_add hp₀, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Generating function $G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t})$ (`\eqref{nGdef}`):
$(1 - |\mathbf{t}|)^{-\beta - |\mathbf{x}|}
\prod_{i=1}^n (1 - \sum_{j=1}^n (1 - u_{ij}) t_j)^{x_i}$. -/
noncomputable def mvMeixnerGenFun (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) (t : Fin n → ℝ) : ℝ :=
  (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ)) *
    ∏ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ x i

/-- Defining formula for `mvMeixnerGenFun`. -/
theorem mvMeixnerGenFun_def (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) (t : Fin n → ℝ) :
    mvMeixnerGenFun β u x t =
      (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ)) *
        ∏ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ x i :=
  rfl

@[simp]
theorem mvMeixnerGenFun_zero (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℕ) :
    mvMeixnerGenFun β u x 0 = 1 := by
  simp [mvMeixnerGenFun_def]

end DualWeightAndGenFun

/-! ### Multivariate Meixner Polynomials and Algebraic API -/

section PolyDef

variable {n : ℕ} {K : Type*} [Field K]

/-- Finite summation index box of $n \times n$ nonnegative integer matrices whose entries are
entrywise bounded by `m p.2` (containing every matrix with column sums $\le m_j$). -/
def mvMeixnerIndexBox (m : Fin n → ℕ) : Finset (Fin n × Fin n → ℕ) :=
  Fintype.piFinset fun p : Fin n × Fin n ↦ Finset.range (m p.2 + 1)

@[simp]
theorem mem_mvMeixnerIndexBox {m : Fin n → ℕ} {A : Fin n × Fin n → ℕ} :
    A ∈ mvMeixnerIndexBox m ↔ ∀ p : Fin n × Fin n, A p ≤ m p.2 := by
  simp [mvMeixnerIndexBox]

/-- Polynomial factor for matrix index `A : Fin n × Fin n → ℕ` inside `\eqref{Pm}`:
$\frac{\prod_i (-X_i)_{\sum_j A_{ij}} \prod_j (-m_j)_{\sum_i A_{ij}}}{(\beta)_{\sum_{i,j} A_{ij}}}
\cdot \frac{\prod_{i,j} u_{ij}^{A_{ij}}}{\prod_{i,j} A_{ij}!}$. -/
noncomputable def mvMeixnerTerm (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ)
    (A : Fin n × Fin n → ℕ) : MvPolynomial (Fin n) K :=
  MvPolynomial.C ((∏ j : Fin n, (ascPochhammer K (∑ i : Fin n, A (i, j))).eval (-(m j : K))) *
      (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
      ((ascPochhammer K (∑ p : Fin n × Fin n, A p)).eval β *
        ∏ p : Fin n × Fin n, ((A p)! : K))) *
    ∏ i : Fin n, (Polynomial.aeval (-X i : MvPolynomial (Fin n) K)
      (ascPochhammer K (∑ j : Fin n, A (i, j))))

/-- Defining formula for `mvMeixnerTerm`. -/
theorem mvMeixnerTerm_def (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ)
    (A : Fin n × Fin n → ℕ) :
    mvMeixnerTerm β u m A =
      MvPolynomial.C ((∏ j : Fin n, (ascPochhammer K (∑ i : Fin n, A (i, j))).eval (-(m j : K))) *
          (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
          ((ascPochhammer K (∑ p : Fin n × Fin n, A p)).eval β *
            ∏ p : Fin n × Fin n, ((A p)! : K))) *
        ∏ i : Fin n, (Polynomial.aeval (-X i : MvPolynomial (Fin n) K)
          (ascPochhammer K (∑ j : Fin n, A (i, j)))) :=
  rfl

/-- Explicit truncated $(n + 1, 2n + 2)$ Aomoto-Gelfand hypergeometric form (`\eqref{Pm}`) of the
multivariate Meixner polynomial $P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{X}) \in
\mathrm{MvPolynomial}\,(\mathrm{Fin}\,n)\,K$. -/
noncomputable def mvMeixnerPoly (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) :
    MvPolynomial (Fin n) K :=
  ∑ A ∈ mvMeixnerIndexBox m, mvMeixnerTerm β u m A

/-- Defining formula for `mvMeixnerPoly`. -/
theorem mvMeixnerPoly_def (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) :
    mvMeixnerPoly β u m = ∑ A ∈ mvMeixnerIndexBox m, mvMeixnerTerm β u m A :=
  rfl

private lemma mvMeixnerTerm_eq_zero_of_not_le (β : K) (u : Matrix (Fin n) (Fin n) K)
    {m : Fin n → ℕ} {A : Fin n × Fin n → ℕ}
    (h : ∃ j : Fin n, m j < ∑ i : Fin n, A (i, j)) :
    mvMeixnerTerm β u m A = 0 := by
  obtain ⟨j, hj⟩ := h
  have hpoch : (ascPochhammer K (∑ i : Fin n, A (i, j))).eval (-(m j : K)) = 0 :=
    ascPochhammer_eval_neg_natCast_of_lt hj
  have hprod :
      (∏ k : Fin n, (ascPochhammer K (∑ i : Fin n, A (i, k))).eval (-(m k : K))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hpoch
  rw [mvMeixnerTerm_def, hprod, zero_mul, zero_div, map_zero, zero_mul]

/-- Alternative summation over any larger finite set `S` containing all matrices with
`∀ j, ∑ i, A (i, j) ≤ m j`. -/
theorem mvMeixnerPoly_eq_sum_of_subset (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ)
    {S : Finset (Fin n × Fin n → ℕ)}
    (hS : ∀ A : Fin n × Fin n → ℕ, (∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ m j) → A ∈ S) :
    mvMeixnerPoly β u m = ∑ A ∈ S, mvMeixnerTerm β u m A := by
  rw [mvMeixnerPoly_def]
  rw [Finset.sum_subset_zero_on_sdiff (s₁ := mvMeixnerIndexBox m)
    (s₂ := mvMeixnerIndexBox m ∪ S) Finset.subset_union_left]
  · symm
    refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right ?_ fun _ _ ↦ rfl
    intro A hA
    rw [Finset.mem_sdiff, Finset.mem_union] at hA
    apply mvMeixnerTerm_eq_zero_of_not_le
    by_contra! hle
    exact hA.2 (hS A hle)
  · intro A hA
    rw [Finset.mem_sdiff] at hA
    apply mvMeixnerTerm_eq_zero_of_not_le
    have hnotB : A ∉ mvMeixnerIndexBox m := hA.2
    rw [mem_mvMeixnerIndexBox] at hnotB
    push Not at hnotB
    obtain ⟨p, hp⟩ := hnotB
    exact ⟨p.2, lt_of_lt_of_le hp
      (Finset.single_le_sum (f := fun i ↦ A (i, p.2)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ p.1))⟩
  · intro _ _; rfl

private lemma totalDegree_aeval_neg_X_ascPochhammer_le (k : ℕ) (i : Fin n) :
    (Polynomial.aeval (-X i : MvPolynomial (Fin n) K) (ascPochhammer K k)).totalDegree ≤ k := by
  have hP : (ascPochhammer K k).natDegree = k := ascPochhammer_natDegree K k
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  have hd_le : d ≤ k := hP ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  refine (totalDegree_mul _ _).trans ?_
  change ((MvPolynomial.C ((ascPochhammer K k).coeff d) : MvPolynomial (Fin n) K).totalDegree +
    ((-X i : MvPolynomial (Fin n) K) ^ d).totalDegree) ≤ k
  rw [totalDegree_C, zero_add]
  refine (totalDegree_pow _ _).trans ?_
  rw [totalDegree_neg, totalDegree_X]
  simpa using hd_le

/-- Total degree of `mvMeixnerPoly β u m` is at most `|m| = ∑ j, m j`. -/
theorem totalDegree_mvMeixnerPoly_le (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) :
    (mvMeixnerPoly β u m).totalDegree ≤ ∑ j : Fin n, m j := by
  rw [mvMeixnerPoly_def]
  refine totalDegree_finsetSum_le fun A _ ↦ ?_
  by_cases hle : ∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ m j
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin n, (Polynomial.aeval (-X i : MvPolynomial (Fin n) K)
            (ascPochhammer K (∑ j : Fin n, A (i, j)))).totalDegree
        ≤ ∑ i : Fin n, ∑ j : Fin n, A (i, j) :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_aeval_neg_X_ascPochhammer_le _ i
      _ = ∑ j : Fin n, ∑ i : Fin n, A (i, j) := Finset.sum_comm
      _ ≤ ∑ j : Fin n, m j := Finset.sum_le_sum fun j _ ↦ hle j
  · push Not at hle
    rw [mvMeixnerTerm_eq_zero_of_not_le β u hle, totalDegree_zero]
    exact Nat.zero_le _

/-- Membership of `mvMeixnerPoly β u m` in `MvPolynomial.restrictTotalDegree (Fin n) K |m|`. -/
theorem mvMeixnerPoly_mem_restrictTotalDegree (β : K) (u : Matrix (Fin n) (Fin n) K)
    (m : Fin n → ℕ) :
    mvMeixnerPoly β u m ∈ restrictTotalDegree (Fin n) K (∑ j : Fin n, m j) :=
  (mem_restrictTotalDegree _ _ _).mpr (totalDegree_mvMeixnerPoly_le β u m)

/-- Degree-`0` multivariate Meixner polynomial:
$P_{\mathbf{0}}(\beta, \mathbf{u}; \mathbf{X}) = 1$. -/
@[simp, grind =]
theorem mvMeixnerPoly_zero (β : K) (u : Matrix (Fin n) (Fin n) K) :
    mvMeixnerPoly β u 0 = 1 := by
  have hbox : mvMeixnerIndexBox (0 : Fin n → ℕ) = {0} := by
    ext A
    simp [mem_mvMeixnerIndexBox, funext_iff]
  rw [mvMeixnerPoly_def, hbox, Finset.sum_singleton, mvMeixnerTerm_def]
  simp

private lemma mvMeixnerTerm_single_zero (β : K) (u : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    mvMeixnerTerm β u (Pi.single j 1) 0 = 1 := by
  rw [mvMeixnerTerm_def]
  simp

private lemma mvMeixnerTerm_single_piSingle (β : K) (u : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    mvMeixnerTerm β u (Pi.single j 1) (Pi.single (i, j) 1) =
      MvPolynomial.C (1 / β) * (MvPolynomial.C (u i j) * X i) := by
  classical
  rw [mvMeixnerTerm_def]
  have hcol_sum : ∀ k : Fin n,
      ∑ r : Fin n, (Pi.single (i, j) 1 : Fin n × Fin n → ℕ) (r, k) =
        if k = j then 1 else 0 := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        rw [Pi.single_apply, ite_eq_right (by simp [hri])]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hkj, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Pi.single_apply, ite_eq_right (by simp [hkj])]
  have hrow_sum : ∀ r : Fin n,
      ∑ k : Fin n, (Pi.single (i, j) 1 : Fin n × Fin n → ℕ) (r, k) =
        if r = i then 1 else 0 := fun r ↦ by
    by_cases hri : r = i
    · subst hri
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        rw [Pi.single_apply, ite_eq_right (by simp [hkj])]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · simp only [hri, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Pi.single_apply, ite_eq_right (by simp [hri])]
  have htot_sum : ∑ p : Fin n × Fin n, (Pi.single (i, j) 1 : Fin n × Fin n → ℕ) p = 1 := by
    simp
  have hpoch_m : (∏ k : Fin n, (ascPochhammer K
      (∑ r : Fin n, (Pi.single (i, j) 1 : Fin n × Fin n → ℕ) (r, k))).eval
      (-((Pi.single j 1 : Fin n → ℕ) k : K))) = -1 := by
    rw [Finset.prod_eq_single j]
    · simp [hcol_sum j]
    · intro k _ hkj
      simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hu_prod : (∏ p : Fin n × Fin n,
      u p.1 p.2 ^ (Pi.single (i, j) 1 : Fin n × Fin n → ℕ) p) = u i j := by
    rw [Finset.prod_eq_single (i, j)]
    · simp
    · intro p _ hp
      rw [Pi.single_apply, ite_eq_right hp, pow_zero]
    · intro hp; exact absurd (Finset.mem_univ (i, j)) hp
  have hfac_prod : (∏ p : Fin n × Fin n,
      (((Pi.single (i, j) 1 : Fin n × Fin n → ℕ) p)! : K)) = 1 := by
    refine Finset.prod_eq_one fun p _ ↦ ?_
    by_cases hp : p = (i, j)
    · subst hp; simp
    · rw [Pi.single_apply, ite_eq_right hp, Nat.factorial_zero, Nat.cast_one]
  have hX_prod : (∏ r : Fin n, (Polynomial.aeval (-X r : MvPolynomial (Fin n) K)
      (ascPochhammer K (∑ k : Fin n, (Pi.single (i, j) 1 : Fin n × Fin n → ℕ) (r, k))))) =
      -X i := by
    rw [Finset.prod_eq_single i]
    · simp [hrow_sum i]
    · intro r _ hri
      simp [hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hpoch_m, hu_prod, htot_sum, hfac_prod, hX_prod]
  simp only [ascPochhammer_one, Polynomial.eval_X, mul_one]
  rw [show (-1 : K) * u i j / β = -(1 / β * u i j) by ring, map_neg, neg_mul_neg, map_mul,
    mul_assoc]

/-- Degree-`1` multivariate Meixner polynomial:
$P_{\mathbf{e}_j}(\beta, \mathbf{u}; \mathbf{X}) = 1 + \frac{1}{\beta} \sum_i u_{ij} X_i$
(`\eqref{udef}`). -/
theorem mvMeixnerPoly_single (β : K) (u : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    mvMeixnerPoly β u (Pi.single j 1) =
      1 + MvPolynomial.C (1 / β) * ∑ i : Fin n, MvPolynomial.C (u i j) * X i := by
  classical
  let f : Fin n → (Fin n × Fin n → ℕ) := fun i ↦ Pi.single (i, j) 1
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have h1 := congr_fun h (i₁, j)
    simp only [f, Pi.single_eq_same] at h1
    by_contra hne
    have h2 : (Pi.single (i₂, j) 1 : Fin n × Fin n → ℕ) (i₁, j) = 0 := by
      rw [Pi.single_apply, ite_eq_right (by simp [hne])]
    omega
  have hf_ne_zero : ∀ i : Fin n, 0 ≠ f i := fun i h ↦ by
    have h1 := congr_fun h (i, j)
    simp [f] at h1
  let S : Finset (Fin n × Fin n → ℕ) := insert 0 (Finset.univ.image f)
  have hS : ∀ A : Fin n × Fin n → ℕ,
      (∀ k : Fin n, ∑ i : Fin n, A (i, k) ≤ (Pi.single j 1 : Fin n → ℕ) k) → A ∈ S := by
    intro A hA
    have hk_ne : ∀ i : Fin n, ∀ k ≠ j, A (i, k) = 0 := fun i k hkj ↦ by
      have hle : A (i, k) ≤ ∑ r : Fin n, A (r, k) :=
        Finset.single_le_sum (fun r _ ↦ Nat.zero_le (A (r, k))) (Finset.mem_univ i)
      have hk := hA k
      rw [Pi.single_apply, ite_eq_right hkj] at hk
      omega
    have hj_sum : ∑ i : Fin n, A (i, j) ≤ 1 := by simpa using hA j
    by_cases hzero : ∑ i : Fin n, A (i, j) = 0
    · have hA0 : A = 0 := by
        ext ⟨i, k⟩
        by_cases hkj : k = j
        · subst hkj
          exact Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
        · exact hk_ne i k hkj
      exact hA0 ▸ Finset.mem_insert_self 0 _
    · have hj_one : ∑ i : Fin n, A (i, j) = 1 := by omega
      have hex : ∃ i₀ : Fin n, A (i₀, j) = 1 ∧ ∀ i ≠ i₀, A (i, j) = 0 := by
        have hpos : ∃ i₀ : Fin n, A (i₀, j) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hzero (Finset.sum_eq_zero fun i _ ↦ hall i)
        obtain ⟨i₀, hi₀⟩ := hpos
        have hle1 : A (i₀, j) ≤ 1 :=
          (Finset.single_le_sum (fun r _ ↦ Nat.zero_le (A (r, j)))
            (Finset.mem_univ i₀)).trans_eq hj_one
        have hi₀_eq : A (i₀, j) = 1 := by omega
        have hrest_sum : ∑ i ∈ Finset.univ.erase i₀, A (i, j) = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ A (i, j)) (Finset.mem_univ i₀)
          omega
        refine ⟨i₀, hi₀_eq, fun i hii₀ ↦ ?_⟩
        exact Finset.sum_eq_zero_iff.mp hrest_sum i (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩)
      obtain ⟨i₀, hi₀_eq, hi₀_ne⟩ := hex
      have hAf : A = f i₀ := by
        ext ⟨i, k⟩
        by_cases hik : (i, k) = (i₀, j)
        · cases hik; simp [f, hi₀_eq]
        · have hfk : f i₀ (i, k) = 0 := by
            dsimp only [f]
            rw [Pi.single_apply, ite_eq_right hik]
          rw [hfk]
          by_cases hkj : k = j
          · subst hkj
            exact hi₀_ne i (fun heq ↦ hik (by simp [heq]))
          · exact hk_ne i k hkj
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, hAf.symm⟩)
  rw [mvMeixnerPoly_eq_sum_of_subset β u (Pi.single j 1) hS]
  have hnot : (0 : Fin n × Fin n → ℕ) ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hfi
    exact hf_ne_zero i hfi.symm
  rw [Finset.sum_insert hnot, mvMeixnerTerm_single_zero,
    Finset.sum_image (fun i₁ _ i₂ _ h ↦ hf_inj h)]
  have hsum : (∑ i ∈ Finset.univ, mvMeixnerTerm β u (Pi.single j 1) (f i)) =
      MvPolynomial.C (1 / β) * ∑ i : Fin n, MvPolynomial.C (u i j) * X i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mvMeixnerTerm_single_piSingle β u i j
  rw [hsum]

private lemma eval_aeval_neg_X (v : Fin n → K) (k : ℕ) (i : Fin n) :
    MvPolynomial.eval v (Polynomial.aeval (-X i : MvPolynomial (Fin n) K) (ascPochhammer K k)) =
      (ascPochhammer K k).eval (-v i) := by
  rw [Polynomial.aeval_def, Polynomial.eval, Polynomial.hom_eval₂,
    show (MvPolynomial.eval v).comp (algebraMap K (MvPolynomial (Fin n) K)) = RingHom.id K from
      RingHom.ext fun a ↦ by simp]
  simp

/-- Explicit evaluation of `mvMeixnerPoly β u m` at any point `v : Fin n → K`. -/
theorem eval_mvMeixnerPoly (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ)
    (v : Fin n → K) :
    MvPolynomial.eval v (mvMeixnerPoly β u m) =
      ∑ A ∈ mvMeixnerIndexBox m,
        ((∏ i : Fin n, (ascPochhammer K (∑ j : Fin n, A (i, j))).eval (-v i)) *
          (∏ j : Fin n, (ascPochhammer K (∑ i : Fin n, A (i, j))).eval (-(m j : K))) *
          (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
          ((ascPochhammer K (∑ p : Fin n × Fin n, A p)).eval β *
            ∏ p : Fin n × Fin n, ((A p)! : K))) := by
  rw [mvMeixnerPoly_def, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [mvMeixnerTerm_def, map_mul, MvPolynomial.eval_C, map_prod]
  simp_rw [eval_aeval_neg_X]
  ring

/-- Origin normalization $P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{0}) = 1$. -/
theorem eval_zero_mvMeixnerPoly (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) :
    MvPolynomial.eval 0 (mvMeixnerPoly β u m) = 1 := by
  rw [eval_mvMeixnerPoly]
  have hzero : (0 : Fin n × Fin n → ℕ) ∈ mvMeixnerIndexBox m := by
    simp [mem_mvMeixnerIndexBox]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro A _ hA0
    have hex : ∃ p : Fin n × Fin n, A p ≠ 0 := by
      by_contra hall; push Not at hall
      exact hA0 (funext hall)
    obtain ⟨p, hp⟩ := hex
    have hrow_pos : 0 < ∑ j : Fin n, A (p.1, j) :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hp)
        (Finset.single_le_sum (f := fun j ↦ A (p.1, j)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ p.2))
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hrow_pos.ne'
    have hpoch0 : (ascPochhammer K (∑ j : Fin n, A (p.1, j))).eval (-(0 : Fin n → K) p.1) = 0 := by
      simp [hd, ascPochhammer_succ_left]
    have hprod0 : (∏ i : Fin n, (ascPochhammer K (∑ j : Fin n, A (i, j))).eval
        (-(0 : Fin n → K) i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p.1) hpoch0
    rw [hprod0, zero_mul, zero_mul, zero_div]
  · intro hnot; exact absurd hzero hnot

/-- Constant term normalization $P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{0}) = 1$. -/
@[simp, grind =]
theorem constantCoeff_mvMeixnerPoly (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) :
    MvPolynomial.constantCoeff (mvMeixnerPoly β u m) = 1 := by
  rw [← MvPolynomial.eval_zero]
  exact eval_zero_mvMeixnerPoly β u m

/-- Every multivariate Meixner polynomial `mvMeixnerPoly β u m` is nonzero. -/
theorem mvMeixnerPoly_ne_zero (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) :
    mvMeixnerPoly β u m ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (0 : Fin n → K)) h0
  rw [eval_zero_mvMeixnerPoly, map_zero] at hev
  exact one_ne_zero hev

/-- Self-duality of multivariate Meixner polynomials on $\mathbb{N}_0^n$:
$P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) = P_{\mathbf{x}}(\beta, \mathbf{u}^T; \mathbf{m})$
for all $\mathbf{x}, \mathbf{m} \in \mathbb{N}_0^n$. -/
theorem eval_natCast_mvMeixnerPoly_symm (β : K) (u : Matrix (Fin n) (Fin n) K)
    (m x : Fin n → ℕ) :
    MvPolynomial.eval (fun i : Fin n ↦ (x i : K)) (mvMeixnerPoly β u m) =
      MvPolynomial.eval (fun j : Fin n ↦ (m j : K)) (mvMeixnerPoly β uᵀ x) := by
  let S : Finset (Fin n × Fin n → ℕ) :=
    Fintype.piFinset fun p : Fin n × Fin n ↦ Finset.range (max (m p.2) (x p.1) + 1)
  have hSm : ∀ A : Fin n × Fin n → ℕ, (∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ m j) → A ∈ S := by
    intro A hA
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)).trans
      ((hA p.2).trans (le_max_left _ _))
  let tr : (Fin n × Fin n → ℕ) ≃ (Fin n × Fin n → ℕ) :=
    { toFun := fun A p ↦ A (p.2, p.1)
      invFun := fun A p ↦ A (p.2, p.1)
      left_inv := fun A ↦ funext fun ⟨i, j⟩ ↦ rfl
      right_inv := fun A ↦ funext fun ⟨i, j⟩ ↦ rfl }
  let S' : Finset (Fin n × Fin n → ℕ) := S.map tr.toEmbedding
  have hSx : ∀ B : Fin n × Fin n → ℕ, (∀ i : Fin n, ∑ j : Fin n, B (j, i) ≤ x i) → B ∈ S' := by
    intro B hB
    rw [Finset.mem_map]
    refine ⟨tr.symm B, ?_, tr.apply_symm_apply B⟩
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range, Nat.lt_succ_iff]
    change B (p.2, p.1) ≤ max (m p.2) (x p.1)
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)).trans
      ((hB p.1).trans (le_max_right _ _))
  rw [mvMeixnerPoly_eq_sum_of_subset β u m hSm, mvMeixnerPoly_eq_sum_of_subset β uᵀ x hSx,
    map_sum, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [mvMeixnerTerm_def, mvMeixnerTerm_def, map_mul, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_C, map_prod, map_prod]
  simp_rw [eval_aeval_neg_X]
  have htr_row : ∀ j : Fin n, ∑ i : Fin n, (tr.toEmbedding A) (j, i) = ∑ i : Fin n, A (i, j) :=
    fun _ ↦ rfl
  have htr_col : ∀ i : Fin n, ∑ j : Fin n, (tr.toEmbedding A) (j, i) = ∑ j : Fin n, A (i, j) :=
    fun _ ↦ rfl
  have htr_tot : ∑ p : Fin n × Fin n, (tr.toEmbedding A) p = ∑ p : Fin n × Fin n, A p :=
    Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) A
  have htr_u : (∏ p : Fin n × Fin n, (uᵀ) p.1 p.2 ^ (tr.toEmbedding A) p) =
      ∏ p : Fin n × Fin n, u p.1 p.2 ^ A p :=
    Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n)) (fun p ↦ u p.1 p.2 ^ A p)
  have htr_fac : (∏ p : Fin n × Fin n, (((tr.toEmbedding A) p)! : K)) =
      ∏ p : Fin n × Fin n, ((A p)! : K) :=
    Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n)) (fun p ↦ ((A p)! : K))
  simp_rw [htr_row, htr_col]
  rw [htr_tot, htr_u, htr_fac]
  ring

/-- Base-change functoriality of `mvMeixnerPoly` along any ring homomorphism `f : K →+* L`. -/
theorem map_mvMeixnerPoly {L : Type*} [Field L] (f : K →+* L)
    (β : K) (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) :
    MvPolynomial.map f (mvMeixnerPoly β u m) =
      mvMeixnerPoly (f β) (u.map f) m := by
  rw [mvMeixnerPoly_def, mvMeixnerPoly_def, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [mvMeixnerTerm_def, mvMeixnerTerm_def, map_mul, MvPolynomial.map_C, map_div₀, map_mul, map_mul,
    map_prod, map_prod, map_prod, map_prod]
  have hpoch_m : ∀ j : Fin n, f ((ascPochhammer K (∑ i : Fin n, A (i, j))).eval (-(m j : K))) =
      (ascPochhammer L (∑ i : Fin n, A (i, j))).eval (-(m j : L)) := by
    intro j
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
    simp
  have hpoch_b : f ((ascPochhammer K (∑ p : Fin n × Fin n, A p)).eval β) =
      (ascPochhammer L (∑ p : Fin n × Fin n, A p)).eval (f β) := by
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  have hu : ∀ p : Fin n × Fin n, f (u p.1 p.2 ^ A p) = (u.map f) p.1 p.2 ^ A p := fun p ↦ by
    simp
  have hfac : ∀ p : Fin n × Fin n, f (((A p)! : K)) = ((A p)! : L) := fun p ↦ by simp
  have hX : ∀ i : Fin n, MvPolynomial.map f
      (Polynomial.aeval (-X i : MvPolynomial (Fin n) K)
        (ascPochhammer K (∑ j : Fin n, A (i, j)))) =
      Polynomial.aeval (-X i : MvPolynomial (Fin n) L)
        (ascPochhammer L (∑ j : Fin n, A (i, j))) := by
    intro i
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
      show (MvPolynomial.map f).comp (algebraMap K (MvPolynomial (Fin n) K)) =
        (algebraMap L (MvPolynomial (Fin n) L)).comp f from
        RingHom.ext fun a ↦ by simp,
      ← Polynomial.eval₂_map, ascPochhammer_map]
    simp
  simp_rw [hpoch_m, hpoch_b, hu, hfac, hX]

/-- One-variable specialization (`n = 1`): evaluating `mvMeixnerPoly β u m` at `![X]` equals
`Polynomial.meixnerPoly K β c (m 0)` whenever `u 0 0 = 1 - c⁻¹` (`\eqref{sMeiform}`). -/
theorem mvMeixnerPoly_fin_one [CharZero K] (β c : K) (u : Matrix (Fin 1) (Fin 1) K)
    (hu : u 0 0 = 1 - c⁻¹) (m : Fin 1 → ℕ) :
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : K[X])) (mvMeixnerPoly β u m) =
      Polynomial.meixnerPoly K β c (m 0) := by
  let e : (Fin 1 × Fin 1 → ℕ) ≃ ℕ :=
    { toFun := fun A ↦ A (0, 0)
      invFun := fun k _ ↦ k
      left_inv := fun A ↦ funext fun ⟨i, j⟩ ↦ by fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl }
  have hbox : mvMeixnerIndexBox m = (Finset.range (m 0 + 1)).map e.symm.toEmbedding := by
    ext A
    simp only [mem_mvMeixnerIndexBox, Finset.mem_map, Finset.mem_range, Equiv.coe_toEmbedding]
    constructor
    · intro hA
      refine ⟨A (0, 0), Nat.lt_succ_of_le (hA (0, 0)), ?_⟩
      ext ⟨i, j⟩; fin_cases i; fin_cases j; rfl
    · rintro ⟨k, hk, rfl⟩ ⟨i, j⟩
      fin_cases i; fin_cases j
      exact Nat.le_of_lt_succ hk
  have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by decide
  have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [mvMeixnerPoly_def, hbox, map_sum, Finset.sum_map, Polynomial.meixnerPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mvMeixnerTerm_def, map_mul, MvPolynomial.aeval_C]
  simp only [Equiv.coe_toEmbedding, huniv, huniv1, Finset.sum_singleton, Finset.prod_singleton,
    e, Equiv.coe_fn_symm_mk]
  have hpoch_neg : (ascPochhammer K k).eval (-(m 0 : K)) =
      (-1 : K) ^ k * (k ! : K) * ((m 0).choose k : K) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
  have hAe : MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))
      (Polynomial.aeval (-MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K)
        (ascPochhammer K k)) =
      (ascPochhammer K k).comp (-Polynomial.X) := by
    have hcomp :
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))).comp
          (Polynomial.aeval (-MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K)) =
        Polynomial.aeval (-Polynomial.X : K[X]) :=
      Polynomial.algHom_ext (by simp)
    have h1 := congrArg (fun f ↦ f (ascPochhammer K k)) hcomp
    simpa [AlgHom.comp_apply, Polynomial.aeval_def, Polynomial.comp] using h1
  rw [hpoch_neg, hu, hAe]
  have hcoef : (-1 : K) ^ k * (k ! : K) * ((m 0).choose k : K) * (1 - c⁻¹) ^ k /
      ((ascPochhammer K k).eval β * (k ! : K)) =
      (-1 : K) ^ k * ((m 0).choose k : K) * (1 - c⁻¹) ^ k / (ascPochhammer K k).eval β := by
    have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac]
  rw [hcoef, Polynomial.C_eq_algebraMap]

end PolyDef

/-! ### Degree-1 Eigenpolynomials and Inner Products (Section 5.3) -/

section DegreeOne

variable {n : ℕ}

/-- Section 5.3 degree-`1` eigenpolynomial equation (`\eqref{deg1form}`, `\eqref{e_jsol}`):
for any root `lam` of `meixnerCharPoly c` (`lam ≠ (c i)⁻¹`, `β ≠ 0`) and
`u i j = lam / (lam - (c i)⁻¹)`, $P_{\mathbf{e}_j}(\beta, \mathbf{u}; \mathbf{X})$ is an
eigenpolynomial of `mvMeixnerDiffOpPoly β c` with eigenvalue `lam`. -/
theorem mvMeixnerDiffOpPoly_mvMeixnerPoly_single {β : ℝ} (hβ : β ≠ 0) {c : Fin n → ℝ}
    {lam : ℝ} (hroot : (meixnerCharPoly c).eval lam = 0)
    (hne : ∀ i : Fin n, lam ≠ (c i)⁻¹) {u : Matrix (Fin n) (Fin n) ℝ} (j : Fin n)
    (hu : ∀ i : Fin n, u i j = lam / (lam - (c i)⁻¹)) :
    mvMeixnerDiffOpPoly β c (mvMeixnerPoly β u (Pi.single j 1)) =
      MvPolynomial.C lam * mvMeixnerPoly β u (Pi.single j 1) := by
  have hsum_inv : ∑ i : Fin n, 1 / (lam - (c i)⁻¹) = -1 :=
    (eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one c hne).mp hroot
  have hsum_u : ∑ i : Fin n, u i j = -lam := by
    have hterm : ∀ i : Fin n, u i j = lam * (1 / (lam - (c i)⁻¹)) := fun i ↦ by
      rw [hu i]; ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_inv]
    ring
  rw [mvMeixnerPoly_single, map_add,
    show (mvMeixnerDiffOpPoly β c) 1 = 0 from mvMeixnerDiffOpPoly_C β c 1, zero_add,
    ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, map_sum]
  have hterm_op : ∀ i : Fin n,
      mvMeixnerDiffOpPoly β c (MvPolynomial.C (u i j) * X i) =
        MvPolynomial.C (u i j) *
          (-MvPolynomial.C β + (MvPolynomial.C (c i)⁻¹ * X i - ∑ k : Fin n, X k)) := fun i ↦ by
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, mvMeixnerDiffOpPoly_X]
  simp_rw [hterm_op]
  have hinner : (∑ i : Fin n, MvPolynomial.C (u i j) *
      (-MvPolynomial.C β + (MvPolynomial.C (c i)⁻¹ * X i - ∑ k : Fin n, X k))) =
      MvPolynomial.C (β * lam) +
        MvPolynomial.C lam * ∑ i : Fin n, MvPolynomial.C (u i j) * X i := by
    have hsplit : ∀ i : Fin n, MvPolynomial.C (u i j) *
        (-MvPolynomial.C β + (MvPolynomial.C (c i)⁻¹ * X i - ∑ k : Fin n, X k)) =
        -(MvPolynomial.C β * MvPolynomial.C (u i j)) +
          (MvPolynomial.C (u i j * (c i)⁻¹) * X i - MvPolynomial.C (u i j) * ∑ k : Fin n, X k) :=
      fun i ↦ by rw [map_mul]; ring
    have hsum_C : (∑ x : Fin n, (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) (u x j)) =
        MvPolynomial.C (∑ x : Fin n, u x j) :=
      (map_sum (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) _ _).symm
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_C, hsum_u, map_neg]
    have hcoeff : ∀ i : Fin n, u i j * (c i)⁻¹ - (-lam) = lam * u i j := fun i ↦ by
      rw [hu i]
      have hd : lam - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i)
      field_simp [hd]; ring
    have hdiag : (∑ i : Fin n, MvPolynomial.C (u i j * (c i)⁻¹) * X i) -
        (-MvPolynomial.C lam) * ∑ k : Fin n, X k =
        MvPolynomial.C lam * ∑ i : Fin n, MvPolynomial.C (u i j) * X i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_mul, ← map_neg, ← map_sub, hcoeff i, map_mul, mul_assoc]
    rw [hdiag, mul_neg, neg_neg, ← map_mul]
  rw [hinner, mul_add, mul_add]
  have hβ_cancel :
      (MvPolynomial.C (1 / β) * MvPolynomial.C (β * lam) : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.C lam := by
    rw [← map_mul, ← mul_assoc, one_div_mul_cancel hβ, one_mul]
  rw [hβ_cancel, MvPolynomial.smul_eq_C_mul]
  ring

/-- Orthogonality of $P_{\mathbf{e}_j}$ to constants (`\eqref{0jort}`):
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x})
P_{\mathbf{e}_j}(\beta, \mathbf{u}; \mathbf{x}) = 0$. -/
theorem tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_zero {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (j : Fin n) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single j 1))) = 0 := by
  have heval : ∀ x : Fin n → ℕ, mvMeixnerWeight β c x *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single j 1)) =
      mvMeixnerWeight β c x +
        (1 / β) * ∑ i : Fin n, u i j * (mvMeixnerWeight β c x * (x i : ℝ)) := fun x ↦ by
    rw [mvMeixnerPoly_single]
    simp only [map_add, map_one, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X,
      mul_add, one_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  simp_rw [heval]
  have hs0 : Summable (mvMeixnerWeight β c) := (hasSum_mvMeixnerWeight hβ hc0 hc_sum).summable
  have hsi : ∀ i : Fin n, Summable (fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * (x i : ℝ)) :=
    fun i ↦ by simpa [MvPolynomial.eval_X] using
      summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (MvPolynomial.X i) 1
  have hsum_i : Summable (fun x : Fin n → ℕ ↦
      (1 / β) * ∑ i : Fin n, u i j * (mvMeixnerWeight β c x * (x i : ℝ))) :=
    (summable_sum fun i _ ↦ (hsi i).mul_left (u i j)).mul_left (1 / β)
  rw [hs0.tsum_add hsum_i, (hasSum_mvMeixnerWeight hβ hc0 hc_sum).tsum_eq, tsum_mul_left,
    Summable.tsum_finsetSum fun i _ ↦ (hsi i).mul_left (u i j)]
  simp_rw [tsum_mul_left, tsum_mvMeixnerWeight_mul_coord hβ hc0 hc_sum]
  have h1 : (∑ i : Fin n, u i j * (c i * β / (1 - ∑ k : Fin n, c k))) =
      (β / (1 - ∑ k : Fin n, c k)) * ∑ i : Fin n, c i * u i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, hu.1 j]
  have h1c : 1 - ∑ k : Fin n, c k ≠ 0 := (sub_pos.mpr hc_sum).ne'
  field_simp [hβ.ne', h1c]
  ring

/-- Mutual orthogonality of distinct degree-`1` polynomials (`\eqref{jkort}`): for `j ≠ k`,
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x})
P_{\mathbf{e}_j}(\beta, \mathbf{u}; \mathbf{x})
P_{\mathbf{e}_k}(\beta, \mathbf{u}; \mathbf{x}) = 0$. -/
theorem tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_ne {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) {j k : Fin n} (hjk : j ≠ k) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single j 1)) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single k 1))) = 0 := by
  have h1c : 1 - ∑ r : Fin n, c r ≠ 0 := (sub_pos.mpr hc_sum).ne'
  have hs0 : Summable (mvMeixnerWeight β c) := (hasSum_mvMeixnerWeight hβ hc0 hc_sum).summable
  have hsi : ∀ i : Fin n, Summable (fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * (x i : ℝ)) :=
    fun i ↦ by simpa [MvPolynomial.eval_X] using
      summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (MvPolynomial.X i) 1
  have hsir : ∀ i r : Fin n,
      Summable (fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * ((x i : ℝ) * (x r : ℝ))) :=
    fun i r ↦
      (by simpa [MvPolynomial.eval_X] using
        summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (MvPolynomial.X i) (MvPolynomial.X r) :
        Summable fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * (x i : ℝ) * (x r : ℝ)).congr
        fun x ↦ by ring
  have hexpand : ∀ x : Fin n → ℕ, mvMeixnerWeight β c x *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single j 1)) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single k 1)) =
      mvMeixnerWeight β c x +
        ((1 / β) * ∑ i : Fin n, u i j * (mvMeixnerWeight β c x * (x i : ℝ)) +
          ((1 / β) * ∑ r : Fin n, u r k * (mvMeixnerWeight β c x * (x r : ℝ)) +
            (1 / β ^ 2) * ∑ i : Fin n, ∑ r : Fin n,
              (u i j * u r k) * (mvMeixnerWeight β c x * ((x i : ℝ) * (x r : ℝ))))) := fun x ↦ by
    rw [mvMeixnerPoly_single, mvMeixnerPoly_single]
    simp only [map_add, map_one, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
    have h1 : ∀ a b d : ℝ, a * (1 + b) * (1 + d) = a + (a * b + (a * d + a * (b * d))) :=
      fun _ _ _ ↦ by ring
    rw [h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [show 1 / β ^ 2 = 1 / β * (1 / β) by ring]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  simp_rw [hexpand]
  have hsA : Summable (fun x : Fin n → ℕ ↦
      (1 / β) * ∑ i : Fin n, u i j * (mvMeixnerWeight β c x * (x i : ℝ))) :=
    (summable_sum fun i _ ↦ (hsi i).mul_left (u i j)).mul_left (1 / β)
  have hsB : Summable (fun x : Fin n → ℕ ↦
      (1 / β) * ∑ r : Fin n, u r k * (mvMeixnerWeight β c x * (x r : ℝ))) :=
    (summable_sum fun r _ ↦ (hsi r).mul_left (u r k)).mul_left (1 / β)
  have hsC : Summable (fun x : Fin n → ℕ ↦
      (1 / β ^ 2) * ∑ i : Fin n, ∑ r : Fin n,
        (u i j * u r k) * (mvMeixnerWeight β c x * ((x i : ℝ) * (x r : ℝ)))) :=
    (summable_sum fun i _ ↦ summable_sum fun r _ ↦ (hsir i r).mul_left (u i j * u r k)).mul_left
      (1 / β ^ 2)
  rw [hs0.tsum_add (hsA.add (hsB.add hsC)), hsA.tsum_add (hsB.add hsC), hsB.tsum_add hsC,
    (hasSum_mvMeixnerWeight hβ hc0 hc_sum).tsum_eq,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    Summable.tsum_finsetSum fun i _ ↦ (hsi i).mul_left (u i j),
    Summable.tsum_finsetSum fun r _ ↦ (hsi r).mul_left (u r k),
    Summable.tsum_finsetSum fun i _ ↦ summable_sum fun r _ ↦ (hsir i r).mul_left (u i j * u r k)]
  simp_rw [Summable.tsum_finsetSum fun r _ ↦ (hsir _ r).mul_left _, tsum_mul_left,
    tsum_mvMeixnerWeight_mul_coord hβ hc0 hc_sum,
    tsum_mvMeixnerWeight_mul_coord_mul_coord hβ hc0 hc_sum]
  have hsum1_j : (∑ i : Fin n, u i j * (c i * β / (1 - ∑ r : Fin n, c r))) =
      β * (∑ r : Fin n, c r - 1) / (1 - ∑ r : Fin n, c r) := by
    have : (∑ i : Fin n, u i j * (c i * β / (1 - ∑ r : Fin n, c r))) =
        (β / (1 - ∑ r : Fin n, c r)) * ∑ i : Fin n, c i * u i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, hu.1 j]; ring
  have hsum1_k : (∑ r : Fin n, u r k * (c r * β / (1 - ∑ s : Fin n, c s))) =
      β * (∑ s : Fin n, c s - 1) / (1 - ∑ s : Fin n, c s) := by
    have : (∑ r : Fin n, u r k * (c r * β / (1 - ∑ s : Fin n, c s))) =
        (β / (1 - ∑ s : Fin n, c s)) * ∑ r : Fin n, c r * u r k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [this, hu.1 k]; ring
  have hsum2 : (∑ i : Fin n, ∑ r : Fin n, (u i j * u r k) *
      (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2 +
        if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0)) =
      β * (β + 1) * (∑ s : Fin n, c s - 1) ^ 2 / (1 - ∑ s : Fin n, c s) ^ 2 +
        β * (∑ s : Fin n, c s - 1) / (1 - ∑ s : Fin n, c s) := by
    have hsplit2 : ∀ i r : Fin n, (u i j * u r k) *
        (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2 +
          if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0) =
        (u i j * u r k) * (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2) +
          (u i j * u r k) * (if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0) :=
      fun _ _ ↦ mul_add _ _ _
    simp_rw [hsplit2, Finset.sum_add_distrib]
    have hp1 : (∑ i : Fin n, ∑ r : Fin n, (u i j * u r k) *
        (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2)) =
        (β * (β + 1) / (1 - ∑ s : Fin n, c s) ^ 2) *
          ((∑ i : Fin n, c i * u i j) * (∑ r : Fin n, c r * u r k)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hp2 : (∑ i : Fin n, ∑ r : Fin n, (u i j * u r k) *
        (if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0)) =
        (β / (1 - ∑ s : Fin n, c s)) * ∑ i : Fin n, c i * u i j * u i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro r _ hri; simp [Ne.symm hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hp1, hp2, hu.1 j, hu.1 k, hu.2 j k hjk]
    ring
  rw [hsum1_j, hsum1_k, hsum2]
  field_simp [hβ.ne', h1c]
  ring

/-- Squared norm of degree-`1` polynomial $P_{\mathbf{e}_j}$ (`\eqref{barcdef}`):
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x})
P_{\mathbf{e}_j}(\beta, \mathbf{u}; \mathbf{x})^2 = \frac{1}{\beta \bar{c}_j}$. -/
theorem tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_sq {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (j : Fin n) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
      (MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single j 1))) ^ 2) =
      1 / (β * mvMeixnerDualParam c u j) := by
  have h1c : 1 - ∑ r : Fin n, c r ≠ 0 := (sub_pos.mpr hc_sum).ne'
  have hs0 : Summable (mvMeixnerWeight β c) := (hasSum_mvMeixnerWeight hβ hc0 hc_sum).summable
  have hsi : ∀ i : Fin n, Summable (fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * (x i : ℝ)) :=
    fun i ↦ by simpa [MvPolynomial.eval_X] using
      summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (MvPolynomial.X i) 1
  have hsir : ∀ i r : Fin n,
      Summable (fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * ((x i : ℝ) * (x r : ℝ))) :=
    fun i r ↦
      (by simpa [MvPolynomial.eval_X] using
        summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum (MvPolynomial.X i) (MvPolynomial.X r) :
        Summable fun x : Fin n → ℕ ↦ mvMeixnerWeight β c x * (x i : ℝ) * (x r : ℝ)).congr
        fun x ↦ by ring
  have hexpand : ∀ x : Fin n → ℕ, mvMeixnerWeight β c x *
      (MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u (Pi.single j 1))) ^ 2 =
      mvMeixnerWeight β c x +
        ((2 / β) * ∑ i : Fin n, u i j * (mvMeixnerWeight β c x * (x i : ℝ)) +
          (1 / β ^ 2) * ∑ i : Fin n, ∑ r : Fin n,
            (u i j * u r j) * (mvMeixnerWeight β c x * ((x i : ℝ) * (x r : ℝ)))) := fun x ↦ by
    rw [mvMeixnerPoly_single]
    simp only [map_add, map_one, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
    have h1 : ∀ a b : ℝ, a * (1 + b) ^ 2 = a + (2 * (a * b) + a * (b * b)) :=
      fun _ _ ↦ by ring
    rw [h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [show 2 / β = 1 / β * 2 by ring, show 1 / β ^ 2 = 1 / β * (1 / β) by ring]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  simp_rw [hexpand]
  have hsA : Summable (fun x : Fin n → ℕ ↦
      (2 / β) * ∑ i : Fin n, u i j * (mvMeixnerWeight β c x * (x i : ℝ))) :=
    (summable_sum fun i _ ↦ (hsi i).mul_left (u i j)).mul_left (2 / β)
  have hsC : Summable (fun x : Fin n → ℕ ↦
      (1 / β ^ 2) * ∑ i : Fin n, ∑ r : Fin n,
        (u i j * u r j) * (mvMeixnerWeight β c x * ((x i : ℝ) * (x r : ℝ)))) :=
    (summable_sum fun i _ ↦ summable_sum fun r _ ↦ (hsir i r).mul_left (u i j * u r j)).mul_left
      (1 / β ^ 2)
  rw [hs0.tsum_add (hsA.add hsC), hsA.tsum_add hsC,
    (hasSum_mvMeixnerWeight hβ hc0 hc_sum).tsum_eq, tsum_mul_left, tsum_mul_left,
    Summable.tsum_finsetSum fun i _ ↦ (hsi i).mul_left (u i j),
    Summable.tsum_finsetSum fun i _ ↦ summable_sum fun r _ ↦ (hsir i r).mul_left (u i j * u r j)]
  simp_rw [Summable.tsum_finsetSum fun r _ ↦ (hsir _ r).mul_left _, tsum_mul_left,
    tsum_mvMeixnerWeight_mul_coord hβ hc0 hc_sum,
    tsum_mvMeixnerWeight_mul_coord_mul_coord hβ hc0 hc_sum]
  have hsum1_j : (∑ i : Fin n, u i j * (c i * β / (1 - ∑ r : Fin n, c r))) =
      β * (∑ r : Fin n, c r - 1) / (1 - ∑ r : Fin n, c r) := by
    have : (∑ i : Fin n, u i j * (c i * β / (1 - ∑ r : Fin n, c r))) =
        (β / (1 - ∑ r : Fin n, c r)) * ∑ i : Fin n, c i * u i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, hu.1 j]; ring
  have hsum2 : (∑ i : Fin n, ∑ r : Fin n, (u i j * u r j) *
      (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2 +
        if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0)) =
      β * (β + 1) * (∑ s : Fin n, c s - 1) ^ 2 / (1 - ∑ s : Fin n, c s) ^ 2 +
        (β / (1 - ∑ s : Fin n, c s)) * ∑ i : Fin n, c i * u i j ^ 2 := by
    have hsplit2 : ∀ i r : Fin n, (u i j * u r j) *
        (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2 +
          if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0) =
        (u i j * u r j) * (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2) +
          (u i j * u r j) * (if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0) :=
      fun _ _ ↦ mul_add _ _ _
    simp_rw [hsplit2, Finset.sum_add_distrib]
    have hp1 : (∑ i : Fin n, ∑ r : Fin n, (u i j * u r j) *
        (β * (β + 1) * c i * c r / (1 - ∑ s : Fin n, c s) ^ 2)) =
        (β * (β + 1) / (1 - ∑ s : Fin n, c s) ^ 2) *
          ((∑ i : Fin n, c i * u i j) * (∑ r : Fin n, c r * u r j)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hp2 : (∑ i : Fin n, ∑ r : Fin n, (u i j * u r j) *
        (if i = r then β * c i / (1 - ∑ s : Fin n, c s) else 0)) =
        (β / (1 - ∑ s : Fin n, c s)) * ∑ i : Fin n, c i * u i j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro r _ hri; simp [Ne.symm hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hp1, hp2, hu.1 j]
    ring
  rw [hsum1_j, hsum2, mvMeixnerDualParam_def]
  field_simp [hβ.ne', h1c]
  ring

end DegreeOne

end Papers.arxiv_2310_04968
