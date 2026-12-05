module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.GeneratorTaylor
public import Papers.arxiv_2312_10831.InterpolatorError

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial Reproduction and Product-Error Bounds for the Wright–Fisher Generator

Formalizes exact spline reproduction of the Wright–Fisher drift and diffusion polynomials
(`wfDriftPoly`, `wfDiffPoly`), local value and first-order forward-difference estimates on the
closed simplex, the first- and second-order generator product-error bounds (`\label{eq:v1}`,
`\label{eq:v2}` of `\label{lem:agxingredients}`), and the standard-axioms counterexample refuting
the literal printed form of the second equation of `\label{lem:agxingredients}` from Anton
Braverman and Han L. Gan, *Steady-state Dirichlet approximation of the Wright-Fisher model using
the prelimit generator comparison approach of Stein's method* (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`), proved entirely under standard Lean axioms.

## Main declarations

- **Polynomial reproduction** (`\label{cor:polynomials}`): `interpOp_wfDriftPoly`,
  `interpOp_wfDiffPoly`.
- **Simplex value and first-order forward-difference bounds**: `abs_wfDriftPoly_le`,
  `abs_multiFwdDiff_wfDriftPoly_le`, `abs_wfDiffPoly_le`, `abs_multiFwdDiff_wfDiffPoly_le`.
- **First- and second-order product-error bounds** (`\label{eq:v1}`, `\label{eq:v2}`):
  `exists_abs_interpOp_wfDriftPoly_partDeriv_sub_le`,
  `exists_abs_interpOp_wfDiffPoly_partDeriv_sub_le`.
- **Source erratum witness**: `agxingredients_literal_eq2_errata_counterexample`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Appendix B
  (`\label{lem:agxingredients}`, `\label{eq:v1}`, `\label{eq:v2}`, and their proofs).

## Formalization notes

- In the displayed statement of Lemma B.2 (`Prelimit_WF.tex`, line 1161), the
  second identity prints $A(a_{ij}\partial_i A f_h)(\bm{x}) = a_{ij}(\bm{x})
  \partial_i\partial_j A f_h(\bm{x}) + \tilde{\epsilon}_{ij}(\bm{x})$ with $\partial_j$ omitted on
  the left-hand side (compare `\label{eq:AGX}` and line 1282 of the proof).
  `exists_abs_interpOp_wfDiffPoly_partDeriv_sub_le` establishes the intended bound with
  $\partial_i\partial_j A f_h$ on both sides, while
  `agxingredients_literal_eq2_errata_counterexample` refutes the literal printed display under all
  standing hypotheses using $K = 2$, $N = 500$, $\beta = (1, 1)$, $h(x) = x_0$, and
  $x = (5/1000)$.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_10831

/-! ### Polynomial reproduction for `wfDriftPoly` and `wfDiffPoly` -/

private lemma totalDegree_neg_le {σ : Type*} (P : MvPolynomial σ ℝ) :
    (-P).totalDegree ≤ P.totalDegree := by
  rw [show -P = MvPolynomial.C (-1 : ℝ) * P by simp]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

private lemma totalDegree_sub_le {σ : Type*} (P Q : MvPolynomial σ ℝ) :
    (P - Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ (totalDegree_neg_le Q))

private lemma totalDegree_wfBarPoly_le {K : ℕ} (p : Fin K → ℝ) (i : Fin (K - 1)) :
    (MvPolynomial.X i * MvPolynomial.C (mutTotal p) -
      MvPolynomial.C (p ⟨i.1, by omega⟩) : MvPolynomial (Fin (K - 1)) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_sub_le _ _).trans
    (max_le ?_ ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)))
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_X i).le

/-- Exact spline reproduction for the Wright–Fisher drift polynomial $b_i(\bm{x}) = -\bar{x}_i$
(via Corollary~\ref{cor:polynomials}). -/
theorem interpOp_wfDriftPoly {K : ℕ} {δ : ℝ} (hδ : 0 < δ) (p : Fin K → ℝ)
    (i : Fin (K - 1)) (x : Fin (K - 1) → ℝ) :
    interpOp δ (wfDriftPoly p i) x = wfDriftPoly p i x := by
  let P : MvPolynomial (Fin (K - 1)) ℝ :=
    -(MvPolynomial.X i * MvPolynomial.C (mutTotal p) - MvPolynomial.C (p ⟨i.1, by omega⟩))
  have hdeg : P.totalDegree ≤ 3 :=
    (totalDegree_neg_le _).trans ((totalDegree_wfBarPoly_le p i).trans (by decide))
  have heval : (fun y : Fin (K - 1) → ℝ ↦ MvPolynomial.eval y P) = wfDriftPoly p i := by
    ext y; simp [P, wfDriftPoly_apply, wfBarCoord_apply]
  have h := interpOp_mvPolynomial_eq hδ P hdeg x
  rw [heval] at h
  exact h.trans (congrFun heval x)

/-- Exact spline reproduction for the Wright–Fisher second-moment polynomial
$a_{ij}(\bm{x}) = \bar{x}_i \bar{x}_j + N^{-1}(x_i - \bar{x}_i)(\delta_{ij} - (x_j - \bar{x}_j))$
(via Corollary~\ref{cor:polynomials}). -/
theorem interpOp_wfDiffPoly {K N : ℕ} {δ : ℝ} (hδ : 0 < δ) (p : Fin K → ℝ)
    (i j : Fin (K - 1)) (x : Fin (K - 1) → ℝ) :
    interpOp δ (wfDiffPoly N p i j) x = wfDiffPoly N p i j x := by
  let B : Fin (K - 1) → MvPolynomial (Fin (K - 1)) ℝ := fun r ↦
    MvPolynomial.X r * MvPolynomial.C (mutTotal p) - MvPolynomial.C (p ⟨r.1, by omega⟩)
  let Q : MvPolynomial (Fin (K - 1)) ℝ :=
    B i * B j +
      MvPolynomial.C (1 / (N : ℝ)) * (MvPolynomial.X i - B i) *
        (MvPolynomial.C (if i = j then (1 : ℝ) else 0) - (MvPolynomial.X j - B j))
  have hB (r : Fin (K - 1)) : (B r).totalDegree ≤ 1 := totalDegree_wfBarPoly_le p r
  have hXB (r : Fin (K - 1)) : (MvPolynomial.X r - B r).totalDegree ≤ 1 :=
    (totalDegree_sub_le _ _).trans (max_le (MvPolynomial.totalDegree_X r).le (hB r))
  have hdeg1 : (B i * B j).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB i) (hB j))
  have hdeg2a : (MvPolynomial.C (1 / (N : ℝ)) * (MvPolynomial.X i - B i)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hXB i
  have hdeg2b :
      (MvPolynomial.C (if i = j then (1 : ℝ) else 0) -
        (MvPolynomial.X j - B j)).totalDegree ≤ 1 :=
    (totalDegree_sub_le _ _).trans
      (max_le ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)) (hXB j))
  have hdeg2 :
      (MvPolynomial.C (1 / (N : ℝ)) * (MvPolynomial.X i - B i) *
        (MvPolynomial.C (if i = j then (1 : ℝ) else 0) -
          (MvPolynomial.X j - B j))).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdeg2a hdeg2b)
  have hdeg : Q.totalDegree ≤ 3 :=
    ((MvPolynomial.totalDegree_add _ _).trans (max_le hdeg1 hdeg2)).trans (by decide)
  have heval : (fun y : Fin (K - 1) → ℝ ↦ MvPolynomial.eval y Q) = wfDiffPoly N p i j := by
    ext y; simp [Q, B, wfDiffPoly_apply, wfBarCoord_apply]
  have h := interpOp_mvPolynomial_eq hδ Q hdeg x
  rw [heval] at h
  exact h.trans (congrFun heval x)

/-! ### Value and first-order forward-difference bounds for `wfDriftPoly` and `wfDiffPoly` -/

private lemma exists_single_of_multiIdxOrder_one {d : ℕ} {a : Fin d → ℕ}
    (ha : multiIdxOrder a = 1) : ∃ r : Fin d, a = Pi.single r 1 := by
  obtain ⟨r, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
  obtain rfl : a' = 0 := multiIdxOrder_eq_zero_iff.mp ha'_ord
  exact ⟨r, by simpa using ha_eq⟩

private lemma sub_wfBarCoord_mem_Icc {K : ℕ} {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) {x : Fin (K - 1) → ℝ} (hx : x ∈ closedSimplex (K - 1))
    (i : Fin (K - 1)) :
    0 ≤ x i - wfBarCoord p x i ∧ x i - wfBarCoord p x i ≤ 1 := by
  have hx' := mem_closedSimplex_iff.mp hx
  have hx0 : 0 ≤ x i := hx'.1 i
  have hx1 : x i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hx'.1 j) (Finset.mem_univ i)).trans hx'.2
  have hp0 : 0 ≤ p ⟨i.1, by omega⟩ := hp_nonneg _
  have hp_le : p ⟨i.1, by omega⟩ ≤ mutTotal p := apply_le_mutTotal hp_nonneg _
  have hrew : x i - wfBarCoord p x i = x i * (1 - mutTotal p) + p ⟨i.1, by omega⟩ := by
    rw [wfBarCoord_apply]; ring
  rw [hrew]
  exact ⟨add_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hp_sum)) hp0, by nlinarith⟩

/-- Value bound $|b_i(\bm{x})| \le \Sigma$ on the closed simplex $\bar{\nabla}^K$. -/
theorem abs_wfDriftPoly_le {K : ℕ} {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedSimplex (K - 1)) (i : Fin (K - 1)) :
    |wfDriftPoly p i x| ≤ mutTotal p := by
  rw [wfDriftPoly_apply, abs_neg]
  exact abs_wfBarCoord_le hp_nonneg hx i

/-- First-order forward-difference bound $|\Delta^{\bm{a}} b_i(\bm{u})| \le \delta \Sigma$ for
$|\bm{a}|_1 = 1$. -/
theorem abs_multiFwdDiff_wfDriftPoly_le {K : ℕ} {δ : ℝ} (hδ : 0 < δ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) {a : Fin (K - 1) → ℕ} (ha : multiIdxOrder a = 1)
    (i : Fin (K - 1)) (u : Fin (K - 1) → ℝ) :
    |multiFwdDiff δ a (wfDriftPoly p i) u| ≤ δ * mutTotal p := by
  classical
  obtain ⟨r, rfl⟩ := exists_single_of_multiIdxOrder_one ha
  rw [multiFwdDiff_single, Function.iterate_one, stepFwdDiff_def, wfDriftPoly_apply,
    wfDriftPoly_apply, wfBarCoord_apply, wfBarCoord_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hS : 0 ≤ mutTotal p := mutTotal_nonneg hp_nonneg
  by_cases hir : i = r
  · subst hir
    have hdiff : -( (u i + δ * Pi.single (M := fun _ ↦ ℝ) i 1 i) * mutTotal p -
        p ⟨i.1, by omega⟩) - -(u i * mutTotal p - p ⟨i.1, by omega⟩) = -(δ * mutTotal p) := by
      simp; ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hδ.le hS)]
  · have hdiff : -((u i + δ * Pi.single (M := fun _ ↦ ℝ) r 1 i) * mutTotal p -
        p ⟨i.1, by omega⟩) - -(u i * mutTotal p - p ⟨i.1, by omega⟩) = 0 := by
      simp [Pi.single_eq_of_ne hir]
    rw [hdiff, abs_zero]
    exact mul_nonneg hδ.le hS

/-- Value bound $|a_{ij}(\bm{x})| \le \Sigma^2 + 1 / N$ on the closed simplex $\bar{\nabla}^K$. -/
theorem abs_wfDiffPoly_le {K N : ℕ} (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedSimplex (K - 1)) (i j : Fin (K - 1)) :
    |wfDiffPoly N p i j x| ≤ mutTotal p ^ 2 + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  have hbi := abs_wfBarCoord_le hp_nonneg hx i
  have hbj := abs_wfBarCoord_le hp_nonneg hx j
  have hqi := sub_wfBarCoord_mem_Icc hp_nonneg hp_sum hx i
  have hqj := sub_wfBarCoord_mem_Icc hp_nonneg hp_sum hx j
  have h1 : |wfBarCoord p x i * wfBarCoord p x j| ≤ mutTotal p ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hbi hbj (abs_nonneg _) (mutTotal_nonneg hp_nonneg)
  have h2 : |(x i - wfBarCoord p x i) *
      ((if i = j then (1 : ℝ) else 0) - (x j - wfBarCoord p x j))| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith [hqi.1, hqi.2, hqj.1, hqj.2]
  rw [wfDiffPoly_apply]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [mul_assoc, abs_mul, abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left h2 hδ.le).trans_eq (mul_one _)

/-- First-order forward-difference bound
$|\Delta^{\bm{a}} a_{ij}(\bm{u})| \le 4 (\Sigma^2 + 1 / N) (1 / N)$ for $|\bm{a}|_1 = 1$ when both
$\bm{u}$ and $\bm{u} + N^{-1}\bm{a}$ lie in $\bar{\nabla}^K$. -/
theorem abs_multiFwdDiff_wfDiffPoly_le {K N : ℕ} (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    {a : Fin (K - 1) → ℕ} (ha : multiIdxOrder a = 1) (i j : Fin (K - 1))
    {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1))
    (hua : (u + fun l ↦ (1 / (N : ℝ)) * (a l : ℝ)) ∈ closedSimplex (K - 1)) :
    |multiFwdDiff (1 / (N : ℝ)) a (wfDiffPoly N p i j) u| ≤
      4 * (mutTotal p ^ 2 + 1 / (N : ℝ)) * (1 / (N : ℝ)) := by
  classical
  obtain ⟨r, rfl⟩ := exists_single_of_multiIdxOrder_one ha
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  let v : Fin (K - 1) → ℝ := u + δ • Pi.single r 1
  have hv_eq :
      v = u + fun l ↦ (1 / (N : ℝ)) * ((Pi.single (M := fun _ ↦ ℕ) r 1 l : ℕ) : ℝ) := by
    ext l; by_cases hlr : l = r <;> simp [v, δ, hlr]
  have hv : v ∈ closedSimplex (K - 1) := hv_eq ▸ hua
  have hS0 : 0 ≤ mutTotal p := mutTotal_nonneg hp_nonneg
  have hstep (l : Fin (K - 1)) : |v l - u l| ≤ δ := by
    by_cases hlr : l = r
    · subst hlr; simp [v, abs_of_pos hδ]
    · simp [v, hlr, hδ.le]
  have hbar_diff (l : Fin (K - 1)) : |wfBarCoord p v l - wfBarCoord p u l| ≤ δ * mutTotal p := by
    have hrew : wfBarCoord p v l - wfBarCoord p u l = (v l - u l) * mutTotal p := by
      simp only [wfBarCoord_apply]; ring
    rw [hrew, abs_mul, abs_of_nonneg hS0]
    exact mul_le_mul_of_nonneg_right (hstep l) hS0
  have hq_diff (l : Fin (K - 1)) :
      |(v l - wfBarCoord p v l) - (u l - wfBarCoord p u l)| ≤ δ := by
    have hrew : (v l - wfBarCoord p v l) - (u l - wfBarCoord p u l) =
        (v l - u l) * (1 - mutTotal p) := by
      simp only [wfBarCoord_apply]; ring
    rw [hrew, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp_sum)]
    exact (mul_le_mul (hstep l) (by linarith) (sub_nonneg.mpr hp_sum) hδ.le).trans_eq (mul_one δ)
  have hpart1 :
      |wfBarCoord p v i * wfBarCoord p v j - wfBarCoord p u i * wfBarCoord p u j| ≤
        2 * mutTotal p ^ 2 * δ := by
    have hsplit : wfBarCoord p v i * wfBarCoord p v j - wfBarCoord p u i * wfBarCoord p u j =
        (wfBarCoord p v i - wfBarCoord p u i) * wfBarCoord p v j +
          wfBarCoord p u i * (wfBarCoord p v j - wfBarCoord p u j) := by ring
    rw [hsplit]
    have ht1 : |(wfBarCoord p v i - wfBarCoord p u i) * wfBarCoord p v j| ≤
        mutTotal p ^ 2 * δ := by
      rw [abs_mul]
      exact (mul_le_mul (hbar_diff i) (abs_wfBarCoord_le hp_nonneg hv j)
        (abs_nonneg _) (mul_nonneg hδ.le hS0)).trans_eq (by ring)
    have ht2 : |wfBarCoord p u i * (wfBarCoord p v j - wfBarCoord p u j)| ≤
        mutTotal p ^ 2 * δ := by
      rw [abs_mul]
      exact (mul_le_mul (abs_wfBarCoord_le hp_nonneg hu i) (hbar_diff j)
        (abs_nonneg _) hS0).trans_eq (by ring)
    linarith [abs_add_le ((wfBarCoord p v i - wfBarCoord p u i) * wfBarCoord p v j)
      (wfBarCoord p u i * (wfBarCoord p v j - wfBarCoord p u j))]
  let δij : ℝ := if i = j then 1 else 0
  have hqi_u := sub_wfBarCoord_mem_Icc hp_nonneg hp_sum hu i
  have hqj_v := sub_wfBarCoord_mem_Icc hp_nonneg hp_sum hv j
  have hδq_v : |δij - (v j - wfBarCoord p v j)| ≤ 1 := by
    dsimp only [δij]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hqj_v.1, hqj_v.2]
  have hpart2 :
      |(v i - wfBarCoord p v i) * (δij - (v j - wfBarCoord p v j)) -
        (u i - wfBarCoord p u i) * (δij - (u j - wfBarCoord p u j))| ≤ 2 * δ := by
    have hsplit : (v i - wfBarCoord p v i) * (δij - (v j - wfBarCoord p v j)) -
        (u i - wfBarCoord p u i) * (δij - (u j - wfBarCoord p u j)) =
        ((v i - wfBarCoord p v i) - (u i - wfBarCoord p u i)) * (δij - (v j - wfBarCoord p v j)) -
          (u i - wfBarCoord p u i) * ((v j - wfBarCoord p v j) - (u j - wfBarCoord p u j)) := by
      ring
    rw [hsplit]
    have ht1 : |((v i - wfBarCoord p v i) - (u i - wfBarCoord p u i)) *
        (δij - (v j - wfBarCoord p v j))| ≤ δ := by
      rw [abs_mul]
      exact (mul_le_mul (hq_diff i) hδq_v (abs_nonneg _) hδ.le).trans_eq (mul_one δ)
    have ht2 : |(u i - wfBarCoord p u i) *
        ((v j - wfBarCoord p v j) - (u j - wfBarCoord p u j))| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hqi_u.1]
      exact (mul_le_mul hqi_u.2 (hq_diff j) (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
    linarith [abs_sub (((v i - wfBarCoord p v i) - (u i - wfBarCoord p u i)) *
      (δij - (v j - wfBarCoord p v j)))
      ((u i - wfBarCoord p u i) * ((v j - wfBarCoord p v j) - (u j - wfBarCoord p u j)))]
  rw [multiFwdDiff_single, Function.iterate_one, stepFwdDiff_def]
  change |wfDiffPoly N p i j v - wfDiffPoly N p i j u| ≤ 4 * (mutTotal p ^ 2 + δ) * δ
  have hsplit_all : wfDiffPoly N p i j v - wfDiffPoly N p i j u =
      (wfBarCoord p v i * wfBarCoord p v j - wfBarCoord p u i * wfBarCoord p u j) +
        δ * ((v i - wfBarCoord p v i) * (δij - (v j - wfBarCoord p v j)) -
          (u i - wfBarCoord p u i) * (δij - (u j - wfBarCoord p u j))) := by
    simp only [wfDiffPoly_apply, δ, δij]; ring
  rw [hsplit_all]
  have h2mul : |δ * ((v i - wfBarCoord p v i) * (δij - (v j - wfBarCoord p v j)) -
      (u i - wfBarCoord p u i) * (δij - (u j - wfBarCoord p u j)))| ≤ 2 * δ * δ := by
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left hpart2 hδ.le).trans_eq (by ring)
  have htri := (abs_add_le _ _).trans (add_le_add hpart1 h2mul)
  nlinarith [sq_nonneg (mutTotal p)]

/-! ### Shared local difference and interpolation-error helpers on $\bar{\nabla}^K_N$ -/

private lemma abs_multiFwdDiff_multiPartDeriv_interpOp_le
    {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) (f : (Fin (K - 1) → ℝ) → ℝ)
    {Cd : ℝ}
    (hderiv : ∀ {δ : ℝ}, 0 < δ → ∀ (g : (Fin (K - 1) → ℝ) → ℝ) (c : Fin (K - 1) → ℕ),
      multiIdxOrder c ≤ 4 → ∀ (z : Fin (K - 1) → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ idx : Fin (K - 1) → ℕ, (∀ m, idx m + c m ≤ 4) →
        |multiFwdDiff δ c g (gridPoint δ (gridFloor δ z + fun m ↦ (idx m : ℤ)))| ≤ M) →
      |multiPartDeriv c (interpOp δ g) z| ≤ Cd * δ⁻¹ ^ multiIdxOrder c * M)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N)
    {b : Fin (K - 1) → ℕ} (hb : multiIdxOrder b ≤ 2)
    {a idx : Fin (K - 1) → ℕ} (ha : multiIdxOrder a = 1) (hidx : ∀ m, idx m + a m ≤ 4) :
    let δ : ℝ := 1 / (N : ℝ)
    |multiFwdDiff δ a (multiPartDeriv b (interpOp δ f))
        (gridPoint δ (gridFloor δ x + fun m ↦ (idx m : ℤ)))| ≤
      Cd * δ⁻¹ ^ multiIdxOrder b * wfDiffSeminorm K N (multiIdxOrder b + 1) f := by
  classical
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  obtain ⟨r, rfl⟩ := exists_single_of_multiIdxOrder_one ha
  let u : Fin (K - 1) → ℝ := gridPoint δ (gridFloor δ x + fun m ↦ (idx m : ℤ))
  let v : Fin (K - 1) → ℝ := u + δ • Pi.single r 1
  have hcd_b : ContDiff ℝ 1 (multiPartDeriv b (interpOp δ f)) :=
    contDiff_multiPartDeriv_of_le (by exact_mod_cast (by omega : 1 + multiIdxOrder b ≤ 3))
      (contDiff_three_interpOp hδ f)
  have hmv := abs_sub_le_of_partDeriv_le (hcd_b.differentiable one_ne_zero) v u
    (M := Cd * δ⁻¹ ^ (multiIdxOrder b + 1) * wfDiffSeminorm K N (multiIdxOrder b + 1) f)
    fun l z hlo hhi ↦ by
      have hpart : partDeriv l (multiPartDeriv b (interpOp δ f)) z =
          multiPartDeriv (b + Pi.single l 1) (interpOp δ f) z := by
        rw [partDeriv_multiPartDeriv_of_contDiff
          ((contDiff_three_interpOp hδ f).of_le
            (by exact_mod_cast (by omega : multiIdxOrder b + 1 ≤ 3)))]
      rw [hpart]
      have hfl_ge : ∀ m, gridFloor δ x m ≤ gridFloor δ z m := fun m ↦ by
        have hum : u m ≤ z m := by
          have hm := hlo m
          have huv : u m ≤ v m := by
            by_cases hmr : m = r
            · subst hmr; simp [v, hδ.le]
            · simp [v, hmr]
          rwa [Pi.inf_apply, min_eq_right huv] at hm
        rw [show gridFloor δ z m = ⌊z m / δ⌋ from gridFloor_apply _ _ _, Int.le_floor,
          le_div_iff₀ hδ, mul_comm]
        have hidx0 : (0 : ℝ) ≤ (idx m : ℝ) := Nat.cast_nonneg _
        have : δ * (gridFloor δ x m : ℝ) ≤ u m := by
          simp only [u, gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast, mul_add]
          nlinarith
        linarith
      have hfl_le : ∀ m, gridFloor δ z m ≤ gridFloor δ x m + 4 := fun m ↦ by
        have hvm : z m ≤ v m := by
          have hm := hhi m
          have huv : u m ≤ v m := by
            by_cases hmr : m = r
            · subst hmr; simp [v, hδ.le]
            · simp [v, hmr]
          rwa [Pi.sup_apply, max_eq_left huv] at hm
        have hle4 : v m ≤ δ * ((gridFloor δ x m : ℝ) + 4) := by
          have h4 : (idx m : ℝ) + ((Pi.single (M := fun _ ↦ ℕ) r 1 m : ℕ) : ℝ) ≤ 4 := by
            exact_mod_cast hidx m
          by_cases hmr : m = r
          · subst hmr
            simp only [v, u, Pi.add_apply, gridPoint_apply, Int.cast_add, Int.cast_natCast,
              Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
            simp only [Pi.single_eq_same, Nat.cast_one] at h4
            nlinarith
          · simp only [v, u, Pi.add_apply, gridPoint_apply, Int.cast_add, Int.cast_natCast,
              Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hmr, mul_zero, add_zero]
            simp only [Pi.single_eq_of_ne hmr, Nat.cast_zero, add_zero] at h4
            nlinarith
        rw [gridFloor_apply]; refine Int.floor_le_iff.mpr ?_
        rw [div_lt_iff₀ hδ]; push_cast; linarith
      have hord : multiIdxOrder (b + Pi.single l 1) = multiIdxOrder b + 1 := by
        rw [multiIdxOrder_add, multiIdxOrder_single]
      have hbd := hderiv hδ f (b + Pi.single l 1) (by omega) z
        (wfDiffSeminorm_nonneg K N (multiIdxOrder b + 1) f) fun idx' hidx' ↦ by
          let s : Fin (K - 1) → ℕ := fun m ↦ (gridFloor δ z m - gridFloor δ x m).toNat
          have hs_le : ∀ m, s m ≤ 4 := fun m ↦ by
            have := hfl_ge m; have := hfl_le m; dsimp only [s]; omega
          have hpt1 : gridPoint δ (gridFloor δ z + fun m ↦ (idx' m : ℤ)) =
              gridPoint δ (gridFloor δ x + fun m ↦ ((s m + idx' m : ℕ) : ℤ)) := by
            ext m; have := hfl_ge m; simp only [gridPoint_apply, Pi.add_apply, s]
            congr 1; exact_mod_cast (by omega : gridFloor δ z m + (idx' m : ℤ) =
              gridFloor δ x m + (((gridFloor δ z m - gridFloor δ x m).toNat + idx' m : ℕ) : ℤ))
          have hpt2 : gridPoint δ (gridFloor δ z + fun m ↦ (idx' m : ℤ)) +
              (fun m ↦ δ * ((b + Pi.single (M := fun _ ↦ ℕ) l 1) m : ℝ)) =
              gridPoint δ (gridFloor δ x +
                fun m ↦ ((s m + idx' m + (b + Pi.single (M := fun _ ↦ ℕ) l 1) m : ℕ) : ℤ)) := by
            rw [hpt1]; ext m; simp [gridPoint_apply]; ring
          exact abs_multiFwdDiff_le_wfDiffSeminorm hN hord
            (hpt1 ▸ gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
              fun m ↦ by have := hs_le m; have := hidx' m; omega)
            (hpt2 ▸ gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
              fun m ↦ by have := hs_le m; have := hidx' m; omega)
      rwa [hord] at hbd
  have hnorm : vecL1Norm (v - u) = δ := by
    rw [show v - u = δ • Pi.single r 1 by simp [v], vecL1Norm_smul, vecL1Norm_single,
      abs_of_pos hδ, abs_one, mul_one]
  dsimp only
  rw [multiFwdDiff_single, Function.iterate_one, stepFwdDiff_def]
  change |multiPartDeriv b (interpOp δ f) v - multiPartDeriv b (interpOp δ f) u| ≤ _
  rw [hnorm] at hmv
  exact hmv.trans_eq (by
    rw [pow_succ]
    calc
      Cd * (δ⁻¹ ^ multiIdxOrder b * δ⁻¹) * wfDiffSeminorm K N (multiIdxOrder b + 1) f * δ
          = Cd * δ⁻¹ ^ multiIdxOrder b *
              wfDiffSeminorm K N (multiIdxOrder b + 1) f * (δ⁻¹ * δ) := by ring
      _ = Cd * δ⁻¹ ^ multiIdxOrder b * wfDiffSeminorm K N (multiIdxOrder b + 1) f := by
            rw [inv_mul_cancel₀ hδ.ne', mul_one])

private lemma abs_interpOp_multiPartDeriv_interpOp_sub_le_seminorm
    {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) (f : (Fin (K - 1) → ℝ) → ℝ)
    {Ce : ℝ}
    (herr : ∀ {δ : ℝ}, 0 < δ → ∀ (F : (Fin (K - 1) → ℝ) → ℝ) {b : Fin (K - 1) → ℕ},
      1 ≤ multiIdxOrder b → multiIdxOrder b ≤ 3 → ∀ (x : Fin (K - 1) → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ (a : Fin (K - 1) → ℕ) (idx : Fin (K - 1) → ℕ), multiIdxOrder a = 4 →
        (∀ m, idx m + a m ≤ 8) →
        |multiFwdDiff δ a F (gridPoint δ (gridFloor δ x + fun m ↦ (idx m : ℤ)))| ≤ M) →
      |interpOp δ (multiPartDeriv b (interpOp δ F)) x -
          multiPartDeriv b (interpOp δ F) x| ≤ Ce * δ⁻¹ ^ multiIdxOrder b * M)
    {b : Fin (K - 1) → ℕ} (hb1 : 1 ≤ multiIdxOrder b) (hb3 : multiIdxOrder b ≤ 3)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N) :
    let δ : ℝ := 1 / (N : ℝ)
    |interpOp δ (multiPartDeriv b (interpOp δ f)) x -
        multiPartDeriv b (interpOp δ f) x| ≤
      Ce * δ⁻¹ ^ multiIdxOrder b * wfDiffSeminorm K N 4 f := by
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  refine herr hδ f hb1 hb3 x (wfDiffSeminorm_nonneg K N 4 f) fun a idx ha hidx ↦ ?_
  have hpt : gridPoint δ (gridFloor δ x + fun m ↦ (idx m : ℤ)) +
      (fun m ↦ δ * (a m : ℝ)) =
      gridPoint δ (gridFloor δ x + fun m ↦ ((idx m + a m : ℕ) : ℤ)) := by
    ext m; simp [gridPoint_apply]; ring
  exact abs_multiFwdDiff_le_wfDiffSeminorm hN ha
    (gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
      fun m ↦ by have := hidx m; omega)
    (hpt ▸ gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
      fun m ↦ by have := hidx m; omega)

/-! ### First- and second-order product-error bounds (`\label{eq:v1}`, `\label{eq:v2}`) -/

/-- First-order product-error bound (`\label{eq:v1}` of `\label{lem:agxingredients}`):
for every $\bm{x} \in \bar{\nabla}^K_N$,
$|A(b_i\,\partial_i A f)(\bm{x}) - b_i(\bm{x})\,\partial_i A f(\bm{x})| \le
C(K)\,\Sigma (B_2(f) + \delta^{-1} B_4(f))$. -/
theorem exists_abs_interpOp_wfDriftPoly_partDeriv_sub_le (K : ℕ) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N → 1 ≤ K → ∀ {p : Fin K → ℝ},
      (∀ m, 0 ≤ p m) → mutTotal p ≤ 1 →
      ∀ (f : (Fin (K - 1) → ℝ) → ℝ) (i : Fin (K - 1)) {x : Fin (K - 1) → ℝ},
      x ∈ closedTrimmedSimplex K N →
      let δ : ℝ := 1 / (N : ℝ)
      |interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
          wfDriftPoly p i x * partDeriv i (interpOp δ f) x| ≤
        C * mutTotal p * (wfDiffSeminorm K N 2 f + δ⁻¹ * wfDiffSeminorm K N 4 f) := by
  obtain ⟨Cm, hCm, hmul⟩ := exists_interpOp_mul_error_bound (K - 1)
  obtain ⟨Cd, hCd, hderiv⟩ := exists_bound_multiPartDeriv_interpOp (K - 1)
  obtain ⟨Ce, hCe, herr⟩ := exists_interpOp_multiPartDeriv_interpOp_sub_le (K - 1)
  refine ⟨Cm * Cd + Ce, by positivity,
    fun {N} hN hK {p} hp_nonneg _ f i {x} hx ↦ ?_⟩
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hS0 : 0 ≤ mutTotal p := mutTotal_nonneg hp_nonneg
  have hB2 : 0 ≤ wfDiffSeminorm K N 2 f := wfDiffSeminorm_nonneg K N 2 f
  have hB4 : 0 ≤ wfDiffSeminorm K N 4 f := wfDiffSeminorm_nonneg K N 4 f
  have hpd_eq : partDeriv i (interpOp δ f) = multiPartDeriv (Pi.single i 1) (interpOp δ f) :=
    funext fun w ↦ by rw [multiPartDeriv_single, Function.iterate_one]
  have hsplit :
      interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
        wfDriftPoly p i x * partDeriv i (interpOp δ f) x =
      (interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
        interpOp δ (wfDriftPoly p i) x * interpOp δ (partDeriv i (interpOp δ f)) x) +
      wfDriftPoly p i x * (interpOp δ (partDeriv i (interpOp δ f)) x -
        partDeriv i (interpOp δ f) x) := by
    rw [interpOp_wfDriftPoly hδ p i x]; ring
  have hterm1 :
      |interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
        interpOp δ (wfDriftPoly p i) x * interpOp δ (partDeriv i (interpOp δ f)) x| ≤
      (Cm * Cd) * mutTotal p * wfDiffSeminorm K N 2 f := by
    have h1 := hmul hδ (wfDriftPoly p i) (partDeriv i (interpOp δ f)) x
      (Mf := δ * mutTotal p) (Mg := Cd * δ⁻¹ * wfDiffSeminorm K N 2 f)
      (by positivity) (by positivity)
      (fun a _ ha _ ↦ abs_multiFwdDiff_wfDriftPoly_le hδ hp_nonneg ha i _)
      (fun a idx ha hidx ↦ by
        rw [hpd_eq]
        simpa [δ, multiIdxOrder_single] using abs_multiFwdDiff_multiPartDeriv_interpOp_le hK hN f
          hderiv hx (b := Pi.single i 1) (by simp) ha hidx)
    exact h1.trans_eq (by field_simp [hδ.ne'])
  have hterm2 :
      |wfDriftPoly p i x * (interpOp δ (partDeriv i (interpOp δ f)) x -
        partDeriv i (interpOp δ f) x)| ≤
      Ce * mutTotal p * (δ⁻¹ * wfDiffSeminorm K N 4 f) := by
    rw [abs_mul]
    have hb_le := abs_wfDriftPoly_le hp_nonneg (closedTrimmedSimplex_subset_closedSimplex K N hx) i
    have he_le : |interpOp δ (partDeriv i (interpOp δ f)) x - partDeriv i (interpOp δ f) x| ≤
        Ce * δ⁻¹ * wfDiffSeminorm K N 4 f := by
      rw [hpd_eq]
      simpa [δ, multiIdxOrder_single] using
        abs_interpOp_multiPartDeriv_interpOp_sub_le_seminorm hK hN f herr
          (b := Pi.single i 1) (by simp) (by simp) hx
    exact (mul_le_mul hb_le he_le (abs_nonneg _) hS0).trans_eq (by ring)
  change |interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
      wfDriftPoly p i x * partDeriv i (interpOp δ f) x| ≤
    (Cm * Cd + Ce) * mutTotal p * (wfDiffSeminorm K N 2 f + δ⁻¹ * wfDiffSeminorm K N 4 f)
  rw [hsplit]
  have htri := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hnn1 : 0 ≤ Ce * mutTotal p * wfDiffSeminorm K N 2 f := by positivity
  have hnn2 : 0 ≤ Cm * Cd * mutTotal p * (δ⁻¹ * wfDiffSeminorm K N 4 f) := by positivity
  linarith

/-- Second-order product-error bound (`\label{eq:v2}` of `\label{lem:agxingredients}`):
for every $\bm{x} \in \bar{\nabla}^K_N$,
$|A(a_{ij}\,\partial_i\partial_j A f)(\bm{x}) - a_{ij}(\bm{x})\,\partial_i\partial_j A f(\bm{x})|
\le C(K)\,(\Sigma^2 + \delta)(\delta^{-1} B_3(f) + \delta^{-2} B_4(f))$. -/
theorem exists_abs_interpOp_wfDiffPoly_partDeriv_sub_le (K : ℕ) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N → 1 ≤ K → ∀ {p : Fin K → ℝ},
      (∀ m, 0 ≤ p m) → mutTotal p ≤ 1 →
      ∀ (f : (Fin (K - 1) → ℝ) → ℝ) (i j : Fin (K - 1)) {x : Fin (K - 1) → ℝ},
      x ∈ closedTrimmedSimplex K N →
      let δ : ℝ := 1 / (N : ℝ)
      |interpOp δ (fun u ↦ wfDiffPoly N p i j u * partDeriv i (partDeriv j (interpOp δ f)) u) x -
          wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x| ≤
        C * (mutTotal p ^ 2 + δ) *
          (δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
  obtain ⟨Cm, hCm, hmul⟩ := exists_interpOp_mul_error_bound (K - 1)
  obtain ⟨Cd, hCd, hderiv⟩ := exists_bound_multiPartDeriv_interpOp (K - 1)
  obtain ⟨Ce, hCe, herr⟩ := exists_interpOp_multiPartDeriv_interpOp_sub_le (K - 1)
  refine ⟨4 * Cm * Cd + Ce, by positivity,
    fun {N} hN hK {p} hp_nonneg hp_sum f i j {x} hx ↦ ?_⟩
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hB3 : 0 ≤ wfDiffSeminorm K N 3 f := wfDiffSeminorm_nonneg K N 3 f
  have hB4 : 0 ≤ wfDiffSeminorm K N 4 f := wfDiffSeminorm_nonneg K N 4 f
  let b : Fin (K - 1) → ℕ := Pi.single j 1 + Pi.single i 1
  have hb_ord : multiIdxOrder b = 2 := by simp [b, multiIdxOrder_add, multiIdxOrder_single]
  have hpd2_eq : partDeriv i (partDeriv j (interpOp δ f)) = multiPartDeriv b (interpOp δ f) := by
    have hj : partDeriv j (interpOp δ f) = multiPartDeriv (Pi.single j 1) (interpOp δ f) :=
      funext fun w ↦ by rw [multiPartDeriv_single, Function.iterate_one]
    rw [hj]
    exact partDeriv_multiPartDeriv_of_contDiff
      ((contDiff_three_interpOp hδ f).of_le (by rw [multiIdxOrder_single]; norm_num))
  have hsplit :
      interpOp δ (fun u ↦ wfDiffPoly N p i j u * partDeriv i (partDeriv j (interpOp δ f)) u) x -
        wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x =
      (interpOp δ (fun u ↦ wfDiffPoly N p i j u * partDeriv i (partDeriv j (interpOp δ f)) u) x -
        interpOp δ (wfDiffPoly N p i j) x *
          interpOp δ (partDeriv i (partDeriv j (interpOp δ f))) x) +
      wfDiffPoly N p i j x * (interpOp δ (partDeriv i (partDeriv j (interpOp δ f))) x -
        partDeriv i (partDeriv j (interpOp δ f)) x) := by
    rw [interpOp_wfDiffPoly hδ p i j x]; ring
  have hterm1 :
      |interpOp δ (fun u ↦ wfDiffPoly N p i j u * partDeriv i (partDeriv j (interpOp δ f)) u) x -
        interpOp δ (wfDiffPoly N p i j) x *
          interpOp δ (partDeriv i (partDeriv j (interpOp δ f))) x| ≤
      (4 * Cm * Cd) * (mutTotal p ^ 2 + δ) * (δ⁻¹ * wfDiffSeminorm K N 3 f) := by
    have h1 := hmul hδ (wfDiffPoly N p i j) (partDeriv i (partDeriv j (interpOp δ f))) x
      (Mf := 4 * (mutTotal p ^ 2 + δ) * δ) (Mg := Cd * δ⁻¹ ^ 2 * wfDiffSeminorm K N 3 f)
      (by positivity) (by positivity)
      (fun a idx ha hidx ↦ by
        have hu_mem : gridPoint δ (gridFloor δ x + fun m ↦ (idx m : ℤ)) ∈ closedSimplex (K - 1) :=
          (mem_wfSimplexGrid_iff.mp (gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex
            hK hN hx fun m ↦ by have := hidx m; omega)).1
        have hua_eq : gridPoint δ (gridFloor δ x + fun m ↦ (idx m : ℤ)) +
            (fun m ↦ δ * (a m : ℝ)) =
            gridPoint δ (gridFloor δ x + fun m ↦ ((idx m + a m : ℕ) : ℤ)) := by
          ext m; simp [gridPoint_apply]; ring
        have hua_mem :
            (gridPoint δ (gridFloor δ x + fun m ↦ (idx m : ℤ)) + fun m ↦ δ * (a m : ℝ)) ∈
              closedSimplex (K - 1) :=
          hua_eq ▸ (mem_wfSimplexGrid_iff.mp
            (gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex
              hK hN hx fun m ↦ by have := hidx m; omega)).1
        exact abs_multiFwdDiff_wfDiffPoly_le hN hp_nonneg hp_sum ha i j hu_mem hua_mem)
      (fun a idx ha hidx ↦ by
        rw [hpd2_eq]
        simpa [δ, hb_ord] using abs_multiFwdDiff_multiPartDeriv_interpOp_le hK hN f
          hderiv hx (b := b) (by omega) ha hidx)
    exact h1.trans_eq (by field_simp [hδ.ne'])
  have hterm2 :
      |wfDiffPoly N p i j x * (interpOp δ (partDeriv i (partDeriv j (interpOp δ f))) x -
        partDeriv i (partDeriv j (interpOp δ f)) x)| ≤
      Ce * (mutTotal p ^ 2 + δ) * (δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
    rw [abs_mul]
    have ha_le : |wfDiffPoly N p i j x| ≤ mutTotal p ^ 2 + δ :=
      abs_wfDiffPoly_le hN hp_nonneg hp_sum (closedTrimmedSimplex_subset_closedSimplex K N hx) i j
    have he_le : |interpOp δ (partDeriv i (partDeriv j (interpOp δ f))) x -
        partDeriv i (partDeriv j (interpOp δ f)) x| ≤ Ce * δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f := by
      rw [hpd2_eq]
      simpa [δ, hb_ord] using
        abs_interpOp_multiPartDeriv_interpOp_sub_le_seminorm hK hN f herr
          (b := b) (by omega) (by omega) hx
    exact (mul_le_mul ha_le he_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  change
    |interpOp δ (fun u ↦ wfDiffPoly N p i j u * partDeriv i (partDeriv j (interpOp δ f)) u) x -
      wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x| ≤
    (4 * Cm * Cd + Ce) * (mutTotal p ^ 2 + δ) *
      (δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f)
  rw [hsplit]
  have htri := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hnn1 : 0 ≤ Ce * (mutTotal p ^ 2 + δ) * (δ⁻¹ * wfDiffSeminorm K N 3 f) := by positivity
  have hnn2 : 0 ≤ 4 * Cm * Cd * (mutTotal p ^ 2 + δ) * (δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
    positivity
  linarith

/-! ### Source erratum witness for literal L1161 of `\label{lem:agxingredients}` -/

private lemma coordZero_mem_smoothTestClass :
    (fun u : Fin 1 → ℝ ↦ u 0) ∈ smoothTestClass 1 4 := by
  rw [mem_smoothTestClass_iff]
  refine ⟨contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1), fun a ha1 _ x ↦ ?_⟩
  have ha0 : 1 ≤ a 0 := by simpa [multiIdxOrder_def, Fin.sum_univ_one] using ha1
  have hpd1 : partDeriv (0 : Fin 1) (fun u : Fin 1 → ℝ ↦ u 0) = fun _ ↦ 1 := by
    ext y; rw [partDeriv_def]
    have hfn : (fun t : ℝ ↦ Function.update y 0 t 0) = id := by ext t; simp
    rw [hfn, deriv_id']
  have hsingle : a = Pi.single (0 : Fin 1) (a 0) := by ext i; fin_cases i; simp
  rw [hsingle, multiPartDeriv_single]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a 0 ≠ 0)
  rw [hm, Function.iterate_succ_apply, hpd1]
  cases m with
  | zero => simp
  | succ m =>
    have h0 : ∀ r : ℕ, (partDeriv (0 : Fin 1))^[r] (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) =
        fun _ ↦ 0 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ihr => rw [Function.iterate_succ_apply', ihr]; ext z; exact partDeriv_const 0 0 z
    rw [Function.iterate_succ_apply, show partDeriv (0 : Fin 1) (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ 0 from funext fun z ↦ partDeriv_const 0 1 z, h0 m]; norm_num

/-- **Erratum witness for the literal second display of `\label{lem:agxingredients}`**
(`Prelimit_WF.tex`, L1161): omitting $\partial_j$ on the left-hand side makes the stated error
bound false for every $K$-dependent constant $C(K) \in \mathbb{R}$, even under all standing
hypotheses ($K \ge 2$, $N > 100 K^2$, $\beta_m > 0$, $\Sigma \le 1$, $h \in \mathcal{M}_4$,
$\bm{x} \in \bar{\nabla}^K_N$). Witnessed at $K = 2$, $N = 500$, $\beta = (1, 1)$,
$h(\bm{u}) = u_0$, $i = j = 0$, and $\bm{x} = (5 / 1000)$. -/
theorem agxingredients_literal_eq2_errata_counterexample :
    ¬ ∀ (K : ℕ) (_hK : 2 ≤ K), ∃ C : ℝ, ∀ {N : ℕ} (hN : 100 * K ^ 2 < N)
      {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) (hp_sum : mutTotal (dirichletMutProb β N) ≤ 1)
      {h : (Fin (K - 1) → ℝ) → ℝ} (_hh : h ∈ smoothTestClass (K - 1) 4)
      (i j : Fin (K - 1)) {x : Fin (K - 1) → ℝ} (_hx : x ∈ closedTrimmedSimplex K N),
      let δ : ℝ := 1 / (N : ℝ)
      let p := dirichletMutProb β N
      let f := steinSol (K := K) (N := N) (p := p) (by omega) (by omega)
        (fun m ↦ by
          rw [show p m = β m / (2 * (N : ℝ)) from dirichletMutProb_apply β N m]
          exact div_pos (hβ m) (mul_pos two_pos (Nat.cast_pos.mpr (by omega)))) hp_sum h
      |interpOp δ (fun u ↦ wfDiffPoly N p i j u * partDeriv i (interpOp δ f) u) x -
          wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x| ≤
        C * (mutTotal p ^ 2 + δ) *
          (δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
  intro hall
  obtain ⟨C, hC⟩ := hall 2 le_rfl
  have hK1 : (1 : ℕ) ≤ 2 := by decide
  have hNbig : 100 * 2 ^ 2 < 500 := by decide
  have hNpos : (0 : ℕ) < 500 := by decide
  let β : Fin 2 → ℝ := fun _ ↦ 1
  have hβ : ∀ m : Fin 2, 0 < β m := fun _ ↦ zero_lt_one
  let p : Fin 2 → ℝ := dirichletMutProb β 500
  have hp_val (m : Fin 2) : p m = 1 / 1000 := by simp [p, dirichletMutProb_apply, β]; norm_num
  have hp_tot : mutTotal p = 1 / 500 := by
    simp [p, mutTotal_dirichletMutProb, β]; norm_num
  have hp_sum : mutTotal p ≤ 1 := by rw [hp_tot]; norm_num
  have hp_pos : ∀ m : Fin 2, 0 < p m := fun m ↦ by rw [hp_val m]; norm_num
  let δ : ℝ := 1 / (500 : ℝ)
  have hδ : 0 < δ := by norm_num [δ]
  let h : (Fin 1 → ℝ) → ℝ := fun u ↦ u 0
  let x : Fin 1 → ℝ := fun _ ↦ 5 / 1000
  have hx_mem : x ∈ closedTrimmedSimplex 2 500 := by
    have hsqrt_le : 20 / Real.sqrt (500 : ℝ) ≤ 99 / 100 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 500))]
      have hsq : (2000 : ℝ) ^ 2 ≤ (99 * Real.sqrt (500 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 500)]; norm_num
      have hle : (2000 : ℝ) ≤ 99 * Real.sqrt (500 : ℝ) :=
        le_of_sq_le_sq hsq (by positivity)
      linarith
    have h0_mem : (0 : Fin 1 → ℝ) ∈ wfTrimmedGrid 2 500 := by
      rw [mem_wfTrimmedGrid_iff]
      refine ⟨zero_mem_wfSimplexGrid 2 500, ?_⟩
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      push_cast; linarith
    let v : Fin 1 → ℝ := fun _ ↦ 5 / 500
    have hv_mem : v ∈ wfTrimmedGrid 2 500 := by
      rw [mem_wfTrimmedGrid_iff, mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
      refine ⟨⟨⟨fun _ ↦ by norm_num [v], by simp [v]; norm_num⟩,
        mem_scaledGrid_iff.mpr
          ⟨fun _ ↦ 5, by ext l; fin_cases l; simp [gridPoint_apply, v]; ring⟩⟩,
        ?_⟩
      simp only [v]; push_cast; linarith
    have hx_comb : (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • v = x := by
      ext l; fin_cases l; simp [v, x]; norm_num
    rw [closedTrimmedSimplex_def, ← hx_comb]
    exact convex_convexHull ℝ (wfTrimmedGrid 2 500) (subset_convexHull ℝ _ h0_mem)
      (subset_convexHull ℝ _ hv_mem) (by norm_num) (by norm_num) (by norm_num)
  have hspec := hC hNbig hβ hp_sum coordZero_mem_smoothTestClass (0 : Fin 1) (0 : Fin 1) hx_mem
  dsimp only at hspec
  let f := steinSol hK1 hNpos hp_pos hp_sum h
  have hstep1 (u : Fin 1 → ℝ) (hu : u ∈ wfSimplexGrid 2 500) :
      ∫ y, h y ∂wfStepLaw hK1 500 (fun m ↦ (hp_pos m).le) hp_sum u =
        (499 / 500 : ℝ) * (u 0 - 1 / 2) + 1 / 2 := by
    let _ := isProbabilityMeasure_wfStepLaw hK1 500 (fun m ↦ (hp_pos m).le) hp_sum u
    have hm := wfStepMean_eq_wfDriftPoly hK1 hNpos (fun m ↦ (hp_pos m).le) hp_sum 0
      (mem_wfSimplexGrid_iff.mp hu).1
    rw [wfStepMean_def, wfDriftPoly_apply, wfBarCoord_apply,
      integral_sub (integrable_wfStepLaw hK1 500 _ hp_sum u _)
        (integrable_wfStepLaw hK1 500 _ hp_sum u _),
      integral_const, probReal_univ, one_smul] at hm
    change (∫ y, h y ∂wfStepLaw hK1 500 _ hp_sum u) - u 0 = -(u 0 * mutTotal p - p 0) at hm
    rw [hp_tot, hp_val 0] at hm; linarith
  have hiter (t : ℕ) : ∀ {u : Fin 1 → ℝ}, u ∈ wfSimplexGrid 2 500 →
      wfStepIterExp hK1 hNpos (fun m ↦ (hp_pos m).le) hp_sum t h u =
        (499 / 500 : ℝ) ^ t * (u 0 - 1 / 2) + 1 / 2 := by
    induction t with
    | zero => intro u hu; simp [wfStepIterExp_zero hK1 hNpos _ hp_sum h hu, h]
    | succ t ih =>
      intro u hu
      rw [wfStepIterExp_succ hK1 hNpos _ hp_sum t h hu]
      let _ := isProbabilityMeasure_wfStepLaw hK1 500 (fun m ↦ (hp_pos m).le) hp_sum u
      have hsupp : ∀ᵐ y ∂wfStepLaw hK1 500 (fun m ↦ (hp_pos m).le) hp_sum u,
          y ∈ wfSimplexGrid 2 500 := by
        rw [ae_iff]; exact wfStepLaw_compl_wfSimplexGrid hK1 hNpos _ hp_sum u
      have hae : ∫ y, wfStepIterExp hK1 hNpos (fun m ↦ (hp_pos m).le) hp_sum t h y
            ∂wfStepLaw hK1 500 (fun m ↦ (hp_pos m).le) hp_sum u =
          ∫ y, ((499 / 500 : ℝ) ^ t * (h y - 1 / 2) + 1 / 2)
            ∂wfStepLaw hK1 500 (fun m ↦ (hp_pos m).le) hp_sum u :=
        integral_congr_ae (by filter_upwards [hsupp] with y hy; exact ih hy)
      have hint := fun g : (Fin 1 → ℝ) → ℝ ↦
        integrable_wfStepLaw hK1 500 (fun m ↦ (hp_pos m).le) hp_sum u g
      rw [hae, integral_add (hint _) (hint _), integral_const_mul, integral_sub (hint _) (hint _),
        integral_const, probReal_univ, one_smul, hstep1 u hu, pow_succ]
      ring
  have hstat : ∫ y, h y ∂wfStationaryLaw hK1 hNpos hp_pos hp_sum = 1 / 2 := by
    have hgen0 := integral_wfGenerator_wfStationaryLaw hK1 hNpos hp_pos hp_sum h
    have hdrift : ∀ᵐ y ∂wfStationaryLaw hK1 hNpos hp_pos hp_sum,
        wfGenerator hK1 500 (fun m ↦ (hp_pos m).le) hp_sum h y = 1 / 1000 - (1 / 500) * h y := by
      have hsupp : ∀ᵐ y ∂wfStationaryLaw hK1 hNpos hp_pos hp_sum, y ∈ wfSimplexGrid 2 500 := by
        rw [ae_iff]; exact wfStationaryLaw_compl_wfSimplexGrid hK1 hNpos hp_pos hp_sum
      filter_upwards [hsupp] with y hy
      rw [wfGenerator_apply, hstep1 y hy]; dsimp only [h]; ring
    rw [integral_congr_ae hdrift] at hgen0
    let _ := isProbabilityMeasure_wfStationaryLaw hK1 hNpos hp_pos hp_sum
    rw [integral_sub (integrable_wfStationaryLaw hK1 hNpos hp_pos hp_sum _)
      (integrable_wfStationaryLaw hK1 hNpos hp_pos hp_sum _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hgen0
    linarith
  let g : (Fin 1 → ℝ) → ℝ := fun u ↦ 500 * (u 0 - 1 / 2)
  have hf_eq : ∀ u ∈ wfSimplexGrid 2 500, f u = g u := fun u hu ↦ by
    have hmem := steinSol_of_mem hK1 hNpos hp_pos hp_sum h hu
    change f u = _ at hmem
    rw [hmem]
    have hterm : ∀ t : ℕ,
        wfStepIterExp hK1 hNpos (fun m ↦ (hp_pos m).le) hp_sum t h u -
          ∫ y, h y ∂wfStationaryLaw hK1 hNpos hp_pos hp_sum =
        (499 / 500 : ℝ) ^ t * (u 0 - 1 / 2) := fun t ↦ by
      rw [hiter t hu, hstat]; ring
    simp_rw [hterm, tsum_mul_right,
      tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 499 / 500) (by norm_num)]
    dsimp only [g]; norm_num
  have hB_zero (k : ℕ) (hk : 2 ≤ k) : wfDiffSeminorm 2 500 k f = 0 := by
    refine le_antisymm (wfDiffSeminorm_le_of_forall le_rfl fun a u ha hu hua ↦ ?_)
      (wfDiffSeminorm_nonneg 2 500 k f)
    have ha0 : a 0 = k := by simpa [multiIdxOrder_def, Fin.sum_univ_one] using ha
    have hcongr : multiFwdDiff δ a f u = multiFwdDiff δ a g u := by
      refine multiFwdDiff_congr_stencil fun b hb ↦ hf_eq _ ?_
      have hu' := mem_wfSimplexGrid_iff.mp hu
      have hua' := mem_wfSimplexGrid_iff.mp hua
      obtain ⟨m, rfl⟩ := mem_scaledGrid_iff.mp hu'.2
      rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
      refine ⟨⟨fun l ↦ by
          fin_cases l
          change 0 ≤ gridPoint (1 / (500 : ℝ)) m 0 + δ * (b 0 : ℝ)
          linarith [(mem_closedSimplex_iff.mp hu'.1).1 0,
            mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) (b 0))],
        ?_⟩, ?_⟩
      · have hb_le : (b 0 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast hb 0
        have hua1 : gridPoint δ m 0 + δ * (a 0 : ℝ) ≤ 1 := by
          simpa [Fin.sum_univ_one, δ] using (mem_closedSimplex_iff.mp hua'.1).2
        rw [Fin.sum_univ_one]
        change gridPoint δ m 0 + δ * (b 0 : ℝ) ≤ 1
        nlinarith
      · refine mem_scaledGrid_iff.mpr ⟨m + fun l ↦ (b l : ℤ), ?_⟩
        ext l; fin_cases l; simp [gridPoint_apply, mul_add, δ]
    have hg0 : multiFwdDiff δ a g u = 0 := by
      have hasing : a = Pi.single (0 : Fin 1) k := by ext l; fin_cases l; simp [ha0]
      rw [hasing, multiFwdDiff_single]
      have hstep_g : stepFwdDiff δ (0 : Fin 1) g = fun _ ↦ 1 := by
        ext y; simp [stepFwdDiff_def, g, δ]; norm_num; ring
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      have hzero_iter : ∀ n : ℕ, (stepFwdDiff δ (0 : Fin 1))^[n] (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) =
          fun _ ↦ 0 := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', ihn]; ext y; exact stepFwdDiff_const _ _ _ _
      rw [show r + 2 = (r + 1) + 1 by omega, Function.iterate_succ_apply, hstep_g,
        Function.iterate_succ_apply,
        show stepFwdDiff δ (0 : Fin 1) (fun _ ↦ (1 : ℝ)) = fun _ ↦ 0 from
          funext fun y ↦ stepFwdDiff_const δ 0 1 y, hzero_iter r]
    change |multiFwdDiff δ a f u| ≤ 0
    rw [hcongr, hg0, abs_zero]
  have hAf_eq (y : Fin 1 → ℝ) (hy0 : 0 ≤ y 0) (hy12 : y 0 ≤ 12 / 500) :
      interpOp δ f y = g y := by
    have hcongr : interpOp δ f y = interpOp δ g y := by
      rw [interpOp_def, interpOp_def]
      refine Finset.sum_congr rfl fun idx _ ↦ congrArg _ (hf_eq _ ?_)
      have hfl0 : 0 ≤ gridFloor δ y 0 := by
        rw [gridFloor_apply]; exact Int.floor_nonneg.mpr (div_nonneg hy0 hδ.le)
      have hfl12 : gridFloor δ y 0 ≤ 12 := by
        rw [gridFloor_apply]; refine Int.floor_le_iff.mpr ?_
        rw [div_lt_iff₀ hδ]; dsimp only [δ]; linarith
      rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
      refine ⟨⟨fun l ↦ ?_, ?_⟩, gridPoint_mem_scaledGrid _ _⟩
      · fin_cases l
        change 0 ≤ gridPoint δ (gridFloor δ y + fun j ↦ ((idx j : ℕ) : ℤ)) 0
        simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast]
        have : (0 : ℝ) ≤ (gridFloor δ y 0 : ℝ) := by exact_mod_cast hfl0
        have : (0 : ℝ) ≤ ((idx 0 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      · rw [Fin.sum_univ_one]
        simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast]
        have : (gridFloor δ y 0 : ℝ) ≤ 12 := by exact_mod_cast hfl12
        have : ((idx 0 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ (idx 0).2
        dsimp only [δ]; nlinarith
    have hg_poly : interpOp δ g y = g y := by
      let P : MvPolynomial (Fin 1) ℝ :=
        MvPolynomial.C 500 * (MvPolynomial.X 0 - MvPolynomial.C (1 / 2))
      have hdeg : P.totalDegree ≤ 3 := by
        have h1 : (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C (1 / 2 : ℝ)).totalDegree ≤ 1 :=
          (totalDegree_sub_le _ _).trans
            (max_le (MvPolynomial.totalDegree_X 0).le
              ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)))
        have hmul : P.totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact h1
        exact hmul.trans (by decide)
      have heval : (fun z : Fin 1 → ℝ ↦ MvPolynomial.eval z P) = g := by ext z; simp [P, g]
      have hP := interpOp_mvPolynomial_eq hδ P hdeg y
      rw [heval] at hP
      exact hP.trans (congrFun heval y)
    rw [hcongr, hg_poly]
  have hpd1 (u : Fin 1 → ℝ) (hu0 : 0 < u 0) (hu12 : u 0 < 12 / 500) :
      partDeriv (0 : Fin 1) (interpOp δ f) u = 500 := by
    rw [partDeriv_def]
    have hEv : (fun t : ℝ ↦ interpOp δ f (Function.update u 0 t)) =ᶠ[nhds (u 0)]
        fun t : ℝ ↦ 500 * (t - 1 / 2) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu0 hu12) fun t ht ↦ by
        simpa [g] using hAf_eq (Function.update u 0 t) ht.1.le ht.2.le
    rw [hEv.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ 500 * (t - 1 / 2)) 500 (u 0) := by
      simpa using ((hasDerivAt_id (u 0)).sub_const (1 / 2 : ℝ)).const_mul (500 : ℝ)
    exact hd.deriv
  have hpd2 : partDeriv (0 : Fin 1) (partDeriv (0 : Fin 1) (interpOp δ f)) x = 0 := by
    rw [partDeriv_def]
    have hx0 : 0 < x 0 := by norm_num [x]
    have hx12 : x 0 < 12 / 500 := by norm_num [x]
    have hEv :
        (fun t : ℝ ↦ partDeriv (0 : Fin 1) (interpOp δ f) (Function.update x 0 t)) =ᶠ[nhds (x 0)]
        fun _ : ℝ ↦ (500 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx12) fun t ht ↦
        hpd1 (Function.update x 0 t) (by simpa using ht.1) (by simpa using ht.2)
    rw [hEv.deriv_eq, deriv_const]
  have hlhs : interpOp δ (fun u ↦ wfDiffPoly 500 p 0 0 u * partDeriv 0 (interpOp δ f) u) x =
      500 * wfDiffPoly 500 p 0 0 x := by
    have hfl_x : gridFloor δ x 0 = 2 := by
      rw [gridFloor_apply]; refine Int.floor_eq_iff.mpr ?_
      dsimp only [x, δ]; norm_num
    have hcongr : interpOp δ (fun u ↦ wfDiffPoly 500 p 0 0 u * partDeriv 0 (interpOp δ f) u) x =
        interpOp δ (fun u ↦ 500 * wfDiffPoly 500 p 0 0 u) x := by
      rw [interpOp_def, interpOp_def]
      refine Finset.sum_congr rfl fun idx _ ↦ congrArg _ ?_
      let u := gridPoint δ (gridFloor δ x + fun l ↦ (idx l : ℤ))
      have hu_val : u 0 = (2 + ((idx 0 : ℕ) : ℝ)) / 500 := by
        simp only [u, gridPoint_apply, Pi.add_apply, hfl_x, Int.cast_add, Int.cast_ofNat,
          Int.cast_natCast, δ]; ring
      have hi4 : ((idx 0 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ (idx 0).2
      have hi0 : (0 : ℝ) ≤ ((idx 0 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpd_u : partDeriv 0 (interpOp δ f) u = 500 :=
        hpd1 u (by rw [hu_val]; linarith) (by rw [hu_val]; linarith)
      rw [hpd_u, mul_comm]
    rw [hcongr, interpOp_const_mul, interpOp_wfDiffPoly hδ p 0 0 x]
  have ha_pos : 0 < wfDiffPoly 500 p 0 0 x := by
    simp only [wfDiffPoly_apply, wfBarCoord_apply, hp_tot, hp_val, x, ↓reduceIte]
    norm_num
  have hB3 := hB_zero 3 (by decide)
  have hB4 := hB_zero 4 (by decide)
  change |interpOp δ (fun u ↦ wfDiffPoly 500 p 0 0 u * partDeriv 0 (interpOp δ f) u) x -
      wfDiffPoly 500 p 0 0 x * partDeriv 0 (partDeriv 0 (interpOp δ f)) x| ≤
    C * (mutTotal p ^ 2 + δ) *
      (δ⁻¹ * wfDiffSeminorm 2 500 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm 2 500 4 f) at hspec
  rw [hlhs, hpd2, mul_zero, sub_zero, hB3, hB4, mul_zero, mul_zero, add_zero, mul_zero,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 500) ha_pos)] at hspec
  linarith

end Papers.arxiv_2312_10831
