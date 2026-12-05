module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung-Joo Moon, Chan-Byoung Chae,
   Mohamed-Slim Alouini, "Performance Analysis of Passive Retro-Reflector Based Tracking in
   Free-Space Optical Communications with Pointing Errors", arXiv:2303.09151 (v1),
   https://arxiv.org/abs/2303.09151, DOI: https://doi.org/10.1109/TVT.2023.3255894. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09151.CosineIntegral
public import Papers.arxiv_2303_09151.ExactMoment

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Approximated Joint Pointing-Loss Moments (Theorem 2)

This module formalizes Section III-C (`\label{approxm}`, Theorem 2 `\label{theo2}`) and
Appendix B of `arXiv:2303.09151v1` under standard Lean axioms, building on the
even Rayleigh moments (`\label{rayleighmoment}`, Eq. (30)), cosine product integrals
(`\label{cosintegral}`, Eq. (31)), and second-order Gaussian beam Taylor approximation
(`\label{dbeamapprox}`, Eq. (33)) in `Papers.arxiv_2303_09151.CosineIntegral`, and the
bivariate Gaussian polar-coordinate bridge in `Papers.arxiv_2303_09151.ExactMoment`.

## Main declarations

- `distinctTuples`, `distinctTuples_def`, `mem_distinctTuples`: ordered $r$-tuples of distinct
  indices in $\{0, \dots, n_0 - 1\}$.
- `jointMomentPoly0`, `jointMomentPoly2`, `jointMomentPoly4`, `jointMomentPoly6`,
  `jointMomentPoly8`, `jointMomentPoly` (with `_def` lemmas and `jointMomentPoly_zero`):
  combinatorial polynomials $P_{n_0}^{(2\nu)}$ for $\nu \in \{0, 1, 2, 3, 4\}$
  (`\label{jointmomentpolys}`, Eqs. (29a)–(29e)).
- `approxJointPointingMomentIntegral`, `approxJointPointingMomentIntegral_def`: polar integral
  representation of the approximated joint pointing-loss moment (`\label{jointmomentproof}`,
  Eq. (34)).
- `approxJointPointingMomentIntegral_eq_sum`: closed-form polynomial evaluation for $n_0 \le 4$
  (**Theorem 2**, Eq. (28)).
- `integrable_norm_pow_beamDisplacementMeasure_zero`,
  `integral_prod_approxBeamPointingLossVec_eq_approxJointPointingMomentIntegral`,
  `integral_prod_approxBeamPointingLossVec_eq_sum`: Gaussian-expectation bridge for **Theorem 2**
  under `beamDisplacementMeasure σ_s 0` (`\label{theo2}`, Eqs. (28), (33), and (34)).

## Source correspondence

- Section III-C: Theorem 2, Eq. (28),
  and Eqs. (29a)–(29e) (`\label{jointmomentpolys}`,
  `\label{jointmomentpoly0}`–`\label{jointmomentpoly8}`).
- Appendix B: Eq. (33) and Eq. (34).

## Formalization notes

Compared with the printed displays in `arXiv:2303.09151v1`,
`approxJointPointingMomentIntegral_eq_sum` and `integral_prod_approxBeamPointingLossVec_eq_sum`
start the summation at $\nu = 0$ (including $P_{n_0}^{(0)} = 2\pi$ from Eq. (29a)) rather than
$\nu = 1$ in Eq. (28), use the constant sign $-\frac{1}{3!}\frac{16\pi}{w^6}$ in $P_{n_0}^{(6)}$
(Eq. (29d)), and use $w^4$ denominators in the $s_{m_{k_j}}^2$ products of $P_{n_0}^{(8)}$
(Eq. (29e)); see `Papers.arxiv_2303_09151.NumericalAnalysis` and
`Papers/arxiv_2303_09151/README.md`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2303_09151

/-! ### Combinatorial Polynomials and Approximated Joint Moment -/

/-- The finite set of ordered $r$-tuples of pairwise distinct indices in $\{0, \dots, n_0 - 1\}$,
modeling $\mathrm{Sym}\{k_i\}_{i=1}^r \in \mathcal{M}$ with $\forall k_p \neq k_q$ in
`\label{jointmomentpolys}` (Eqs. (29b)–(29e)). -/
def distinctTuples (r n_0 : ℕ) : Finset (Fin r → Fin n_0) :=
  Finset.univ.filter Function.Injective

theorem distinctTuples_def (r n_0 : ℕ) :
    distinctTuples r n_0 = Finset.univ.filter Function.Injective := by rfl

theorem mem_distinctTuples {r n_0 : ℕ} {k : Fin r → Fin n_0} :
    k ∈ distinctTuples r n_0 ↔ Function.Injective k := by
  simp [distinctTuples]

private lemma fin_one_fun_eq {α : Type*} (k : Fin 1 → α) : k = ![k 0] := by
  ext i; fin_cases i; rfl

private lemma fin_two_fun_eq {α : Type*} (k : Fin 2 → α) : k = ![k 0, k 1] := by
  ext i; fin_cases i <;> rfl

private lemma fin_three_fun_eq {α : Type*} (k : Fin 3 → α) : k = ![k 0, k 1, k 2] := by
  ext i; fin_cases i <;> rfl

private lemma fin_four_fun_eq {α : Type*} (k : Fin 4 → α) : k = ![k 0, k 1, k 2, k 3] := by
  ext i; fin_cases i <;> rfl

private lemma fin_one_injective {α : Type*} (k : Fin 1 → α) : Function.Injective k :=
  fun i j _ ↦ Subsingleton.elim i j

private lemma fin_two_injective_iff {α : Type*} (k : Fin 2 → α) :
    Function.Injective k ↔ k 0 ≠ k 1 := by
  refine ⟨fun h h01 ↦ absurd (h h01) (by decide), fun h01 i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h01
  · exact absurd hij.symm h01
  · rfl

private lemma fin_three_injective_iff {α : Type*} (k : Fin 3 → α) :
    Function.Injective k ↔ k 0 ≠ k 1 ∧ k 0 ≠ k 2 ∧ k 1 ≠ k 2 := by
  refine ⟨fun h ↦ ⟨fun e ↦ absurd (h e) (by decide), fun e ↦ absurd (h e) (by decide),
    fun e ↦ absurd (h e) (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h12⟩ i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h12
    | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h12

private lemma fin_four_injective_iff {α : Type*} (k : Fin 4 → α) :
    Function.Injective k ↔
      k 0 ≠ k 1 ∧ k 0 ≠ k 2 ∧ k 0 ≠ k 3 ∧ k 1 ≠ k 2 ∧ k 1 ≠ k 3 ∧ k 2 ≠ k 3 := by
  refine ⟨fun h ↦ ⟨fun e ↦ absurd (h e) (by decide), fun e ↦ absurd (h e) (by decide),
    fun e ↦ absurd (h e) (by decide), fun e ↦ absurd (h e) (by decide),
    fun e ↦ absurd (h e) (by decide), fun e ↦ absurd (h e) (by decide)⟩, ?_⟩
  rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
    | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23
    | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03
    | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23

private lemma sum_distinctTuples_one {n_0 : ℕ} (f : (Fin 1 → Fin n_0) → ℝ) :
    (∑ k ∈ distinctTuples 1 n_0, f k) = ∑ i : Fin n_0, f ![i] := by
  rw [distinctTuples, Finset.sum_filter]
  simp_rw [ite_eq_left (fin_one_injective _)]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n_0)) _ _ fun k ↦ ?_
  exact congrArg f (fin_one_fun_eq k)

private lemma sum_distinctTuples_two {n_0 : ℕ} (f : (Fin 2 → Fin n_0) → ℝ) :
    (∑ k ∈ distinctTuples 2 n_0, f k) =
      ∑ i : Fin n_0, ∑ j : Fin n_0, if i ≠ j then f ![i, j] else 0 := by
  rw [distinctTuples, Finset.sum_filter]
  simp_rw [fin_two_injective_iff]
  let e : (Fin 2 → Fin n_0) ≃ Fin n_0 × Fin n_0 :=
    { toFun := fun k ↦ (k 0, k 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun k ↦ (fin_two_fun_eq k).symm
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p : Fin n_0 × Fin n_0 ↦ if p.1 ≠ p.2 then f ![p.1, p.2] else 0)]
  · rw [← Finset.univ_product_univ, Finset.sum_product]
  · intro k
    exact congrArg (fun g ↦ if k 0 ≠ k 1 then f g else 0) (fin_two_fun_eq k)

private lemma sum_distinctTuples_three {n_0 : ℕ} (f : (Fin 3 → Fin n_0) → ℝ) :
    (∑ k ∈ distinctTuples 3 n_0, f k) =
      ∑ i : Fin n_0, ∑ j : Fin n_0, ∑ l : Fin n_0,
        if i ≠ j ∧ i ≠ l ∧ j ≠ l then f ![i, j, l] else 0 := by
  rw [distinctTuples, Finset.sum_filter]
  simp_rw [fin_three_injective_iff]
  let e : (Fin 3 → Fin n_0) ≃ Fin n_0 × Fin n_0 × Fin n_0 :=
    { toFun := fun k ↦ (k 0, k 1, k 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun k ↦ (fin_three_fun_eq k).symm
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p : Fin n_0 × Fin n_0 × Fin n_0 ↦
    if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then f ![p.1, p.2.1, p.2.2] else 0)]
  · rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
  · intro k
    exact congrArg (fun g ↦ if k 0 ≠ k 1 ∧ k 0 ≠ k 2 ∧ k 1 ≠ k 2 then f g else 0)
      (fin_three_fun_eq k)

private lemma sum_distinctTuples_four {n_0 : ℕ} (f : (Fin 4 → Fin n_0) → ℝ) :
    (∑ k ∈ distinctTuples 4 n_0, f k) =
      ∑ i : Fin n_0, ∑ j : Fin n_0, ∑ l : Fin n_0, ∑ p : Fin n_0,
        if i ≠ j ∧ i ≠ l ∧ i ≠ p ∧ j ≠ l ∧ j ≠ p ∧ l ≠ p then f ![i, j, l, p] else 0 := by
  rw [distinctTuples, Finset.sum_filter]
  simp_rw [fin_four_injective_iff]
  let e : (Fin 4 → Fin n_0) ≃ Fin n_0 × Fin n_0 × Fin n_0 × Fin n_0 :=
    { toFun := fun k ↦ (k 0, k 1, k 2, k 3)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun k ↦ (fin_four_fun_eq k).symm
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p : Fin n_0 × Fin n_0 × Fin n_0 × Fin n_0 ↦
    if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2
    then f ![p.1, p.2.1, p.2.2.1, p.2.2.2] else 0)]
  · rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
  · intro k
    exact congrArg
      (fun g ↦ if k 0 ≠ k 1 ∧ k 0 ≠ k 2 ∧ k 0 ≠ k 3 ∧ k 1 ≠ k 2 ∧ k 1 ≠ k 3 ∧ k 2 ≠ k 3
        then f g else 0) (fin_four_fun_eq k)

private def symCoeff2 {n_0 : ℕ} (a d : Fin n_0 → ℝ) (e_0 : ℝ) : ℝ :=
  (∑ k ∈ distinctTuples 2 n_0, (1 / 2 : ℝ) * (a (k 0) * a (k 1))) +
    ∑ k ∈ distinctTuples 1 n_0, (d (k 0) - e_0)

private def symCoeff4 {n_0 : ℕ} (a d : Fin n_0 → ℝ) (e_0 : ℝ) : ℝ :=
  (∑ k ∈ distinctTuples 4 n_0, (1 / 24 : ℝ) * (a (k 0) * a (k 1) * a (k 2) * a (k 3))) +
    (∑ k ∈ distinctTuples 3 n_0, (1 / 2 : ℝ) * (a (k 0) * a (k 1)) * (d (k 2) - e_0)) +
    (∑ k ∈ distinctTuples 2 n_0,
      ((1 / 2 : ℝ) * (d (k 0) * d (k 1)) - e_0 * d (k 0) + (1 / 2 : ℝ) * e_0 ^ 2))

private def symCoeff6 {n_0 : ℕ} (a d : Fin n_0 → ℝ) (e_0 : ℝ) : ℝ :=
  (∑ k ∈ distinctTuples 4 n_0,
      (1 / 2 : ℝ) * (a (k 0) * a (k 1)) *
        ((1 / 2 : ℝ) * (d (k 2) * d (k 3)) - e_0 * d (k 2) + (1 / 2 : ℝ) * e_0 ^ 2)) +
    (∑ k ∈ distinctTuples 3 n_0,
      ((1 / 6 : ℝ) * (d (k 0) * d (k 1) * d (k 2)) -
        (1 / 2 : ℝ) * (d (k 0) * d (k 1)) * e_0 +
        (1 / 2 : ℝ) * d (k 0) * e_0 ^ 2 - (1 / 6 : ℝ) * e_0 ^ 3))

private def symCoeff8 {n_0 : ℕ} (d : Fin n_0 → ℝ) (e_0 : ℝ) : ℝ :=
  ∑ k ∈ distinctTuples 4 n_0,
    ((1 / 24 : ℝ) * (d (k 0) * d (k 1) * d (k 2) * d (k 3)) -
      (1 / 6 : ℝ) * (d (k 0) * d (k 1) * d (k 2)) * e_0 +
      (1 / 4 : ℝ) * (d (k 0) * d (k 1)) * e_0 ^ 2 -
      (1 / 6 : ℝ) * d (k 0) * e_0 ^ 3 + (1 / 24 : ℝ) * e_0 ^ 4)

private def symCoeff {n_0 : ℕ} (a d : Fin n_0 → ℝ) (e_0 : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => symCoeff2 a d e_0
  | 2 => symCoeff4 a d e_0
  | 3 => symCoeff6 a d e_0
  | 4 => symCoeff8 d e_0
  | _ => 0

private def prodQuad {n_0 : ℕ} (a d : Fin n_0 → ℝ) (e_0 δ : ℝ) : ℝ :=
  ∏ i : Fin n_0, (1 + a i * δ + (d i - e_0) * δ ^ 2)

private def oddPartQuad {n_0 : ℕ} (a d : Fin n_0 → ℝ) (e_0 δ : ℝ) : ℝ :=
  (prodQuad a d e_0 δ - prodQuad a d e_0 (-δ)) / 2

private def oddLagrange1 (δ : ℝ) : ℝ :=
  -(1 / 360 : ℝ) * δ * (δ ^ 2 - 4) * (δ ^ 2 - 9) * (δ ^ 2 - 16)

private def oddLagrange2 (δ : ℝ) : ℝ :=
  (1 / 360 : ℝ) * δ * (δ ^ 2 - 1) * (δ ^ 2 - 9) * (δ ^ 2 - 16)

private def oddLagrange3 (δ : ℝ) : ℝ :=
  -(1 / 840 : ℝ) * δ * (δ ^ 2 - 1) * (δ ^ 2 - 4) * (δ ^ 2 - 16)

private def oddLagrange4 (δ : ℝ) : ℝ :=
  (1 / 5040 : ℝ) * δ * (δ ^ 2 - 1) * (δ ^ 2 - 4) * (δ ^ 2 - 9)

private lemma oddPartQuad_eq_lagrange {n_0 : ℕ} (hn0 : n_0 ≤ 4) (a d : Fin n_0 → ℝ) (e_0 δ : ℝ) :
    oddPartQuad a d e_0 δ =
      oddPartQuad a d e_0 1 * oddLagrange1 δ +
        oddPartQuad a d e_0 2 * oddLagrange2 δ +
        oddPartQuad a d e_0 3 * oddLagrange3 δ +
        oddPartQuad a d e_0 4 * oddLagrange4 δ := by
  unfold oddPartQuad prodQuad oddLagrange1 oddLagrange2 oddLagrange3 oddLagrange4
  interval_cases n_0
  · simp
  · simp only [Fin.prod_univ_one]; ring
  · simp only [Fin.prod_univ_two]; ring
  · simp only [Fin.prod_univ_three]; ring
  · simp only [Fin.prod_univ_four]; ring

private lemma even_part_prodQuad_eq {n_0 : ℕ} (hn0 : n_0 ≤ 4) (a d : Fin n_0 → ℝ) (e_0 δ : ℝ) :
    (prodQuad a d e_0 δ + prodQuad a d e_0 (-δ)) / 2 =
      ∑ ν ∈ Finset.range (n_0 + 1), symCoeff a d e_0 ν * δ ^ (2 * ν) := by
  unfold prodQuad symCoeff symCoeff2 symCoeff4 symCoeff6 symCoeff8
  simp_rw [sum_distinctTuples_one, sum_distinctTuples_two, sum_distinctTuples_three,
    sum_distinctTuples_four]
  interval_cases n_0
  · simp
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.prod_univ_one,
      Fin.sum_univ_one, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Matrix.cons_val_zero]
    ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.prod_univ_two,
      Fin.sum_univ_two, Fin.isValue, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
      true_and, false_and, and_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.prod_univ_three,
      Fin.sum_univ_three, Fin.isValue, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
      false_and, and_false, and_self, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.prod_univ_four,
      Fin.sum_univ_four, Fin.isValue, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
      false_and, and_false, and_self, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.tail_cons, Matrix.head_cons]
    ring

private lemma prodQuad_eq_even_add_odd_lagrange {n_0 : ℕ} (hn0 : n_0 ≤ 4)
    (a d : Fin n_0 → ℝ) (e_0 δ : ℝ) :
    prodQuad a d e_0 δ =
      (∑ ν ∈ Finset.range (n_0 + 1), symCoeff a d e_0 ν * δ ^ (2 * ν)) +
        (oddPartQuad a d e_0 1 * oddLagrange1 δ +
          oddPartQuad a d e_0 2 * oddLagrange2 δ +
          oddPartQuad a d e_0 3 * oddLagrange3 δ +
          oddPartQuad a d e_0 4 * oddLagrange4 δ) := by
  have hsplit : prodQuad a d e_0 δ =
      (prodQuad a d e_0 δ + prodQuad a d e_0 (-δ)) / 2 + oddPartQuad a d e_0 δ := by
    unfold oddPartQuad; ring
  rw [hsplit, even_part_prodQuad_eq hn0, oddPartQuad_eq_lagrange hn0]

/-- Degree-$0$ combinatorial polynomial $P_{n_0}^{(0)} = 2\pi$ (`\label{jointmomentpoly0}`,
Eq. (29a)). -/
def jointMomentPoly0 : ℝ := 2 * π

theorem jointMomentPoly0_def : jointMomentPoly0 = 2 * π := by rfl

/-- Degree-$2$ combinatorial polynomial $P_{n_0}^{(2)}(m_1, \dots, m_{n_0})$
(`\label{jointmomentpoly2}`, Eq. (29b)). -/
def jointMomentPoly2 {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  (∑ k ∈ distinctTuples 2 n_0,
      (1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (-4 / w ^ 2 * s (m (k j)))) *
        cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 1))]) +
    ∑ k ∈ distinctTuples 1 n_0,
      (8 / w ^ 4 * s (m (k 0)) ^ 2 * cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] -
        4 * π / w ^ 2)

theorem jointMomentPoly2_def {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    jointMomentPoly2 w s φ m =
      (∑ k ∈ distinctTuples 2 n_0,
          (1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (-4 / w ^ 2 * s (m (k j)))) *
            cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 1))]) +
        ∑ k ∈ distinctTuples 1 n_0,
          (8 / w ^ 4 * s (m (k 0)) ^ 2 * cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] -
            4 * π / w ^ 2) := by rfl

/-- Degree-$4$ combinatorial polynomial $P_{n_0}^{(4)}(m_1, \dots, m_{n_0})$
(`\label{jointmomentpoly4}`, Eq. (29c)). -/
def jointMomentPoly4 {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  (∑ k ∈ distinctTuples 4 n_0,
      (1 / (4 : ℕ).factorial : ℝ) * (∏ j : Fin 4, (-4 / w ^ 2 * s (m (k j)))) *
        cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 3))]) +
    (∑ k ∈ distinctTuples 3 n_0,
      (1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (-4 / w ^ 2 * s (m (![k 0, k 1] j)))) *
        (8 / w ^ 4 * s (m (k 2)) ^ 2 *
          cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] -
          2 / w ^ 2 * cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 1))])) +
    (∑ k ∈ distinctTuples 2 n_0,
      ((1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (8 / w ^ 4 * s (m (k j)) ^ 2)) *
          cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] -
        16 / w ^ 6 * s (m (k 0)) ^ 2 *
          cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] +
        (1 / (2 : ℕ).factorial : ℝ) * (8 * π / w ^ 4)))

theorem jointMomentPoly4_def {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    jointMomentPoly4 w s φ m =
      (∑ k ∈ distinctTuples 4 n_0,
          (1 / (4 : ℕ).factorial : ℝ) * (∏ j : Fin 4, (-4 / w ^ 2 * s (m (k j)))) *
            cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 3))]) +
        (∑ k ∈ distinctTuples 3 n_0,
          (1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (-4 / w ^ 2 * s (m (![k 0, k 1] j)))) *
            (8 / w ^ 4 * s (m (k 2)) ^ 2 *
              cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] -
              2 / w ^ 2 * cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 1))])) +
        (∑ k ∈ distinctTuples 2 n_0,
          ((1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (8 / w ^ 4 * s (m (k j)) ^ 2)) *
              cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] -
            16 / w ^ 6 * s (m (k 0)) ^ 2 *
              cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] +
            (1 / (2 : ℕ).factorial : ℝ) * (8 * π / w ^ 4))) := by rfl

/-- Degree-$6$ combinatorial polynomial $P_{n_0}^{(6)}(m_1, \dots, m_{n_0})$
(`\label{jointmomentpoly6}`, Eq. (29d), with the constant sign
$-\frac{1}{3!}\frac{16\pi}{w^6}$ from $(-2/w^2)^3$). -/
def jointMomentPoly6 {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  (∑ k ∈ distinctTuples 4 n_0,
      (1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (-4 / w ^ 2 * s (m (![k 0, k 1] j)))) *
        ((1 / (2 : ℕ).factorial : ℝ) *
            (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 2, k 3] j)) ^ 2)) *
            cosProductIntegral 3
              ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2)), φ (m (k 3)), φ (m (k 3))] -
          16 / w ^ 6 * s (m (k 2)) ^ 2 *
            cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
          (1 / (2 : ℕ).factorial : ℝ) * (4 / w ^ 4) *
            cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 1))])) +
    (∑ k ∈ distinctTuples 3 n_0,
      ((1 / (3 : ℕ).factorial : ℝ) * (∏ j : Fin 3, (8 / w ^ 4 * s (m (k j)) ^ 2)) *
          cosProductIntegral 3
            ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
        (1 / (2 : ℕ).factorial : ℝ) *
          (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 0, k 1] j)) ^ 2)) * (-2 / w ^ 2) *
          cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] +
        (1 / (2 : ℕ).factorial : ℝ) * (32 / w ^ 8) * s (m (k 0)) ^ 2 *
          cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] -
        (1 / (3 : ℕ).factorial : ℝ) * (16 * π / w ^ 6)))

theorem jointMomentPoly6_def {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    jointMomentPoly6 w s φ m =
      (∑ k ∈ distinctTuples 4 n_0,
          (1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (-4 / w ^ 2 * s (m (![k 0, k 1] j)))) *
            ((1 / (2 : ℕ).factorial : ℝ) *
                (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 2, k 3] j)) ^ 2)) *
                cosProductIntegral 3
                  ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2)), φ (m (k 3)), φ (m (k 3))] -
              16 / w ^ 6 * s (m (k 2)) ^ 2 *
                cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
              (1 / (2 : ℕ).factorial : ℝ) * (4 / w ^ 4) *
                cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 1))])) +
        (∑ k ∈ distinctTuples 3 n_0,
          ((1 / (3 : ℕ).factorial : ℝ) * (∏ j : Fin 3, (8 / w ^ 4 * s (m (k j)) ^ 2)) *
              cosProductIntegral 3
                ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
            (1 / (2 : ℕ).factorial : ℝ) *
              (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 0, k 1] j)) ^ 2)) * (-2 / w ^ 2) *
              cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] +
            (1 / (2 : ℕ).factorial : ℝ) * (32 / w ^ 8) * s (m (k 0)) ^ 2 *
              cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] -
            (1 / (3 : ℕ).factorial : ℝ) * (16 * π / w ^ 6))) := by rfl

/-- Degree-$8$ combinatorial polynomial $P_{n_0}^{(8)}(m_1, \dots, m_{n_0})$
(`\label{jointmomentpoly8}`, Eq. (29e), with denominator $w^4$ in
$\prod_{j=1}^r (\frac{8}{w^4} s_{m_{k_j}}^2)$). -/
def jointMomentPoly8 {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  ∑ k ∈ distinctTuples 4 n_0,
    ((1 / (4 : ℕ).factorial : ℝ) * (∏ j : Fin 4, (8 / w ^ 4 * s (m (k j)) ^ 2)) *
        cosProductIntegral 4
          ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)),
            φ (m (k 2)), φ (m (k 2)), φ (m (k 3)), φ (m (k 3))] +
      (1 / (3 : ℕ).factorial : ℝ) *
        (∏ j : Fin 3, (8 / w ^ 4 * s (m (![k 0, k 1, k 2] j)) ^ 2)) * (-2 / w ^ 2) *
        cosProductIntegral 3
          ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
      (1 / ((2 : ℕ).factorial * (2 : ℕ).factorial : ℕ) : ℝ) *
        (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 0, k 1] j)) ^ 2)) * (4 / w ^ 4) *
        cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] -
      (1 / (3 : ℕ).factorial : ℝ) * (64 / w ^ 10) * s (m (k 0)) ^ 2 *
        cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] +
      2 * π * (1 / (4 : ℕ).factorial : ℝ) * (16 / w ^ 8))

theorem jointMomentPoly8_def {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    jointMomentPoly8 w s φ m =
      ∑ k ∈ distinctTuples 4 n_0,
        ((1 / (4 : ℕ).factorial : ℝ) * (∏ j : Fin 4, (8 / w ^ 4 * s (m (k j)) ^ 2)) *
            cosProductIntegral 4
              ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)),
                φ (m (k 2)), φ (m (k 2)), φ (m (k 3)), φ (m (k 3))] +
          (1 / (3 : ℕ).factorial : ℝ) *
            (∏ j : Fin 3, (8 / w ^ 4 * s (m (![k 0, k 1, k 2] j)) ^ 2)) * (-2 / w ^ 2) *
            cosProductIntegral 3
              ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
          (1 / ((2 : ℕ).factorial * (2 : ℕ).factorial : ℕ) : ℝ) *
            (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 0, k 1] j)) ^ 2)) * (4 / w ^ 4) *
            cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] -
          (1 / (3 : ℕ).factorial : ℝ) * (64 / w ^ 10) * s (m (k 0)) ^ 2 *
            cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] +
          2 * π * (1 / (4 : ℕ).factorial : ℝ) * (16 / w ^ 8)) := by rfl

/-- Indexed family of combinatorial polynomials $P_{n_0}^{(2\nu)}(m_1, \dots, m_{n_0})$ for
$\nu \in \{0, 1, 2, 3, 4\}$ (`\label{jointmomentpolys}`, Eqs. (29a)–(29e)). -/
def jointMomentPoly {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℕ → ℝ
  | 0 => jointMomentPoly0
  | 1 => jointMomentPoly2 w s φ m
  | 2 => jointMomentPoly4 w s φ m
  | 3 => jointMomentPoly6 w s φ m
  | 4 => jointMomentPoly8 w s φ m
  | _ => 0

theorem jointMomentPoly_def {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M)
    (ν : ℕ) :
    jointMomentPoly w s φ m ν =
      match ν with
      | 0 => jointMomentPoly0
      | 1 => jointMomentPoly2 w s φ m
      | 2 => jointMomentPoly4 w s φ m
      | 3 => jointMomentPoly6 w s φ m
      | 4 => jointMomentPoly8 w s φ m
      | _ => 0 := by
  rcases ν with _ | _ | _ | _ | _ | ν <;> rfl

@[simp]
theorem jointMomentPoly_zero {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    jointMomentPoly w s φ m 0 = jointMomentPoly0 := by rfl

private def cosProdAt (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) (θ : ℝ) : ℝ :=
  ∏ i : Fin (2 * ℓ), Real.cos (θ - η i)

private lemma continuous_cosProdAt (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) :
    Continuous (cosProdAt ℓ η) := by unfold cosProdAt; fun_prop

private lemma intervalIntegrable_cosProdAt (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) :
    IntervalIntegrable (cosProdAt ℓ η) volume 0 (2 * π) :=
  (continuous_cosProdAt ℓ η).intervalIntegrable 0 (2 * π)

private lemma integral_cosProdAt_one (c1 : ℝ) (ℓ1 : ℕ) (η1 : Fin (2 * ℓ1) → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), c1 * cosProdAt ℓ1 η1 θ) = c1 * cosProductIntegral ℓ1 η1 := by
  rw [cosProductIntegral_def]
  exact intervalIntegral.integral_const_mul c1 _

private lemma integral_cosProdAt_sub_const (c1 c0 : ℝ) (ℓ1 : ℕ) (η1 : Fin (2 * ℓ1) → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), (c1 * cosProdAt ℓ1 η1 θ - c0)) =
      c1 * cosProductIntegral ℓ1 η1 - 2 * π * c0 := by
  rw [intervalIntegral.integral_sub
    ((intervalIntegrable_cosProdAt ℓ1 η1).const_mul c1) intervalIntegrable_const,
    integral_cosProdAt_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma integral_cosProdAt_two (c0 c1 c2 : ℝ) (ℓ1 ℓ2 : ℕ)
    (η1 : Fin (2 * ℓ1) → ℝ) (η2 : Fin (2 * ℓ2) → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), c0 * (c1 * cosProdAt ℓ1 η1 θ - c2 * cosProdAt ℓ2 η2 θ)) =
      c0 * (c1 * cosProductIntegral ℓ1 η1 - c2 * cosProductIntegral ℓ2 η2) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((intervalIntegrable_cosProdAt ℓ1 η1).const_mul c1)
      ((intervalIntegrable_cosProdAt ℓ2 η2).const_mul c2),
    integral_cosProdAt_one, integral_cosProdAt_one]

private lemma integral_cosProdAt_two_add_const (c1 c2 c0 : ℝ) (ℓ1 ℓ2 : ℕ)
    (η1 : Fin (2 * ℓ1) → ℝ) (η2 : Fin (2 * ℓ2) → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), (c1 * cosProdAt ℓ1 η1 θ - c2 * cosProdAt ℓ2 η2 θ + c0)) =
      c1 * cosProductIntegral ℓ1 η1 - c2 * cosProductIntegral ℓ2 η2 + c0 * (2 * π) := by
  have hi1 := (intervalIntegrable_cosProdAt ℓ1 η1).const_mul c1
  have hi2 := (intervalIntegrable_cosProdAt ℓ2 η2).const_mul c2
  rw [intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub hi1 hi2, integral_cosProdAt_one, integral_cosProdAt_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (2 * π) c0]

private lemma integral_cosProdAt_three (c0 c1 c2 c3 : ℝ) (ℓ1 ℓ2 ℓ3 : ℕ)
    (η1 : Fin (2 * ℓ1) → ℝ) (η2 : Fin (2 * ℓ2) → ℝ) (η3 : Fin (2 * ℓ3) → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
        c0 * (c1 * cosProdAt ℓ1 η1 θ - c2 * cosProdAt ℓ2 η2 θ + c3 * cosProdAt ℓ3 η3 θ)) =
      c0 * (c1 * cosProductIntegral ℓ1 η1 - c2 * cosProductIntegral ℓ2 η2 +
        c3 * cosProductIntegral ℓ3 η3) := by
  have hi1 := (intervalIntegrable_cosProdAt ℓ1 η1).const_mul c1
  have hi2 := (intervalIntegrable_cosProdAt ℓ2 η2).const_mul c2
  have hi3 := (intervalIntegrable_cosProdAt ℓ3 η3).const_mul c3
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, integral_cosProdAt_one, integral_cosProdAt_one,
    integral_cosProdAt_one]

private lemma integral_cosProdAt_three_sub_const (c1 c2 c3 c0 : ℝ) (ℓ1 ℓ2 ℓ3 : ℕ)
    (η1 : Fin (2 * ℓ1) → ℝ) (η2 : Fin (2 * ℓ2) → ℝ) (η3 : Fin (2 * ℓ3) → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
        (c1 * cosProdAt ℓ1 η1 θ + c2 * cosProdAt ℓ2 η2 θ + c3 * cosProdAt ℓ3 η3 θ - c0)) =
      c1 * cosProductIntegral ℓ1 η1 + c2 * cosProductIntegral ℓ2 η2 +
        c3 * cosProductIntegral ℓ3 η3 - c0 * (2 * π) := by
  have hi1 := (intervalIntegrable_cosProdAt ℓ1 η1).const_mul c1
  have hi2 := (intervalIntegrable_cosProdAt ℓ2 η2).const_mul c2
  have hi3 := (intervalIntegrable_cosProdAt ℓ3 η3).const_mul c3
  rw [intervalIntegral.integral_sub ((hi1.add hi2).add hi3) intervalIntegrable_const,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    integral_cosProdAt_one, integral_cosProdAt_one, integral_cosProdAt_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (2 * π) c0]

private lemma integral_cosProdAt_four_add_const (c1 c2 c3 c4 c0 : ℝ) (ℓ1 ℓ2 ℓ3 ℓ4 : ℕ)
    (η1 : Fin (2 * ℓ1) → ℝ) (η2 : Fin (2 * ℓ2) → ℝ)
    (η3 : Fin (2 * ℓ3) → ℝ) (η4 : Fin (2 * ℓ4) → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
        (c1 * cosProdAt ℓ1 η1 θ + c2 * cosProdAt ℓ2 η2 θ +
          c3 * cosProdAt ℓ3 η3 θ - c4 * cosProdAt ℓ4 η4 θ + c0)) =
      c1 * cosProductIntegral ℓ1 η1 + c2 * cosProductIntegral ℓ2 η2 +
        c3 * cosProductIntegral ℓ3 η3 - c4 * cosProductIntegral ℓ4 η4 + 2 * π * c0 := by
  have hi1 := (intervalIntegrable_cosProdAt ℓ1 η1).const_mul c1
  have hi2 := (intervalIntegrable_cosProdAt ℓ2 η2).const_mul c2
  have hi3 := (intervalIntegrable_cosProdAt ℓ3 η3).const_mul c3
  have hi4 := (intervalIntegrable_cosProdAt ℓ4 η4).const_mul c4
  rw [intervalIntegral.integral_add (((hi1.add hi2).add hi3).sub hi4) intervalIntegrable_const,
    intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    integral_cosProdAt_one, integral_cosProdAt_one, integral_cosProdAt_one,
    integral_cosProdAt_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private def linCoeff {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M)
    (θ : ℝ) (i : Fin n_0) : ℝ :=
  (-4 / w ^ 2 * s (m i)) * Real.cos (θ - φ (m i))

private def quadCosCoeff {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M)
    (θ : ℝ) (i : Fin n_0) : ℝ :=
  (8 / w ^ 4 * s (m i) ^ 2) * (Real.cos (θ - φ (m i)) * Real.cos (θ - φ (m i)))

private lemma intervalIntegral_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * π), (f θ + g θ)) =
      (∫ θ in (0 : ℝ)..(2 * π), f θ) + (∫ θ in (0 : ℝ)..(2 * π), g θ) :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 (2 * π))
    (hg.intervalIntegrable 0 (2 * π))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ θ in (0 : ℝ)..(2 * π), ∑ i ∈ s, f i θ) =
      ∑ i ∈ s, ∫ θ in (0 : ℝ)..(2 * π), f i θ := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_finsetSum s (fun i hi ↦ (hf i hi).integrableOn_Ioc)]
  simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma cosProdAt_one (α β θ : ℝ) :
    cosProdAt 1 ![α, β] θ = Real.cos (θ - α) * Real.cos (θ - β) := by
  change (∏ i : Fin 2, Real.cos (θ - ![α, β] i)) = _; simp [Fin.prod_univ_two]

private lemma cosProdAt_two (α_1 α_2 α_3 α_4 θ : ℝ) :
    cosProdAt 2 ![α_1, α_2, α_3, α_4] θ =
      Real.cos (θ - α_1) * Real.cos (θ - α_2) * Real.cos (θ - α_3) * Real.cos (θ - α_4) := by
  change (∏ i : Fin 4, Real.cos (θ - ![α_1, α_2, α_3, α_4] i)) = _; simp [Fin.prod_univ_four]

private lemma cosProdAt_three (α_1 α_2 α_3 α_4 α_5 α_6 θ : ℝ) :
    cosProdAt 3 ![α_1, α_2, α_3, α_4, α_5, α_6] θ =
      Real.cos (θ - α_1) * Real.cos (θ - α_2) * Real.cos (θ - α_3) *
        Real.cos (θ - α_4) * Real.cos (θ - α_5) * Real.cos (θ - α_6) := by
  change (∏ i : Fin 6, Real.cos (θ - ![α_1, α_2, α_3, α_4, α_5, α_6] i)) = _
  simp [Fin.prod_univ_six]

private lemma cosProdAt_four (α_1 α_2 α_3 α_4 α_5 α_6 α_7 α_8 θ : ℝ) :
    cosProdAt 4 ![α_1, α_2, α_3, α_4, α_5, α_6, α_7, α_8] θ =
      Real.cos (θ - α_1) * Real.cos (θ - α_2) * Real.cos (θ - α_3) * Real.cos (θ - α_4) *
        Real.cos (θ - α_5) * Real.cos (θ - α_6) * Real.cos (θ - α_7) * Real.cos (θ - α_8) := by
  change (∏ i : Fin 8, Real.cos (θ - ![α_1, α_2, α_3, α_4, α_5, α_6, α_7, α_8] i)) = _
  simp [Fin.prod_univ_eight]

private lemma continuous_symCoeff {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M)
    (ν : ℕ) :
    Continuous (fun θ : ℝ ↦
      symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν) := by
  rcases ν with _ | _ | _ | _ | _ | ν
  · exact continuous_const
  · simp only [symCoeff]; unfold symCoeff2 linCoeff quadCosCoeff; fun_prop
  · simp only [symCoeff]; unfold symCoeff4 linCoeff quadCosCoeff; fun_prop
  · simp only [symCoeff]; unfold symCoeff6 linCoeff quadCosCoeff; fun_prop
  · simp only [symCoeff]; unfold symCoeff8 quadCosCoeff; fun_prop
  · exact continuous_const

private lemma integral_symCoeff_eq_jointMomentPoly {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ)
    (m : Fin n_0 → Fin M) (ν : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * π),
        symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν) =
      jointMomentPoly w s φ m ν := by
  rcases ν with _ | _ | _ | _ | _ | ν
  · simp [symCoeff, jointMomentPoly, jointMomentPoly0]
  · simp only [symCoeff, jointMomentPoly]
    unfold symCoeff2 jointMomentPoly2
    rw [intervalIntegral_add (by unfold linCoeff; fun_prop)
      (by unfold quadCosCoeff; fun_prop),
      intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold linCoeff; fun_prop),
      intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold quadCosCoeff; fun_prop)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_cosProdAt_one]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [linCoeff, cosProdAt_one, Fin.prod_univ_two, Fin.isValue, Nat.factorial]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (4 * π / w ^ 2 : ℝ) = 2 * π * (2 / w ^ 2) by ring, ← integral_cosProdAt_sub_const]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [quadCosCoeff, cosProdAt_one]
  · simp only [symCoeff, jointMomentPoly]
    unfold symCoeff4 jointMomentPoly4
    rw [intervalIntegral_add (by unfold linCoeff quadCosCoeff; fun_prop)
      (by unfold quadCosCoeff; fun_prop),
      intervalIntegral_add (by unfold linCoeff; fun_prop)
        (by unfold linCoeff quadCosCoeff; fun_prop),
      intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold linCoeff; fun_prop),
      intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold linCoeff quadCosCoeff; fun_prop),
      intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold quadCosCoeff; fun_prop)]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← integral_cosProdAt_one]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [linCoeff, cosProdAt_two, Fin.prod_univ_four, Fin.isValue, Nat.factorial]; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← integral_cosProdAt_two]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [linCoeff, quadCosCoeff, cosProdAt_two, cosProdAt_one, Fin.prod_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Nat.factorial]
        ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show ((1 / (2 : ℕ).factorial : ℝ) * (8 * π / w ^ 4)) =
        ((1 / (2 : ℕ).factorial : ℝ) * (4 / w ^ 4)) * (2 * π) by
          simp only [Nat.factorial]; ring,
        ← integral_cosProdAt_two_add_const]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [quadCosCoeff, cosProdAt_two, cosProdAt_one, Fin.prod_univ_two, Fin.isValue,
        Nat.factorial]
      ring
  · simp only [symCoeff, jointMomentPoly]
    unfold symCoeff6 jointMomentPoly6
    rw [intervalIntegral_add (by unfold linCoeff quadCosCoeff; fun_prop)
      (by unfold quadCosCoeff; fun_prop),
      intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold linCoeff quadCosCoeff; fun_prop),
      intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold quadCosCoeff; fun_prop)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_cosProdAt_three]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [linCoeff, quadCosCoeff, cosProdAt_three, cosProdAt_two, cosProdAt_one,
        Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.factorial]
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show ((1 / (3 : ℕ).factorial : ℝ) * (16 * π / w ^ 6)) =
        ((1 / (3 : ℕ).factorial : ℝ) * (8 / w ^ 6)) * (2 * π) by
          simp only [Nat.factorial]; ring,
        ← integral_cosProdAt_three_sub_const]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [quadCosCoeff, cosProdAt_three, cosProdAt_two, cosProdAt_one, Fin.prod_univ_three,
        Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.factorial]
      ring
  · simp only [symCoeff, jointMomentPoly]
    unfold symCoeff8 jointMomentPoly8
    rw [intervalIntegral_finset_sum _ _ (fun _ _ ↦ by unfold quadCosCoeff; fun_prop)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (2 * π * (1 / (4 : ℕ).factorial : ℝ) * (16 / w ^ 8)) =
      2 * π * ((1 / (4 : ℕ).factorial : ℝ) * (16 / w ^ 8)) by ring,
      ← integral_cosProdAt_four_add_const]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [quadCosCoeff, cosProdAt_four, cosProdAt_three, cosProdAt_two, cosProdAt_one,
      Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.tail_cons, Matrix.head_cons, Nat.factorial]
    ring
  · simp [symCoeff, jointMomentPoly]

/-- Polar integral representation of the second-order Taylor approximated joint pointing-loss
moment $E[Z_{m_1} Z_{m_2} \cdots Z_{m_{n_0}}]$ (`\label{jointmomentproof}`, Eq. (34)). -/
def approxJointPointingMomentIntegral {M n_0 : ℕ} (A_0 w σ_s : ℝ)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    ∫ δ in Ioi (0 : ℝ),
      (∏ i : Fin n_0, approxBeamPointingLossPolar A_0 w (s (m i)) (φ (m i)) δ θ) *
        (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2)))

theorem approxJointPointingMomentIntegral_def {M n_0 : ℕ} (A_0 w σ_s : ℝ)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    approxJointPointingMomentIntegral A_0 w σ_s s φ m =
      ∫ θ in (0 : ℝ)..(2 * π),
        ∫ δ in Ioi (0 : ℝ),
          (∏ i : Fin n_0, approxBeamPointingLossPolar A_0 w (s (m i)) (φ (m i)) δ θ) *
            (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))) := by rfl

private def rayleighWeight (σ_s δ : ℝ) : ℝ :=
  δ / σ_s ^ 2 * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))

private lemma integrableOn_pow_mul_rayleighWeight {σ_s : ℝ} (hσ : 0 < σ_s) (n : ℕ) :
    IntegrableOn (fun δ : ℝ ↦ δ ^ n * rayleighWeight σ_s δ) (Ioi (0 : ℝ)) := by
  have hb : 0 < 1 / (2 * σ_s ^ 2) := by positivity
  have hq : -1 < ((n + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hint :
      IntegrableOn
        (fun x : ℝ ↦
          1 / σ_s ^ 2 * (x ^ ((n + 1 : ℕ) : ℝ) * Real.exp (-(1 / (2 * σ_s ^ 2)) * x ^ (2 : ℝ))))
        (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hq two_pos hb).const_mul (1 / σ_s ^ 2)
  refine hint.congr_fun (fun δ _ ↦ ?_) measurableSet_Ioi
  dsimp [rayleighWeight]
  rw [Real.rpow_natCast, pow_succ δ n, Real.rpow_two]
  ring_nf

private lemma setIntegral_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    (∫ δ in Ioi (0 : ℝ), (f δ + g δ)) =
      (∫ δ in Ioi (0 : ℝ), f δ) + (∫ δ in Ioi (0 : ℝ), g δ) :=
  integral_add hf hg

private lemma integrableOn_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    IntegrableOn (fun δ : ℝ ↦ f δ + g δ) (Ioi (0 : ℝ)) :=
  hf.add hg

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    IntegrableOn (fun δ : ℝ ↦ ∑ i ∈ s, f i δ) (Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact integrableOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_oddLagrange_mul_rayleighWeight {σ_s : ℝ} (hσ : 0 < σ_s) :
    IntegrableOn (fun δ : ℝ ↦ oddLagrange1 δ * rayleighWeight σ_s δ) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun δ : ℝ ↦ oddLagrange2 δ * rayleighWeight σ_s δ) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun δ : ℝ ↦ oddLagrange3 δ * rayleighWeight σ_s δ) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun δ : ℝ ↦ oddLagrange4 δ * rayleighWeight σ_s δ) (Ioi (0 : ℝ)) := by
  have h1 := integrableOn_pow_mul_rayleighWeight hσ 1
  have h3 := integrableOn_pow_mul_rayleighWeight hσ 3
  have h5 := integrableOn_pow_mul_rayleighWeight hσ 5
  have h7 := integrableOn_pow_mul_rayleighWeight hσ 7
  have hlin : ∀ c7 c5 c3 c1 : ℝ,
      IntegrableOn
        (fun δ : ℝ ↦ (c7 * δ ^ 7 + c5 * δ ^ 5 + c3 * δ ^ 3 + c1 * δ ^ 1) * rayleighWeight σ_s δ)
        (Ioi (0 : ℝ)) := fun c7 c5 c3 c1 ↦ by
    have hsum := integrableOn_add
      (integrableOn_add (integrableOn_add (h7.const_mul c7) (h5.const_mul c5)) (h3.const_mul c3))
      (h1.const_mul c1)
    refine hsum.congr_fun (fun δ _ ↦ ?_) measurableSet_Ioi
    dsimp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hlin (-(1 / 360)) (29 / 360) (-(244 / 360)) (576 / 360)).congr_fun
      (fun δ _ ↦ ?_) measurableSet_Ioi
    unfold oddLagrange1; ring
  · refine (hlin (1 / 360) (-(26 / 360)) (169 / 360) (-(144 / 360))).congr_fun
      (fun δ _ ↦ ?_) measurableSet_Ioi
    unfold oddLagrange2; ring
  · refine (hlin (-(1 / 840)) (21 / 840) (-(84 / 840)) (64 / 840)).congr_fun
      (fun δ _ ↦ ?_) measurableSet_Ioi
    unfold oddLagrange3; ring
  · refine (hlin (1 / 5040) (-(14 / 5040)) (49 / 5040) (-(36 / 5040))).congr_fun
      (fun δ _ ↦ ?_) measurableSet_Ioi
    unfold oddLagrange4; ring

private lemma prod_approxBeamPointingLossPolar_eq {M n_0 : ℕ} (A_0 w : ℝ)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) (δ θ : ℝ) :
    (∏ i : Fin n_0, approxBeamPointingLossPolar A_0 w (s (m i)) (φ (m i)) δ θ) =
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s (m i) ^ 2 / w ^ 2) *
        prodQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) δ := by
  have hfac : ∀ i : Fin n_0,
      approxBeamPointingLossPolar A_0 w (s (m i)) (φ (m i)) δ θ =
        (A_0 * Real.exp (-(2 * s (m i) ^ 2 / w ^ 2))) *
          (1 + linCoeff w s φ m θ i * δ + (quadCosCoeff w s φ m θ i - 2 / w ^ 2) * δ ^ 2) :=
    fun i ↦ by
      rw [approxBeamPointingLossPolar_def, linCoeff, quadCosCoeff,
        ← Real.cos_neg (φ (m i) - θ), neg_sub]
      ring_nf
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
  rfl

private lemma oddPartQuad_add_pi_eq_neg {M n_0 : ℕ} (w : ℝ)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) (δ θ : ℝ) :
    oddPartQuad (linCoeff w s φ m (θ + π)) (quadCosCoeff w s φ m (θ + π)) (2 / w ^ 2) δ =
      -oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) δ := by
  have hlin : linCoeff w s φ m (θ + π) = fun i ↦ -linCoeff w s φ m θ i := by
    ext i; dsimp [linCoeff]
    rw [show θ + π - φ (m i) = (θ - φ (m i)) + π by ring, Real.cos_add_pi]; ring
  have hquad : quadCosCoeff w s φ m (θ + π) = quadCosCoeff w s φ m θ := by
    ext i; dsimp [quadCosCoeff]
    rw [show θ + π - φ (m i) = (θ - φ (m i)) + π by ring, Real.cos_add_pi]; ring
  have hprod : ∀ t : ℝ,
      prodQuad (linCoeff w s φ m (θ + π)) (quadCosCoeff w s φ m (θ + π)) (2 / w ^ 2) t =
        prodQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) (-t) := fun t ↦ by
    rw [hlin, hquad]; unfold prodQuad; refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
  unfold oddPartQuad; rw [hprod δ, hprod (-δ), neg_neg]; ring

private lemma integral_oddPartQuad_eq_zero {M n_0 : ℕ} (w : ℝ)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) (δ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
      oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) δ) = 0 := by
  refine integral_eq_zero_of_add_pi_eq_neg ?_ (oddPartQuad_add_pi_eq_neg w s φ m δ)
  unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop

/-- **Theorem 2: Approximated Joint Pointing-Loss Moment** (`\label{theo2}`,
Eq. (28)):
For $n_0 \le 4$ and $\sigma_s > 0$, the second-order Taylor approximated joint pointing-loss moment
integral (`\label{jointmomentproof}`, Eq. (34)) evaluates in closed form to
$$\frac{A_0^{n_0}}{2\pi} e^{-\sum_{i=1}^{n_0}\frac{2 s_{m_i}^2}{w^2}}
  \sum_{\nu=0}^{n_0} \mu_{\sigma_s}^{(2\nu)} P_{n_0}^{(2\nu)}(m_1, m_2, \dots, m_{n_0}),$$
where the sum begins at $\nu = 0$ so as to include the degree-$0$ term
$\mu_{\sigma_s}^{(0)} P_{n_0}^{(0)} = 2\pi$ defined in Eq. (29a). -/
theorem approxJointPointingMomentIntegral_eq_sum {M n_0 : ℕ} (hn0 : n_0 ≤ 4)
    (A_0 w : ℝ) {σ_s : ℝ} (hσ : 0 < σ_s) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    approxJointPointingMomentIntegral A_0 w σ_s s φ m =
      (A_0 ^ n_0 / (2 * π)) * Real.exp (-∑ i : Fin n_0, 2 * s (m i) ^ 2 / w ^ 2) *
        ∑ ν ∈ Finset.range (n_0 + 1), rayleighEvenMoment σ_s ν * jointMomentPoly w s φ m ν := by
  rw [approxJointPointingMomentIntegral]
  let C0 : ℝ := (A_0 ^ n_0 / (2 * π)) * Real.exp (-∑ i : Fin n_0, 2 * s (m i) ^ 2 / w ^ 2)
  let R1 : ℝ := ∫ δ in Ioi (0 : ℝ), oddLagrange1 δ * rayleighWeight σ_s δ
  let R2 : ℝ := ∫ δ in Ioi (0 : ℝ), oddLagrange2 δ * rayleighWeight σ_s δ
  let R3 : ℝ := ∫ δ in Ioi (0 : ℝ), oddLagrange3 δ * rayleighWeight σ_s δ
  let R4 : ℝ := ∫ δ in Ioi (0 : ℝ), oddLagrange4 δ * rayleighWeight σ_s δ
  obtain ⟨hL1, hL2, hL3, hL4⟩ := integrableOn_oddLagrange_mul_rayleighWeight hσ
  have dinner : ∀ θ : ℝ,
      (∫ δ in Ioi (0 : ℝ),
        (∏ i : Fin n_0, approxBeamPointingLossPolar A_0 w (s (m i)) (φ (m i)) δ θ) *
          (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2)))) =
        C0 *
          ((∑ ν ∈ Finset.range (n_0 + 1),
              rayleighEvenMoment σ_s ν *
                symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν) +
            (oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 1 * R1 +
              oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 2 * R2 +
              oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 3 * R3 +
              oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 4 * R4)) := by
    intro θ
    have hcongr :
        (fun δ : ℝ ↦
          (∏ i : Fin n_0, approxBeamPointingLossPolar A_0 w (s (m i)) (φ (m i)) δ θ) *
            (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2)))) =
        fun δ : ℝ ↦
          C0 *
            (((∑ ν ∈ Finset.range (n_0 + 1),
                symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν *
                  (δ ^ (2 * ν) * rayleighWeight σ_s δ))) +
              ((oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 1 *
                  (oddLagrange1 δ * rayleighWeight σ_s δ) +
                oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 2 *
                  (oddLagrange2 δ * rayleighWeight σ_s δ) +
                oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 3 *
                  (oddLagrange3 δ * rayleighWeight σ_s δ) +
                oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 4 *
                  (oddLagrange4 δ * rayleighWeight σ_s δ)))) := by
      ext δ
      rw [prod_approxBeamPointingLossPolar_eq, prodQuad_eq_even_add_odd_lagrange hn0]
      have hsum_eq :
          (∑ ν ∈ Finset.range (n_0 + 1),
              symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν *
                (δ ^ (2 * ν) * rayleighWeight σ_s δ)) =
            (∑ ν ∈ Finset.range (n_0 + 1),
              symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν *
                δ ^ (2 * ν)) * rayleighWeight σ_s δ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]; dsimp [C0, rayleighWeight]; ring
    rw [hcongr, integral_const_mul]
    congr 1
    have heven_int :
        IntegrableOn
          (fun δ : ℝ ↦
            ∑ ν ∈ Finset.range (n_0 + 1),
              symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν *
                (δ ^ (2 * ν) * rayleighWeight σ_s δ))
          (Ioi (0 : ℝ)) :=
      integrableOn_finset_sum _ _ fun ν _ ↦
        (integrableOn_pow_mul_rayleighWeight hσ (2 * ν)).const_mul _
    have h1 : IntegrableOn
        (fun δ : ℝ ↦
          oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 1 *
            (oddLagrange1 δ * rayleighWeight σ_s δ)) (Ioi (0 : ℝ)) := hL1.const_mul _
    have h2 : IntegrableOn
        (fun δ : ℝ ↦
          oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 2 *
            (oddLagrange2 δ * rayleighWeight σ_s δ)) (Ioi (0 : ℝ)) := hL2.const_mul _
    have h3 : IntegrableOn
        (fun δ : ℝ ↦
          oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 3 *
            (oddLagrange3 δ * rayleighWeight σ_s δ)) (Ioi (0 : ℝ)) := hL3.const_mul _
    have h4 : IntegrableOn
        (fun δ : ℝ ↦
          oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 4 *
            (oddLagrange4 δ * rayleighWeight σ_s δ)) (Ioi (0 : ℝ)) := hL4.const_mul _
    rw [setIntegral_add heven_int
        (integrableOn_add (integrableOn_add (integrableOn_add h1 h2) h3) h4),
      integral_finsetSum _ (fun ν _ ↦
        (integrableOn_pow_mul_rayleighWeight hσ (2 * ν)).const_mul _),
      setIntegral_add (integrableOn_add (integrableOn_add h1 h2) h3) h4,
      setIntegral_add (integrableOn_add h1 h2) h3, setIntegral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [integral_const_mul]; unfold rayleighWeight
    rw [integral_rayleigh_even_moment hσ ν, mul_comm]
  simp_rw [dinner]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hcont_even :
      Continuous fun θ : ℝ ↦
        ∑ ν ∈ Finset.range (n_0 + 1),
          rayleighEvenMoment σ_s ν *
            symCoeff (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) ν := by
    have := continuous_symCoeff w s φ m; fun_prop
  rw [intervalIntegral_add hcont_even
    (by unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop)]
  have hodd_zero :
      (∫ θ in (0 : ℝ)..(2 * π),
        (oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 1 * R1 +
          oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 2 * R2 +
          oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 3 * R3 +
          oddPartQuad (linCoeff w s φ m θ) (quadCosCoeff w s φ m θ) (2 / w ^ 2) 4 * R4)) = 0 := by
    rw [intervalIntegral_add (by unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop)
        (by unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop),
      intervalIntegral_add (by unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop)
        (by unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop),
      intervalIntegral_add (by unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop)
        (by unfold oddPartQuad prodQuad linCoeff quadCosCoeff; fun_prop),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_oddPartQuad_eq_zero, integral_oddPartQuad_eq_zero,
      integral_oddPartQuad_eq_zero, integral_oddPartQuad_eq_zero]
    ring
  rw [hodd_zero, add_zero,
    intervalIntegral_finset_sum _ _
      (fun ν _ ↦ (continuous_symCoeff w s φ m ν).const_mul (rayleighEvenMoment σ_s ν))]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_symCoeff_eq_jointMomentPoly]

/-- Every $k$-th power of the Euclidean norm $\|\mathbf{d}\|^k$ is integrable under the centered
isotropic bivariate Gaussian beam displacement law `beamDisplacementMeasure σ_s 0` ($\sigma_s > 0$).
-/
theorem integrable_norm_pow_beamDisplacementMeasure_zero {σ_s : ℝ} (hσ : 0 < σ_s) (k : ℕ) :
    Integrable (fun d : EuclideanSpace ℝ (Fin 2) ↦ ‖d‖ ^ k) (beamDisplacementMeasure σ_s 0) := by
  have hray : Integrable (fun x : ℝ ↦ x ^ k)
      ((beamDisplacementMeasure σ_s 0).map (fun d : EuclideanSpace ℝ (Fin 2) ↦ ‖d‖)) := by
    rw [map_norm_beamDisplacementMeasure_zero_eq_rayleighMeasure hσ]
    exact ProbabilityTheory.integrable_pow_rayleighMeasure σ_s k
  exact (integrable_map_measure (continuous_pow k).aestronglyMeasurable
    continuous_norm.aemeasurable).mp hray

private lemma abs_approxBeamPointingLossVec_le (A_0 w : ℝ)
    (s_i d : EuclideanSpace ℝ (Fin 2)) :
    |approxBeamPointingLossVec A_0 w s_i d| ≤
      (|A_0| * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2) *
        (1 + 4 / w ^ 2 * ‖s_i‖ + (1 / 2 : ℝ) * (16 / w ^ 4 * ‖s_i‖ ^ 2 + 4 / w ^ 2))) *
        (1 + ‖d‖ ^ 2) := by
  rw [approxBeamPointingLossVec_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hinner : |@inner ℝ _ _ s_i d| ≤ ‖s_i‖ * ‖d‖ := abs_real_inner_le_norm s_i d
  have hinner_sq : (@inner ℝ _ _ s_i d) ^ 2 ≤ ‖s_i‖ ^ 2 * ‖d‖ ^ 2 := by
    rw [← sq_abs (@inner ℝ _ _ s_i d), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
  have hd_le : ‖d‖ ≤ 1 + ‖d‖ ^ 2 := by nlinarith [sq_nonneg (‖d‖ - 1), norm_nonneg d]
  have hd2_le : ‖d‖ ^ 2 ≤ 1 + ‖d‖ ^ 2 := le_add_of_nonneg_left zero_le_one
  have h1_le : (1 : ℝ) ≤ 1 + ‖d‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hw2 : 0 ≤ 4 / w ^ 2 := by positivity
  have hw4 : 0 ≤ 16 / w ^ 4 := by positivity
  have htri :
      |1 - 4 / w ^ 2 * @inner ℝ _ _ s_i d +
        (1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2)| ≤
        (1 + 4 / w ^ 2 * ‖s_i‖ + (1 / 2 : ℝ) * (16 / w ^ 4 * ‖s_i‖ ^ 2 + 4 / w ^ 2)) *
          (1 + ‖d‖ ^ 2) := by
    calc
      |1 - 4 / w ^ 2 * @inner ℝ _ _ s_i d +
          (1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2)|
          ≤ |1 - 4 / w ^ 2 * @inner ℝ _ _ s_i d| +
              |(1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2)| :=
            abs_add_le _ _
      _ ≤ (|1| + |4 / w ^ 2 * @inner ℝ _ _ s_i d|) +
            |(1 / 2 : ℝ)| *
              (|16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2| + |4 / w ^ 2 * ‖d‖ ^ 2|) := by
            rw [abs_mul]
            gcongr
            · exact abs_sub _ _
            · exact abs_sub _ _
      _ = (1 + 4 / w ^ 2 * |@inner ℝ _ _ s_i d|) +
            (1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 + 4 / w ^ 2 * ‖d‖ ^ 2) := by
            rw [abs_one, abs_mul, abs_of_nonneg hw2,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (by positivity : 0 ≤ 16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2),
              abs_of_nonneg (by positivity : 0 ≤ 4 / w ^ 2 * ‖d‖ ^ 2)]
      _ ≤ (1 + 4 / w ^ 2 * (‖s_i‖ * ‖d‖)) +
            (1 / 2 : ℝ) * (16 / w ^ 4 * (‖s_i‖ ^ 2 * ‖d‖ ^ 2) + 4 / w ^ 2 * ‖d‖ ^ 2) := by
            gcongr
      _ ≤ ((1 + ‖d‖ ^ 2) + 4 / w ^ 2 * (‖s_i‖ * (1 + ‖d‖ ^ 2))) +
            (1 / 2 : ℝ) *
              (16 / w ^ 4 * (‖s_i‖ ^ 2 * (1 + ‖d‖ ^ 2)) + 4 / w ^ 2 * (1 + ‖d‖ ^ 2)) := by
            gcongr
      _ = (1 + 4 / w ^ 2 * ‖s_i‖ + (1 / 2 : ℝ) * (16 / w ^ 4 * ‖s_i‖ ^ 2 + 4 / w ^ 2)) *
            (1 + ‖d‖ ^ 2) := by ring
  calc
    |A_0| * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2) *
        |1 - 4 / w ^ 2 * @inner ℝ _ _ s_i d +
          (1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2)|
        ≤ |A_0| * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2) *
            ((1 + 4 / w ^ 2 * ‖s_i‖ +
              (1 / 2 : ℝ) * (16 / w ^ 4 * ‖s_i‖ ^ 2 + 4 / w ^ 2)) * (1 + ‖d‖ ^ 2)) := by
          gcongr
    _ = _ := by ring

/-- **Gaussian Expectation Bridge for Eq. (33) and Eq. (34)**: For any $\sigma_s > 0$, the
bivariate Gaussian expectation of the
product of second-order Taylor approximated pointing losses `approxBeamPointingLossVec` under
$\mathbf{d} \sim \mathcal{N}(\mathbf{0}, \sigma_s^2 I_2)$ equals the polar integral
`approxJointPointingMomentIntegral`. -/
theorem integral_prod_approxBeamPointingLossVec_eq_approxJointPointingMomentIntegral
    {M n_0 : ℕ} (A_0 w : ℝ) {σ_s : ℝ} (hσ : 0 < σ_s)
    (s_vec : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin n_0 → Fin M) :
    ∫ d, (∏ i : Fin n_0, approxBeamPointingLossVec A_0 w (s_vec (m i)) d)
        ∂beamDisplacementMeasure σ_s 0 =
      approxJointPointingMomentIntegral A_0 w σ_s
        (fun i ↦ ‖s_vec i‖) (fun i ↦ vecArg (s_vec i)) m := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun d ↦
    ∏ i : Fin n_0, approxBeamPointingLossVec A_0 w (s_vec (m i)) d
  let C : Fin n_0 → ℝ := fun i ↦
    |A_0| * Real.exp (-2 * ‖s_vec (m i)‖ ^ 2 / w ^ 2) *
      (1 + 4 / w ^ 2 * ‖s_vec (m i)‖ +
        (1 / 2 : ℝ) * (16 / w ^ 4 * ‖s_vec (m i)‖ ^ 2 + 4 / w ^ 2))
  let K : ℝ := ∏ i : Fin n_0, C i
  have hf_cont : Continuous f := by
    dsimp [f]
    simp_rw [approxBeamPointingLossVec_def]
    fun_prop
  have hdom_int : Integrable
      (fun d : EuclideanSpace ℝ (Fin 2) ↦ K * (1 + ‖d‖ ^ 2) ^ n_0)
      (beamDisplacementMeasure σ_s 0) := by
    have hpoly :
        (fun d : EuclideanSpace ℝ (Fin 2) ↦ K * (1 + ‖d‖ ^ 2) ^ n_0) =
          fun d ↦ K * ∑ j ∈ Finset.range (n_0 + 1), (n_0.choose j : ℝ) * ‖d‖ ^ (2 * j) := by
      ext d
      rw [add_comm (1 : ℝ) (‖d‖ ^ 2), add_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ← pow_mul, mul_comm]
    rw [hpoly]
    refine Integrable.const_mul ?_ K
    refine integrable_finsetSum _ fun j _ ↦ ?_
    exact (integrable_norm_pow_beamDisplacementMeasure_zero hσ (2 * j)).const_mul _
  have hf_bound : ∀ d : EuclideanSpace ℝ (Fin 2), ‖f d‖ ≤ ‖K * (1 + ‖d‖ ^ 2) ^ n_0‖ := fun d ↦ by
    have hC_nn : ∀ i : Fin n_0, 0 ≤ C i := fun i ↦ by dsimp [C]; positivity
    have hK_nn : 0 ≤ K := Finset.prod_nonneg fun i _ ↦ hC_nn i
    have hrhs_nn : 0 ≤ K * (1 + ‖d‖ ^ 2) ^ n_0 := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn]
    dsimp [f]
    rw [Finset.abs_prod]
    calc
      ∏ i : Fin n_0, |approxBeamPointingLossVec A_0 w (s_vec (m i)) d|
          ≤ ∏ i : Fin n_0, (C i * (1 + ‖d‖ ^ 2)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
              abs_approxBeamPointingLossVec_le A_0 w (s_vec (m i)) d
      _ = K * (1 + ‖d‖ ^ 2) ^ n_0 := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hf_int : Integrable f (beamDisplacementMeasure σ_s 0) :=
    hdom_int.mono hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall hf_bound)
  rw [integral_beamDisplacementMeasure_zero_eq_polar hσ hf_int,
    approxJointPointingMomentIntegral_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  nth_rw 1 [← polarVec_norm_vecArg (s_vec (m i))]
  rw [approxBeamPointingLossVec_eq_polar]

/-- **Probabilistic Theorem 2** (`\label{theo2}`, Eq. (28)):
For $n_0 \le 4$ and $\sigma_s > 0$, the bivariate Gaussian expectation of the product of $n_0$
second-order Taylor approximated pointing losses under
$\mathbf{d} \sim \mathcal{N}(\mathbf{0}, \sigma_s^2 I_2)$ evaluates in closed form to
$$\frac{A_0^{n_0}}{2\pi} e^{-\sum_{i=1}^{n_0}\frac{2\|\mathbf{s}_{m_i}\|^2}{w^2}}
  \sum_{\nu=0}^{n_0} \mu_{\sigma_s}^{(2\nu)} P_{n_0}^{(2\nu)}(m_1, m_2, \dots, m_{n_0}).$$ -/
theorem integral_prod_approxBeamPointingLossVec_eq_sum {M n_0 : ℕ} (hn0 : n_0 ≤ 4) (A_0 w : ℝ)
    {σ_s : ℝ} (hσ : 0 < σ_s) (s_vec : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin n_0 → Fin M) :
    ∫ d, (∏ i : Fin n_0, approxBeamPointingLossVec A_0 w (s_vec (m i)) d)
        ∂beamDisplacementMeasure σ_s 0 =
      (A_0 ^ n_0 / (2 * π)) * Real.exp (-∑ i : Fin n_0, 2 * ‖s_vec (m i)‖ ^ 2 / w ^ 2) *
        ∑ ν ∈ Finset.range (n_0 + 1),
          rayleighEvenMoment σ_s ν *
            jointMomentPoly w (fun i ↦ ‖s_vec i‖) (fun i ↦ vecArg (s_vec i)) m ν := by
  rw [integral_prod_approxBeamPointingLossVec_eq_approxJointPointingMomentIntegral A_0 w hσ s_vec m,
    approxJointPointingMomentIntegral_eq_sum hn0 A_0 w hσ]

end Papers.arxiv_2303_09151

end

