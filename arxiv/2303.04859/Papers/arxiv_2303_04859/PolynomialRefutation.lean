module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04859.PolynomialPAC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Refutation of High-Probability Theorem 4 (`thm:L2 polynomials`)

Formalizes the standard-Lean-axioms disproof of the published high-probability `(1 - δ)`
generalization bound in Theorem 4 (`thm:L2 polynomials`, `generalhypothesis.tex:32-38`) of
`arXiv:2303.04859v1`:

1. `thm_l2_polynomials_refuted_given_params`: disproves the `(1 - δ)` high-probability bound even
   if the `O(·)` constant `C` and threshold `N₀` are permitted to depend on `(d, k, ε)`, and even
   against arbitrary (possibly non-measurable) Algorithm 3 predictors `gSel` on finitely supported
   realizable distributions.
2. `thm_l2_polynomials_refuted`: disproves the uniform `∃ C ≥ 0, ∃ N₀` form of Theorem 4.
3. `thm_l2_polynomials_literal_standing_nonempty`: proves joint satisfiability (non-vacuity) of all
   standing and local hypotheses of the refuted claim.

## Mechanism of the counterexample

For fixed `d = 2`, `k = 1`, `ε = 1 / 100`, large `n = m ^ 4`, and `δ = exp (-n / 100)`, place mass
`(1 - q) / 2` on `q₀ = (![0, 0], -1)`, mass `(1 - q) / 2` on `q₁ = (![1, 0], 1)`, and small tail
mass `q = 2 δ / n` on the high-leverage point `q₂ = (![M, 0], -1)` with `M = ε / (2 √q) > n + 2`.
The threshold concept `c(x) = 1` on `[1/2, 2]` (else `-1`) achieves `zeroOneLoss D c = 0`, and
`p₀(x) = -1 + 2 x₀` achieves `‖c - p₀‖_{2,D_X}^2 = q (2 M)^2 = ε^2`, so `{c}` is `(ε, 1)`-
approximated. Yet with probability `> δ` (whenever `q₀, q₁, q₂` all appear in the `n`-sample),
the unique slope `a₁` of any Algorithm 3 least-squares linear fit satisfies
`(n₀ n₁ + M^2 n₀ n₂ + (M - 1)^2 n₁ n₂) a₁ = -2 n₁ ((M - 1) n₂ - n₀) < 0`, forcing
`p̂(![1, 0]) < p̂(![0, 0])` and hence `zeroOneLoss D (gSel S) ≥ (1 - q) / 2 > 3 / 8` for every
threshold `θ ∈ [-1, 1]`, strictly exceeding the claimed bound `< 1 / 4`.

## Main declarations

- `Papers.arxiv_2303_04859.thm_l2_polynomials_refuted_given_params`
- `Papers.arxiv_2303_04859.thm_l2_polynomials_refuted`
- `Papers.arxiv_2303_04859.thm_l2_polynomials_literal_standing_nonempty`

## Source correspondence

- `generalhypothesis.tex:32-38` (`thm:L2 polynomials`), `Proofs/proof_thm_L2_polynomials.tex:1-45`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

section CounterexampleHelpers

private lemma mvPolynomial_deg1_eval_line (p : MvPolynomial (Fin 2) ℝ) (hp : p ∈ polyDegLE 2 1)
    (t : ℝ) :
    MvPolynomial.eval ![t, 0] p =
      MvPolynomial.eval ![0, 0] p +
        (MvPolynomial.eval ![1, 0] p - MvPolynomial.eval ![0, 0] p) * t := by
  have hp_deg : p.totalDegree ≤ 1 := mem_polyDegLE_iff.mp hp
  have heval : ∀ x : Fin 2 → ℝ,
      MvPolynomial.eval x p = ∑ m ∈ p.support, p.coeff m * ∏ i : Fin 2, x i ^ (m i) := by
    intro x
    rw [MvPolynomial.eval_eq']
  rw [heval ![t, 0], heval ![0, 0], heval ![1, 0], ← Finset.sum_sub_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_sum : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hp_deg
  have hm_add : m 0 + m 1 ≤ 1 := by
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hm_sum
  have hterm : ∏ i : Fin 2, (![t, 0] : Fin 2 → ℝ) i ^ (m i) =
      ∏ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ^ (m i) +
        (∏ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i ^ (m i) -
          ∏ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ^ (m i)) * t := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases Nat.eq_zero_or_pos (m 1) with hm1 | hm1
    · rw [hm1, pow_zero, mul_one, mul_one, mul_one]
      have hm0 : m 0 = 0 ∨ m 0 = 1 := by omega
      rcases hm0 with h0 | h0 <;> simp [h0]
    · have hm0 : m 0 = 0 := by omega
      have hm1_eq : m 1 = 1 := by omega
      simp [hm0, hm1_eq]
  rw [hterm]
  ring

private lemma normal_eq_of_empSqMinimizer {n : ℕ} (hn : 0 < n) {S : Fin n → (Fin 2 → ℝ) × ℝ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : IsEmpSqMinimizerDeg 1 S p)
    {r : MvPolynomial (Fin 2) ℝ} (hr : r ∈ polyDegLE 2 1) :
    ∑ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 p) * MvPolynomial.eval (S i).1 r = 0 := by
  obtain ⟨hp_deg, hp_min⟩ := isEmpSqMinimizerDeg_iff.mp hp
  let a : ℝ := ∑ i : Fin n, MvPolynomial.eval (S i).1 r ^ 2
  let b : ℝ := -2 * ∑ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 p) *
    MvPolynomial.eval (S i).1 r
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t := fun t ↦ by
    have hq_mem : p + t • r ∈ polyDegLE 2 1 :=
      Submodule.add_mem _ hp_deg (Submodule.smul_mem _ t hr)
    have hle := hp_min (p + t • r) hq_mem
    rw [empiricalSqLoss_def, empiricalSqLoss_def] at hle
    have hsum := le_of_mul_le_mul_left hle (inv_pos.mpr (Nat.cast_pos.mpr hn))
    have hpt : ∀ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 (p + t • r)) ^ 2 =
        ((S i).2 - MvPolynomial.eval (S i).1 p) ^ 2 -
          2 * t * (((S i).2 - MvPolynomial.eval (S i).1 p) * MvPolynomial.eval (S i).1 r) +
          t ^ 2 * MvPolynomial.eval (S i).1 r ^ 2 := fun i ↦ by
      rw [map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    dsimp [a, b]
    linarith
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb0 : b = 0 := by
    by_contra hne
    have hbad := hquad (-b / (2 * (a + 1)))
    have hlt : a * (-b / (2 * (a + 1))) ^ 2 + b * (-b / (2 * (a + 1))) =
        -b ^ 2 * (a + 2) / (4 * (a + 1) ^ 2) := by
      field_simp
      ring
    have hneg : -b ^ 2 * (a + 2) / (4 * (a + 1) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hne]) (by positivity)
    linarith
  dsimp [b] at hb0
  linarith

private lemma one_sub_pow_le_quad {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ n : ℕ, (1 - q) ^ n ≤ 1 - (n : ℝ) * q + ((n : ℝ) ^ 2) * q ^ 2 / 2
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_le_quad hq0 hq1 k
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hmul : (1 - q) ^ (k + 1) ≤ (1 - (k : ℝ) * q + (k : ℝ) ^ 2 * q ^ 2 / 2) * (1 - q) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih h1q
    have hq3 : 0 ≤ (k : ℝ) ^ 2 * q ^ 3 := by positivity
    have hdiff : (1 - ((k : ℝ) + 1) * q + ((k : ℝ) + 1) ^ 2 * q ^ 2 / 2) -
        (1 - (k : ℝ) * q + (k : ℝ) ^ 2 * q ^ 2 / 2) * (1 - q) =
        q ^ 2 / 2 + (k : ℝ) ^ 2 * q ^ 3 / 2 := by ring
    push_cast
    linarith [sq_nonneg q]

private lemma slope_neg_of_hit_three {n : ℕ} {M : ℝ} (hM : (n : ℝ) + 2 < M)
    {S : Fin n → (Fin 2 → ℝ) × ℝ}
    (hS_sub : ∀ i, S i = (![0, 0], -1) ∨ S i = (![1, 0], 1) ∨ S i = (![M, 0], -1))
    (h0 : ∃ i, S i = (![0, 0], -1)) (h1 : ∃ i, S i = (![1, 0], 1))
    (h2 : ∃ i, S i = (![M, 0], -1))
    {p : MvPolynomial (Fin 2) ℝ} (hp : IsEmpSqMinimizerDeg 1 S p) :
    MvPolynomial.eval ![1, 0] p < MvPolynomial.eval ![0, 0] p := by
  classical
  have hn : 0 < n := by
    obtain ⟨i₀, _⟩ := h0
    exact Fin.pos i₀
  let q₀ : (Fin 2 → ℝ) × ℝ := (![0, 0], -1)
  let q₁ : (Fin 2 → ℝ) × ℝ := (![1, 0], 1)
  let q₂ : (Fin 2 → ℝ) × ℝ := (![M, 0], -1)
  have hq01 : q₀ ≠ q₁ := fun h ↦ by
    have := congrArg Prod.snd h
    norm_num [q₀, q₁] at this
  have hq02 : q₀ ≠ q₂ := fun h ↦ by
    have h0 := congrArg (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) h
    simp only [q₀, q₂, Matrix.cons_val_zero] at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq12 : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg Prod.snd h
    norm_num [q₁, q₂] at this
  let I₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ S i = q₀
  let I₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ S i = q₁
  let I₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ S i = q₂
  have hsum_split : ∀ φ : (Fin 2 → ℝ) × ℝ → ℝ,
      ∑ i : Fin n, φ (S i) = (I₀.card : ℝ) * φ q₀ + (I₁.card : ℝ) * φ q₁ +
        (I₂.card : ℝ) * φ q₂ := fun φ ↦ by
    have hdisj01 : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun i hi0 hi1 ↦
      hq01 ((Finset.mem_filter.mp hi0).2.symm.trans (Finset.mem_filter.mp hi1).2)
    have hdisj01_2 : Disjoint (I₀ ∪ I₁) I₂ := Finset.disjoint_left.mpr fun i hi01 hi2 ↦ by
      rcases Finset.mem_union.mp hi01 with hi0 | hi1
      · exact hq02 ((Finset.mem_filter.mp hi0).2.symm.trans (Finset.mem_filter.mp hi2).2)
      · exact hq12 ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    have huniv : Finset.univ = (I₀ ∪ I₁) ∪ I₂ := by
      ext i
      simp only [I₀, I₁, I₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases hS_sub i with hi | hi | hi
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    rw [huniv, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
    have hc0 : ∑ i ∈ I₀, φ (S i) = (I₀.card : ℝ) * φ q₀ := by
      rw [Finset.sum_congr rfl fun i hi ↦ congrArg φ (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    have hc1 : ∑ i ∈ I₁, φ (S i) = (I₁.card : ℝ) * φ q₁ := by
      rw [Finset.sum_congr rfl fun i hi ↦ congrArg φ (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    have hc2 : ∑ i ∈ I₂, φ (S i) = (I₂.card : ℝ) * φ q₂ := by
      rw [Finset.sum_congr rfl fun i hi ↦ congrArg φ (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    rw [hc0, hc1, hc2]
  have h1_mem : (1 : MvPolynomial (Fin 2) ℝ) ∈ polyDegLE 2 1 :=
    mem_polyDegLE_iff.mpr (by rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1)
  have hx0_mem : MvPolynomial.X (0 : Fin 2) ∈ polyDegLE 2 1 :=
    mem_polyDegLE_iff.mpr (MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2)).le
  have heq1 := normal_eq_of_empSqMinimizer hn hp h1_mem
  have heq2 := normal_eq_of_empSqMinimizer hn hp hx0_mem
  let a₀ : ℝ := MvPolynomial.eval ![0, 0] p
  let a₁ : ℝ := MvPolynomial.eval ![1, 0] p - MvPolynomial.eval ![0, 0] p
  have hp_deg : p ∈ polyDegLE 2 1 := (isEmpSqMinimizerDeg_iff.mp hp).1
  have hpM : MvPolynomial.eval ![M, 0] p = a₀ + a₁ * M := mvPolynomial_deg1_eval_line p hp_deg M
  have hp0 : MvPolynomial.eval q₀.1 p = a₀ := rfl
  have hp1 : MvPolynomial.eval q₁.1 p = a₀ + a₁ := by dsimp [q₁, a₀, a₁]; ring
  have hp2 : MvPolynomial.eval q₂.1 p = a₀ + a₁ * M := hpM
  have heq1' : (I₀.card : ℝ) * (-1 - a₀) + (I₁.card : ℝ) * (1 - (a₀ + a₁)) +
      (I₂.card : ℝ) * (-1 - (a₀ + a₁ * M)) = 0 := by
    have hs := hsum_split fun q : (Fin 2 → ℝ) × ℝ ↦
      (q.2 - MvPolynomial.eval q.1 p) * MvPolynomial.eval q.1 (1 : MvPolynomial (Fin 2) ℝ)
    simp only [map_one, mul_one] at heq1 hs
    rw [heq1] at hs
    dsimp [q₀, q₁, q₂] at hs ⊢
    rw [hp0, hp1, hp2] at hs
    exact hs.symm
  have heq2' : (I₁.card : ℝ) * (1 - (a₀ + a₁)) +
      (I₂.card : ℝ) * ((-1 - (a₀ + a₁ * M)) * M) = 0 := by
    have hs := hsum_split fun q : (Fin 2 → ℝ) × ℝ ↦
      (q.2 - MvPolynomial.eval q.1 p) * MvPolynomial.eval q.1 (MvPolynomial.X (0 : Fin 2))
    simp only [MvPolynomial.eval_X] at heq2 hs
    rw [heq2] at hs
    dsimp [q₀, q₁, q₂] at hs ⊢
    rw [hp0, hp1, hp2] at hs
    simp only [mul_zero, mul_one, zero_add] at hs
    exact hs.symm
  let n₀ : ℝ := I₀.card
  let n₁ : ℝ := I₁.card
  let n₂ : ℝ := I₂.card
  have hn₀_ge : (1 : ℝ) ≤ n₀ := by
    obtain ⟨i₀, hi₀⟩ := h0
    have hcard : 1 ≤ I₀.card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    dsimp [n₀]; exact_mod_cast hcard
  have hn₁_ge : (1 : ℝ) ≤ n₁ := by
    obtain ⟨i₁, hi₁⟩ := h1
    have hcard : 1 ≤ I₁.card :=
      Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
    dsimp [n₁]; exact_mod_cast hcard
  have hn₂_ge : (1 : ℝ) ≤ n₂ := by
    obtain ⟨i₂, hi₂⟩ := h2
    have hcard : 1 ≤ I₂.card :=
      Finset.card_pos.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩⟩
    dsimp [n₂]; exact_mod_cast hcard
  have hn₀_le : n₀ ≤ n := by
    have hcard : I₀.card ≤ n := by
      simpa using Finset.card_le_univ I₀
    dsimp [n₀]; exact_mod_cast hcard
  have hcomb : (n₀ + n₁ + n₂) * (n₁ * (1 - (a₀ + a₁)) + n₂ * ((-1 - (a₀ + a₁ * M)) * M)) -
      (n₁ + M * n₂) * (n₀ * (-1 - a₀) + n₁ * (1 - (a₀ + a₁)) + n₂ * (-1 - (a₀ + a₁ * M))) =
      0 := by
    rw [heq2', heq1', mul_zero, mul_zero, sub_zero]
  have halg : (n₀ * n₁ + M ^ 2 * n₀ * n₂ + (M - 1) ^ 2 * n₁ * n₂) * a₁ =
      -2 * n₁ * ((M - 1) * n₂ - n₀) := by
    linear_combination -hcomb
  have hcoeff_pos : 0 < n₀ * n₁ + M ^ 2 * n₀ * n₂ + (M - 1) ^ 2 * n₁ * n₂ := by
    have h1 : 0 < n₀ * n₁ := by nlinarith
    have h2 : 0 ≤ M ^ 2 * n₀ * n₂ :=
      mul_nonneg (mul_nonneg (sq_nonneg M) (by linarith)) (by linarith)
    have h3 : 0 ≤ (M - 1) ^ 2 * n₁ * n₂ :=
      mul_nonneg (mul_nonneg (sq_nonneg (M - 1)) (by linarith)) (by linarith)
    linarith
  have hrhs_neg : -2 * n₁ * ((M - 1) * n₂ - n₀) < 0 := by
    have hMn : (M - 1) * n₂ - n₀ > 0 := by nlinarith
    nlinarith
  have ha₁_neg : a₁ < 0 := by nlinarith
  dsimp [a₁] at ha₁_neg
  linarith

private def threePtQ₀ : (Fin 2 → ℝ) × ℝ := (![0, 0], -1)
private def threePtQ₁ : (Fin 2 → ℝ) × ℝ := (![1, 0], 1)
private def threePtQ₂ (M : ℝ) : (Fin 2 → ℝ) × ℝ := (![M, 0], -1)

private def threePtMeas (q M : ℝ) : Measure ((Fin 2 → ℝ) × ℝ) :=
  ENNReal.ofReal ((1 - q) / 2) • Measure.dirac threePtQ₀ +
    ENNReal.ofReal ((1 - q) / 2) • Measure.dirac threePtQ₁ +
    ENNReal.ofReal q • Measure.dirac (threePtQ₂ M)

private lemma zeroOneLoss_threePt_ge {q : ℝ} (hq1 : q ≤ 1) (M : ℝ)
    (g : (Fin 2 → ℝ) → ℝ)
    (hmon : g ![1, 0] = 1 → g ![0, 0] = 1) :
    (1 - q) / 2 ≤ zeroOneLoss (threePtMeas q M) g := by
  let E : Set ((Fin 2 → ℝ) × ℝ) := {p | p.2 ≠ g p.1}
  have hw0_nn : 0 ≤ (1 - q) / 2 := by linarith
  have hw0_top : ENNReal.ofReal ((1 - q) / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsingle : ∀ r : (Fin 2 → ℝ) × ℝ, r ∈ E →
      ENNReal.ofReal ((1 - q) / 2) ≤ ENNReal.ofReal ((1 - q) / 2) * (Measure.dirac r) E :=
    fun r hr ↦ by rw [Measure.dirac_apply_of_mem hr, mul_one]
  have hzero_le : ENNReal.ofReal ((1 - q) / 2) ≤ threePtMeas q M E := by
    by_cases hg1 : g ![1, 0] = 1
    · have hq0E : threePtQ₀ ∈ E := by
        dsimp [E, threePtQ₀]; rw [hmon hg1]; norm_num
      have h1 : ENNReal.ofReal ((1 - q) / 2) * Measure.dirac threePtQ₀ E ≤
          threePtMeas q M E := by
        dsimp [threePtMeas]
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact le_add_right (le_add_right le_rfl)
      exact (hsingle threePtQ₀ hq0E).trans h1
    · have hq1E : threePtQ₁ ∈ E := by
        dsimp [E, threePtQ₁]; exact Ne.symm hg1
      have h1 : ENNReal.ofReal ((1 - q) / 2) * Measure.dirac threePtQ₁ E ≤
          threePtMeas q M E := by
        dsimp [threePtMeas]
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact le_add_right (le_add_left le_rfl)
      exact (hsingle threePtQ₁ hq1E).trans h1
  have hD_top : threePtMeas q M E ≠ ⊤ := by
    dsimp [threePtMeas]
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top hw0_top (measure_ne_top _ _)
    · exact ENNReal.mul_ne_top hw0_top (measure_ne_top _ _)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [zeroOneLoss_def, Measure.real_def]
  have htoReal := ENNReal.toReal_mono hD_top hzero_le
  rwa [ENNReal.toReal_ofReal hw0_nn] at htoReal

end CounterexampleHelpers

section Refutation

private lemma threePt_isProb_and_bool {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M : ℝ) :
    IsProbabilityMeasure (threePtMeas q M) ∧ IsBoolLabel (threePtMeas q M) := by
  have hw0_nn : 0 ≤ (1 - q) / 2 := by linarith
  refine ⟨⟨?_⟩, ?_⟩
  · dsimp [threePtMeas]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hw0_nn hw0_nn, ← ENNReal.ofReal_add (by linarith) hq0]
    norm_num [sub_add_cancel]
  · rw [isBoolLabel_iff, ae_iff]
    have hs : MeasurableSet {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} :=
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)).compl
    have hq₀ : threePtQ₀ ∉ {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} := by
      simp [threePtQ₀]
    have hq₁ : threePtQ₁ ∉ {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} := by
      simp [threePtQ₁]
    have hq₂ : threePtQ₂ M ∉ {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} := by
      simp [threePtQ₂]
    dsimp [threePtMeas]
    rw [add_apply, add_apply, smul_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem hq₀, Set.indicator_of_notMem hq₁, Set.indicator_of_notMem hq₂]
    simp

private lemma threePt_map_fst {q : ℝ} (M : ℝ) :
    (threePtMeas q M).map Prod.fst =
      ENNReal.ofReal ((1 - q) / 2) • Measure.dirac (![0, 0] : Fin 2 → ℝ) +
        ENNReal.ofReal ((1 - q) / 2) • Measure.dirac (![1, 0] : Fin 2 → ℝ) +
        ENNReal.ofReal q • Measure.dirac (![M, 0] : Fin 2 → ℝ) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  dsimp [threePtMeas, threePtQ₀, threePtQ₁, threePtQ₂]
  rw [add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, add_apply, add_apply, smul_apply,
    smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ (measurable_fst hs),
    Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  rfl

private lemma threePt_integrable {q : ℝ} (M : ℝ) {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    Integrable f
      (ENNReal.ofReal ((1 - q) / 2) • Measure.dirac (![0, 0] : Fin 2 → ℝ) +
        ENNReal.ofReal ((1 - q) / 2) • Measure.dirac (![1, 0] : Fin 2 → ℝ) +
        ENNReal.ofReal q • Measure.dirac (![M, 0] : Fin 2 → ℝ)) := by
  have hi0 := (integrable_dirac' (a := (![0, 0] : Fin 2 → ℝ)) hf.stronglyMeasurable
    (by simp)).smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal ((1 - q) / 2))
  have hi1 := (integrable_dirac' (a := (![1, 0] : Fin 2 → ℝ)) hf.stronglyMeasurable
    (by simp)).smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal ((1 - q) / 2))
  have hi2 := (integrable_dirac' (a := (![M, 0] : Fin 2 → ℝ)) hf.stronglyMeasurable
    (by simp)).smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal q)
  exact (hi0.add_measure hi1).add_measure hi2

private lemma hit_three_prob_gt {n : ℕ} (hn : 1000 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 4)
    {M : ℝ} (hM : 2 < M) {δ : ℝ} (hδ_eq : δ = Real.exp (-(n : ℝ) / 100))
    (hq_eq : q = 2 * δ / n) :
    have : IsProbabilityMeasure (threePtMeas q M) :=
      (threePt_isProb_and_bool hq0.le (by linarith) M).1
    (Measure.pi fun _ : Fin n ↦ threePtMeas q M).real
      ({S | (∀ i, S i = threePtQ₀ ∨ S i = threePtQ₁ ∨ S i = threePtQ₂ M) ∧
        (∃ i, S i = threePtQ₀) ∧ (∃ i, S i = threePtQ₁) ∧ (∃ i, S i = threePtQ₂ M)}ᶜ) <
      1 - δ := by
  intro hDprob
  let q₀ := threePtQ₀
  let q₁ := threePtQ₁
  let q₂ := threePtQ₂ M
  let D := threePtMeas q M
  let Pn : Measure (Fin n → (Fin 2 → ℝ) × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have : IsProbabilityMeasure D := hDprob
  let Ball : Set (Fin n → (Fin 2 → ℝ) × ℝ) := {S | ∀ i, S i = q₀ ∨ S i = q₁ ∨ S i = q₂}
  let B₀ : Set (Fin n → (Fin 2 → ℝ) × ℝ) := {S | ∀ i, S i ≠ q₀}
  let B₁ : Set (Fin n → (Fin 2 → ℝ) × ℝ) := {S | ∀ i, S i ≠ q₁}
  let B₂ : Set (Fin n → (Fin 2 → ℝ) × ℝ) := {S | ∀ i, S i ≠ q₂}
  have hsub : {S | (∀ i, S i = q₀ ∨ S i = q₁ ∨ S i = q₂) ∧
      (∃ i, S i = q₀) ∧ (∃ i, S i = q₁) ∧ (∃ i, S i = q₂)}ᶜ ⊆ Ballᶜ ∪ B₀ ∪ B₁ ∪ B₂ := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_exists] at hS
    by_cases h1 : ∀ i, S i = q₀ ∨ S i = q₁ ∨ S i = q₂
    · by_cases h2 : ∃ i, S i = q₀
      · obtain ⟨i₀, hi₀⟩ := h2
        by_cases h3 : ∃ i, S i = q₁
        · obtain ⟨i₁, hi₁⟩ := h3
          have h4 := hS h1 ⟨i₀, hi₀⟩ ⟨i₁, hi₁⟩
          exact Or.inr h4
        · push Not at h3
          exact Or.inl (Or.inr h3)
      · push Not at h2
        exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inl (Or.inl h1))
  have hBall_null : Pn Ballᶜ = 0 := by
    have heq : Ballᶜ = ⋃ i : Fin n, {S : Fin n → (Fin 2 → ℝ) × ℝ |
        S i ∈ ({q₀, q₁, q₂} : Set ((Fin 2 → ℝ) × ℝ))ᶜ} := by
      ext S
      simp [Ball]
    rw [heq]
    refine measure_iUnion_null fun i ↦ ?_
    have hpre : {S : Fin n → (Fin 2 → ℝ) × ℝ |
        S i ∈ ({q₀, q₁, q₂} : Set ((Fin 2 → ℝ) × ℝ))ᶜ} =
        (fun S : Fin n → (Fin 2 → ℝ) × ℝ ↦ S i) ⁻¹'
          ({q₀, q₁, q₂} : Set ((Fin 2 → ℝ) × ℝ))ᶜ := rfl
    have hms : MeasurableSet ({q₀, q₁, q₂} : Set ((Fin 2 → ℝ) × ℝ))ᶜ :=
      ((measurableSet_singleton q₀).union
        ((measurableSet_singleton q₁).union (measurableSet_singleton q₂))).compl
    rw [hpre, (measurePreserving_eval (fun _ : Fin n ↦ D) i).measure_preimage hms.nullMeasurableSet]
    have hq0m : q₀ ∉ ({q₀, q₁, q₂} : Set ((Fin 2 → ℝ) × ℝ))ᶜ := by simp
    have hq1m : q₁ ∉ ({q₀, q₁, q₂} : Set ((Fin 2 → ℝ) × ℝ))ᶜ := by simp
    have hq2m : q₂ ∉ ({q₀, q₁, q₂} : Set ((Fin 2 → ℝ) × ℝ))ᶜ := by simp
    dsimp [D, threePtMeas]
    rw [add_apply, add_apply, smul_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hms,
      Set.indicator_of_notMem hq0m, Set.indicator_of_notMem hq1m, Set.indicator_of_notMem hq2m]
    simp
  have hBall_real : Pn.real Ballᶜ = 0 := by rw [measureReal_def, hBall_null, ENNReal.toReal_zero]
  have hq01 : q₀ ≠ q₁ := fun h ↦ by
    have := congrArg Prod.snd h; norm_num [q₀, q₁, threePtQ₀, threePtQ₁] at this
  have hq02 : q₀ ≠ q₂ := fun h ↦ by
    have h0 := congrArg (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) h
    simp only [q₀, q₂, threePtQ₀, threePtQ₂, Matrix.cons_val_zero] at h0; linarith
  have hq12 : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg Prod.snd h; norm_num [q₁, q₂, threePtQ₁, threePtQ₂] at this
  have hB0_prob : Pn.real B₀ ≤ (3 / 4 : ℝ) ^ n := by
    have hpi : B₀ = Set.pi Set.univ (fun _ : Fin n ↦ ({q₀}ᶜ : Set _)) := by
      ext S; simp [B₀]
    rw [measureReal_def, hpi, Measure.pi_pi]
    have hm0 : MeasurableSet ({q₀}ᶜ : Set ((Fin 2 → ℝ) × ℝ)) := (measurableSet_singleton q₀).compl
    have hD0 : D ({q₀}ᶜ) = ENNReal.ofReal ((1 + q) / 2) := by
      dsimp [D, threePtMeas]
      have h00 : threePtQ₀ ∉ ({q₀}ᶜ : Set _) := by simp [q₀]
      have h01 : threePtQ₁ ∈ ({q₀}ᶜ : Set _) := by simpa [q₀, q₁] using hq01.symm
      have h02 : threePtQ₂ M ∈ ({q₀}ᶜ : Set _) := by simpa [q₀, q₂] using hq02.symm
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Measure.dirac_apply' _ hm0, Set.indicator_of_notMem h00,
        Measure.dirac_apply_of_mem h01, Measure.dirac_apply_of_mem h02, mul_zero, mul_one, mul_one,
        zero_add, ← ENNReal.ofReal_add (by linarith) hq0.le]
      ring_nf
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hD0,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 + q) / 2)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have hB1_prob : Pn.real B₁ ≤ (3 / 4 : ℝ) ^ n := by
    have hpi : B₁ = Set.pi Set.univ (fun _ : Fin n ↦ ({q₁}ᶜ : Set _)) := by
      ext S; simp [B₁]
    rw [measureReal_def, hpi, Measure.pi_pi]
    have hm1 : MeasurableSet ({q₁}ᶜ : Set ((Fin 2 → ℝ) × ℝ)) := (measurableSet_singleton q₁).compl
    have hD1 : D ({q₁}ᶜ) = ENNReal.ofReal ((1 + q) / 2) := by
      dsimp [D, threePtMeas]
      have h10 : threePtQ₀ ∈ ({q₁}ᶜ : Set _) := by simpa [q₀, q₁] using hq01
      have h11 : threePtQ₁ ∉ ({q₁}ᶜ : Set _) := by simp [q₁]
      have h12 : threePtQ₂ M ∈ ({q₁}ᶜ : Set _) := by simpa [q₁, q₂] using hq12.symm
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Measure.dirac_apply_of_mem h10, Measure.dirac_apply' _ hm1,
        Set.indicator_of_notMem h11, Measure.dirac_apply_of_mem h12, mul_zero, mul_one, mul_one,
        add_zero, ← ENNReal.ofReal_add (by linarith) hq0.le]
      ring_nf
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hD1,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 + q) / 2)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have hB2_prob : Pn.real B₂ = (1 - q) ^ n := by
    have hpi : B₂ = Set.pi Set.univ (fun _ : Fin n ↦ ({q₂}ᶜ : Set _)) := by
      ext S; simp [B₂]
    rw [measureReal_def, hpi, Measure.pi_pi]
    have hm2 : MeasurableSet ({q₂}ᶜ : Set ((Fin 2 → ℝ) × ℝ)) := (measurableSet_singleton q₂).compl
    have hD2 : D ({q₂}ᶜ) = ENNReal.ofReal (1 - q) := by
      dsimp [D, threePtMeas]
      have h20 : threePtQ₀ ∈ ({q₂}ᶜ : Set _) := by simpa [q₀, q₂] using hq02
      have h21 : threePtQ₁ ∈ ({q₂}ᶜ : Set _) := by simpa [q₁, q₂] using hq12
      have h22 : threePtQ₂ M ∉ ({q₂}ᶜ : Set _) := by simp [q₂]
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Measure.dirac_apply_of_mem h20, Measure.dirac_apply_of_mem h21,
        Measure.dirac_apply' _ hm2, Set.indicator_of_notMem h22, mul_zero, mul_one,
        add_zero, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hD2,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - q)]
  have hunion : Pn.real
      ({S | (∀ i, S i = q₀ ∨ S i = q₁ ∨ S i = q₂) ∧
        (∃ i, S i = q₀) ∧ (∃ i, S i = q₁) ∧ (∃ i, S i = q₂)}ᶜ) ≤
      2 * (3 / 4 : ℝ) ^ n + (1 - q) ^ n := by
    have h1 := measureReal_mono (μ := Pn) hsub
    have h2 := measureReal_union_le (μ := Pn) (Ballᶜ ∪ B₀ ∪ B₁) B₂
    have h3 := measureReal_union_le (μ := Pn) (Ballᶜ ∪ B₀) B₁
    have h4 := measureReal_union_le (μ := Pn) Ballᶜ B₀
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1q_bound : (1 - q) ^ n ≤ 1 - 2 * δ + 2 * δ ^ 2 := by
    have hquad := one_sub_pow_le_quad hq0.le (by linarith) n
    have hnq : (n : ℝ) * q = 2 * δ := by rw [hq_eq]; field_simp [hn_pos.ne']
    have hsq : ((n : ℝ) ^ 2) * q ^ 2 / 2 = 2 * δ ^ 2 := by
      rw [hq_eq]; field_simp [hn_pos.ne']
    linarith
  have hδ_le_tenth : δ ≤ 1 / 10 := by
    rw [hδ_eq]
    have hexp_ge : (10 : ℝ) ≤ Real.exp ((n : ℝ) / 100) := by
      have h10_div : (10 : ℝ) ≤ (n : ℝ) / 100 := by
        have : (1000 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hx : 1 + (n : ℝ) / 100 ≤ Real.exp ((n : ℝ) / 100) := by
        linarith [Real.add_one_lt_exp (show ((n : ℝ) / 100) ≠ 0 by positivity)]
      linarith
    rw [show -(n : ℝ) / 100 = -((n : ℝ) / 100) by ring, Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hexp_ge
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact Real.exp_pos _
  have h34_bound : 2 * (3 / 4 : ℝ) ^ n < (1 / 2 : ℝ) * δ := by
    have hlt := Real.add_one_lt_exp (show (-1 / 100 : ℝ) ≠ 0 by norm_num)
    have hexp1 : Real.exp (1 / 100 : ℝ) < 100 / 99 := by
      have h99 : (99 / 100 : ℝ) < (Real.exp (1 / 100 : ℝ))⁻¹ := by
        rw [← Real.exp_neg, show -(1 / 100 : ℝ) = -1 / 100 by ring]
        linarith
      have hexp_pos : 0 < Real.exp (1 / 100 : ℝ) := Real.exp_pos _
      rw [lt_inv_comm₀ (by norm_num) hexp_pos] at h99
      linarith
    have hexp_n : Real.exp ((n : ℝ) / 100) < (100 / 99 : ℝ) ^ n := by
      rw [show (n : ℝ) / 100 = (n : ℝ) * (1 / 100 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by omega)
    have hpow_gt : (4 : ℝ) < (33 / 25 : ℝ) ^ n := by
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 8 / 25) n
      have h33 : (1 + (8 / 25 : ℝ)) ^ n = (33 / 25 : ℝ) ^ n := by norm_num
      have hn_r : (1000 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hcomb : (4 : ℝ) * Real.exp ((n : ℝ) / 100) < (4 / 3 : ℝ) ^ n := by
      have hprod : (33 / 25 : ℝ) ^ n * (100 / 99 : ℝ) ^ n = (4 / 3 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      have hpow_pos : (0 : ℝ) < (100 / 99 : ℝ) ^ n := by positivity
      calc (4 : ℝ) * Real.exp ((n : ℝ) / 100)
          < 4 * (100 / 99 : ℝ) ^ n := mul_lt_mul_of_pos_left hexp_n (by norm_num)
        _ < (33 / 25 : ℝ) ^ n * (100 / 99 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right hpow_gt hpow_pos
        _ = (4 / 3 : ℝ) ^ n := hprod
    have hinv_le : 2 * (3 / 4 : ℝ) ^ n < (1 / 2 : ℝ) * Real.exp (-(n : ℝ) / 100) := by
      rw [show -(n : ℝ) / 100 = -((n : ℝ) / 100) by ring, Real.exp_neg,
        show (3 / 4 : ℝ) ^ n = ((4 / 3 : ℝ) ^ n)⁻¹ by rw [← inv_pow]; norm_num]
      have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 4 * Real.exp ((n : ℝ) / 100)) hcomb
      rw [mul_inv_rev] at hinv
      nlinarith
    rwa [← hδ_eq] at hinv_le
  have h2delta : 2 * δ ^ 2 ≤ (1 / 5 : ℝ) * δ := by nlinarith
  linarith

/-- Strong disproof of `thm:L2 polynomials` (`generalhypothesis.tex:32-38`): even if the
`O(·)` constant `C` and threshold `N₀` are permitted to depend on `(d, k, ε)` and even against
arbitrary (non-measurable) Algorithm 3 predictors, the published `(1 - δ)` high-probability bound
fails on compactly supported realizable distributions. -/
theorem thm_l2_polynomials_refuted_given_params :
    ¬ (∀ {d k : ℕ}, 2 ≤ d → 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → d ^ (k + 1) ≤ n →
        ∀ (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
        ∀ {𝒞 : Set ((Fin d → ℝ) → ℝ)}, 𝒞.Nonempty →
          (∀ c ∈ 𝒞, IsBoolFunc c ∧ Measurable c) →
          IsPolyApproxClass (D.map Prod.fst) ε k 𝒞 →
          (∀ c ∈ 𝒞, ∀ p ∈ polyDegLE d k,
            Integrable (fun x ↦ (c x - MvPolynomial.eval x p) ^ 2) (D.map Prod.fst)) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
        ∃ gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ,
          (∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2PolyOutput k S (gSel S)) ∧
          1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S |
            zeroOneLoss D (gSel S) ≤
              2 * polyApproxOpt D 𝒞 + 3 * ε +
                C * √((2 * (d : ℝ) ^ (k + 1) / n) *
                  Real.log (Real.exp 1 * n / (d : ℝ) ^ (k + 1))) +
                √(Real.log (1 / δ) / (2 * n))}) := by
  intro hthm
  obtain ⟨C, hC0, N₀, hbound⟩ :=
    hthm (d := 2) (k := 1) le_rfl le_rfl (ε := 1 / 100) (by norm_num) (by norm_num)
  let m : ℕ := max N₀ (max 200 (Nat.ceil (100 * C) + 1))
  let n : ℕ := m ^ 4
  have hm_ge_200 : 200 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_ge_C : Nat.ceil (100 * C) + 1 ≤ m :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hn_ge_N₀ : N₀ ≤ n := by
    have hm_ge_N₀ : N₀ ≤ m := le_max_left _ _
    have hm_le_n : m ≤ n := Nat.le_self_pow (by omega) m
    exact hm_ge_N₀.trans hm_le_n
  have hm_r_ge : (200 : ℝ) ≤ m := by exact_mod_cast hm_ge_200
  have hn_ge_1000 : 1000 ≤ n := by
    dsimp [n]
    have : 200 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm_ge_200 4
    omega
  have hn_ge_4 : 2 ^ (1 + 1) ≤ n := by omega
  let ε : ℝ := 1 / 100
  let δ : ℝ := Real.exp (-(n : ℝ) / 100)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]
    have hexp_ge : (2 : ℝ) ≤ Real.exp ((n : ℝ) / 100) := by
      have hn_r : (1000 : ℝ) ≤ n := by exact_mod_cast hn_ge_1000
      linarith [Real.add_one_lt_exp (show ((n : ℝ) / 100) ≠ 0 by positivity)]
    rw [show -(n : ℝ) / 100 = -((n : ℝ) / 100) by ring, Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hexp_ge
  let q : ℝ := 2 * δ / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hexp_pow4 : ((n : ℝ) / 100) ^ 4 / 24 ≤ Real.exp ((n : ℝ) / 100) := by
    have := Real.pow_div_factorial_le_exp ((n : ℝ) / 100) (by positivity) 4
    simpa [Nat.factorial] using this
  have hn_ge_1e9 : (10 ^ 9 : ℝ) ≤ n := by
    have hn_eq : (n : ℝ) = (m : ℝ) ^ 4 := by dsimp [n]; push_cast; rfl
    rw [hn_eq]
    calc (10 ^ 9 : ℝ) ≤ (200 : ℝ) ^ 4 := by norm_num
      _ ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hm_r_ge 4
  have hM_den_lt : 80000 * ((n : ℝ) + 2) ^ 2 < (n : ℝ) * Real.exp ((n : ℝ) / 100) := by
    have hpoly : 80000 * ((n : ℝ) + 2) ^ 2 < (n : ℝ) * (((n : ℝ) / 100) ^ 4 / 24) := by
      have h_eq : (n : ℝ) * (((n : ℝ) / 100) ^ 4 / 24) = (n : ℝ) ^ 5 / (24 * 10 ^ 8) := by ring
      rw [h_eq, lt_div_iff₀ (by norm_num)]
      have h_lhs : 24 * 10 ^ 8 * (80000 * ((n : ℝ) + 2) ^ 2) ≤ 768 * 10 ^ 12 * (n : ℝ) ^ 2 := by
        nlinarith
      have h_rhs : 768 * 10 ^ 12 * (n : ℝ) ^ 2 < (n : ℝ) ^ 3 * (n : ℝ) ^ 2 := by
        have hn3 : 768 * 10 ^ 12 < (n : ℝ) ^ 3 := by
          have : (10 ^ 9 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_ge_1e9 3
          linarith
        nlinarith [sq_nonneg (n : ℝ)]
      nlinarith [show (n : ℝ) ^ 3 * (n : ℝ) ^ 2 = (n : ℝ) ^ 5 by ring]
    exact hpoly.trans_le (mul_le_mul_of_nonneg_left hexp_pow4 hn_pos.le)
  let M : ℝ := ε / (2 * √q)
  have hM_gt : (n : ℝ) + 2 < M := by
    have hq_lt : 4 * ((n : ℝ) + 2) ^ 2 * q < ε ^ 2 := by
      dsimp [q, ε, δ]
      rw [show -(n : ℝ) / 100 = -((n : ℝ) / 100) by ring, Real.exp_neg]
      rw [show 4 * ((n : ℝ) + 2) ^ 2 * (2 * (Real.exp ((n : ℝ) / 100))⁻¹ / n) =
        (8 * ((n : ℝ) + 2) ^ 2) / (n * Real.exp ((n : ℝ) / 100)) by ring]
      rw [div_lt_iff₀ (mul_pos hn_pos (Real.exp_pos _))]
      linarith
    have h_lhs : (2 * ((n : ℝ) + 2) * √q) ^ 2 = 4 * ((n : ℝ) + 2) ^ 2 * q := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
    have h_sqrt_lt : 2 * ((n : ℝ) + 2) * √q < ε :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num [ε]) (by rw [h_lhs]; exact hq_lt)
    dsimp [M]
    rw [lt_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hq_pos))]
    linarith
  have hq_le_fourth : q ≤ 1 / 4 := by
    have hq_lt_sq : 4 * ((n : ℝ) + 2) ^ 2 * q < (1 / 100 : ℝ) ^ 2 := by
      have h_lhs : (2 * ((n : ℝ) + 2) * √q) ^ 2 = 4 * ((n : ℝ) + 2) ^ 2 * q := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
      have h_lt : 2 * ((n : ℝ) + 2) * √q < ε := by
        dsimp [M] at hM_gt
        rw [lt_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hq_pos))] at hM_gt
        linarith
      have h_sq := pow_lt_pow_left₀ h_lt (by positivity) (by norm_num : 2 ≠ 0)
      simpa [ε, h_lhs] using h_sq
    nlinarith
  let q₀ := threePtQ₀
  let q₁ := threePtQ₁
  let q₂ := threePtQ₂ M
  let D := threePtMeas q M
  have hD_pb := threePt_isProb_and_bool hq_pos.le (by linarith) M
  have : IsProbabilityMeasure D := hD_pb.1
  have hD_bool : IsBoolLabel D := hD_pb.2
  let c : (Fin 2 → ℝ) → ℝ := fun x ↦ if (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 then 1 else -1
  have hc_bool : IsBoolFunc c := isBoolFunc_iff.mpr fun x ↦ by dsimp [c]; split_ifs <;> simp
  have hc_meas : Measurable c :=
    Measurable.ite
      ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const))
      measurable_const measurable_const
  let pApprox : MvPolynomial (Fin 2) ℝ :=
    (-1 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) + (2 : ℝ) • MvPolynomial.X 0
  have hpApprox_deg : pApprox ∈ polyDegLE 2 1 := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ (-1) (mem_polyDegLE_iff.mpr ?_))
      (Submodule.smul_mem _ 2 (mem_polyDegLE_iff.mpr ?_))
    · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
    · exact (MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2)).trans_le (by omega)
  have hmap_fst : D.map Prod.fst =
      ENNReal.ofReal ((1 - q) / 2) • Measure.dirac (![0, 0] : Fin 2 → ℝ) +
        ENNReal.ofReal ((1 - q) / 2) • Measure.dirac (![1, 0] : Fin 2 → ℝ) +
        ENNReal.ofReal q • Measure.dirac (![M, 0] : Fin 2 → ℝ) := threePt_map_fst M
  have hc_L2 : ∫ x : Fin 2 → ℝ, (c x - MvPolynomial.eval x pApprox) ^ 2 ∂(D.map Prod.fst) ≤
      ε ^ 2 := by
    let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ (c x - MvPolynomial.eval x pApprox) ^ 2
    have hφ_meas : Measurable φ := (hc_meas.sub (measurable_mvPolynomial_eval pApprox)).pow_const 2
    have hi0 := (integrable_dirac' (a := (![0, 0] : Fin 2 → ℝ)) hφ_meas.stronglyMeasurable
      (by simp)).smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal ((1 - q) / 2))
    have hi1 := (integrable_dirac' (a := (![1, 0] : Fin 2 → ℝ)) hφ_meas.stronglyMeasurable
      (by simp)).smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal ((1 - q) / 2))
    have hi2 := (integrable_dirac' (a := (![M, 0] : Fin 2 → ℝ)) hφ_meas.stronglyMeasurable
      (by simp)).smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal q)
    rw [hmap_fst]
    change ∫ x : Fin 2 → ℝ, φ x ∂_ ≤ ε ^ 2
    rw [integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1,
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac' φ _ hφ_meas.stronglyMeasurable,
      integral_dirac' φ _ hφ_meas.stronglyMeasurable,
      integral_dirac' φ _ hφ_meas.stronglyMeasurable]
    have hφ0 : φ ![0, 0] = 0 := by
      dsimp [φ, c, pApprox]
      simp only [Matrix.cons_val_zero, map_add, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, map_one, MvPolynomial.eval_X]
      split_ifs <;> norm_num at *
    have hφ1 : φ ![1, 0] = 0 := by
      dsimp [φ, c, pApprox]
      simp only [Matrix.cons_val_zero, map_add, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, map_one, MvPolynomial.eval_X]
      split_ifs <;> norm_num at *
    have hφ2 : φ ![M, 0] = 4 * M ^ 2 := by
      have hcM : c ![M, 0] = -1 :=
        ite_eq_right_iff.mpr fun h ↦ by simp only [Matrix.cons_val_zero] at h; linarith
      dsimp [φ, pApprox]
      rw [hcM]
      simp only [map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_one,
        MvPolynomial.eval_X, Matrix.cons_val_zero]
      ring
    rw [hφ0, hφ1, hφ2, ENNReal.toReal_ofReal hq_pos.le]
    have heq_M : q * (4 * M ^ 2) = ε ^ 2 := by
      dsimp [M]
      have hsq_pos : (√q) ^ 2 = q := Real.sq_sqrt hq_pos.le
      field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hq_pos).ne']
      rw [hsq_pos]; ring
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact heq_M.le
  have hint_all : ∀ c' ∈ ({c} : Set ((Fin 2 → ℝ) → ℝ)), ∀ p ∈ polyDegLE 2 1,
      Integrable (fun x ↦ (c' x - MvPolynomial.eval x p) ^ 2) (D.map Prod.fst) := by
    rintro _ rfl p _
    rw [hmap_fst]
    exact threePt_integrable M ((hc_meas.sub (measurable_mvPolynomial_eval p)).pow_const 2)
  have hpoly_approx : IsPolyApproxClass (D.map Prod.fst) ε 1 {c} := by
    rw [isPolyApproxClass_def]
    exact ⟨fun _ hc ↦ hc ▸ ⟨hc_bool, hc_meas⟩,
      fun _ hc ↦ hc ▸ ⟨pApprox, hpApprox_deg, hint_all c rfl pApprox hpApprox_deg, hc_L2⟩⟩
  obtain ⟨gSel, hgAlg, hgProb⟩ :=
    hbound hn_ge_N₀ hn_ge_4 D hD_bool (Set.singleton_nonempty c)
      (fun _ hc ↦ hc ▸ ⟨hc_bool, hc_meas⟩) hpoly_approx hint_all hδ_pos hδ_le_half
  have hloss_c0 : zeroOneLoss D c = 0 := by
    have hE0 : q₀ ∉ {p : (Fin 2 → ℝ) × ℝ | p.2 ≠ c p.1} := by simp [q₀, threePtQ₀, c]
    have hE1 : q₁ ∉ {p : (Fin 2 → ℝ) × ℝ | p.2 ≠ c p.1} := by
      simp [q₁, threePtQ₁, c]; norm_num
    have hE2 : q₂ ∉ {p : (Fin 2 → ℝ) × ℝ | p.2 ≠ c p.1} := by
      have hcM : c ![M, 0] = -1 :=
        ite_eq_right_iff.mpr fun h ↦ by simp only [Matrix.cons_val_zero] at h; linarith
      simp [q₂, threePtQ₂, hcM]
    have hm : MeasurableSet {p : (Fin 2 → ℝ) × ℝ | p.2 ≠ c p.1} := measurableSet_ne_pred hc_meas
    rw [zeroOneLoss_def, Measure.real_def]
    dsimp [D, threePtMeas]
    rw [add_apply, add_apply, smul_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
      Set.indicator_of_notMem hE0, Set.indicator_of_notMem hE1, Set.indicator_of_notMem hE2]
    simp
  have hopt_0 : polyApproxOpt D {c} = 0 :=
    le_antisymm ((polyApproxOpt_le D (Set.mem_singleton c)).trans hloss_c0.le)
      (polyApproxOpt_nonneg D {c})
  let RHS : ℝ := 2 * polyApproxOpt D {c} + 3 * ε +
    C * √((2 * (2 : ℝ) ^ (1 + 1) / n) * Real.log (Real.exp 1 * n / (2 : ℝ) ^ (1 + 1))) +
    √(Real.log (1 / δ) / (2 * n))
  have hRHS_lt : RHS < (1 - q) / 2 := by
    have hlog_le : Real.log (Real.exp 1 * n / (2 : ℝ) ^ (1 + 1)) ≤ 4 * m := by
      have he4 : Real.exp 1 * n / (2 : ℝ) ^ (1 + 1) ≤ (n : ℝ) := by
        have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith
      have hlog1 := Real.log_le_log (by positivity) he4
      have hlog_n : Real.log (n : ℝ) = 4 * Real.log (m : ℝ) := by
        have hn_eq : (n : ℝ) = (m : ℝ) ^ 4 := by dsimp [n]; push_cast; rfl
        rw [hn_eq, Real.log_pow]; push_cast; ring
      have hlog_m : Real.log (m : ℝ) ≤ m := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m)]
      linarith
    have hC_term : C * √((2 * (2 : ℝ) ^ (1 + 1) / n) *
        Real.log (Real.exp 1 * n / (2 : ℝ) ^ (1 + 1))) ≤ 6 / 100 := by
      have hinside : (2 * (2 : ℝ) ^ (1 + 1) / n) *
          Real.log (Real.exp 1 * n / (2 : ℝ) ^ (1 + 1)) ≤ 36 / (m : ℝ) ^ 2 := by
        have hn_eq : (n : ℝ) = (m : ℝ) ^ 4 := by dsimp [n]; push_cast; rfl
        have hm_pos : (0 : ℝ) < m := by positivity
        calc (2 * (2 : ℝ) ^ (1 + 1) / n) * Real.log (Real.exp 1 * n / (2 : ℝ) ^ (1 + 1))
            ≤ (2 * (2 : ℝ) ^ (1 + 1) / n) * (4 * m) :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (8 / (m : ℝ) ^ 4) * (4 * m) := by rw [hn_eq]; ring
          _ = 32 / (m : ℝ) ^ 3 := by field_simp [hm_pos.ne']; ring
          _ ≤ 36 / (m : ℝ) ^ 3 := by gcongr; norm_num
          _ ≤ 36 / (m : ℝ) ^ 2 := by
                refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
                have : (1 : ℝ) ≤ m := by linarith
                calc (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * 1 := by ring
                  _ ≤ (m : ℝ) ^ 2 * m := mul_le_mul_of_nonneg_left this (sq_nonneg _)
                  _ = (m : ℝ) ^ 3 := by ring
      have hsq : √((2 * (2 : ℝ) ^ (1 + 1) / n) *
          Real.log (Real.exp 1 * n / (2 : ℝ) ^ (1 + 1))) ≤ 6 / m := by
        refine (Real.sqrt_le_sqrt hinside).trans_eq ?_
        rw [show (36 : ℝ) / (m : ℝ) ^ 2 = (6 / (m : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hm_C : 100 * C ≤ m := by
        have h1 : 100 * C ≤ (Nat.ceil (100 * C) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (100 * C) : ℝ) + 1 ≤ m := by exact_mod_cast hm_ge_C
        linarith
      calc C * √_ ≤ C * (6 / m) := mul_le_mul_of_nonneg_left hsq hC0
        _ = (6 * (100 * C)) / (100 * m) := by ring
        _ ≤ (6 * m) / (100 * m) := by gcongr
        _ = 6 / 100 := by field_simp [(by positivity : (m : ℝ) ≠ 0)]
    have hδ_term : √(Real.log (1 / δ) / (2 * n)) ≤ 1 / 10 := by
      have hlogδ : Real.log (1 / δ) = (n : ℝ) / 100 := by
        dsimp [δ]
        rw [one_div, ← Real.exp_neg, neg_div, neg_neg, Real.log_exp]
      rw [hlogδ]
      have hdiv : ((n : ℝ) / 100) / (2 * n) = 1 / 200 := by
        field_simp [hn_pos.ne']
        norm_num
      rw [hdiv, Real.sqrt_le_iff]
      constructor <;> norm_num
    have hlhs_le : RHS ≤ 19 / 100 := by dsimp [RHS, ε]; linarith
    linarith
  let Ωgood : Set (Fin n → (Fin 2 → ℝ) × ℝ) :=
    {S | (∀ i, S i = q₀ ∨ S i = q₁ ∨ S i = q₂) ∧
      (∃ i, S i = q₀) ∧ (∃ i, S i = q₁) ∧ (∃ i, S i = q₂)}
  have hgood_sub : {S | zeroOneLoss D (gSel S) ≤ RHS} ⊆ Ωgoodᶜ := by
    intro S hS_le hS_good
    obtain ⟨hS_sub, h0, h1, h2⟩ := hS_good
    have hS_bool : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1 := fun i ↦ by
      rcases hS_sub i with hi | hi | hi <;> simp [hi, q₀, q₁, q₂, threePtQ₀, threePtQ₁, threePtQ₂]
    obtain ⟨p, _, _, hp_min, _, hg_eq⟩ := isAlgL2PolyOutput_iff.mp (hgAlg S hS_bool)
    have hslope := slope_neg_of_hit_three hM_gt hS_sub h0 h1 h2 hp_min
    have hmon : gSel S ![1, 0] = 1 → gSel S ![0, 0] = 1 := fun hg1 ↦ by
      rw [hg_eq] at hg1 ⊢
      rw [signPred_eq_one_iff] at hg1 ⊢
      linarith
    have hloss_ge := zeroOneLoss_threePt_ge (by linarith : q ≤ 1) M (gSel S) hmon
    change zeroOneLoss D (gSel S) ≤ RHS at hS_le
    linarith
  have hmeas_lt := hit_three_prob_gt hn_ge_1000 hq_pos hq_le_fourth (M := M) (by linarith) rfl rfl
  have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ D) hgood_sub
  have hgProb' : 1 - δ ≤
      (Measure.pi fun _ : Fin n ↦ D).real {S | zeroOneLoss D (gSel S) ≤ RHS} := by
    simpa only [RHS, ε, Nat.cast_ofNat] using hgProb
  change (Measure.pi fun _ : Fin n ↦ D).real {S | zeroOneLoss D (gSel S) ≤ RHS} ≤
    (Measure.pi fun _ : Fin n ↦ D).real Ωgoodᶜ at hmono
  change (Measure.pi fun _ : Fin n ↦ D).real Ωgoodᶜ < 1 - δ at hmeas_lt
  linarith

/-- Formal refutation of `thm:L2 polynomials` (`generalhypothesis.tex:32-38`) under standard Lean
axioms. -/
theorem thm_l2_polynomials_refuted :
    ¬ (∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ,
        ∀ {d k n : ℕ}, 2 ≤ d → 1 ≤ k → N₀ ≤ n → d ^ (k + 1) ≤ n →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∀ (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
        ∀ {𝒞 : Set ((Fin d → ℝ) → ℝ)}, 𝒞.Nonempty →
          (∀ c ∈ 𝒞, IsBoolFunc c ∧ Measurable c) →
          IsPolyApproxClass (D.map Prod.fst) ε k 𝒞 →
          (∀ c ∈ 𝒞, ∀ p ∈ polyDegLE d k,
            Integrable (fun x ↦ (c x - MvPolynomial.eval x p) ^ 2) (D.map Prod.fst)) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
        ∃ gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ,
          (∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2PolyOutput k S (gSel S)) ∧
          1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S |
            zeroOneLoss D (gSel S) ≤
              2 * polyApproxOpt D 𝒞 + 3 * ε +
                C * √((2 * (d : ℝ) ^ (k + 1) / n) *
                  Real.log (Real.exp 1 * n / (d : ℝ) ^ (k + 1))) +
                √(Real.log (1 / δ) / (2 * n))}) := by
  rintro ⟨C, hC, N₀, h⟩
  exact thm_l2_polynomials_refuted_given_params fun {_ _} hd hk {_} hε0 hε1 ↦
    ⟨C, hC, N₀, fun hn1 hn2 ↦ h hd hk hn1 hn2 hε0 hε1⟩

/-- Joint standing-hypothesis non-vacuity witness for the hypothesis bundle of
`thm_l2_polynomials_refuted` (on a compact two-point distribution in `ℝ²`). -/
theorem thm_l2_polynomials_literal_standing_nonempty :
    ∃ (d k n : ℕ) (_ : 2 ≤ d) (_ : 1 ≤ k) (_ : d ^ (k + 1) ≤ n)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (D : Measure ((Fin d → ℝ) × ℝ)) (_ : IsProbabilityMeasure D) (_ : IsBoolLabel D)
      (𝒞 : Set ((Fin d → ℝ) → ℝ)) (_ : 𝒞.Nonempty),
      (∀ c ∈ 𝒞, IsBoolFunc c ∧ Measurable c) ∧
      IsPolyApproxClass (D.map Prod.fst) ε k 𝒞 ∧
      (∀ c ∈ 𝒞, ∀ p ∈ polyDegLE d k,
        Integrable (fun x ↦ (c x - MvPolynomial.eval x p) ^ 2) (D.map Prod.fst)) ∧
      ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1 / 2)
        (gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ),
        ∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2PolyOutput k S (gSel S) := by
  let q₀ : (Fin 2 → ℝ) × ℝ := (![0, 0], -1)
  let q₁ : (Fin 2 → ℝ) × ℝ := (![1, 0], 1)
  let D : Measure ((Fin 2 → ℝ) × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac q₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac q₁
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    simp only [D, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hD_bool : IsBoolLabel D := by
    rw [isBoolLabel_iff, ae_iff]
    have hs : MeasurableSet {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} :=
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)).compl
    have hq₀ : q₀ ∉ {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} := by simp [q₀]
    have hq₁ : q₁ ∉ {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} := by simp [q₁]
    dsimp [D]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem hq₀, Set.indicator_of_notMem hq₁, mul_zero, add_zero]
  let c : (Fin 2 → ℝ) → ℝ := fun x ↦ if (1 / 2 : ℝ) ≤ x 0 then 1 else -1
  have hc_bool : IsBoolFunc c := isBoolFunc_iff.mpr fun x ↦ by dsimp [c]; split_ifs <;> simp
  have hc_meas : Measurable c :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  let p : MvPolynomial (Fin 2) ℝ :=
    (-1 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) + (2 : ℝ) • MvPolynomial.X 0
  have hp_deg : p ∈ polyDegLE 2 1 := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ (-1) (mem_polyDegLE_iff.mpr ?_))
      (Submodule.smul_mem _ 2 (mem_polyDegLE_iff.mpr ?_))
    · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
    · exact (MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2)).trans_le (by omega)
  have hf_map : D.map Prod.fst =
      (1 / 2 : ℝ≥0∞) • Measure.dirac q₀.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac q₁.1 := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    dsimp [D]
    rw [add_apply, smul_apply, smul_apply,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ (measurable_fst hs),
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    rfl
  have hc_q0 : c q₀.1 = MvPolynomial.eval q₀.1 p := by
    simp [c, p, q₀, MvPolynomial.smul_eq_C_mul]
  have hc_q1 : c q₁.1 = MvPolynomial.eval q₁.1 p := by
    dsimp [c, p, q₁]
    simp [MvPolynomial.smul_eq_C_mul]
    norm_num
  have hL2 : ∫ x : Fin 2 → ℝ, (c x - MvPolynomial.eval x p) ^ 2 ∂(D.map Prod.fst) ≤
      (1 / 100 : ℝ) ^ 2 := by
    have h0 : (c q₀.1 - MvPolynomial.eval q₀.1 p) ^ 2 = 0 := by rw [hc_q0, sub_self, sq, mul_zero]
    have h1 : (c q₁.1 - MvPolynomial.eval q₁.1 p) ^ 2 = 0 := by rw [hc_q1, sub_self, sq, mul_zero]
    have hf_meas : Measurable (fun x : Fin 2 → ℝ ↦ (c x - MvPolynomial.eval x p) ^ 2) :=
      (hc_meas.sub (measurable_mvPolynomial_eval p)).pow_const 2
    have hm : MeasurableSet {a : Fin 2 → ℝ | (c a - MvPolynomial.eval a p) ^ 2 ≠ (0 : ℝ)} :=
      (measurableSet_eq_fun hf_meas measurable_const).compl
    have hae : (fun x : Fin 2 → ℝ ↦ (c x - MvPolynomial.eval x p) ^ 2) =ᵐ[D.map Prod.fst] 0 := by
      rw [Filter.EventuallyEq, ae_iff, hf_map]
      change ((1 / 2 : ℝ≥0∞) • Measure.dirac q₀.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac q₁.1)
        {a : Fin 2 → ℝ | (c a - MvPolynomial.eval a p) ^ 2 ≠ (0 : ℝ)} = 0
      have hq0m : q₀.1 ∉ {a : Fin 2 → ℝ | (c a - MvPolynomial.eval a p) ^ 2 ≠ (0 : ℝ)} :=
        not_not.mpr h0
      have hq1m : q₁.1 ∉ {a : Fin 2 → ℝ | (c a - MvPolynomial.eval a p) ^ 2 ≠ (0 : ℝ)} :=
        not_not.mpr h1
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
        Set.indicator_of_notMem hq0m, Set.indicator_of_notMem hq1m, mul_zero, add_zero]
    rw [integral_congr_ae hae, show (0 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      integral_zero]
    positivity
  have hint_all : ∀ c' ∈ ({c} : Set ((Fin 2 → ℝ) → ℝ)), ∀ q ∈ polyDegLE 2 1,
      Integrable (fun x ↦ (c' x - MvPolynomial.eval x q) ^ 2) (D.map Prod.fst) := by
    rintro _ rfl q _
    rw [hf_map]
    have hm : Measurable (fun x : Fin 2 → ℝ ↦ (c x - MvPolynomial.eval x q) ^ 2) :=
      (hc_meas.sub (measurable_mvPolynomial_eval q)).pow_const 2
    exact ((integrable_dirac' hm.stronglyMeasurable (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac' hm.stronglyMeasurable (by simp)).smul_measure (by simp))
  have hpoly_approx : IsPolyApproxClass (D.map Prod.fst) (1 / 100) 1 {c} := by
    rw [isPolyApproxClass_def]
    exact ⟨fun _ hc ↦ hc ▸ ⟨hc_bool, hc_meas⟩,
      fun _ hc ↦ hc ▸ ⟨p, hp_deg, hint_all c rfl p hp_deg, hL2⟩⟩
  obtain ⟨gSel, _, hgAlg⟩ := exists_measurable_algL2PolyOutput 2 1 4
  exact ⟨2, 1, 4, le_rfl, le_rfl, by norm_num, 1 / 100, by norm_num, by norm_num, D, hD_prob,
    hD_bool, {c}, Set.singleton_nonempty c, fun _ hc ↦ hc ▸ ⟨hc_bool, hc_meas⟩,
    hpoly_approx, hint_all, 1 / 2, by norm_num, le_rfl, gSel, fun S _ ↦ hgAlg S⟩

end Refutation

end Papers.arxiv_2303_04859
