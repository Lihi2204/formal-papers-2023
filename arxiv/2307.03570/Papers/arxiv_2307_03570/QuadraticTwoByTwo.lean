module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Oliu-Barton, "Absorbing games with
   irrational values", arXiv:2307.03570, https://arxiv.org/abs/2307.03570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.AbsorbingGame.LimitValue
public import Papers.arxiv_2307_03570.PolynomialAlgebra

import PaperLib.Probability.Control.AbsorbingGame.ShapleySnow

/-!
# The $2 \times 2$ Rational Absorbing Game Family with Square-Root Limit Values

This module formalizes Theorem 3, Remark 1, and the degree-$2$ case of Conjectures 1 and 2 from
Miquel Oliu-Barton, *Absorbing games with irrational values* (`arXiv:2307.03570`), under standard
Lean axioms:

1. The $2 \times 2$ rational symmetric absorbing game family
   $$G_k = \begin{bmatrix} (0, 1/k, k) & (1, 1, 1) \\ (1, 1, 1) & (k, 1, k) \end{bmatrix}$$
   (`quadGame`), defined for all $k \in \mathbb{N}$ via $\max(k, 1)$.
2. **First proof of Theorem 3** (`limitValue_quadGame_eq_sqrt`): via the equalizer stationary
   strategy $x_0 = \bigl(\frac{k - \sqrt{k}}{k - 1}, \frac{\sqrt{k} - 1}{k - 1}\bigr)$ for
   $k \ge 2$ and direct evaluation at $k = 1$, establishing $v(G_k) = \sqrt{k}$ for all
   $k \ge 1$.
3. **Second proof of Theorem 3** (`det_limitAuxMatrix_quadGame_eq_zero`): via the barycenter
   strict security bound $v(G_k) > 1$, full support of optimal stationary strategies for small
   discount factors $\lambda > 0$, and the Shapley--Snow auxiliary determinant identity
   $\frac{1}{k}(k - v(G_k))^2 - (1 - v(G_k))^2 = 0$.
4. **Irrationality, Remark 1, and Conjectures 1 & 2** (`irrational_limitValue_quadGame`,
   `remark1_quadratic_algebraic_limitValue`, `degree_two_case_of_conjectures`): proving that
   $v(G_k)$ is irrational whenever $k$ is not a square and that every real algebraic number of
   degree $2$ over $\mathbb{Q}$ is the limit value of a rational $2 \times 2$ absorbing game.
-/

public section

namespace Papers.arxiv_2307_03570

open Convexity Finset Matrix PaperLib.ProbabilityTheory PaperLib.ProbabilityTheory.AbsorbingGame

/-! ### 1. The $2 \times 2$ Rational Absorbing Game Family $G_k$ -/

/-- The $2 \times 2$ rational absorbing game family $G_k$ from Theorem 3 of `arXiv:2307.03570`,
indexed by $k \in \mathbb{N}$ (totalized at $k = 0$ via $\max(k, 1)$):
$$G_k = \begin{bmatrix} (0, 1/\max(k, 1), \max(k, 1)) & (1, 1, 1) \\
(1, 1, 1) & (\max(k, 1), 1, \max(k, 1)) \end{bmatrix}.$$ -/
@[expose] def quadGame (k : ℕ) : AbsorbingGame (Fin 2) (Fin 2) :=
  ofRat
    (Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then (max k 1 : ℚ) else 1)
    (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / (max k 1 : ℚ) else 1)
    (Matrix.of fun i j ↦ if i = j then (max k 1 : ℚ) else 1)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> positivity)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
      · exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl)

/-- Definitional unfolding of `quadGame`. -/
theorem quadGame_def (k : ℕ) :
    quadGame k =
      ofRat
        (Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then (max k 1 : ℚ) else 1)
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / (max k 1 : ℚ) else 1)
        (Matrix.of fun i j ↦ if i = j then (max k 1 : ℚ) else 1)
        (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> positivity)
        (fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
          · exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl) :=
  rfl

@[simp] theorem quadGame_g_zero_zero (k : ℕ) : (quadGame k).g 0 0 = 0 := by
  simp [quadGame, ofRat_g]

@[simp] theorem quadGame_g_zero_one (k : ℕ) : (quadGame k).g 0 1 = 1 := by
  simp [quadGame, ofRat_g]

@[simp] theorem quadGame_g_one_zero (k : ℕ) : (quadGame k).g 1 0 = 1 := by
  simp [quadGame, ofRat_g]

@[simp] theorem quadGame_g_one_one (k : ℕ) : (quadGame k).g 1 1 = max (k : ℝ) 1 := by
  simp [quadGame, ofRat_g]

@[simp] theorem quadGame_q_zero_zero (k : ℕ) :
    (quadGame k).q 0 0 = 1 / max (k : ℝ) 1 := by
  simp [quadGame, ofRat_q]

@[simp] theorem quadGame_q_zero_one (k : ℕ) : (quadGame k).q 0 1 = 1 := by
  simp [quadGame, ofRat_q]

@[simp] theorem quadGame_q_one_zero (k : ℕ) : (quadGame k).q 1 0 = 1 := by
  simp [quadGame, ofRat_q]

@[simp] theorem quadGame_q_one_one (k : ℕ) : (quadGame k).q 1 1 = 1 := by
  simp [quadGame, ofRat_q]

@[simp] theorem quadGame_w_zero_zero (k : ℕ) : (quadGame k).w 0 0 = max (k : ℝ) 1 := by
  simp [quadGame, ofRat_w]

@[simp] theorem quadGame_w_zero_one (k : ℕ) : (quadGame k).w 0 1 = 1 := by
  simp [quadGame, ofRat_w]

@[simp] theorem quadGame_w_one_zero (k : ℕ) : (quadGame k).w 1 0 = 1 := by
  simp [quadGame, ofRat_w]

@[simp] theorem quadGame_w_one_one (k : ℕ) : (quadGame k).w 1 1 = max (k : ℝ) 1 := by
  simp [quadGame, ofRat_w]

/-- Every game `quadGame k` in the family has rational data. -/
theorem quadGame_isRational (k : ℕ) : (quadGame k).IsRational :=
  isRational_ofRat _ _ _ _ _

/-- Every game `quadGame k` in the family is symmetric. -/
theorem quadGame_isSymmetric (k : ℕ) : (quadGame k).IsSymmetric := by
  rw [isSymmetric_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private lemma limitPayoff_symm_of_isSymmetric {I : Type*} [Fintype I]
    {G : AbsorbingGame I I} (hG : G.IsSymmetric) (x y : StdSimplex ℝ I) :
    G.limitPayoff y x = G.limitPayoff x y := by
  rw [isSymmetric_iff] at hG
  have hswap : ∀ M : Matrix I I ℝ, M.IsSymm →
      (∑ j, ∑ i, y.weights j * M j i * x.weights i) =
        ∑ i, ∑ j, x.weights i * M i j * y.weights j := by
    intro M hM
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM.apply i j]
    ring
  have hq : (∑ j, ∑ i, y.weights j * G.q j i * x.weights i) =
      ∑ i, ∑ j, x.weights i * G.q i j * y.weights j := hswap G.q hG.2.1
  have hg : (∑ j, ∑ i, y.weights j * G.g j i * x.weights i) =
      ∑ i, ∑ j, x.weights i * G.g i j * y.weights j := hswap G.g hG.1
  have hqw : (∑ j, ∑ i, y.weights j * (G.q j i * G.w j i) * x.weights i) =
      ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j := by
    have hM : (Matrix.of fun i j ↦ G.q i j * G.w i j).IsSymm := by
      ext i j
      simp [hG.2.1.apply i j, hG.2.2.apply i j]
    exact hswap _ hM
  rw [limitPayoff_def, limitPayoff_def, hq, hqw, hg]

/-! ### 2. First Proof of Theorem 3 via the Equalizer Strategy -/

/-- For $k = 1$, the limit value of `quadGame 1` equals $1$. -/
theorem limitValue_quadGame_one : (quadGame 1).limitValue = 1 := by
  refine (quadGame 1).limitValue_eq_of_equalizer (c := 1)
    (x := StdSimplex.single 0) (y := StdSimplex.single 0) ?_ ?_
  · intro j
    have hq : 0 < ∑ i : Fin 2, ∑ j' : Fin 2,
        (StdSimplex.single (0 : Fin 2)).weights i * (quadGame 1).q i j' *
          (StdSimplex.single j).weights j' := by
      fin_cases j <;> simp [Fin.sum_univ_two, StdSimplex.weights_single]
    rw [(quadGame 1).limitPayoff_of_pos hq]
    fin_cases j <;> simp [Fin.sum_univ_two, StdSimplex.weights_single]
  · intro i
    have hq : 0 < ∑ i' : Fin 2, ∑ j : Fin 2,
        (StdSimplex.single i).weights i' * (quadGame 1).q i' j *
          (StdSimplex.single (0 : Fin 2)).weights j := by
      fin_cases i <;> simp [Fin.sum_univ_two, StdSimplex.weights_single]
    rw [(quadGame 1).limitPayoff_of_pos hq]
    fin_cases i <;> simp [Fin.sum_univ_two, StdSimplex.weights_single]

private lemma one_lt_sqrt_natCast {k : ℕ} (hk : 2 ≤ k) : (1 : ℝ) < Real.sqrt k := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hk1

private lemma sqrt_natCast_lt_self {k : ℕ} (hk : 2 ≤ k) : Real.sqrt k < (k : ℝ) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

/-- The equalizer stationary strategy
$$x_0 = \left(\frac{k - \sqrt{k}}{k - 1}, \frac{\sqrt{k} - 1}{k - 1}\right) \in \Delta_2$$
for `quadGame k` when $k \ge 2$, satisfying $x_0^1 + k x_0^2 = \sqrt{k}$. -/
@[expose] noncomputable def equalizerStrategyTwo (k : ℕ) (hk : 2 ≤ k) : StdSimplex ℝ (Fin 2) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦
      if i = 0 then ((k : ℝ) - Real.sqrt k) / ((k : ℝ) - 1)
      else (Real.sqrt k - 1) / ((k : ℝ) - 1)),
    fun i ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        linarith
      have hgt1 := one_lt_sqrt_natCast hk
      have hltk := sqrt_natCast_lt_self hk
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs
      · exact div_nonneg (by linarith) hk1.le
      · exact div_nonneg (by linarith) hk1.le,
    by
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        linarith
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      field_simp [hk1.ne']
      ring⟩

/-- Coordinate formula for `equalizerStrategyTwo k hk`. -/
theorem equalizerStrategyTwo_weights (k : ℕ) (hk : 2 ≤ k) (i : Fin 2) :
    (equalizerStrategyTwo k hk).weights i =
      if i = 0 then ((k : ℝ) - Real.sqrt k) / ((k : ℝ) - 1)
      else (Real.sqrt k - 1) / ((k : ℝ) - 1) :=
  rfl

/-- First coordinate of `equalizerStrategyTwo k hk`. -/
@[simp]
theorem equalizerStrategyTwo_weights_zero (k : ℕ) (hk : 2 ≤ k) :
    (equalizerStrategyTwo k hk).weights 0 = ((k : ℝ) - Real.sqrt k) / ((k : ℝ) - 1) :=
  rfl

/-- Second coordinate of `equalizerStrategyTwo k hk`. -/
@[simp]
theorem equalizerStrategyTwo_weights_one (k : ℕ) (hk : 2 ≤ k) :
    (equalizerStrategyTwo k hk).weights 1 = (Real.sqrt k - 1) / ((k : ℝ) - 1) :=
  rfl

private lemma equalizerStrategyTwo_linear_comb {k : ℕ} (hk : 2 ≤ k) :
    (equalizerStrategyTwo k hk).weights 0 + (k : ℝ) * (equalizerStrategyTwo k hk).weights 1 =
      Real.sqrt k := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  simp only [equalizerStrategyTwo_weights_zero, equalizerStrategyTwo_weights_one]
  field_simp [hk1.ne']
  ring

private lemma limitPayoff_quadGame_equalizerStrategyTwo {k : ℕ} (hk : 2 ≤ k) (j : Fin 2) :
    (quadGame k).limitPayoff (equalizerStrategyTwo k hk) (StdSimplex.single j) =
      Real.sqrt k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hmax : max (k : ℝ) 1 = (k : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ k))
  have hlin := equalizerStrategyTwo_linear_comb hk
  have hsum1 := (equalizerStrategyTwo k hk).total_fin_two
  fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · have hq_eq : (∑ i : Fin 2, ∑ j' : Fin 2,
        (equalizerStrategyTwo k hk).weights i * (quadGame k).q i j' *
          (StdSimplex.single (0 : Fin 2)).weights j') = Real.sqrt k / (k : ℝ) := by
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero, quadGame_q_zero_zero,
        quadGame_q_one_zero, hmax]
      calc (equalizerStrategyTwo k hk).weights 0 * (1 / (k : ℝ)) +
              (equalizerStrategyTwo k hk).weights 1
        _ = ((equalizerStrategyTwo k hk).weights 0 +
              (k : ℝ) * (equalizerStrategyTwo k hk).weights 1) / (k : ℝ) := by
            field_simp [hk_pos.ne']
        _ = Real.sqrt k / (k : ℝ) := by rw [hlin]
    have hq_pos : 0 < ∑ i : Fin 2, ∑ j' : Fin 2,
        (equalizerStrategyTwo k hk).weights i * (quadGame k).q i j' *
          (StdSimplex.single (0 : Fin 2)).weights j' := by
      rw [hq_eq]
      exact div_pos hsqrt_pos hk_pos
    rw [(quadGame k).limitPayoff_of_pos hq_pos, hq_eq]
    have hnum : (∑ i : Fin 2, ∑ j' : Fin 2,
        (equalizerStrategyTwo k hk).weights i * ((quadGame k).q i j' * (quadGame k).w i j') *
          (StdSimplex.single (0 : Fin 2)).weights j') = 1 := by
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero, quadGame_q_zero_zero,
        quadGame_q_one_zero, quadGame_w_zero_zero, quadGame_w_one_zero, hmax]
      rw [one_div_mul_cancel hk_pos.ne', mul_one, hsum1]
    rw [hnum, one_div_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hk_pos.le]
  · have hq_eq : (∑ i : Fin 2, ∑ j' : Fin 2,
        (equalizerStrategyTwo k hk).weights i * (quadGame k).q i j' *
          (StdSimplex.single (1 : Fin 2)).weights j') = 1 := by
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add, quadGame_q_zero_one,
        quadGame_q_one_one]
      exact hsum1
    have hq_pos : 0 < ∑ i : Fin 2, ∑ j' : Fin 2,
        (equalizerStrategyTwo k hk).weights i * (quadGame k).q i j' *
          (StdSimplex.single (1 : Fin 2)).weights j' := by
      rw [hq_eq]
      exact zero_lt_one
    rw [(quadGame k).limitPayoff_of_pos hq_pos, hq_eq, div_one]
    simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
      ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add, quadGame_q_zero_one,
      quadGame_q_one_one, quadGame_w_zero_one, quadGame_w_one_one, hmax]
    simpa [mul_comm (k : ℝ)] using hlin

/-- **Theorem 3 (`arXiv:2307.03570`)**: for every integer $k \ge 1$, the limit value of the
$2 \times 2$ rational absorbing game $G_k$ equals $\sqrt{k}$. -/
theorem limitValue_quadGame_eq_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (quadGame k).limitValue = Real.sqrt k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [limitValue_quadGame_one, Nat.cast_one, Real.sqrt_one]
  · refine (quadGame k).limitValue_eq_of_equalizer (c := Real.sqrt k)
      (x := equalizerStrategyTwo k hk2) (y := equalizerStrategyTwo k hk2) ?_ ?_
    · intro j
      exact (limitPayoff_quadGame_equalizerStrategyTwo hk2 j).ge
    · intro i
      rw [limitPayoff_symm_of_isSymmetric (quadGame_isSymmetric k)]
      exact (limitPayoff_quadGame_equalizerStrategyTwo hk2 i).le

/-! ### 3. Second Proof of Theorem 3 via Full-Support Shapley--Snow Auxiliary Determinant -/

private lemma one_lt_limitValue_quadGame {k : ℕ} (hk : 2 ≤ k) :
    1 < (quadGame k).limitValue := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hmax : max (k : ℝ) 1 = (k : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ k))
  let xMid : StdSimplex ℝ (Fin 2) := StdSimplex.barycenter
  have h0 : 1 < (quadGame k).limitPayoff xMid (StdSimplex.single 0) := by
    have hq_eq : (∑ i : Fin 2, ∑ j : Fin 2,
        xMid.weights i * (quadGame k).q i j * (StdSimplex.single (0 : Fin 2)).weights j) =
        ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero, xMid,
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat,
        quadGame_q_zero_zero, quadGame_q_one_zero, hmax]
      field_simp [hk_pos.ne']
      ring
    have hq_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2,
        xMid.weights i * (quadGame k).q i j * (StdSimplex.single (0 : Fin 2)).weights j := by
      rw [hq_eq]
      positivity
    rw [(quadGame k).limitPayoff_of_pos hq_pos, hq_eq]
    have hnum : (∑ i : Fin 2, ∑ j : Fin 2,
        xMid.weights i * ((quadGame k).q i j * (quadGame k).w i j) *
          (StdSimplex.single (0 : Fin 2)).weights j) = 1 := by
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero, xMid,
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat,
        quadGame_q_zero_zero, quadGame_q_one_zero, quadGame_w_zero_zero, quadGame_w_one_zero,
        hmax]
      field_simp [hk_pos.ne']
      ring
    rw [hnum, one_div_div, lt_div_iff₀ (by linarith)]
    linarith
  have h1 : 1 < (quadGame k).limitPayoff xMid (StdSimplex.single 1) := by
    have hq_eq : (∑ i : Fin 2, ∑ j : Fin 2,
        xMid.weights i * (quadGame k).q i j * (StdSimplex.single (1 : Fin 2)).weights j) = 1 := by
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add, xMid,
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat,
        quadGame_q_zero_one, quadGame_q_one_one]
      norm_num
    have hq_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2,
        xMid.weights i * (quadGame k).q i j * (StdSimplex.single (1 : Fin 2)).weights j := by
      rw [hq_eq]
      exact zero_lt_one
    rw [(quadGame k).limitPayoff_of_pos hq_pos, hq_eq, div_one]
    have hnum : (∑ i : Fin 2, ∑ j : Fin 2,
        xMid.weights i * ((quadGame k).q i j * (quadGame k).w i j) *
          (StdSimplex.single (1 : Fin 2)).weights j) = (1 + (k : ℝ)) / 2 := by
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add, xMid,
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat,
        quadGame_q_zero_one, quadGame_q_one_one, quadGame_w_zero_one, quadGame_w_one_one, hmax]
      ring
    rw [hnum]
    linarith
  have hinf : 1 < Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ (quadGame k).limitPayoff xMid (StdSimplex.single j)) := by
    rw [Finset.lt_inf'_iff]
    intro j _
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact h0
    · exact h1
  exact hinf.trans_le ((quadGame k).inf'_limitPayoff_le_limitValue xMid)

private lemma fullSupport_of_isOptimalStationary_quadGame {k : ℕ}
    {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) (hv : 1 < (quadGame k).discountedValue lam)
    {x y : StdSimplex ℝ (Fin 2)} (hopt : (quadGame k).IsOptimalStationary lam x y)
    (i : Fin 2) : 0 < x.weights i := by
  have htot := x.total_fin_two
  have hinf := ((quadGame k).inf'_and_sup'_discountedPayoff_of_isOptimalStationary hlam hopt).1
  by_contra hnot_pos
  have hi0 : x.weights i = 0 := le_antisymm (not_lt.mp hnot_pos) (x.weights_nonneg i)
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hi0
  · have hx1 : x.weights 1 = 1 := by linarith
    have hp0 : (quadGame k).discountedPayoff lam x (StdSimplex.single 0) = 1 := by
      rw [discountedPayoff_def]
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero, quadGame_g_zero_zero,
        quadGame_g_one_zero, quadGame_q_zero_zero, quadGame_q_one_zero, quadGame_w_zero_zero,
        quadGame_w_one_zero, hi0, hx1]
      ring
    have hle : (quadGame k).discountedValue lam ≤ 1 := by
      rw [← hinf, ← hp0]
      exact Finset.inf'_le _ (Finset.mem_univ 0)
    linarith
  · have hx0 : x.weights 0 = 1 := by linarith
    have hp1 : (quadGame k).discountedPayoff lam x (StdSimplex.single 1) = 1 := by
      rw [discountedPayoff_def]
      simp only [Fin.sum_univ_two, Fin.isValue, StdSimplex.weights_single, Finsupp.single_apply,
        ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add, quadGame_g_zero_one,
        quadGame_g_one_one, quadGame_q_zero_one, quadGame_q_one_one, quadGame_w_zero_one,
        quadGame_w_one_one, hi0, hx0]
      ring
    have hle : (quadGame k).discountedValue lam ≤ 1 := by
      rw [← hinf, ← hp1]
      exact Finset.inf'_le _ (Finset.mem_univ 1)
    linarith

private lemma det_auxMatrix_quadGame {k : ℕ} (hk : 2 ≤ k) (lam z : ℝ) :
    ((quadGame k).auxMatrix lam z).det =
      ((1 - lam) - z * (lam + (1 - lam) / (k : ℝ))) * ((k : ℝ) - z) - (1 - z) ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmax : max (k : ℝ) 1 = (k : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ k))
  rw [Matrix.det_fin_two]
  simp only [auxMatrix_apply, Fin.isValue, quadGame_g_zero_zero, quadGame_g_zero_one,
    quadGame_g_one_zero, quadGame_g_one_one, quadGame_q_zero_zero, quadGame_q_zero_one,
    quadGame_q_one_zero, quadGame_q_one_one, quadGame_w_zero_zero, quadGame_w_zero_one,
    quadGame_w_one_zero, quadGame_w_one_one, hmax]
  field_simp [hk_ne]
  ring

/-- **Second Proof of Theorem 3 (`arXiv:2307.03570`)**: for every $k \ge 2$, the limit value
$v = v(G_k)$ satisfies the vanishing-discount auxiliary determinant equation
$$\frac{1}{k}(k - v)^2 - (1 - v)^2 = 0.$$ -/
theorem det_limitAuxMatrix_quadGame_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    (1 / (k : ℝ)) * ((k : ℝ) - (quadGame k).limitValue) ^ 2 -
      (1 - (quadGame k).limitValue) ^ 2 = 0 := by
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℝ × ℝ → ℝ := fun p ↦
    ((1 - p.1) - p.2 * (p.1 + (1 - p.1) / (k : ℝ))) * ((k : ℝ) - p.2) - (1 - p.2) ^ 2
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have htend_v := (quadGame k).tendsto_discountedValue_limitValue
  have htend_pair : Filter.Tendsto (fun lam : ℝ ↦ (lam, (quadGame k).discountedValue lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, (quadGame k).limitValue)) :=
    Filter.Tendsto.prodMk_nhds nhdsWithin_le_nhds htend_v
  have htend_f : Filter.Tendsto (fun lam : ℝ ↦ f (lam, (quadGame k).discountedValue lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f (0, (quadGame k).limitValue))) :=
    hf_cont.continuousAt.tendsto.comp htend_pair
  have hev_gt : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 < (quadGame k).discountedValue lam :=
    (tendsto_order.mp htend_v).1 1 (one_lt_limitValue_quadGame hk)
  have hev_zero : (fun lam : ℝ ↦ f (lam, (quadGame k).discountedValue lam)) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hev_gt] with lam hlam hv
    have hdet0 : ((quadGame k).auxMatrix lam ((quadGame k).discountedValue lam)).det = 0 :=
      ((quadGame k).shapleySnow_auxMatrix_fullSupport hlam
        (Or.inl fun _ _ hopt i ↦ fullSupport_of_isOptimalStationary_quadGame hlam hv hopt i)).1
    dsimp only [f]
    rw [← det_auxMatrix_quadGame hk lam ((quadGame k).discountedValue lam)]
    exact hdet0
  have hf0 : f (0, (quadGame k).limitValue) = 0 :=
    tendsto_nhds_unique (htend_f.congr' hev_zero) tendsto_const_nhds
  dsimp only [f] at hf0
  field_simp [hk_ne] at hf0 ⊢
  linear_combination hf0

/-! ### 4. Irrationality, Remark 1, and Degree-$2$ Case of Conjectures 1 and 2 -/

/-- Whenever $k \ge 1$ is not a perfect square, the limit value $v(G_k) = \sqrt{k}$ is
irrational. -/
theorem irrational_limitValue_quadGame {k : ℕ} (hk : 1 ≤ k) (hnsq : ¬ IsSquare k) :
    Irrational (quadGame k).limitValue := by
  rw [limitValue_quadGame_eq_sqrt hk]
  exact irrational_sqrt_natCast_iff.mpr hnsq

private lemma isRational_affineScale_rat {I J : Type*}
    {G : AbsorbingGame I J} (hG : G.IsRational) (a b : ℚ) :
    (G.affineScale (a : ℝ) (b : ℝ)).IsRational := by
  rw [isRational_iff] at hG ⊢
  intro i j
  obtain ⟨⟨gq, hgq⟩, ⟨qq, hqq⟩, ⟨wq, hwq⟩⟩ := hG i j
  refine ⟨⟨a * gq + b, ?_⟩, ⟨qq, ?_⟩, ⟨a * wq + b, ?_⟩⟩
  · simp [affineScale_g, ← hgq]
  · simp [affineScale_q, hqq]
  · simp [affineScale_w, ← hwq]

/-- **Remark 1 (`arXiv:2307.03570`)**: every real algebraic number $\beta$ of degree $2$ over
$\mathbb{Q}$ is the limit value of a rational $2 \times 2$ absorbing game (obtained by affine
scaling of $G_k$). -/
theorem remark1_quadratic_algebraic_limitValue {β : ℝ} (hβ : IsAlgebraic ℚ β)
    (hdeg : (minpoly ℚ β).natDegree = 2) :
    ∃ G : AbsorbingGame (Fin 2) (Fin 2), G.IsRational ∧ G.limitValue = β := by
  obtain ⟨k, a, b, hk2, _, hβ_eq⟩ := exists_rat_affine_sqrt_of_minpoly_natDegree_two hβ hdeg
  refine ⟨(quadGame k).affineScale (a : ℝ) (b : ℝ),
    isRational_affineScale_rat (quadGame_isRational k) a b, ?_⟩
  rw [(quadGame_isSymmetric k).limitValue_affineScale (a : ℝ) (b : ℝ),
    limitValue_quadGame_eq_sqrt (by omega : 1 ≤ k), ← hβ_eq]

/-- **Degree-$2$ Case of Conjectures 1 and 2 (`arXiv:2307.03570`)**:
1. The $m = 2$ instance of `TightAlgebraicDegreeConjecture`: there exists a rational $2 \times 2$
   absorbing game whose limit value is algebraic of degree $2$ over $\mathbb{Q}$ (namely $G_2$,
   with limit value $\sqrt{2}$).
2. The degree-$2$ case of `AlgebraicLimitValueUniversalityConjecture`: every real algebraic
   number $\beta$ of degree $2$ over $\mathbb{Q}$ is attained as the limit value of a rational
   $2 \times 2$ absorbing game. -/
theorem degree_two_case_of_conjectures :
    (∃ G : AbsorbingGame (Fin 2) (Fin 2),
      G.IsRational ∧ IsAlgebraic ℚ G.limitValue ∧
        (minpoly ℚ G.limitValue).natDegree = 2) ∧
    (∀ β : ℝ, IsAlgebraic ℚ β → (minpoly ℚ β).natDegree = 2 →
      ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n)
        (G : AbsorbingGame (Fin m) (Fin n)),
        G.IsRational ∧ G.limitValue = β) := by
  refine ⟨?_, ?_⟩
  · refine ⟨quadGame 2, quadGame_isRational 2,
      (quadGame_isRational 2).isAlgebraic_limitValue, ?_⟩
    set v : ℝ := (quadGame 2).limitValue
    have hv : v = Real.sqrt 2 := limitValue_quadGame_eq_sqrt (by decide)
    have hint : IsIntegral ℚ v :=
      (quadGame_isRational 2).isAlgebraic_limitValue.isIntegral
    have haeval : Polynomial.aeval v
        (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0 := by
      simp [hv, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hne : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide)).ne_zero
    have hdeg_le : (minpoly ℚ v).natDegree ≤ 2 := by
      have hd := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ v haeval) hne
      rwa [Polynomial.natDegree_X_pow_sub_C] at hd
    have hdeg_pos : 0 < (minpoly ℚ v).natDegree := minpoly.natDegree_pos hint
    have hdeg_ne1 : (minpoly ℚ v).natDegree ≠ 1 := by
      intro hdeg1
      set P : Polynomial ℚ := minpoly ℚ v
      have hP_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
      have hlc : P.coeff 1 = 1 := by
        rw [← hdeg1, Polynomial.coeff_natDegree, (minpoly.monic hint).leadingCoeff]
      have hroot : Polynomial.aeval v P = 0 := minpoly.aeval ℚ v
      rw [hP_eq, hlc] at hroot
      simp at hroot
      have hrat_val : v = ((-P.coeff 0 : ℚ) : ℝ) := by
        push_cast
        linarith
      exact irrational_limitValue_quadGame (by decide : 1 ≤ 2)
        Nat.prime_two.not_isSquare ⟨-P.coeff 0, hrat_val.symm⟩
    omega
  · intro β hβ hdeg
    obtain ⟨G, hG_rat, hG_val⟩ := remark1_quadratic_algebraic_limitValue hβ hdeg
    exact ⟨2, 2, by decide, by decide, G, hG_rat, hG_val⟩

end Papers.arxiv_2307_03570
