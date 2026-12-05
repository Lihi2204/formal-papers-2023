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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# The $3 \times 3$ Integer Starred Absorbing Game with Irrational Value

This module formalizes Theorem 2 and both of its proofs from Miquel Oliu-Barton,
*Absorbing games with irrational values* (`arXiv:2307.03570`, Section 3.3), under standard Lean
axioms:
1. the $3 \times 3$ symmetric integer starred absorbing game `starredGameThree` associated with
   the matrix
   $$A = \begin{pmatrix} 1^* & 1^* & 2^* \\ 1^* & 2^* & 0 \\ 2^* & 0 & 1^* \end{pmatrix};$$
2. the first proof via the stationary equalizer strategy
   $x^* = y^* = (\alpha, 1 - 2\alpha - \alpha^2, \alpha + \alpha^2)$, where $\alpha \in (0, 1/2)$
   solves $\alpha^3 + 3\alpha^2 + 2\alpha - 1 = 0$, showing $v(G_A) = 1 + \alpha + \alpha^2$ and
   $P(v(G_A)) = 0$ for $P(z) = z^3 - 5z^2 + 10z - 7$;
3. the second proof via the lower bound $v(G_A) \ge 4/3$, eventual full support of optimal
   stationary strategies as $\lambda \to 0^+$, and the vanishing-discount limit of the full
   Shapley--Snow auxiliary determinant $\det W_\lambda(v_\lambda(G_A)) = 0$;
4. the main result (`theorem2_starredThreeByThree`): $v(G_A)$ is the unique real root of
   $z^3 - 5z^2 + 10z - 7$, is irrational, and is algebraic of degree $3$ over $\mathbb{Q}$.
-/

public section

namespace Papers.arxiv_2307_03570

open Convexity Filter Finset Matrix Polynomial Topology
open PaperLib.ProbabilityTheory PaperLib.ProbabilityTheory.AbsorbingGame

/-! ### 1. The $3 \times 3$ Integer Starred Absorbing Game -/

/-- Payoff matrix
$A = \begin{pmatrix} 1 & 1 & 2 \\ 1 & 2 & 0 \\ 2 & 0 & 1 \end{pmatrix}$
of the $3 \times 3$ integer starred absorbing game. -/
@[expose] def starredMatrixThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 2
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 0
    | 2, 0 => 2
    | 2, 1 => 0
    | _, _ => 1

/-- Definitional unfolding of `starredMatrixThree`. -/
theorem starredMatrixThree_def :
    starredMatrixThree =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => 1
        | 0, 2 => 2
        | 1, 0 => 1
        | 1, 1 => 2
        | 1, 2 => 0
        | 2, 0 => 2
        | 2, 1 => 0
        | _, _ => 1 :=
  rfl

/-- Entrywise evaluation of `starredMatrixThree`. -/
@[simp, grind =]
theorem starredMatrixThree_apply (i j : Fin 3) :
    starredMatrixThree i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 1 => 1
      | 0, 2 => 2
      | 1, 0 => 1
      | 1, 1 => 2
      | 1, 2 => 0
      | 2, 0 => 2
      | 2, 1 => 0
      | _, _ => 1 :=
  rfl

/-- Starred-entry indicator mask of the $3 \times 3$ integer starred absorbing game: `true` on
$(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,2)$ and `false` on $(1,2),(2,1)$. -/
@[expose] def starredMaskThree : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 2 => false
    | 2, 1 => false
    | _, _ => true

/-- Definitional unfolding of `starredMaskThree`. -/
theorem starredMaskThree_def :
    starredMaskThree =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 2 => false
        | 2, 1 => false
        | _, _ => true :=
  rfl

/-- Entrywise evaluation of `starredMaskThree`. -/
@[simp, grind =]
theorem starredMaskThree_apply (i j : Fin 3) :
    starredMaskThree i j =
      match i.1, j.1 with
      | 1, 2 => false
      | 2, 1 => false
      | _, _ => true :=
  rfl

/-- The $3 \times 3$ integer starred absorbing game $G_A$ associated with
$A = \begin{pmatrix} 1^* & 1^* & 2^* \\ 1^* & 2^* & 0 \\ 2^* & 0 & 1^* \end{pmatrix}$. -/
@[expose] def starredGameThree : AbsorbingGame (Fin 3) (Fin 3) :=
  AbsorbingGame.ofStarred starredMatrixThree starredMaskThree

/-- Definitional unfolding of `starredGameThree`. -/
theorem starredGameThree_def :
    starredGameThree = AbsorbingGame.ofStarred starredMatrixThree starredMaskThree :=
  rfl

/-- The $3 \times 3$ game `starredGameThree` is a starred matrix game. -/
theorem starredGameThree_isStarred : starredGameThree.IsStarred :=
  AbsorbingGame.isStarred_ofStarred starredMatrixThree starredMaskThree

/-- Every payoff and transition probability of `starredGameThree` is rational. -/
theorem starredGameThree_isRational : starredGameThree.IsRational := by
  refine AbsorbingGame.isRational_ofStarred starredMaskThree fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [starredMatrixThree_apply]
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- The $3 \times 3$ starred absorbing game `starredGameThree` is symmetric. -/
theorem starredGameThree_isSymmetric : starredGameThree.IsSymmetric := by
  rw [isSymmetric_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [starredGameThree_def])

/-! ### 2. First Proof via Equalizer Stationary Strategy -/

/-- Equalizer stationary strategy
$x^* = (\alpha, 1 - 2\alpha - \alpha^2, \alpha + \alpha^2) \in \Delta_3$ for a root
$\alpha \in (0, 1/2)$ of $\alpha^3 + 3\alpha^2 + 2\alpha - 1 = 0$. -/
@[expose] noncomputable def equalizerStrategyThree (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hα : alphaPoly.eval α = 0) : StdSimplex ℝ (Fin 3) :=
  let h := equalizer_identities_of_alpha hα₀ hα₁ hα
  ⟨Finsupp.equivFunOnFinite.symm
      (fun i : Fin 3 ↦
        match i.1 with
        | 0 => α
        | 1 => 1 - 2 * α - α ^ 2
        | _ => α + α ^ 2),
    fun i ↦ by
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      fin_cases i
      · exact hα₀.le
      · exact h.1.le
      · exact h.2.1.le,
    by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      exact h.2.2.1⟩

/-- Definitional unfolding of `equalizerStrategyThree`. -/
theorem equalizerStrategyThree_def (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hα : alphaPoly.eval α = 0) :
    equalizerStrategyThree α hα₀ hα₁ hα =
      ⟨Finsupp.equivFunOnFinite.symm
          (fun i : Fin 3 ↦
            match i.1 with
            | 0 => α
            | 1 => 1 - 2 * α - α ^ 2
            | _ => α + α ^ 2),
        (equalizerStrategyThree α hα₀ hα₁ hα).nonneg,
        (equalizerStrategyThree α hα₀ hα₁ hα).total⟩ :=
  rfl

/-- Coordinate weights of `equalizerStrategyThree`. -/
@[simp]
theorem equalizerStrategyThree_weights_apply (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hα : alphaPoly.eval α = 0) (i : Fin 3) :
    (equalizerStrategyThree α hα₀ hα₁ hα).weights i =
      match i.1 with
      | 0 => α
      | 1 => 1 - 2 * α - α ^ 2
      | _ => α + α ^ 2 :=
  rfl

private theorem limitPayoff_comm_of_isSymmetric {I : Type*} [Fintype I]
    {G : AbsorbingGame I I} (hG : G.IsSymmetric) (x y : StdSimplex ℝ I) :
    G.limitPayoff x y = G.limitPayoff y x := by
  rw [isSymmetric_iff] at hG
  have hswap : ∀ M : Matrix I I ℝ, M.IsSymm →
      (∑ i, ∑ j, x.weights i * M i j * y.weights j) =
        ∑ i, ∑ j, y.weights i * M i j * x.weights j := fun M hM ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.apply j i]
    ring
  have hq : (∑ i, ∑ j, x.weights i * G.q i j * y.weights j) =
      ∑ i, ∑ j, y.weights i * G.q i j * x.weights j := hswap G.q hG.2.1
  have hg : (∑ i, ∑ j, x.weights i * G.g i j * y.weights j) =
      ∑ i, ∑ j, y.weights i * G.g i j * x.weights j := hswap G.g hG.1
  have hqw : (∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) =
      ∑ i, ∑ j, y.weights i * (G.q i j * G.w i j) * x.weights j := by
    have hM : (Matrix.of fun i j ↦ G.q i j * G.w i j).IsSymm :=
      Matrix.IsSymm.ext fun i j ↦ by simp [hG.2.1.apply i j, hG.2.2.apply i j]
    exact hswap (Matrix.of fun i j ↦ G.q i j * G.w i j) hM
  simp only [limitPayoff_def, hq, hg, hqw]

/-- Against every pure column $e_j$ ($j \in \{0, 1, 2\}$), the equalizer strategy $x^*$ achieves
vanishing-discount limit payoff $1 + \alpha + \alpha^2$. -/
theorem limitPayoff_equalizerStrategyThree_single {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hα : alphaPoly.eval α = 0) (j : Fin 3) :
    starredGameThree.limitPayoff (equalizerStrategyThree α hα₀ hα₁ hα)
        (StdSimplex.single j) = 1 + α + α ^ 2 := by
  have h := equalizer_identities_of_alpha hα₀ hα₁ hα
  fin_cases j
  · change starredGameThree.limitPayoff (equalizerStrategyThree α hα₀ hα₁ hα)
        (StdSimplex.single 0) = 1 + α + α ^ 2
    have hq : 0 < ∑ i, ∑ j',
        (equalizerStrategyThree α hα₀ hα₁ hα).weights i * starredGameThree.q i j' *
          (StdSimplex.single (0 : Fin 3)).weights j' := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, equalizerStrategyThree_weights_apply, starredGameThree_def,
        ofStarred_q, starredMaskThree_apply, Matrix.of_apply, StdSimplex.weights_single,
        Finsupp.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true]
      linarith [h.2.2.1]
    rw [starredGameThree.limitPayoff_of_pos hq]
    simp only [Fin.sum_univ_three, equalizerStrategyThree_weights_apply, starredGameThree_def,
      ofStarred_q, ofStarred_w, starredMaskThree_apply, starredMatrixThree_apply,
      Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one,
      add_zero]
    rw [h.2.2.1, div_one]
    linarith [h.2.2.2.1]
  · change starredGameThree.limitPayoff (equalizerStrategyThree α hα₀ hα₁ hα)
        (StdSimplex.single 1) = 1 + α + α ^ 2
    have hq : 0 < ∑ i, ∑ j',
        (equalizerStrategyThree α hα₀ hα₁ hα).weights i * starredGameThree.q i j' *
          (StdSimplex.single (1 : Fin 3)).weights j' := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, equalizerStrategyThree_weights_apply, starredGameThree_def,
        ofStarred_q, starredMaskThree_apply, Matrix.of_apply, StdSimplex.weights_single,
        Finsupp.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true]
      linarith [hα₀, h.1]
    rw [starredGameThree.limitPayoff_of_pos hq]
    simp only [Fin.sum_univ_three, equalizerStrategyThree_weights_apply, starredGameThree_def,
      ofStarred_q, ofStarred_w, starredMaskThree_apply, starredMatrixThree_apply,
      Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte,
      Bool.false_eq_true, mul_zero, mul_one, add_zero]
    convert h.2.2.2.2.1 using 2 <;> ring
  · change starredGameThree.limitPayoff (equalizerStrategyThree α hα₀ hα₁ hα)
        (StdSimplex.single 2) = 1 + α + α ^ 2
    have hq : 0 < ∑ i, ∑ j',
        (equalizerStrategyThree α hα₀ hα₁ hα).weights i * starredGameThree.q i j' *
          (StdSimplex.single (2 : Fin 3)).weights j' := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, equalizerStrategyThree_weights_apply, starredGameThree_def,
        ofStarred_q, starredMaskThree_apply, Matrix.of_apply, StdSimplex.weights_single,
        Finsupp.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true]
      linarith [hα₀, h.2.1]
    rw [starredGameThree.limitPayoff_of_pos hq]
    simp only [Fin.sum_univ_three, equalizerStrategyThree_weights_apply, starredGameThree_def,
      ofStarred_q, ofStarred_w, starredMaskThree_apply, starredMatrixThree_apply,
      Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte,
      Bool.false_eq_true, mul_zero, mul_one, add_zero]
    convert h.2.2.2.2.2.1 using 2 <;> ring

/-- By symmetry of `starredGameThree`, against every pure row $e_i$ ($i \in \{0, 1, 2\}$), the
equalizer strategy $y^* = x^*$ holds the limit payoff to $1 + \alpha + \alpha^2$. -/
theorem limitPayoff_single_equalizerStrategyThree {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hα : alphaPoly.eval α = 0) (i : Fin 3) :
    starredGameThree.limitPayoff (StdSimplex.single i)
        (equalizerStrategyThree α hα₀ hα₁ hα) = 1 + α + α ^ 2 :=
  (limitPayoff_comm_of_isSymmetric starredGameThree_isSymmetric _ _).trans
    (limitPayoff_equalizerStrategyThree_single hα₀ hα₁ hα i)

/-- **First Proof of Theorem 2**: the limit value of `starredGameThree` equals
$1 + \alpha + \alpha^2$, where $\alpha \in (0, 1/2)$ satisfies
$\alpha^3 + 3\alpha^2 + 2\alpha - 1 = 0$. -/
theorem limitValue_starredGameThree_eq_equalizer :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧ alphaPoly.eval α = 0 ∧
      starredGameThree.limitValue = 1 + α + α ^ 2 := by
  obtain ⟨α, hα₀, hα₁, hα⟩ := exists_alpha_root
  refine ⟨α, hα₀, hα₁, hα, ?_⟩
  exact starredGameThree.limitValue_eq_of_equalizer
    (fun j ↦ (limitPayoff_equalizerStrategyThree_single hα₀ hα₁ hα j).ge)
    (fun i ↦ (limitPayoff_single_equalizerStrategyThree hα₀ hα₁ hα i).le)

/-- Consequently, $v(G_A)$ is a real root of $P(z) = z^3 - 5z^2 + 10z - 7 = 0$. -/
theorem charPolyThree_eval_limitValue_starredGameThree :
    charPolyThree.eval starredGameThree.limitValue = 0 := by
  obtain ⟨α, hα₀, hα₁, hα, hval⟩ := limitValue_starredGameThree_eq_equalizer
  rw [hval]
  exact (equalizer_identities_of_alpha hα₀ hα₁ hα).2.2.2.2.2.2

/-! ### 3. Second Proof via Full Support and the Auxiliary Determinant -/

/-- **Step 1 of Second Proof**: testing the uniform barycenter strategy $(1/3, 1/3, 1/3)$ against
the three pure columns yields $v(G_A) \ge 4/3$. -/
theorem four_thirds_le_limitValue_starredGameThree :
    (4 : ℝ) / 3 ≤ starredGameThree.limitValue := by
  refine (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_).trans
    (starredGameThree.inf'_limitPayoff_le_limitValue StdSimplex.barycenter)
  fin_cases j
  · change (4 : ℝ) / 3 ≤ starredGameThree.limitPayoff StdSimplex.barycenter (StdSimplex.single 0)
    have hq : 0 < ∑ i, ∑ j',
        (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights i * starredGameThree.q i j' *
          (StdSimplex.single (0 : Fin 3)).weights j' := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
        Nat.cast_ofNat, starredGameThree_def, ofStarred_q, starredMaskThree_apply,
        Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true]
      norm_num
    rw [starredGameThree.limitPayoff_of_pos hq]
    simp only [Fin.sum_univ_three, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
      Nat.cast_ofNat, starredGameThree_def, ofStarred_q, ofStarred_w, starredMaskThree_apply,
      starredMatrixThree_apply, Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · change (4 : ℝ) / 3 ≤ starredGameThree.limitPayoff StdSimplex.barycenter (StdSimplex.single 1)
    have hq : 0 < ∑ i, ∑ j',
        (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights i * starredGameThree.q i j' *
          (StdSimplex.single (1 : Fin 3)).weights j' := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
        Nat.cast_ofNat, starredGameThree_def, ofStarred_q, starredMaskThree_apply,
        Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true]
      norm_num
    rw [starredGameThree.limitPayoff_of_pos hq]
    simp only [Fin.sum_univ_three, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
      Nat.cast_ofNat, starredGameThree_def, ofStarred_q, ofStarred_w, starredMaskThree_apply,
      starredMatrixThree_apply, Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · change (4 : ℝ) / 3 ≤ starredGameThree.limitPayoff StdSimplex.barycenter (StdSimplex.single 2)
    have hq : 0 < ∑ i, ∑ j',
        (StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).weights i * starredGameThree.q i j' *
          (StdSimplex.single (2 : Fin 3)).weights j' := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
        Nat.cast_ofNat, starredGameThree_def, ofStarred_q, starredMaskThree_apply,
        Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true]
      norm_num
    rw [starredGameThree.limitPayoff_of_pos hq]
    simp only [Fin.sum_univ_three, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
      Nat.cast_ofNat, starredGameThree_def, ofStarred_q, ofStarred_w, starredMaskThree_apply,
      starredMatrixThree_apply, Matrix.of_apply, StdSimplex.weights_single, Finsupp.single_apply,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true]
    norm_num

private theorem discountedValue_starredGameThree_le_one_of_zero_weight {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 1) {x y : StdSimplex ℝ (Fin 3)}
    (hopt : starredGameThree.IsOptimalStationary lam x y) {i₀ : Fin 3}
    (hzero : x.weights i₀ = 0) :
    starredGameThree.discountedValue lam ≤ 1 := by
  have hval := (starredGameThree.discountedPayoff_eq_discountedValue_of_isOptimalStationary
    hlam hopt).1
  have hsum : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    rw [← x.total_of_fintype, Fin.sum_univ_three]
  have h0_nn : 0 ≤ x.weights 0 := x.weights_nonneg 0
  have h1_nn : 0 ≤ x.weights 1 := x.weights_nonneg 1
  have h2_nn : 0 ≤ x.weights 2 := x.weights_nonneg 2
  fin_cases i₀
  · change x.weights 0 = 0 at hzero
    have hle : starredGameThree.discountedValue lam ≤
        starredGameThree.discountedPayoff lam x (StdSimplex.single 2) :=
      hval.symm.trans_le (isOptimalStationary_iff.mp hopt x (StdSimplex.single 2))
    have hden : 0 < lam + (1 - lam) * x.weights 2 := by nlinarith [hlam.1, hlam.2]
    have hcalc : starredGameThree.discountedPayoff lam x (StdSimplex.single 2) =
        x.weights 2 / (lam + (1 - lam) * x.weights 2) := by
      rw [starredGameThree.discountedPayoff_single_right]
      simp only [Fin.sum_univ_three, starredGameThree_def, ofStarred_g, ofStarred_q, ofStarred_w,
        starredMaskThree_apply, starredMatrixThree_apply, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true, hzero]
      congr 1 <;> ring
    rw [hcalc] at hle
    exact hle.trans ((div_le_one hden).mpr (by nlinarith [hlam.1]))
  · change x.weights 1 = 0 at hzero
    have hle : starredGameThree.discountedValue lam ≤
        starredGameThree.discountedPayoff lam x (StdSimplex.single 1) :=
      hval.symm.trans_le (isOptimalStationary_iff.mp hopt x (StdSimplex.single 1))
    have hden : 0 < lam + (1 - lam) * x.weights 0 := by nlinarith [hlam.1, hlam.2]
    have hcalc : starredGameThree.discountedPayoff lam x (StdSimplex.single 1) =
        x.weights 0 / (lam + (1 - lam) * x.weights 0) := by
      rw [starredGameThree.discountedPayoff_single_right]
      simp only [Fin.sum_univ_three, starredGameThree_def, ofStarred_g, ofStarred_q, ofStarred_w,
        starredMaskThree_apply, starredMatrixThree_apply, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true, hzero]
      congr 1 <;> ring
    rw [hcalc] at hle
    exact hle.trans ((div_le_one hden).mpr (by nlinarith [hlam.1]))
  · change x.weights 2 = 0 at hzero
    have hle : starredGameThree.discountedValue lam ≤
        starredGameThree.discountedPayoff lam x (StdSimplex.single 0) :=
      hval.symm.trans_le (isOptimalStationary_iff.mp hopt x (StdSimplex.single 0))
    have hden : 0 < lam + (1 - lam) * (x.weights 0 + x.weights 1) := by
      nlinarith [hlam.1, hlam.2]
    have hcalc : starredGameThree.discountedPayoff lam x (StdSimplex.single 0) =
        (x.weights 0 + x.weights 1) / (lam + (1 - lam) * (x.weights 0 + x.weights 1)) := by
      rw [starredGameThree.discountedPayoff_single_right]
      simp only [Fin.sum_univ_three, starredGameThree_def, ofStarred_g, ofStarred_q, ofStarred_w,
        starredMaskThree_apply, starredMatrixThree_apply, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, hzero]
      congr 1 <;> ring
    rw [hcalc] at hle
    exact hle.trans ((div_le_one hden).mpr (by nlinarith [hlam.1]))

/-- **Step 2 of Second Proof**: since $v(G_A) \ge 4/3 > 1$ whereas any row strategy with a zero
coordinate yields at most $1$ against the corresponding pure column, for all sufficiently small
$\lambda > 0$ every optimal stationary strategy of Player $1$ in `starredGameThree` has full
support on $\mathrm{Fin}\,3$. -/
theorem eventually_fullSupport_starredGameThree :
    ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ (x y : StdSimplex ℝ (Fin 3)),
        starredGameThree.IsOptimalStationary lam x y → ∀ i : Fin 3, 0 < x.weights i := by
  have hgt1 : (1 : ℝ) < starredGameThree.limitValue := by
    linarith [four_thirds_le_limitValue_starredGameThree]
  have hev_gt : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      1 < starredGameThree.discountedValue lam :=
    starredGameThree.tendsto_discountedValue_limitValue.eventually (eventually_gt_nhds hgt1)
  refine (Filter.Eventually.and (Ioc_mem_nhdsGT zero_lt_one) hev_gt).mono
    fun lam ⟨hlam, hval_gt⟩ x y hopt i ↦ ?_
  by_contra hnot_pos
  have hzero : x.weights i = 0 := le_antisymm (not_lt.mp hnot_pos) (x.weights_nonneg i)
  have hle1 : starredGameThree.discountedValue lam ≤ 1 :=
    discountedValue_starredGameThree_le_one_of_zero_weight hlam hopt hzero
  linarith

/-- Explicit determinant formula for the $3 \times 3$ auxiliary matrix $W_\lambda(z)$ of
`starredGameThree`:
$$\det W_\lambda(z) = (z^3 - 5z^2 + 10z - 7) - \lambda \bigl(2z(1 - z)(2 - z) +
\lambda z^2(1 - z)\bigr).$$ -/
theorem det_starredGameThree_auxMatrix (lam z : ℝ) :
    (starredGameThree.auxMatrix lam z).det =
      charPolyThree.eval z -
        lam * (2 * z * (1 - z) * (2 - z) + lam * z ^ 2 * (1 - z)) := by
  rw [Matrix.det_fin_three]
  simp only [starredGameThree_def, auxMatrix_apply, ofStarred_g, ofStarred_q, ofStarred_w,
    starredMatrixThree_apply, starredMaskThree_apply, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, ↓reduceIte, Bool.false_eq_true, eval_charPolyThree]
  ring

/-- **Step 3 of Second Proof**: combining eventual full support of optimal stationary strategies
with the Shapley--Snow full-support determinant theorem $\det W_\lambda(v_\lambda(G_A)) = 0$ and
passing to the limit $\lambda \to 0^+$ yields $P(v(G_A)) = 0$. -/
theorem charPolyThree_eval_limitValue_starredGameThree_via_fullSupport :
    charPolyThree.eval starredGameThree.limitValue = 0 := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hev_det :
      (fun lam ↦ (starredGameThree.auxMatrix lam (starredGameThree.discountedValue lam)).det) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (0 : ℝ) := by
    refine (Filter.Eventually.and (Ioc_mem_nhdsGT zero_lt_one)
      eventually_fullSupport_starredGameThree).mono fun lam ⟨hlam, hsupp⟩ ↦ ?_
    exact (starredGameThree.shapleySnow_auxMatrix_fullSupport hlam (Or.inl hsupp)).1
  have hlim_zero :
      Filter.Tendsto
        (fun lam ↦ (starredGameThree.auxMatrix lam (starredGameThree.discountedValue lam)).det)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.congr' hev_det.symm
  have hv := starredGameThree.tendsto_discountedValue_limitValue
  have hlam0 : Filter.Tendsto (fun lam : ℝ ↦ lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id
  have hpoly :
      Filter.Tendsto
        (fun lam ↦
          charPolyThree.eval (starredGameThree.discountedValue lam) -
            lam * (2 * starredGameThree.discountedValue lam *
              (1 - starredGameThree.discountedValue lam) *
              (2 - starredGameThree.discountedValue lam) +
              lam * starredGameThree.discountedValue lam ^ 2 *
                (1 - starredGameThree.discountedValue lam)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (charPolyThree.eval starredGameThree.limitValue)) := by
    simp only [eval_charPolyThree]
    have hP : Filter.Tendsto
        (fun lam ↦
          starredGameThree.discountedValue lam ^ 3 -
            5 * starredGameThree.discountedValue lam ^ 2 +
            10 * starredGameThree.discountedValue lam - 7)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (starredGameThree.limitValue ^ 3 - 5 * starredGameThree.limitValue ^ 2 +
          10 * starredGameThree.limitValue - 7)) :=
      (((hv.pow 3).sub ((hv.pow 2).const_mul 5)).add (hv.const_mul 10)).sub tendsto_const_nhds
    have hrem : Filter.Tendsto
        (fun lam ↦
          lam * (2 * starredGameThree.discountedValue lam *
            (1 - starredGameThree.discountedValue lam) *
            (2 - starredGameThree.discountedValue lam) +
            lam * starredGameThree.discountedValue lam ^ 2 *
              (1 - starredGameThree.discountedValue lam)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hfactor : Filter.Tendsto
          (fun lam ↦
            2 * starredGameThree.discountedValue lam *
              (1 - starredGameThree.discountedValue lam) *
              (2 - starredGameThree.discountedValue lam) +
              lam * starredGameThree.discountedValue lam ^ 2 *
                (1 - starredGameThree.discountedValue lam))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (2 * starredGameThree.limitValue * (1 - starredGameThree.limitValue) *
            (2 - starredGameThree.limitValue) +
            0 * starredGameThree.limitValue ^ 2 * (1 - starredGameThree.limitValue))) :=
        (((hv.const_mul 2).mul (tendsto_const_nhds.sub hv)).mul
          (tendsto_const_nhds.sub hv)).add
          ((hlam0.mul (hv.pow 2)).mul (tendsto_const_nhds.sub hv))
      simpa using hlam0.mul hfactor
    simpa using hP.sub hrem
  have hlim_poly :
      Filter.Tendsto
        (fun lam ↦ (starredGameThree.auxMatrix lam (starredGameThree.discountedValue lam)).det)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (charPolyThree.eval starredGameThree.limitValue)) :=
    hpoly.congr fun lam ↦
      (det_starredGameThree_auxMatrix lam (starredGameThree.discountedValue lam)).symm
  exact tendsto_nhds_unique hlim_poly hlim_zero

/-! ### 4. Main Theorem 2 -/

/-- **Main Theorem (Oliu-Barton, Theorem 2)**: the $3 \times 3$ integer starred absorbing game
$G_A$ has limit value $v(G_A)$ equal to the unique real root of $z^3 - 5z^2 + 10z - 7 = 0$; in
particular, $v(G_A)$ is irrational and algebraic of degree $3$ over $\mathbb{Q}$. -/
theorem theorem2_starredThreeByThree :
    starredGameThree.IsStarred ∧
    starredGameThree.IsRational ∧
    charPolyThree.eval starredGameThree.limitValue = 0 ∧
    (∀ z : ℝ, charPolyThree.eval z = 0 → z = starredGameThree.limitValue) ∧
    Irrational starredGameThree.limitValue ∧
    minpoly ℚ starredGameThree.limitValue = charPolyThreeRat ∧
    (minpoly ℚ starredGameThree.limitValue).natDegree = 3 := by
  have hroot : charPolyThree.eval starredGameThree.limitValue = 0 :=
    charPolyThree_eval_limitValue_starredGameThree
  obtain ⟨_, _, huniq⟩ := existsUnique_root_charPolyThree
  obtain ⟨hirr, hmin, hdeg⟩ := irrational_and_minpoly_of_isRoot_charPolyThree hroot
  refine ⟨starredGameThree_isStarred, starredGameThree_isRational, hroot, ?_, hirr, hmin, hdeg⟩
  intro z hz
  exact (huniq z hz).trans (huniq starredGameThree.limitValue hroot).symm

end Papers.arxiv_2307_03570
