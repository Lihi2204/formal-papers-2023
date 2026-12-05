module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Aritra Mitra, Hamed Hassani,
   "Min-Max Optimization under Delays", arXiv:2307.06886 (v3), https://arxiv.org/abs/2307.06886.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06886.Setup
public import PaperLib.Optimization.Minimax.StrongSaddle
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Gradient Descent-Ascent for Smooth Convex-Concave Min-Max Problems

This module formalizes Section IV ("Analysis of Delayed Gradient Descent-Ascent for
Convex-Concave functions") of Arman Adibi, Aritra Mitra, and Hamed Hassani, *Min-Max Optimization
under Delays* (`arXiv:2307.06886v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_06886.dgda_lemma4`: monotonicity of the saddle gradient operator and
  vanishing at saddle points.
- `Papers.arxiv_2307_06886.dgda_lemma5`: sharp upper bound
  `‖e_k‖ ≤ 2 * Real.sqrt 2 * α * L * G * τ_max` on the delay-induced operator error.
- `Papers.arxiv_2307_06886.dgda_lemma6`: uniform iterate boundedness
  `‖z_k - z^*‖ ^ 2 ≤ 10 * B` along the delayed gradient descent-ascent trajectory.
- `Papers.arxiv_2307_06886.dgda_theorem2`: `O(B * Real.sqrt (G * L * τ_max / T))` ergodic
  restricted primal-dual gap rate for delayed gradient descent-ascent.
Counterexamples and intended-domain witnesses live in
`Papers.arxiv_2307_06886.DelayedGDAConvexExamples`.

## Source correspondence

- `dgda_lemma4` corresponds to Lemma 4 (`MainV2.tex`, line 444).
- `dgda_lemma5` corresponds to Lemma 5 (`MainV2.tex`, Eq. (17), line 453), incorporating the factor
  `Real.sqrt 2` from the `ℓ₂`-to-`ℓ₁` norm comparison on product Euclidean spaces.
- `dgda_lemma6` corresponds to Lemma 6 (`MainV2.tex`, line 482).
- `dgda_theorem2` corresponds to Theorem 2 (`MainV2.tex`, line 566).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2307_06886

/-- Monotonicity of the saddle gradient operator and vanishing at saddle points for a
continuously differentiable convex-concave objective. -/
theorem dgda_lemma4 {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    (hf : HasPartialGrads f gx gy) (hcc : IsConvexConcave f) :
    (∀ z₁ z₂ : JointEuclid m n, 0 ≤ ⟪saddleOp gx gy z₁ - saddleOp gx gy z₂, z₁ - z₂⟫_ℝ) ∧
      (∀ xStar yStar,
        _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar →
          saddleOp gx gy (mkJoint xStar yStar) = 0) := by
  have hgrad := hasPartialGrads_iff.mp hf
  have hconv := isConvexConcave_iff.mp hcc
  have hmono := Optimization.isMonotoneOperatorOn_saddleGradOp
    (X := Set.univ) (Y := Set.univ)
    (fun y _ ↦ hconv.1 y) (fun x _ ↦ hconv.2 x)
    (fun x _ y _ ↦ hgrad.1 x y) (fun x _ y _ ↦ hgrad.2 x y)
  have hgx_grad : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x := fun x y ↦
    hasGradientAt_iff_hasFDerivAt.mpr ((hgrad.1 x y).congr_fderiv (by ext w; simp))
  have hgy_grad : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y := fun x y ↦
    hasGradientAt_iff_hasFDerivAt.mpr ((hgrad.2 x y).congr_fderiv (by ext w; simp))
  refine ⟨fun z₁ z₂ ↦ hmono z₁ ⟨Set.mem_univ _, Set.mem_univ _⟩ z₂ ⟨Set.mem_univ _, Set.mem_univ _⟩,
    fun xStar yStar hs ↦ ?_⟩
  exact (Optimization.isSaddlePointOn_univ_iff_saddleGradOp_eq_zero
    hconv.1 hconv.2 hgx_grad hgy_grad xStar yStar).mp hs

/-- Upper bound on the delay-induced saddle gradient operator error along the delayed gradient
descent-ascent trajectory under bounded gradients and Lipschitz smoothness. -/
theorem dgda_lemma5 {m n : ℕ} {gx : Euclid m → Euclid n → Euclid m}
    {gy : Euclid m → Euclid n → Euclid n} {G L α : ℝ} {τ : ℕ → ℕ} {τ_max k : ℕ}
    {z₁ : JointEuclid m n}
    (hG : SatisfiesAssumption1 gx gy G) (hL : SatisfiesAssumption2 gx gy L)
    (hτ : IsBoundedDelaySeq τ τ_max) (hα : 0 ≤ α) (hk : 1 ≤ k) :
    ‖dgdaErr gx gy α τ z₁ k‖ ≤ 2 * Real.sqrt 2 * α * L * G * (τ_max : ℝ) := by
  have hG1 := satisfiesAssumption1_iff.mp hG
  have hL1 := satisfiesAssumption2_iff.mp hL
  have hG_nonneg : 0 ≤ G := by linarith [hG1.1]
  have hL_nonneg : 0 ≤ L := by linarith [hL1.1]
  have hstep : ∀ j : ℤ,
      ‖dgdaSeq gx gy α τ z₁ (j + 1) - dgdaSeq gx gy α τ z₁ j‖ ≤ α * (Real.sqrt 2 * G) := by
    intro j
    by_cases hj : j ≤ 0
    · rw [dgdaSeq_of_le_one (by omega), dgdaSeq_of_le_one (by omega), sub_self, norm_zero]
      positivity
    · push Not at hj
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = (r : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      rw [dgdaSeq_succ gx gy α τ z₁ (by omega), sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hα]
      gcongr
      exact Optimization.norm_saddleGradOp_le (hG1.2 _ _).1 (hG1.2 _ _).2
  have hlip : ‖dgdaErr gx gy α τ z₁ k‖ ≤
      2 * L * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))‖ := by
    change ‖saddleOp gx gy (dgdaSeq gx gy α τ z₁ (k : ℤ)) -
        saddleOp gx gy (dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ)))‖ ≤ _
    have hglob := Optimization.norm_saddleGradOp_sub_le_global
      (fun x₁ x₂ y ↦ by simpa using (hL1.2 x₁ x₂ y y).1)
      (fun x y₁ y₂ ↦ by simpa using (hL1.2 x x y₁ y₂).1)
      (fun x₁ x₂ y ↦ by simpa using (hL1.2 x₁ x₂ y y).2)
      (fun x y₁ y₂ ↦ by simpa using (hL1.2 x x y₁ y₂).2)
      (dgdaSeq gx gy α τ z₁ (k : ℤ)) (dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ)))
    have hconst : Optimization.saddleBlockLipConst L L L L = 2 * L := by
      rw [Optimization.saddleBlockLipConst_def, max_self, max_self]
    rwa [hconst] at hglob
  have hsum : ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))‖ ≤
      (τ_max : ℝ) * (α * (Real.sqrt 2 * G)) := by
    calc ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))‖
        ≤ ∑ j ∈ Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ),
            ‖dgdaSeq gx gy α τ z₁ (j + 1) - dgdaSeq gx gy α τ z₁ j‖ :=
          norm_sub_le_sum_Ico_step (dgdaSeq gx gy α τ z₁) (by omega)
      _ ≤ ∑ _j ∈ Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ), (α * (Real.sqrt 2 * G)) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = ((Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ)).card : ℝ) * (α * (Real.sqrt 2 * G)) := by
          simp
      _ ≤ (τ_max : ℝ) * (α * (Real.sqrt 2 * G)) := by
          gcongr
          rw [show (Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ)).card = τ k by
            rw [Int.card_Ico]; omega]
          exact_mod_cast hτ.2 k hk
  calc ‖dgdaErr gx gy α τ z₁ k‖
      ≤ 2 * L * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))‖ := hlip
    _ ≤ 2 * L * ((τ_max : ℝ) * (α * (Real.sqrt 2 * G))) := by gcongr
    _ = 2 * Real.sqrt 2 * α * L * G * (τ_max : ℝ) := by ring

private lemma dgda_step_inner_bound {m n : ℕ} {gx : Euclid m → Euclid n → Euclid m}
    {gy : Euclid m → Euclid n → Euclid n} {G L α : ℝ} {τ : ℕ → ℕ} {τ_max k : ℕ}
    {z₁ z : JointEuclid m n}
    (hG : SatisfiesAssumption1 gx gy G) (hL : SatisfiesAssumption2 gx gy L)
    (hτ : IsBoundedDelaySeq τ τ_max) (hα : 0 ≤ α) (hk : 1 ≤ k) :
    2 * α * ⟪saddleOp gx gy (dgdaSeq gx gy α τ z₁ (k : ℤ)),
        dgdaSeq gx gy α τ z₁ (k : ℤ) - z⟫_ℝ ≤
      ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ ^ 2 -
        ‖dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - z‖ ^ 2 +
        4 * Real.sqrt 2 * α ^ 2 * L * G * (τ_max : ℝ) * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ +
        2 * α ^ 2 * G ^ 2 := by
  set zk := dgdaSeq gx gy α τ z₁ (k : ℤ)
  set zdel := dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))
  set ek := dgdaErr gx gy α τ z₁ k
  have hG1 := satisfiesAssumption1_iff.mp hG
  have hsucc : dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - z =
      (zk - z) - α • saddleOp gx gy zdel := by
    push_cast; rw [dgdaSeq_succ gx gy α τ z₁ hk]; abel
  have hnorm_sq : ‖dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - z‖ ^ 2 =
      ‖zk - z‖ ^ 2 - 2 * α * ⟪saddleOp gx gy zdel, zk - z⟫_ℝ +
        α ^ 2 * ‖saddleOp gx gy zdel‖ ^ 2 := by
    rw [hsucc, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hα,
      real_inner_comm]; ring
  have hsplit : saddleOp gx gy zdel = saddleOp gx gy zk - ek := by
    change _ = saddleOp gx gy zk - (saddleOp gx gy zk - saddleOp gx gy zdel); abel
  have hinner_eq : 2 * α * ⟪saddleOp gx gy zk, zk - z⟫_ℝ =
      ‖zk - z‖ ^ 2 - ‖dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - z‖ ^ 2 +
        2 * α * ⟪ek, zk - z⟫_ℝ + α ^ 2 * ‖saddleOp gx gy zdel‖ ^ 2 := by
    rw [hnorm_sq, hsplit, inner_sub_left]; ring
  have herr_cs : 2 * α * ⟪ek, zk - z⟫_ℝ ≤
      4 * Real.sqrt 2 * α ^ 2 * L * G * (τ_max : ℝ) * ‖zk - z‖ := by
    have herr := dgda_lemma5 hG hL hτ hα hk (z₁ := z₁)
    calc 2 * α * ⟪ek, zk - z⟫_ℝ
        ≤ 2 * α * (‖ek‖ * ‖zk - z‖) := by gcongr; exact real_inner_le_norm ek (zk - z)
      _ ≤ 2 * α * ((2 * Real.sqrt 2 * α * L * G * (τ_max : ℝ)) * ‖zk - z‖) := by gcongr
      _ = 4 * Real.sqrt 2 * α ^ 2 * L * G * (τ_max : ℝ) * ‖zk - z‖ := by ring
  have hgrad_sq : α ^ 2 * ‖saddleOp gx gy zdel‖ ^ 2 ≤ 2 * α ^ 2 * G ^ 2 := by
    have hsq := Optimization.norm_saddleGradOp_sq_le (z := zdel) (hG1.2 _ _).1 (hG1.2 _ _).2
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg α)]
  linarith

private lemma exp_three_fourths_le : Real.exp (3 / 4) ≤ 11 / 5 := by
  have hexp1 : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow4 : (Real.exp (3 / 4)) ^ 4 < (11 / 5) ^ 4 := by
    rw [show (Real.exp (3 / 4)) ^ 4 = (Real.exp 1) ^ 3 by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num]
    have h2 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
    linarith [show (68 / 25 : ℝ) ^ 3 < (11 / 5) ^ 4 by norm_num]
  exact le_of_lt ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow4)

/-- Uniform iterate bound along the delayed gradient descent-ascent trajectory for smooth
convex-concave problems with bounded gradients. -/
theorem dgda_lemma6 {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {G L α : ℝ} {τ : ℕ → ℕ} {τ_max T : ℕ} {z₁ : JointEuclid m n}
    {xStar : Euclid m} {yStar : Euclid n}
    (hf : HasPartialGrads f gx gy) (hcc : IsConvexConcave f)
    (hG : SatisfiesAssumption1 gx gy G) (hL : SatisfiesAssumption2 gx gy L)
    (hτ : IsBoundedDelaySeq τ τ_max)
    (hs : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hT : 1 ≤ T) (hα_pos : 0 < α)
    (hα_le : α ≤ 1 / (2 * Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ)))) :
    ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - mkJoint xStar yStar‖ ^ 2 ≤
        10 * max (‖z₁ - mkJoint xStar yStar‖ ^ 2) G := by
  have hG1 := satisfiesAssumption1_iff.mp hG
  have hL1 := satisfiesAssumption2_iff.mp hL
  have hG_gt1 : 1 < G := hG1.1
  have hL_gt1 : 1 < L := hL1.1
  have hτ_ge1 : (1 : ℝ) ≤ (τ_max : ℝ) := by exact_mod_cast hτ.1
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLGT_pos : 0 < L * G * (τ_max : ℝ) * (T : ℝ) := by positivity
  have hα_sq : α ^ 2 ≤ 1 / (4 * L * G * (τ_max : ℝ) * (T : ℝ)) := by
    have h1 := pow_le_pow_left₀ hα_pos.le hα_le 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hLGT_pos.le] at h1
    linarith [show 1 / (2 ^ 2 * (L * G * (τ_max : ℝ) * (T : ℝ))) =
      1 / (4 * L * G * (τ_max : ℝ) * (T : ℝ)) by ring]
  have hαLGτ : α ^ 2 * L * G * (τ_max : ℝ) ≤ 1 / (4 * (T : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hα_sq (by positivity : 0 ≤ L * G * (τ_max : ℝ))
    have heq : 1 / (4 * L * G * (τ_max : ℝ) * (T : ℝ)) * (L * G * (τ_max : ℝ)) =
        1 / (4 * (T : ℝ)) := by field_simp
    linarith
  set zStar := mkJoint xStar yStar
  set B := max (‖z₁ - zStar‖ ^ 2) G
  set β := 1 + 3 * α ^ 2 * L * G * (τ_max : ℝ)
  set A := α ^ 2 * L * G * (τ_max : ℝ) * (8 / 3 + 2 * G)
  have hlem4 := dgda_lemma4 hf hcc
  have hrec : ∀ k : ℕ, 1 ≤ k →
      ‖dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - zStar‖ ^ 2 ≤
        β * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - zStar‖ ^ 2 + A := by
    intro k hk
    set zk := dgdaSeq gx gy α τ z₁ (k : ℤ)
    have hmono : 0 ≤ ⟪saddleOp gx gy zk, zk - zStar⟫_ℝ := by
      have h1 := hlem4.1 zk zStar
      rw [hlem4.2 xStar yStar hs, sub_zero] at h1
      exact h1
    have hstep := dgda_step_inner_bound hG hL hτ hα_pos.le hk (z₁ := z₁) (z := zStar)
    have hyoung : 4 * Real.sqrt 2 * ‖zk - zStar‖ ≤ 8 / 3 + 3 * ‖zk - zStar‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * Real.sqrt 2 - 3 * ‖zk - zStar‖),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hyoung_mul : 4 * Real.sqrt 2 * α ^ 2 * L * G * (τ_max : ℝ) * ‖zk - zStar‖ ≤
        α ^ 2 * L * G * (τ_max : ℝ) * (8 / 3 + 3 * ‖zk - zStar‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hyoung
        (by positivity : 0 ≤ α ^ 2 * L * G * (τ_max : ℝ))
      linarith
    have hLτ : 1 ≤ L * (τ_max : ℝ) := by nlinarith
    have hG2_le : 2 * α ^ 2 * G ^ 2 ≤ α ^ 2 * L * G * (τ_max : ℝ) * (2 * G) := by
      have h2 := mul_le_mul_of_nonneg_right hLτ (by positivity : 0 ≤ 2 * α ^ 2 * G ^ 2)
      linarith
    have h0 : 0 ≤ 2 * α * ⟪saddleOp gx gy zk, zk - zStar⟫_ℝ := by positivity
    dsimp only [β, A]; linarith
  have hβ_gt1 : 1 < β := by
    dsimp only [β]; linarith [show 0 < 3 * α ^ 2 * L * G * (τ_max : ℝ) by positivity]
  have hβ_nonneg : 0 ≤ β := by linarith
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
  have hind : ∀ j : ℕ,
      ‖dgdaSeq gx gy α τ z₁ ((j + 1 : ℕ) : ℤ) - zStar‖ ^ 2 ≤
        β ^ j * ‖z₁ - zStar‖ ^ 2 + (∑ i ∈ Finset.range j, β ^ i) * A := by
    intro j
    induction j with
    | zero => simp [dgdaSeq_of_le_one (le_rfl : (1 : ℤ) ≤ 1)]
    | succ j ih =>
      calc ‖dgdaSeq gx gy α τ z₁ ((j + 1 + 1 : ℕ) : ℤ) - zStar‖ ^ 2
          ≤ β * ‖dgdaSeq gx gy α τ z₁ ((j + 1 : ℕ) : ℤ) - zStar‖ ^ 2 + A := hrec (j + 1) (by omega)
        _ ≤ β * (β ^ j * ‖z₁ - zStar‖ ^ 2 + (∑ i ∈ Finset.range j, β ^ i) * A) + A := by gcongr
        _ = β ^ (j + 1) * ‖z₁ - zStar‖ ^ 2 + (β * (∑ i ∈ Finset.range j, β ^ i) + 1) * A := by
            rw [pow_succ']; ring
        _ = β ^ (j + 1) * ‖z₁ - zStar‖ ^ 2 + (∑ i ∈ Finset.range (j + 1), β ^ i) * A := by
            rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ']
  have hβT : β ^ T ≤ 11 / 5 := by
    have hT_ne : (T : ℝ) ≠ 0 := by positivity
    have hβ_exp : β ≤ Real.exp (3 / (4 * (T : ℝ))) := by
      have h3 : 3 * α ^ 2 * L * G * (τ_max : ℝ) ≤ 3 / (4 * (T : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hαLGτ (by norm_num : (0 : ℝ) ≤ 3)
        linarith [show 3 * (α ^ 2 * L * G * (τ_max : ℝ)) = 3 * α ^ 2 * L * G * (τ_max : ℝ) by ring,
          show 3 * (1 / (4 * (T : ℝ))) = 3 / (4 * (T : ℝ)) by ring]
      calc β = 3 * α ^ 2 * L * G * (τ_max : ℝ) + 1 := by ring
        _ ≤ 3 / (4 * (T : ℝ)) + 1 := by linarith
        _ ≤ Real.exp (3 / (4 * (T : ℝ))) := Real.add_one_le_exp _
    calc β ^ T ≤ (Real.exp (3 / (4 * (T : ℝ)))) ^ T := pow_le_pow_left₀ hβ_nonneg hβ_exp T
      _ = Real.exp ((T : ℝ) * (3 / (4 * (T : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (3 / 4) := by congr 1; field_simp
      _ ≤ 11 / 5 := exp_three_fourths_le
  have hgeom_bound : ∀ j : ℕ, j ≤ T → (∑ i ∈ Finset.range j, β ^ i) * A ≤ 5 * G := by
    intro j hj
    have hsum_eq : (∑ i ∈ Finset.range j, β ^ i) * (β - 1) = β ^ j - 1 := by
      linarith [mul_geom_sum β j]
    have hβ_sub_pos : 0 < β - 1 := sub_pos.mpr hβ_gt1
    have hβj_le : β ^ j ≤ β ^ T := pow_le_pow_right₀ hβ_gt1.le hj
    have hsum_le : ∑ i ∈ Finset.range j, β ^ i ≤ (6 / 5) / (β - 1) := by
      rw [le_div_iff₀ hβ_sub_pos, hsum_eq]; linarith
    have hA_div : A / (β - 1) = (8 / 3 + 2 * G) / 3 := by
      have hβ_sub : β - 1 = 3 * α ^ 2 * L * G * (τ_max : ℝ) := by dsimp only [β]; ring
      rw [hβ_sub]; dsimp only [A]
      have hne : α ^ 2 * L * G * (τ_max : ℝ) ≠ 0 := by positivity
      field_simp
    calc (∑ i ∈ Finset.range j, β ^ i) * A
        ≤ ((6 / 5) / (β - 1)) * A := by gcongr
      _ = (6 / 5) * (A / (β - 1)) := by ring
      _ = (6 / 5) * ((8 / 3 + 2 * G) / 3) := by rw [hA_div]
      _ ≤ 5 * G := by linarith
  intro k hk1 hkT
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hjT : j ≤ T := by omega
  have hβj : β ^ j ≤ 11 / 5 := (pow_le_pow_right₀ hβ_gt1.le hjT).trans hβT
  have hr1_le : ‖z₁ - zStar‖ ^ 2 ≤ B := le_max_left _ _
  have hG_le : G ≤ B := le_max_right _ _
  have hterm_a : β ^ j * ‖z₁ - zStar‖ ^ 2 ≤ (11 / 5) * B :=
    mul_le_mul hβj hr1_le (sq_nonneg _) (by norm_num)
  have hterm_b : (∑ i ∈ Finset.range j, β ^ i) * A ≤ 5 * B :=
    (hgeom_bound j hjT).trans (by linarith)
  calc ‖dgdaSeq gx gy α τ z₁ ((j + 1 : ℕ) : ℤ) - zStar‖ ^ 2
      ≤ β ^ j * ‖z₁ - zStar‖ ^ 2 + (∑ i ∈ Finset.range j, β ^ i) * A := hind j
    _ ≤ (11 / 5) * B + 5 * B := add_le_add hterm_a hterm_b
    _ ≤ 10 * B := by linarith

private lemma avg_dist_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ} (hT : 1 ≤ T) (u : ℕ → E) (uStar : E) {M : ℝ}
    (hu : ∀ k ∈ Finset.Icc 1 T, ‖u k - uStar‖ ^ 2 ≤ M) :
    ‖(1 / (T : ℝ)) • (∑ k ∈ Finset.Icc 1 T, u k) - uStar‖ ^ 2 ≤ M := by
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  rw [show (1 / (T : ℝ)) • (∑ k ∈ Finset.Icc 1 T, u k) - uStar =
      (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, (u k - uStar) by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul]; simp [hT_pos.ne'],
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hcs : ‖∑ k ∈ Finset.Icc 1 T, (u k - uStar)‖ ^ 2 ≤
      (T : ℝ) * ∑ k ∈ Finset.Icc 1 T, ‖u k - uStar‖ ^ 2 := by
    calc ‖∑ k ∈ Finset.Icc 1 T, (u k - uStar)‖ ^ 2
        ≤ (∑ k ∈ Finset.Icc 1 T, ‖u k - uStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.Icc 1 T).card : ℝ) * ∑ k ∈ Finset.Icc 1 T, ‖u k - uStar‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (T : ℝ) * ∑ k ∈ Finset.Icc 1 T, ‖u k - uStar‖ ^ 2 := by rw [hcard]
  have hsum : ∑ k ∈ Finset.Icc 1 T, ‖u k - uStar‖ ^ 2 ≤ (T : ℝ) * M := by
    simpa [hcard] using Finset.sum_le_sum hu
  calc (1 / (T : ℝ)) ^ 2 * ‖∑ k ∈ Finset.Icc 1 T, (u k - uStar)‖ ^ 2
      ≤ (1 / (T : ℝ)) ^ 2 * ((T : ℝ) * ((T : ℝ) * M)) := by gcongr; exact hcs.trans (by gcongr)
    _ = M := by field_simp

private lemma ergodic_two_mul_alpha_Icc_gap_le {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {zSeq : ℕ → JointEuclid m n} {T : ℕ} {α : ℝ} (hT : 1 ≤ T) (hα : 0 < α)
    (hf : HasPartialGrads f gx gy) (hcc : IsConvexConcave f)
    (x : Euclid m) (y : Euclid n) :
    let xBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointX (zSeq k)
    let yBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointY (zSeq k)
    2 * α * (T : ℝ) * (f xBar y - f x yBar) ≤
      ∑ k ∈ Finset.Icc 1 T,
        2 * α * ⟪saddleOp gx gy (zSeq k), zSeq k - mkJoint x y⟫_ℝ := by
  dsimp only
  have hgrad := hasPartialGrads_iff.mp hf
  have hconv := isConvexConcave_iff.mp hcc
  let seq : ℕ → JointEuclid m n := fun j ↦ zSeq (j + 1)
  have hgap := Optimization.saddle_gap_ergodicAvg_le
    (X := Set.univ) (Y := Set.univ)
    (fun y' _ ↦ hconv.1 y') (fun x' _ ↦ hconv.2 x')
    (fun x' _ y' _ ↦ hgrad.1 x' y') (fun x' _ y' _ ↦ hgrad.2 x' y')
    (seq := seq) hT (fun j _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)
    (w := mkJoint x y) ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hshift_x :
      (∑ k ∈ Finset.Icc 1 T, jointX (zSeq k)) = ∑ j ∈ Finset.range T, (seq j).fst := by
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hshift_y :
      (∑ k ∈ Finset.Icc 1 T, jointY (zSeq k)) = ∑ j ∈ Finset.range T, (seq j).snd := by
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have havg_x : (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointX (zSeq k) =
      (Optimization.ergodicAvg seq T).fst := by
    rw [hshift_x, Optimization.ergodicAvg_prod_fst, Optimization.ergodicAvg_def, one_div]
  have havg_y : (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointY (zSeq k) =
      (Optimization.ergodicAvg seq T).snd := by
    rw [hshift_y, Optimization.ergodicAvg_prod_snd, Optimization.ergodicAvg_def, one_div]
  have hsum_eq :
      (∑ j ∈ Finset.range T, ⟪seq j - mkJoint x y, Optimization.saddleGradOp gx gy (seq j)⟫_ℝ) =
        ∑ k ∈ Finset.Icc 1 T, ⟪saddleOp gx gy (zSeq k), zSeq k - mkJoint x y⟫_ℝ := by
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun j _ ↦ real_inner_comm _ _)
  rw [havg_x, havg_y]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * α * (T : ℝ))
  have hcancel : 2 * α * (T : ℝ) * ((T : ℝ)⁻¹ *
      ∑ j ∈ Finset.range T, ⟪seq j - mkJoint x y, Optimization.saddleGradOp gx gy (seq j)⟫_ℝ) =
      ∑ k ∈ Finset.Icc 1 T, 2 * α * ⟪saddleOp gx gy (zSeq k), zSeq k - mkJoint x y⟫_ℝ := by
    rw [hsum_eq, ← mul_assoc, mul_assoc (2 * α), mul_inv_cancel₀ hT_pos.ne', mul_one,
      Finset.mul_sum]
  exact hmul.trans_eq hcancel

/-- Ergodic restricted primal-dual gap convergence rate for delayed gradient descent-ascent on
smooth convex-concave problems with bounded gradients. -/
theorem dgda_theorem2 {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {G L α : ℝ} {τ : ℕ → ℕ} {τ_max T : ℕ} {z₁ : JointEuclid m n}
    {xStar : Euclid m} {yStar : Euclid n}
    (hf : HasPartialGrads f gx gy) (hcc : IsConvexConcave f)
    (hG : SatisfiesAssumption1 gx gy G) (hL : SatisfiesAssumption2 gx gy L)
    (hτ : IsBoundedDelaySeq τ τ_max)
    (hs : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hT : 1 ≤ T) (hα : α = 1 / (2 * Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ)))) :
    let zStar := mkJoint xStar yStar
    let B := max (‖z₁ - zStar‖ ^ 2) G
    let H_set : Set (JointEuclid m n) := {z | ‖z - zStar‖ ^ 2 ≤ 10 * B}
    let xBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointX (dgdaSeq gx gy α τ z₁ (k : ℤ))
    let yBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, jointY (dgdaSeq gx gy α τ z₁ (k : ℤ))
    sSup ((fun y ↦ f xBar y) '' {y | mkJoint xBar y ∈ H_set}) -
      sInf ((fun x ↦ f x yBar) '' {x | mkJoint x yBar ∈ H_set}) ≤
        44 * B * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) := by
  intro zStar B H_set xBar yBar
  have hG1 := satisfiesAssumption1_iff.mp hG
  have hL1 := satisfiesAssumption2_iff.mp hL
  have hG_gt1 : 1 < G := hG1.1
  have hL_gt1 : 1 < L := hL1.1
  have hτ_ge1 : (1 : ℝ) ≤ (τ_max : ℝ) := by exact_mod_cast hτ.1
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLGT_pos : 0 < L * G * (τ_max : ℝ) * (T : ℝ) := by positivity
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hlem6 := dgda_lemma6 (z₁ := z₁) hf hcc hG hL hτ hs hT hα_pos hα.le
  have hr1_le : ‖z₁ - zStar‖ ^ 2 ≤ B := le_max_left _ _
  have hG_le : G ≤ B := le_max_right _ _
  have hB_nonneg : 0 ≤ B := by linarith
  have hsqrtB_le : Real.sqrt B ≤ B := by
    calc Real.sqrt B ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = B := Real.sqrt_sq hB_nonneg
  have hsqrt5 : Real.sqrt 5 ≤ 9 / 4 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt10 : Real.sqrt 10 ≤ 13 / 4 := by rw [Real.sqrt_le_iff]; norm_num
  have hcard_Icc : (Finset.Icc 1 T).card = T := by simp
  have hxBar_mem : yStar ∈ {y | mkJoint xBar y ∈ H_set} := by
    change ‖mkJoint xBar yStar - zStar‖ ^ 2 ≤ 10 * B
    have hdiff : mkJoint xBar yStar - zStar = mkJoint (xBar - xStar) 0 := by
      change mkJoint (xBar - xStar) (yStar - yStar) = mkJoint (xBar - xStar) 0; rw [sub_self]
    rw [hdiff, norm_mkJoint_sq]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    refine avg_dist_sq_le hT _ xStar fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_bound := hlem6 k hk.1 hk.2
    rw [show dgdaSeq gx gy α τ z₁ (k : ℤ) - zStar =
      mkJoint (jointX (dgdaSeq gx gy α τ z₁ (k : ℤ)) - xStar)
        (jointY (dgdaSeq gx gy α τ z₁ (k : ℤ)) - yStar) from rfl, norm_mkJoint_sq] at hk_bound
    linarith [sq_nonneg ‖jointY (dgdaSeq gx gy α τ z₁ (k : ℤ)) - yStar‖]
  have hyBar_mem : xStar ∈ {x | mkJoint x yBar ∈ H_set} := by
    change ‖mkJoint xStar yBar - zStar‖ ^ 2 ≤ 10 * B
    have hdiff : mkJoint xStar yBar - zStar = mkJoint 0 (yBar - yStar) := by
      change mkJoint (xStar - xStar) (yBar - yStar) = mkJoint 0 (yBar - yStar); rw [sub_self]
    rw [hdiff, norm_mkJoint_sq]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    refine avg_dist_sq_le hT _ yStar fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_bound := hlem6 k hk.1 hk.2
    rw [show dgdaSeq gx gy α τ z₁ (k : ℤ) - zStar =
      mkJoint (jointX (dgdaSeq gx gy α τ z₁ (k : ℤ)) - xStar)
        (jointY (dgdaSeq gx gy α τ z₁ (k : ℤ)) - yStar) from rfl, norm_mkJoint_sq] at hk_bound
    linarith [sq_nonneg ‖jointX (dgdaSeq gx gy α τ z₁ (k : ℤ)) - xStar‖]
  have hSy_nonempty : ((fun y ↦ f xBar y) '' {y | mkJoint xBar y ∈ H_set}).Nonempty :=
    ⟨f xBar yStar, yStar, hxBar_mem, rfl⟩
  have hSx_nonempty : ((fun x ↦ f x yBar) '' {x | mkJoint x yBar ∈ H_set}).Nonempty :=
    ⟨f xStar yBar, xStar, hyBar_mem, rfl⟩
  set S_rate := Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ))
  have hpair_bound : ∀ x y, mkJoint x yBar ∈ H_set → mkJoint xBar y ∈ H_set →
      f xBar y - f x yBar ≤ 44 * B * S_rate := by
    intro x y hx hy
    have herg : 2 * α * (T : ℝ) * (f xBar y - f x yBar) ≤
        ∑ k ∈ Finset.Icc 1 T,
          2 * α * ⟪saddleOp gx gy (dgdaSeq gx gy α τ z₁ (k : ℤ)),
            dgdaSeq gx gy α τ z₁ (k : ℤ) - mkJoint x y⟫_ℝ :=
      ergodic_two_mul_alpha_Icc_gap_le (zSeq := fun k : ℕ ↦ dgdaSeq gx gy α τ z₁ (k : ℤ))
        hT hα_pos hf hcc x y
    have hx_norm : ‖x - xStar‖ ^ 2 ≤ 10 * B := by
      have h1 : ‖mkJoint x yBar - zStar‖ ^ 2 ≤ 10 * B := hx
      rw [show mkJoint x yBar - zStar = mkJoint (x - xStar) (yBar - yStar) from rfl,
        norm_mkJoint_sq] at h1
      linarith [sq_nonneg ‖yBar - yStar‖]
    have hy_norm : ‖y - yStar‖ ^ 2 ≤ 10 * B := by
      have h1 : ‖mkJoint xBar y - zStar‖ ^ 2 ≤ 10 * B := hy
      rw [show mkJoint xBar y - zStar = mkJoint (xBar - xStar) (y - yStar) from rfl,
        norm_mkJoint_sq] at h1
      linarith [sq_nonneg ‖xBar - xStar‖]
    have hlem6' : ∀ k : ℕ, 1 ≤ k → k ≤ T →
        ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - zStar‖ ^ 2 ≤ 10 * B := hlem6
    clear_value B H_set xBar yBar
    set z := mkJoint x y
    have hz_norm_sq : ‖z - zStar‖ ^ 2 ≤ 20 * B := by
      rw [show z - zStar = mkJoint (x - xStar) (y - yStar) from rfl, norm_mkJoint_sq]; linarith
    have hz_norm : ‖z - zStar‖ ≤ 2 * Real.sqrt 5 * Real.sqrt B := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      calc Real.sqrt (‖z - zStar‖ ^ 2) ≤ Real.sqrt (20 * B) := Real.sqrt_le_sqrt hz_norm_sq
        _ = 2 * Real.sqrt 5 * Real.sqrt B := by
            rw [show (20 : ℝ) * B = 2 ^ 2 * (5 * B) by ring, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num), Real.sqrt_mul (by norm_num), mul_assoc]
    have hz1_norm : ‖z₁ - zStar‖ ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hr1_le
    have hz1z_sq : ‖z₁ - z‖ ^ 2 ≤ 30 * B := by
      have htri : ‖z₁ - z‖ ≤ (1 + 2 * Real.sqrt 5) * Real.sqrt B := by
        calc ‖z₁ - z‖ ≤ ‖z₁ - zStar‖ + ‖zStar - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖z₁ - zStar‖ + ‖z - zStar‖ := by rw [norm_sub_rev zStar z]
          _ ≤ (1 + 2 * Real.sqrt 5) * Real.sqrt B := by linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      rw [mul_pow, Real.sq_sqrt hB_nonneg] at hsq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have h20 : Real.sqrt 2 * Real.sqrt 10 = 2 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 10 = 2 ^ 2 * 5 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hzkz_bound : ∀ k : ℕ, 1 ≤ k → k ≤ T →
        Real.sqrt 2 * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ ≤ 11 * B := by
      intro k hk1 hkT
      have hzk_star : ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - zStar‖ ≤ Real.sqrt 10 * Real.sqrt B := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (hlem6' k hk1 hkT)
      have htri : ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ ≤
          (Real.sqrt 10 + 2 * Real.sqrt 5) * Real.sqrt B := by
        calc ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖
            ≤ ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - zStar‖ + ‖zStar - z‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - zStar‖ + ‖z - zStar‖ := by rw [norm_sub_rev zStar z]
          _ ≤ (Real.sqrt 10 + 2 * Real.sqrt 5) * Real.sqrt B := by linarith
      calc Real.sqrt 2 * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖
          ≤ Real.sqrt 2 * ((Real.sqrt 10 + 2 * Real.sqrt 5) * Real.sqrt B) := by gcongr
        _ = (2 * Real.sqrt 10 + 2 * Real.sqrt 5) * Real.sqrt B := by
            calc Real.sqrt 2 * ((Real.sqrt 10 + 2 * Real.sqrt 5) * Real.sqrt B)
                = (Real.sqrt 2 * Real.sqrt 10 + 2 * (Real.sqrt 2 * Real.sqrt 5)) * Real.sqrt B := by
                  ring
              _ = (2 * Real.sqrt 10 + 2 * Real.sqrt 5) * Real.sqrt B := by rw [h20, h10]; ring
        _ ≤ 11 * Real.sqrt B := by gcongr; linarith
        _ ≤ 11 * B := by gcongr
    have htele : ∑ k ∈ Finset.Icc 1 T,
        (‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ ^ 2 -
          ‖dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - z‖ ^ 2) ≤ ‖z₁ - z‖ ^ 2 := by
      have hreindex : ∑ k ∈ Finset.Icc 1 T,
          (‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ ^ 2 -
            ‖dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - z‖ ^ 2) =
          ∑ j ∈ Finset.range T,
            (‖dgdaSeq gx gy α τ z₁ ((j + 1 : ℕ) : ℤ) - z‖ ^ 2 -
              ‖dgdaSeq gx gy α τ z₁ ((j + 2 : ℕ) : ℤ) - z‖ ^ 2) := by
        symm
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
            by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
      have hbase : dgdaSeq gx gy α τ z₁ ((0 + 1 : ℕ) : ℤ) = z₁ :=
        dgdaSeq_of_le_one (le_rfl : (1 : ℤ) ≤ 1)
      rw [hreindex,
        Finset.sum_range_sub' (fun j ↦ ‖dgdaSeq gx gy α τ z₁ ((j + 1 : ℕ) : ℤ) - z‖ ^ 2) T, hbase]
      linarith [sq_nonneg ‖dgdaSeq gx gy α τ z₁ ((T + 1 : ℕ) : ℤ) - z‖]
    have hsum_inner : ∑ k ∈ Finset.Icc 1 T,
        2 * α * ⟪saddleOp gx gy (dgdaSeq gx gy α τ z₁ (k : ℤ)),
          dgdaSeq gx gy α τ z₁ (k : ℤ) - z⟫_ℝ ≤
        ‖z₁ - z‖ ^ 2 +
          (T : ℝ) * (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2) := by
      have hstep_sum : ∑ k ∈ Finset.Icc 1 T,
            2 * α * ⟪saddleOp gx gy (dgdaSeq gx gy α τ z₁ (k : ℤ)),
              dgdaSeq gx gy α τ z₁ (k : ℤ) - z⟫_ℝ ≤
          ∑ k ∈ Finset.Icc 1 T,
            ((‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ ^ 2 -
              ‖dgdaSeq gx gy α τ z₁ ((k + 1 : ℕ) : ℤ) - z‖ ^ 2) +
              (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hstep := dgda_step_inner_bound hG hL hτ hα_pos.le hk.1 (z₁ := z₁) (z := z)
        have hzk := hzkz_bound k hk.1 hk.2
        have hmul : 4 * Real.sqrt 2 * α ^ 2 * L * G * (τ_max : ℝ) *
            ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ ≤
            4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) := by
          rw [show 4 * Real.sqrt 2 * α ^ 2 * L * G * (τ_max : ℝ) *
            ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖ =
            4 * α ^ 2 * L * G * (τ_max : ℝ) *
              (Real.sqrt 2 * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - z‖) by ring]
          gcongr
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard_Icc, nsmul_eq_mul] at hstep_sum
      linarith
    clear_value zStar z
    have h2αT_pos : 0 < 2 * α * (T : ℝ) := by positivity
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hT_ne : (T : ℝ) ≠ 0 := by positivity
    have hsqrt_ne : Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hLGT_pos).ne'
    have hdiv : f xBar y - f x yBar ≤
        (30 * B) / (2 * α * (T : ℝ)) +
          (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2) / (2 * α) := by
      have hdiv1 := (le_div_iff₀ h2αT_pos).mpr (by linarith :
        (f xBar y - f x yBar) * (2 * α * (T : ℝ)) ≤
          30 * B + (T : ℝ) * (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2))
      rw [show (30 * B + (T : ℝ) *
        (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2)) / (2 * α * (T : ℝ)) =
        (30 * B) / (2 * α * (T : ℝ)) +
          (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2) / (2 * α) by
        field_simp] at hdiv1
      exact hdiv1
    have hα_rate : 1 / (2 * α * (T : ℝ)) = S_rate := by
      rw [hα]; dsimp only [S_rate]
      rw [show 1 / (2 * (1 / (2 * Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ)))) * (T : ℝ)) =
        Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ)) / (T : ℝ) by field_simp]
      refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, Real.sq_sqrt hLGT_pos.le, Real.sq_sqrt (by positivity)]; field_simp
    have hαLGτ_rate : α * L * G * (τ_max : ℝ) = (1 / 2) * S_rate := by
      rw [hα]; dsimp only [S_rate]
      rw [show 1 / (2 * Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ))) * L * G * (τ_max : ℝ) =
        (1 / 2) * ((L * G * (τ_max : ℝ)) / Real.sqrt (L * G * (τ_max : ℝ) * (T : ℝ))) by
          field_simp]
      congr 1
      refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, Real.sq_sqrt hLGT_pos.le, Real.sq_sqrt (by positivity)]; field_simp
    have hterm1 : (30 * B) / (2 * α * (T : ℝ)) = 30 * B * S_rate := by
      rw [div_eq_mul_one_div, hα_rate]
    have hBS_nonneg : 0 ≤ B * S_rate := mul_nonneg hB_nonneg (Real.sqrt_nonneg _)
    have hterm2 : (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2) / (2 * α) ≤
        12 * B * S_rate := by
      rw [show (4 * α ^ 2 * L * G * (τ_max : ℝ) * (11 * B) + 2 * α ^ 2 * G ^ 2) / (2 * α) =
        22 * B * (α * L * G * (τ_max : ℝ)) + α * G ^ 2 by field_simp; ring, hαLGτ_rate]
      have hLτ : 1 ≤ L * (τ_max : ℝ) := by nlinarith
      have hGB : G ≤ (L * (τ_max : ℝ)) * B := by nlinarith
      have hG2_le : α * G ^ 2 ≤ (α * L * G * (τ_max : ℝ)) * B := by
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hGB (by positivity : 0 ≤ G)) hα_pos.le
        linarith [show α * (G * G) = α * G ^ 2 by ring,
          show α * (L * (τ_max : ℝ) * B * G) = (α * L * G * (τ_max : ℝ)) * B by ring]
      rw [hαLGτ_rate] at hG2_le
      linarith [show 22 * B * ((1 / 2) * S_rate) = 11 * (B * S_rate) by ring,
        show (1 / 2) * S_rate * B = (1 / 2) * (B * S_rate) by ring,
        show 12 * B * S_rate = 12 * (B * S_rate) by ring]
    linarith
  rw [sub_le_iff_le_add]
  refine csSup_le hSy_nonempty ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [add_comm (44 * B * S_rate), ← sub_le_iff_le_add]
  refine le_csInf hSx_nonempty ?_
  rintro _ ⟨x, hx, rfl⟩
  linarith [hpair_bound x y hx hy]


end Papers.arxiv_2307_06886
