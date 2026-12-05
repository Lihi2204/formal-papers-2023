module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.FirstOrderSystem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exact Rotated Prandtl–Meyer Wave, Compact $C^3$ Hermite Bump, and Characteristic Inversion

Analytic constructions supporting the refutation of `Theorem \ref{thm:main}` (lines 423–487)
in Yannis Angelopoulos, *Supersonic flow past an airfoil* (`arXiv:2312.17408`,
`supersonic.tex`) under standard Lean axioms:

1. Monatomic polytropic EOS ($\gamma = 5 / 3$, $C = 1$, $H_0 = 2$): `monatomicBernoulliEOS`.
2. Exact rotated Prandtl–Meyer curve on $[1 / 2, 1]$: `pmU1`, `pmU2`, `pmLambdaMinus`,
   `pmLambdaPlus`, derivatives, characteristic identities, $C^3$ regularity, and bounds.
3. Degree-$7$ $C^3$ Hermite step `hermiteStep` and compact bump `bumpM` with sharp bounds.
4. Global characteristic inversion `charInv`, $C^3$ regularity, partial derivatives, and
   $\partial_y \xi + \lambda(\xi)\,\partial_x \xi = 0$.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) for the refutation of
`Theorem \ref{thm:main}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Set Filter Topology

/-! ### 1. Monatomic Polytropic Ideal Gas Equation of State -/

/-- Monatomic polytropic ideal gas Bernoulli EOS with $C = 1$, $\gamma = 5 / 3$, $H_0 = 2$. -/
def monatomicBernoulliEOS : BernoulliEOS :=
  polytropicBernoulliEOS 1 (5 / 3) 2 zero_lt_one (by norm_num) (by norm_num)
theorem monatomicBernoulliEOS_def :
    monatomicBernoulliEOS =
      polytropicBernoulliEOS 1 (5 / 3) 2 zero_lt_one (by norm_num) (by norm_num) := by rfl
private lemma monatomicBernoulliEOS_qCr_eq :
    monatomicBernoulliEOS.qCr = Real.sqrt (2 * ((5 : ℝ) / 3 - 1) / (5 / 3 + 1) * 2) := rfl
private lemma monatomicBernoulliEOS_qMax_eq :
    monatomicBernoulliEOS.qMax = Real.sqrt (2 * 2) := rfl
/-- Critical sonic speed of `monatomicBernoulliEOS` is $q_{\mathrm{cr}} = 1$. -/
@[simp] theorem monatomicBernoulliEOS_qCr : monatomicBernoulliEOS.qCr = 1 := by
  rw [monatomicBernoulliEOS_qCr_eq]; norm_num
/-- Maximal speed of `monatomicBernoulliEOS` is $q_{\max} = 2$. -/
@[simp] theorem monatomicBernoulliEOS_qMax : monatomicBernoulliEOS.qMax = 2 := by
  rw [monatomicBernoulliEOS_qMax_eq, show (2 * 2 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
/-- Sound speed formula $c(q) = \sqrt{(4 - q^2) / 3}$ for `monatomicBernoulliEOS` on $(0, 2)$. -/
theorem monatomicBernoulliEOS_soundSpeed_eq {q : ℝ} (hq : q ∈ Ioo 0 2) :
    monatomicBernoulliEOS.soundSpeed q = Real.sqrt ((4 - q ^ 2) / 3) := by
  have hq' : q ∈ Ioo 0 monatomicBernoulliEOS.qMax := by rwa [monatomicBernoulliEOS_qMax]
  rw [monatomicBernoulliEOS_def] at hq' ⊢
  rw [polytropicBernoulliEOS_soundSpeed_eq zero_lt_one (by norm_num) (by norm_num) hq']
  congr 1; ring
/-- Squared sound speed formula $c(q)^2 = (4 - q^2) / 3$ on $(0, 2)$. -/
theorem monatomicBernoulliEOS_soundSpeed_sq {q : ℝ} (hq : q ∈ Ioo 0 2) :
    monatomicBernoulliEOS.soundSpeed q ^ 2 = (4 - q ^ 2) / 3 := by
  rw [monatomicBernoulliEOS_soundSpeed_eq hq, Real.sq_sqrt]; nlinarith [hq.1, hq.2]

/-! ### 2. Exact Rotated Prandtl–Meyer Curve -/

/-- Unrotated first Prandtl–Meyer velocity component $V_1(w) = 2 w^3 / (4 + w^2)^{3/2}$. -/
def pmV1 (w : ℝ) : ℝ := 2 * w ^ 3 / (4 + w ^ 2) ^ ((3 : ℝ) / 2)
/-- Unrotated second Prandtl–Meyer velocity component $V_2(w) = 2(4 + 3 w^2)/(4 + w^2)^{3/2}$. -/
def pmV2 (w : ℝ) : ℝ := 2 * (4 + 3 * w ^ 2) / (4 + w ^ 2) ^ ((3 : ℝ) / 2)
/-- Rotated first velocity component $u_1(w)$ along the Prandtl–Meyer simple-wave curve. -/
def pmU1 (w : ℝ) : ℝ :=
  -(1 / (5 * Real.sqrt 2)) * pmV2 w + (7 / (5 * Real.sqrt 2)) * pmV1 w
/-- Rotated second velocity component $u_2(w)$ along the Prandtl–Meyer simple-wave curve. -/
def pmU2 (w : ℝ) : ℝ :=
  (7 / (5 * Real.sqrt 2)) * pmV2 w + (1 / (5 * Real.sqrt 2)) * pmV1 w
/-- Asymptotic flow speed $K = \sqrt{8 / 5}$ attained at $w = 1$. -/
def pmK : ℝ := Real.sqrt (8 / 5)
/-- Smaller-branch characteristic slope $\lambda_-(w)$ along the Prandtl–Meyer curve. -/
def pmLambdaMinus (w : ℝ) : ℝ := (4 - 28 * w - w ^ 2) / (28 + 4 * w - 7 * w ^ 2)
/-- Larger-branch characteristic slope $\lambda_+(w)$ along the Prandtl–Meyer curve. -/
def pmLambdaPlus (w : ℝ) : ℝ :=
  -2 * pmU1 w * pmU2 w / (4 / (4 + w ^ 2) - pmU1 w ^ 2) - pmLambdaMinus w
/-- Exact derivative $u_1'(w)$ of `pmU1`. -/
def pmU1Deriv (w : ℝ) : ℝ :=
  6 * w * (w ^ 2 + 28 * w - 4) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2))
/-- Exact derivative $u_2'(w)$ of `pmU2`. -/
def pmU2Deriv (w : ℝ) : ℝ :=
  6 * w * (28 + 4 * w - 7 * w ^ 2) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2))
/-- Exact derivative $\lambda_-'(w)$ of `pmLambdaMinus`. -/
def pmLambdaMinusDeriv (w : ℝ) : ℝ := -200 * (4 + w ^ 2) / (28 + 4 * w - 7 * w ^ 2) ^ 2
theorem pmV1_def (w : ℝ) : pmV1 w = 2 * w ^ 3 / (4 + w ^ 2) ^ ((3 : ℝ) / 2) := by rfl
theorem pmV2_def (w : ℝ) : pmV2 w = 2 * (4 + 3 * w ^ 2) / (4 + w ^ 2) ^ ((3 : ℝ) / 2) := by rfl
theorem pmU1_def (w : ℝ) :
    pmU1 w = -(1 / (5 * Real.sqrt 2)) * pmV2 w + (7 / (5 * Real.sqrt 2)) * pmV1 w := by rfl
theorem pmU2_def (w : ℝ) :
    pmU2 w = (7 / (5 * Real.sqrt 2)) * pmV2 w + (1 / (5 * Real.sqrt 2)) * pmV1 w := by rfl
theorem pmK_def : pmK = Real.sqrt (8 / 5) := by rfl
theorem pmLambdaMinus_def (w : ℝ) :
    pmLambdaMinus w = (4 - 28 * w - w ^ 2) / (28 + 4 * w - 7 * w ^ 2) := by rfl
theorem pmLambdaPlus_def (w : ℝ) :
    pmLambdaPlus w =
      -2 * pmU1 w * pmU2 w / (4 / (4 + w ^ 2) - pmU1 w ^ 2) - pmLambdaMinus w := by rfl
theorem pmU1Deriv_def (w : ℝ) :
    pmU1Deriv w =
      6 * w * (w ^ 2 + 28 * w - 4) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2)) := by rfl
theorem pmU2Deriv_def (w : ℝ) :
    pmU2Deriv w =
      6 * w * (28 + 4 * w - 7 * w ^ 2) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2)) := by rfl
theorem pmLambdaMinusDeriv_def (w : ℝ) :
    pmLambdaMinusDeriv w = -200 * (4 + w ^ 2) / (28 + 4 * w - 7 * w ^ 2) ^ 2 := by rfl
private lemma euler2x2CharPoly_eq (c u₁ u₂ lam : ℝ) :
    euler2x2CharPoly c u₁ u₂ lam =
      lam ^ 2 + (2 * u₁ * u₂ / (c ^ 2 - u₁ ^ 2)) * lam + (c ^ 2 - u₂ ^ 2) / (c ^ 2 - u₁ ^ 2) :=
  rfl
private lemma euler2x2EigenvaluePlus_eq (c u₁ u₂ : ℝ) :
    euler2x2EigenvaluePlus c u₁ u₂ =
      (-u₁ * u₂ + Real.sqrt (c ^ 2 * (-c ^ 2 + u₁ ^ 2 + u₂ ^ 2))) / (c ^ 2 - u₁ ^ 2) := rfl
private lemma euler2x2EigenvalueMinus_eq (c u₁ u₂ : ℝ) :
    euler2x2EigenvalueMinus c u₁ u₂ =
      (-u₁ * u₂ - Real.sqrt (c ^ 2 * (-c ^ 2 + u₁ ^ 2 + u₂ ^ 2))) / (c ^ 2 - u₁ ^ 2) := rfl
private lemma four_add_sq_pos (w : ℝ) : 0 < 4 + w ^ 2 := by positivity
private lemma rpow_half_sq (w : ℝ) (k : ℕ) :
    ((4 + w ^ 2) ^ ((k : ℝ) / 2)) ^ 2 = (4 + w ^ 2) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (four_add_sq_pos w).le,
    show (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
private lemma pmDenom32_sq (w : ℝ) :
    (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = 50 * (4 + w ^ 2) ^ 3 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) / 2 by norm_num, rpow_half_sq]; ring
private lemma pmU1_eq (w : ℝ) :
    pmU1 w = 2 * (7 * w ^ 3 - 3 * w ^ 2 - 4) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [pmU1_def, pmV1_def, pmV2_def]; have h4 := four_add_sq_pos w
  field_simp [show Real.sqrt 2 ≠ 0 by positivity, (Real.rpow_pos_of_pos h4 _).ne']; ring
private lemma pmU2_eq (w : ℝ) :
    pmU2 w = 2 * (w ^ 3 + 21 * w ^ 2 + 28) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [pmU2_def, pmV1_def, pmV2_def]; have h4 := four_add_sq_pos w
  field_simp [show Real.sqrt 2 ≠ 0 by positivity, (Real.rpow_pos_of_pos h4 _).ne']; ring
private lemma pmU1_sq_eq (w : ℝ) :
    pmU1 w ^ 2 = 4 * (7 * w ^ 3 - 3 * w ^ 2 - 4) ^ 2 / (50 * (4 + w ^ 2) ^ 3) := by
  rw [pmU1_eq, div_pow, pmDenom32_sq]; ring
private lemma pmU2_sq_eq (w : ℝ) :
    pmU2 w ^ 2 = 4 * (w ^ 3 + 21 * w ^ 2 + 28) ^ 2 / (50 * (4 + w ^ 2) ^ 3) := by
  rw [pmU2_eq, div_pow, pmDenom32_sq]; ring
/-- At $w = 1$, $u_1(1) = 0$. -/
@[simp] theorem pmU1_one : pmU1 1 = 0 := by rw [pmU1_eq]; norm_num
/-- At $w = 1$, $u_2(1) = K = \sqrt{8 / 5}$. -/
@[simp] theorem pmU2_one : pmU2 1 = pmK := by
  rw [pmK_def, ← Real.sqrt_sq (by rw [pmU2_eq]; positivity : 0 ≤ pmU2 1), pmU2_sq_eq]; norm_num
/-- At $w = 1$, $\lambda_-(1) = -1$. -/
@[simp] theorem pmLambdaMinus_one : pmLambdaMinus 1 = -1 := by rw [pmLambdaMinus_def]; norm_num
/-- At $w = 1$, $\lambda_+(1) = 1$. -/
@[simp] theorem pmLambdaPlus_one : pmLambdaPlus 1 = 1 := by
  rw [pmLambdaPlus_def, pmU1_one, pmLambdaMinus_one]; norm_num
/-- Exact squared speed identity $u_1(w)^2 + u_2(w)^2 = 4(w^2 + 1)/(w^2 + 4)$. -/
theorem pmU1_sq_add_pmU2_sq (w : ℝ) :
    pmU1 w ^ 2 + pmU2 w ^ 2 = 4 * (w ^ 2 + 1) / (w ^ 2 + 4) := by
  rw [pmU1_sq_eq, pmU2_sq_eq]; have h4 := four_add_sq_pos w
  field_simp [h4.ne', show w ^ 2 + 4 ≠ 0 by linarith]; ring
/-- Along $w \in [1 / 2, 1]$, the flow speed lies strictly in the supersonic range $(1, 2)$. -/
theorem pmSpeed_mem_Ioo {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    flowSpeed (pmU1 w) (pmU2 w) ∈ Ioo 1 2 := by
  have hsq : flowSpeed (pmU1 w) (pmU2 w) ^ 2 = 4 * (w ^ 2 + 1) / (w ^ 2 + 4) := by
    rw [flowSpeed_sq, pmU1_sq_add_pmU2_sq]
  have hpos : 0 < w ^ 2 + 4 := by positivity
  have h1 : 1 < flowSpeed (pmU1 w) (pmU2 w) ^ 2 := by rw [hsq, one_lt_div hpos]; nlinarith [hw.1]
  have h4 : flowSpeed (pmU1 w) (pmU2 w) ^ 2 < 4 := by
    rw [hsq, div_lt_iff₀ hpos]; nlinarith [hw.1, hw.2]
  exact ⟨by nlinarith [flowSpeed_nonneg (pmU1 w) (pmU2 w)],
    by nlinarith [flowSpeed_nonneg (pmU1 w) (pmU2 w)]⟩
/-- Along $w \in [1 / 2, 1]$, the squared sound speed equals $4 / (4 + w^2)$. -/
theorem pmSoundSpeed_sq {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)) ^ 2 = 4 / (4 + w ^ 2) := by
  have hm := pmSpeed_mem_Ioo hw; have h4 := four_add_sq_pos w
  rw [monatomicBernoulliEOS_soundSpeed_sq ⟨by linarith [hm.1], hm.2⟩, flowSpeed_sq,
    pmU1_sq_add_pmU2_sq]
  field_simp [h4.ne', show w ^ 2 + 4 ≠ 0 by linarith]; ring
private lemma pmSoundSpeed_sq_sub_pmU1_sq_pos_Ioo {w : ℝ} (hw : w ∈ Ioo (1 / 4) (3 / 2)) :
    0 < 4 / (4 + w ^ 2) - pmU1 w ^ 2 := by
  rw [pmU1_sq_eq]; have h4 := four_add_sq_pos w
  rw [show 4 / (4 + w ^ 2) - 4 * (7 * w ^ 3 - 3 * w ^ 2 - 4) ^ 2 / (50 * (4 + w ^ 2) ^ 3) =
      (200 * (4 + w ^ 2) ^ 2 - 4 * (7 * w ^ 3 - 3 * w ^ 2 - 4) ^ 2) / (50 * (4 + w ^ 2) ^ 3) by
    field_simp [h4.ne']; ring]
  apply div_pos _ (by positivity)
  have hw0 : 0 < w := by linarith [hw.1]
  have hw2 : w ^ 2 ≤ 9 / 4 := by nlinarith [hw.1, hw.2]
  have hw3 : 0 ≤ w ^ 3 ∧ w ^ 3 ≤ 27 / 8 := ⟨by positivity, by nlinarith [hw.1, hw.2]⟩
  nlinarith [sq_nonneg w, show (7 * w ^ 3 - 3 * w ^ 2 - 4) ^ 2 ≤ 400 by nlinarith]
/-- On $w \in [1 / 2, 1]$, the hyperbolicity denominator $4 / (4 + w^2) - u_1(w)^2$ is positive. -/
theorem pmSoundSpeed_sq_sub_pmU1_sq_pos {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    0 < 4 / (4 + w ^ 2) - pmU1 w ^ 2 :=
  pmSoundSpeed_sq_sub_pmU1_sq_pos_Ioo ⟨by linarith [hw.1], by linarith [hw.2]⟩
private lemma pmDenom_pos_Ioo {w : ℝ} (hw : w ∈ Ioo (1 / 4) (3 / 2)) :
    0 < 28 + 4 * w - 7 * w ^ 2 := by nlinarith [hw.1, hw.2]
private lemma hasDerivAt_div_rpow32 {f : ℝ → ℝ} {f' w : ℝ} (hf : HasDerivAt f f' w) :
    HasDerivAt (fun t ↦ f t / (4 + t ^ 2) ^ ((3 : ℝ) / 2))
      ((f' * (4 + w ^ 2) - 3 * w * f w) / (4 + w ^ 2) ^ ((5 : ℝ) / 2)) w := by
  have h4 := four_add_sq_pos w
  have hb : HasDerivAt (fun t : ℝ ↦ 4 + t ^ 2) (2 * w) w :=
    ((hasDerivAt_const w (4 : ℝ)).add (hasDerivAt_pow 2 w)).congr_deriv (by ring)
  refine (hf.div (hb.rpow_const (p := (3 : ℝ) / 2) (Or.inl h4.ne'))
    (Real.rpow_pos_of_pos h4 _).ne').congr_deriv ?_
  have h1 : (4 + w ^ 2) ^ ((1 : ℝ) / 2) * (4 + w ^ 2) = (4 + w ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add_one h4.ne']; norm_num
  have h3 : ((4 + w ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 =
      (4 + w ^ 2) ^ ((5 : ℝ) / 2) * (4 + w ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add h4, ← Real.rpow_natCast, ← Real.rpow_mul h4.le]; norm_num
  rw [show ((3 : ℝ) / 2) - 1 = 1 / 2 by norm_num, h3, ← h1]
  field_simp [(Real.rpow_pos_of_pos h4 _).ne']
private lemma hasDerivAt_pmV1 (w : ℝ) :
    HasDerivAt pmV1 (24 * w ^ 2 / (4 + w ^ 2) ^ ((5 : ℝ) / 2)) w :=
  (hasDerivAt_div_rpow32 (show HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (6 * w ^ 2) w from
    ((hasDerivAt_pow 3 w).const_mul 2).congr_deriv (by ring))).congr_deriv (by ring)
private lemma hasDerivAt_pmV2 (w : ℝ) :
    HasDerivAt pmV2 (6 * w * (4 - w ^ 2) / (4 + w ^ 2) ^ ((5 : ℝ) / 2)) w :=
  (hasDerivAt_div_rpow32 (show HasDerivAt (fun t : ℝ ↦ 2 * (4 + 3 * t ^ 2)) (12 * w) w from
    (((hasDerivAt_const w (4 : ℝ)).add ((hasDerivAt_pow 2 w).const_mul 3)).const_mul 2).congr_deriv
      (by ring))).congr_deriv (by ring)
/-- Exact derivative of `pmU1` on $\mathbb{R}$. -/
theorem hasDerivAt_pmU1 (w : ℝ) : HasDerivAt pmU1 (pmU1Deriv w) w := by
  refine (((hasDerivAt_pmV2 w).const_mul (-(1 / (5 * Real.sqrt 2)))).add
    ((hasDerivAt_pmV1 w).const_mul (7 / (5 * Real.sqrt 2)))).congr_deriv ?_
  rw [pmU1Deriv_def]; have h4 := four_add_sq_pos w
  field_simp [show Real.sqrt 2 ≠ 0 by positivity, (Real.rpow_pos_of_pos h4 _).ne']; ring
/-- Exact derivative of `pmU2` on $\mathbb{R}$. -/
theorem hasDerivAt_pmU2 (w : ℝ) : HasDerivAt pmU2 (pmU2Deriv w) w := by
  refine (((hasDerivAt_pmV2 w).const_mul (7 / (5 * Real.sqrt 2))).add
    ((hasDerivAt_pmV1 w).const_mul (1 / (5 * Real.sqrt 2)))).congr_deriv ?_
  rw [pmU2Deriv_def]; have h4 := four_add_sq_pos w
  field_simp [show Real.sqrt 2 ≠ 0 by positivity, (Real.rpow_pos_of_pos h4 _).ne']; ring
/-- Simple-wave eigenvector relation $u_1'(w) = -\lambda_-(w)\,u_2'(w)$. -/
theorem pmU1Deriv_eq_neg_lambdaMinus_mul_pmU2Deriv {w : ℝ} (hw : 28 + 4 * w - 7 * w ^ 2 ≠ 0) :
    pmU1Deriv w = -pmLambdaMinus w * pmU2Deriv w := by
  rw [pmU1Deriv_def, pmLambdaMinus_def, pmU2Deriv_def, ← neg_div, div_mul_div_comm]
  have hD : 5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2) ≠ 0 := by
    have h4 := four_add_sq_pos w; positivity
  rw [div_eq_div_iff hD (mul_ne_zero hw hD)]; ring
/-- Exact derivative of `pmLambdaMinus` wherever $28 + 4 w - 7 w^2 \ne 0$. -/
theorem hasDerivAt_pmLambdaMinus {w : ℝ} (hw : 28 + 4 * w - 7 * w ^ 2 ≠ 0) :
    HasDerivAt pmLambdaMinus (pmLambdaMinusDeriv w) w := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 - 28 * t - t ^ 2) (-28 - 2 * w) w :=
    (((hasDerivAt_const w (4 : ℝ)).sub ((hasDerivAt_id w).const_mul 28)).sub
      (hasDerivAt_pow 2 w)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 28 + 4 * t - 7 * t ^ 2) (4 - 14 * w) w :=
    (((hasDerivAt_const w (28 : ℝ)).add ((hasDerivAt_id w).const_mul 4)).sub
      ((hasDerivAt_pow 2 w).const_mul 7)).congr_deriv (by ring)
  refine (hnum.div hden hw).congr_deriv ?_; rw [pmLambdaMinusDeriv_def]; ring
/-- Characteristic polynomial vanishes at $\lambda_-(w)$ on $w \in [1 / 2, 1]$. -/
theorem pm_euler2x2CharPoly_eq_zero {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    euler2x2CharPoly (monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)))
      (pmU1 w) (pmU2 w) (pmLambdaMinus w) = 0 := by
  rw [euler2x2CharPoly_eq, pmSoundSpeed_sq hw, pmLambdaMinus_def]
  set c2 := 4 / (4 + w ^ 2); set d1 := c2 - pmU1 w ^ 2
  set A := 4 - 28 * w - w ^ 2; set B := 28 + 4 * w - 7 * w ^ 2
  have hd1 : d1 ≠ 0 := (pmSoundSpeed_sq_sub_pmU1_sq_pos hw).ne'
  have hB : B ≠ 0 := (pmDenom_pos_Ioo (w := w) ⟨by linarith [hw.1], by linarith [hw.2]⟩).ne'
  have h4 : 4 + w ^ 2 ≠ 0 := (four_add_sq_pos w).ne'
  have hlin_sq : (pmU1 w * A - pmU2 w * B) ^ 2 = 200 * (4 + w ^ 2) := by
    rw [show pmU1 w * A - pmU2 w * B =
      -100 * (4 + w ^ 2) ^ 2 / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((3 : ℝ) / 2)) by
      rw [pmU1_eq, pmU2_eq]; dsimp only [A, B]; ring, div_pow, pmDenom32_sq]
    field_simp [h4]; ring
  have hcAB : c2 * (A ^ 2 + B ^ 2) = 200 * (4 + w ^ 2) := by
    dsimp only [c2, A, B]; field_simp [h4]; ring
  apply mul_left_cancel₀ (mul_ne_zero hd1 (pow_ne_zero 2 hB)); rw [mul_zero]
  have h1 : (A / B) ^ 2 * (d1 * B ^ 2) = d1 * A ^ 2 := by rw [div_pow]; field_simp [hB]
  have h2 : (2 * pmU1 w * pmU2 w / d1) * (A / B) * (d1 * B ^ 2) =
      2 * pmU1 w * pmU2 w * A * B := by field_simp [hd1, hB]
  have h3 : ((c2 - pmU2 w ^ 2) / d1) * (d1 * B ^ 2) = (c2 - pmU2 w ^ 2) * B ^ 2 := by
    field_simp [hd1]
  linear_combination h1 + h2 + h3 + hcAB - hlin_sq
/-- Characteristic polynomial vanishes at $\lambda_+(w)$ on $w \in [1 / 2, 1]$. -/
theorem pm_euler2x2CharPoly_plus_eq_zero {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    euler2x2CharPoly (monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)))
      (pmU1 w) (pmU2 w) (pmLambdaPlus w) = 0 := by
  have hm := pm_euler2x2CharPoly_eq_zero hw
  rw [euler2x2CharPoly_eq, pmSoundSpeed_sq hw] at hm ⊢
  rw [pmLambdaPlus_def]; linear_combination hm
private lemma pmU2_pos {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) : 0 < pmU2 w := by
  rw [pmU2_eq]; have h4 := four_add_sq_pos w; have hw0 : 0 < w := by linarith [hw.1]
  positivity
private lemma euler2x2CharPoly_eq_factor {c u₁ u₂ lam : ℝ}
    (h1 : c ^ 2 - u₁ ^ 2 ≠ 0) (hsup : c ^ 2 ≤ u₁ ^ 2 + u₂ ^ 2) :
    euler2x2CharPoly c u₁ u₂ lam =
      (lam - euler2x2EigenvalueMinus c u₁ u₂) * (lam - euler2x2EigenvaluePlus c u₁ u₂) := by
  have hsq := Real.sq_sqrt (mul_nonneg (sq_nonneg c) (by linarith : 0 ≤ -c ^ 2 + u₁ ^ 2 + u₂ ^ 2))
  rw [euler2x2CharPoly_eq, euler2x2EigenvalueMinus_eq, euler2x2EigenvaluePlus_eq]
  field_simp [h1]; linear_combination hsq
/-- Along $w \in [1 / 2, 1]$, `euler2x2EigenvalueMinus` equals `pmLambdaMinus w`. -/
theorem pm_euler2x2EigenvalueMinus_eq {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    euler2x2EigenvalueMinus (monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)))
      (pmU1 w) (pmU2 w) = pmLambdaMinus w := by
  set c := monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w))
  have hc2 : c ^ 2 = 4 / (4 + w ^ 2) := pmSoundSpeed_sq hw
  have hpos1 : 0 < c ^ 2 - pmU1 w ^ 2 := by rw [hc2]; exact pmSoundSpeed_sq_sub_pmU1_sq_pos hw
  have hm := pmSpeed_mem_Ioo hw
  have hc_pos : 0 < c := monatomicBernoulliEOS.soundSpeed_pos _
    ⟨by linarith [hm.1], by rw [monatomicBernoulliEOS_qMax]; exact hm.2⟩
  have hsup : c ^ 2 < pmU1 w ^ 2 + pmU2 w ^ 2 := by
    rw [hc2, pmU1_sq_add_pmU2_sq, show w ^ 2 + 4 = 4 + w ^ 2 by ring,
      div_lt_div_iff_of_pos_right (four_add_sq_pos w)]; nlinarith [hw.1]
  have hlt := euler2x2EigenvalueMinus_lt_plus_of_supersonic hc_pos hpos1 hsup
  have hm0 := pm_euler2x2CharPoly_eq_zero hw; have hp0 := pm_euler2x2CharPoly_plus_eq_zero hw
  rw [euler2x2CharPoly_eq_factor hpos1.ne' hsup.le, mul_eq_zero] at hm0 hp0
  have hu1 : pmU1 w ≤ 0 := by
    rw [pmU1_eq]; have h4 := four_add_sq_pos w
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hw.1, hw.2,
      show 7 * w ^ 3 - 3 * w ^ 2 - 4 = (w - 1) * (7 * w ^ 2 + 4 * w + 4) by ring]) (by positivity)
  have hlm : pmLambdaMinus w < 0 := by
    rw [pmLambdaMinus_def]; exact div_neg_of_neg_of_pos (by nlinarith [hw.1, hw.2])
      (pmDenom_pos_Ioo ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hpm : pmLambdaMinus w < pmLambdaPlus w := by
    rw [pmLambdaPlus_def]; linarith [div_nonneg (by nlinarith [hu1, pmU2_pos hw] :
      0 ≤ -2 * pmU1 w * pmU2 w) (pmSoundSpeed_sq_sub_pmU1_sq_pos hw).le]
  rcases hm0 with h | h
  · linarith
  · rcases hp0 with hp | hp <;> linarith
/-- Along $w \in [1 / 2, 1]$, `euler2x2EigenvaluePlus` equals `pmLambdaPlus w`. -/
theorem pm_euler2x2EigenvaluePlus_eq {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    euler2x2EigenvaluePlus (monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)))
      (pmU1 w) (pmU2 w) = pmLambdaPlus w := by
  set c := monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w))
  have hc2 : c ^ 2 = 4 / (4 + w ^ 2) := pmSoundSpeed_sq hw
  have hpos1 : 0 < c ^ 2 - pmU1 w ^ 2 := by rw [hc2]; exact pmSoundSpeed_sq_sub_pmU1_sq_pos hw
  have hsum : euler2x2EigenvaluePlus c (pmU1 w) (pmU2 w) +
      euler2x2EigenvalueMinus c (pmU1 w) (pmU2 w) =
      -2 * pmU1 w * pmU2 w / (c ^ 2 - pmU1 w ^ 2) := by
    rw [euler2x2EigenvaluePlus_eq, euler2x2EigenvalueMinus_eq]; field_simp [hpos1.ne']; ring
  have hmin := pm_euler2x2EigenvalueMinus_eq hw; rw [pmLambdaPlus_def, ← hc2]; linarith
private lemma contDiffOn_div_rpow32 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ioo (1 / 4) (3 / 2))) :
    ContDiffOn ℝ 3 (fun w ↦ f w / (4 + w ^ 2) ^ ((3 : ℝ) / 2)) (Ioo (1 / 4) (3 / 2)) :=
  hf.div ((contDiffOn_const.add (contDiffOn_id.pow 2)).rpow_const_of_ne
    fun w _ ↦ (four_add_sq_pos w).ne') fun w _ ↦ (Real.rpow_pos_of_pos (four_add_sq_pos w) _).ne'
/-- `pmU1` is $C^3$ on $(1 / 4, 3 / 2)$. -/
theorem contDiffOn_pmU1 : ContDiffOn ℝ 3 pmU1 (Ioo (1 / 4) (3 / 2)) :=
  (contDiffOn_const.mul (contDiffOn_div_rpow32 (contDiffOn_const.mul
    (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.pow 2)))))).add
    (contDiffOn_const.mul (contDiffOn_div_rpow32 (contDiffOn_const.mul (contDiffOn_id.pow 3))))
/-- `pmU2` is $C^3$ on $(1 / 4, 3 / 2)$. -/
theorem contDiffOn_pmU2 : ContDiffOn ℝ 3 pmU2 (Ioo (1 / 4) (3 / 2)) :=
  (contDiffOn_const.mul (contDiffOn_div_rpow32 (contDiffOn_const.mul
    (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.pow 2)))))).add
    (contDiffOn_const.mul (contDiffOn_div_rpow32 (contDiffOn_const.mul (contDiffOn_id.pow 3))))
/-- `pmLambdaMinus` is $C^3$ on $(1 / 4, 3 / 2)$. -/
theorem contDiffOn_pmLambdaMinus : ContDiffOn ℝ 3 pmLambdaMinus (Ioo (1 / 4) (3 / 2)) :=
  ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sub (contDiffOn_id.pow 2)).div
    ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).sub
      (contDiffOn_const.mul (contDiffOn_id.pow 2))) fun _ hw ↦ (pmDenom_pos_Ioo hw).ne'
/-- `pmLambdaPlus` is $C^3$ on $(1 / 4, 3 / 2)$. -/
theorem contDiffOn_pmLambdaPlus : ContDiffOn ℝ 3 pmLambdaPlus (Ioo (1 / 4) (3 / 2)) :=
  (((contDiffOn_const.mul contDiffOn_pmU1).mul contDiffOn_pmU2).div
    ((contDiffOn_const.div (contDiffOn_const.add (contDiffOn_id.pow 2))
      fun w _ ↦ (four_add_sq_pos w).ne').sub (contDiffOn_pmU1.pow 2))
    fun _ hw ↦ (pmSoundSpeed_sq_sub_pmU1_sq_pos_Ioo hw).ne').sub contDiffOn_pmLambdaMinus
/-- Quantitative derivative bounds $-2 \le \lambda_-'(w) \le -1 / 2$ on $[1 / 2, 1]$. -/
theorem pmLambdaMinusDeriv_bounds {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    -2 ≤ pmLambdaMinusDeriv w ∧ pmLambdaMinusDeriv w ≤ -1 / 2 := by
  rw [pmLambdaMinusDeriv_def]
  have hB1 : 25 ≤ 28 + 4 * w - 7 * w ^ 2 := by nlinarith [hw.1, hw.2]
  have hB2 : 28 + 4 * w - 7 * w ^ 2 ≤ 29 := by nlinarith [hw.1, hw.2]
  have hBp : 0 < (28 + 4 * w - 7 * w ^ 2) ^ 2 := by positivity
  exact ⟨(le_div_iff₀ hBp).mpr (by nlinarith [hw.1, hw.2]),
    (div_le_iff₀ hBp).mpr (by nlinarith [hw.1, hw.2])⟩
/-- Quantitative bounds $1 \le u_2(w) \le K$ on $[1 / 2, 1]$. -/
theorem pmU2_bounds {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) : 1 ≤ pmU2 w ∧ pmU2 w ≤ pmK := by
  have hmono : MonotoneOn pmU2 (Icc (1 / 2) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
      (fun x _ ↦ (hasDerivAt_pmU2 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_pmU2 x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hasDerivAt_pmU2 x).deriv, pmU2Deriv_def]
        have h4 := four_add_sq_pos x; have hx0 : 0 < x := by linarith [hx.1]
        have hB : 0 < 28 + 4 * x - 7 * x ^ 2 := by nlinarith [hx.1, hx.2]
        positivity
  have h12 : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := ⟨le_rfl, by norm_num⟩
  have hlb : 1 ≤ pmU2 (1 / 2) := by
    nlinarith [(pmU2_pos h12).le, show (1 : ℝ) ≤ pmU2 (1 / 2) ^ 2 by rw [pmU2_sq_eq]; norm_num]
  exact ⟨hlb.trans (hmono h12 hw hw.1), (hmono hw ⟨by norm_num, le_rfl⟩ hw.2).trans_eq pmU2_one⟩
private lemma pmDeriv_denom_ge (w : ℝ) :
    160 ≤ 5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2) := by
  have hs2 : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpow : (32 : ℝ) ≤ (4 + w ^ 2) ^ ((5 : ℝ) / 2) := by
    rw [show (32 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ ((5 : ℝ) / 2) by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by nlinarith [sq_nonneg w]) (by norm_num)
  nlinarith
/-- Quantitative bounds $1 / 5 \le u_2'(w) \le 2$ on $[1 / 2, 1]$. -/
theorem pmU2Deriv_bounds {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    1 / 5 ≤ pmU2Deriv w ∧ pmU2Deriv w ≤ 2 := by
  rw [pmU2Deriv_def]; have h4 := four_add_sq_pos w
  have hden : 0 < 5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2) := by positivity
  have hB1 : 25 ≤ 28 + 4 * w - 7 * w ^ 2 := by nlinarith [hw.1, hw.2]
  have hB2 : 28 + 4 * w - 7 * w ^ 2 ≤ 29 := by nlinarith [hw.1, hw.2]
  have hw0 : 0 < w := by linarith [hw.1]
  refine ⟨(le_div_iff₀ hden).mpr ?_,
    (div_le_iff₀ hden).mpr (by nlinarith [hw.1, hw.2, pmDeriv_denom_ge w])⟩
  have hnum_nn : 0 ≤ 6 * w * (28 + 4 * w - 7 * w ^ 2) := by positivity
  suffices hsq : (1 / 5 * (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2))) ^ 2 ≤
      (6 * w * (28 + 4 * w - 7 * w ^ 2)) ^ 2 by nlinarith
  rw [show (1 / 5 * (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2))) ^ 2 = 2 * (4 + w ^ 2) ^ 5 by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show ((5 : ℝ) / 2) = ((5 : ℕ) : ℝ) / 2 by norm_num, rpow_half_sq]; ring,
    show (6 * w * (28 + 4 * w - 7 * w ^ 2)) ^ 2 = 36 * w ^ 2 * (28 + 4 * w - 7 * w ^ 2) ^ 2 by ring]
  have ht1 : 1 / 4 ≤ w ^ 2 := by nlinarith [hw.1]
  have ht2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  have h0 : 0 ≤ w ^ 2 := sq_nonneg w; have h1 : 0 ≤ 1 - w ^ 2 := by linarith
  have hnn : 0 ≤ w ^ 2 * (1 - w ^ 2) * (821 + 181 * w ^ 2 + 21 * (w ^ 2) ^ 2 + (w ^ 2) ^ 3) := by
    positivity
  have hpoly : (4 + w ^ 2) ^ 5 ≤ 1024 + 2101 * w ^ 2 := by
    linarith [show (1024 + 2101 * w ^ 2) - (4 + w ^ 2) ^ 5 =
      w ^ 2 * (1 - w ^ 2) * (821 + 181 * w ^ 2 + 21 * (w ^ 2) ^ 2 + (w ^ 2) ^ 3) by ring]
  nlinarith [show (625 : ℝ) ≤ (28 + 4 * w - 7 * w ^ 2) ^ 2 by nlinarith]
/-- Quantitative derivative bound $|u_1'(w)| \le 2$ on $[1 / 2, 1]$. -/
theorem pmU1Deriv_abs_le {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) : |pmU1Deriv w| ≤ 2 := by
  rw [pmU1Deriv_def]; have h4 := four_add_sq_pos w
  have hden : 0 < 5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2) := by positivity
  rw [abs_of_nonneg (div_nonneg (by nlinarith [hw.1, hw.2]) hden.le), div_le_iff₀ hden]
  nlinarith [hw.1, hw.2, pmDeriv_denom_ge w]
/-- Uniform bounds and strict hyperbolicity gap for $\lambda_+(w)$ and $\lambda_-(w)$ on
$[1 / 2, 1]$. -/
theorem pmLambdaPlus_pos_and_gap {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    1 / 2 ≤ pmLambdaPlus w ∧ pmLambdaPlus w ≤ 2 ∧
      -2 ≤ pmLambdaMinus w ∧ pmLambdaMinus w ≤ -1 / 4 ∧
      1 ≤ pmLambdaPlus w - pmLambdaMinus w := by
  have h4 := four_add_sq_pos w
  have hB := pmDenom_pos_Ioo (w := w) ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hlm_lb : -2 ≤ pmLambdaMinus w := by
    rw [pmLambdaMinus_def, le_div_iff₀ hB]; nlinarith [hw.1, hw.2]
  have hlm_ub : pmLambdaMinus w ≤ -1 / 4 := by
    rw [pmLambdaMinus_def, div_le_iff₀ hB]; nlinarith [hw.1, hw.2]
  have hgap_eq : pmLambdaPlus w - pmLambdaMinus w =
      (8 * w / (4 + w ^ 2)) / (4 / (4 + w ^ 2) - pmU1 w ^ 2) := by
    rw [← pm_euler2x2EigenvaluePlus_eq hw, ← pm_euler2x2EigenvalueMinus_eq hw,
      euler2x2EigenvaluePlus_eq, euler2x2EigenvalueMinus_eq, pmSoundSpeed_sq hw,
      add_assoc (-(4 / (4 + w ^ 2))), pmU1_sq_add_pmU2_sq]
    have h4' : w ^ 2 + 4 ≠ 0 := by linarith
    rw [show 4 / (4 + w ^ 2) * (-(4 / (4 + w ^ 2)) + 4 * (w ^ 2 + 1) / (w ^ 2 + 4)) =
      (4 * w / (4 + w ^ 2)) ^ 2 by field_simp [h4.ne', h4']; ring,
      Real.sqrt_sq (div_nonneg (by linarith [hw.1]) h4.le)]; ring
  have hd := pmSoundSpeed_sq_sub_pmU1_sq_pos hw
  have hgap_ge : 2 * w ≤ pmLambdaPlus w - pmLambdaMinus w := by
    rw [hgap_eq, le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (pmU1 w)] : 4 / (4 + w ^ 2) - pmU1 w ^ 2 ≤ 4 / (4 + w ^ 2))
      (by linarith [hw.1] : 0 ≤ 2 * w),
      show 2 * w * (4 / (4 + w ^ 2)) = 8 * w / (4 + w ^ 2) by ring]
  have hlp_lb : 1 / 2 ≤ pmLambdaPlus w := by
    have hw2 : w ^ 2 ≤ w := by nlinarith [hw.1, hw.2]
    have hw3 : w ^ 3 ≤ w ^ 2 := by nlinarith [hw.1, hw.2]
    linarith [show 1 / 2 - 2 * w ≤ pmLambdaMinus w by
      rw [pmLambdaMinus_def]; exact (le_div_iff₀ hB).mpr (by nlinarith [hw.1, hw.2])]
  have hlp_ub : pmLambdaPlus w ≤ 2 := by
    have hu1_sq : pmU1 w ^ 2 ≤ (1 / 5) / (4 + w ^ 2) := by
      rw [pmU1_sq_eq, div_le_div_iff₀ (by positivity) h4]
      have hpol : -4 ≤ 7 * w ^ 3 - 3 * w ^ 2 - 4 ∧ 7 * w ^ 3 - 3 * w ^ 2 - 4 ≤ 0 :=
        ⟨by nlinarith [hw.1, hw.2, sq_nonneg w,
          show 7 * w ^ 3 - 3 * w ^ 2 = w ^ 2 * (7 * w - 3) by ring],
         by nlinarith [hw.1, hw.2,
          show 7 * w ^ 3 - 3 * w ^ 2 - 4 = (w - 1) * (7 * w ^ 2 + 4 * w + 4) by ring]⟩
      nlinarith [sq_nonneg w, show (7 * w ^ 3 - 3 * w ^ 2 - 4) ^ 2 ≤ 16 by nlinarith]
    have hgap_ub : pmLambdaPlus w - pmLambdaMinus w ≤ 40 / 19 := by
      rw [hgap_eq, div_le_iff₀ hd]
      linarith [mul_le_mul_of_nonneg_left (by linarith [show (19 / 5) / (4 + w ^ 2) +
          (1 / 5) / (4 + w ^ 2) = 4 / (4 + w ^ 2) by ring] :
          (19 / 5) / (4 + w ^ 2) ≤ 4 / (4 + w ^ 2) - pmU1 w ^ 2) (by norm_num : (0 : ℝ) ≤ 40 / 19),
        div_le_div_of_nonneg_right (by linarith [hw.2] : 8 * w ≤ 8) h4.le,
        show (40 / 19 : ℝ) * ((19 / 5) / (4 + w ^ 2)) = 8 / (4 + w ^ 2) by ring]
    linarith
  exact ⟨hlp_lb, hlp_ub, hlm_lb, hlm_ub, by linarith [hw.1]⟩

/-! ### 3. Degree-7 $C^3$ Hermite Step and Compact Product Bump -/

/-- Degree-$7$ Hermite transition polynomial $35 s^4 - 84 s^5 + 70 s^6 - 20 s^7$. -/
def hermitePoly (s : ℝ) : ℝ := 35 * s ^ 4 - 84 * s ^ 5 + 70 * s ^ 6 - 20 * s ^ 7
/-- Globally $C^3$ monotone step transitioning from $0$ on $(-\infty, 0]$ to $1$ on
$[1, \infty)$. -/
def hermiteStep (s : ℝ) : ℝ := if s ≤ 0 then 0 else if 1 ≤ s then 1 else hermitePoly s
/-- Compactly supported $C^3$ product bump on $[-M - 1, 0]$. -/
def bumpM (M ξ : ℝ) : ℝ := hermiteStep (ξ + M + 1) * hermiteStep (-ξ / M)
theorem hermitePoly_def (s : ℝ) :
    hermitePoly s = 35 * s ^ 4 - 84 * s ^ 5 + 70 * s ^ 6 - 20 * s ^ 7 := by rfl
theorem hermiteStep_def (s : ℝ) :
    hermiteStep s = if s ≤ 0 then 0 else if 1 ≤ s then 1 else hermitePoly s := by rfl
theorem bumpM_def (M ξ : ℝ) :
    bumpM M ξ = hermiteStep (ξ + M + 1) * hermiteStep (-ξ / M) := by rfl
private def hermitePoly1 (s : ℝ) : ℝ := 140 * s ^ 3 - 420 * s ^ 4 + 420 * s ^ 5 - 140 * s ^ 6
private def hermitePoly2 (s : ℝ) : ℝ := 420 * s ^ 2 - 1680 * s ^ 3 + 2100 * s ^ 4 - 840 * s ^ 5
private def hermitePoly3 (s : ℝ) : ℝ := 840 * s - 5040 * s ^ 2 + 8400 * s ^ 3 - 4200 * s ^ 4
private def hermiteStep1 (s : ℝ) : ℝ := if s ≤ 0 then 0 else if 1 ≤ s then 0 else hermitePoly1 s
private def hermiteStep2 (s : ℝ) : ℝ := if s ≤ 0 then 0 else if 1 ≤ s then 0 else hermitePoly2 s
private def hermiteStep3 (s : ℝ) : ℝ := if s ≤ 0 then 0 else if 1 ≤ s then 0 else hermitePoly3 s
private lemma hasDerivAt_piecewise_unit {p q : ℝ → ℝ} {a b : ℝ}
    (hp0 : p 0 = a) (hp1 : p 1 = b) (hq0 : q 0 = 0) (hq1 : q 1 = 0)
    (hpq : ∀ s, HasDerivAt p (q s) s) (s : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ 0 then a else if 1 ≤ t then b else p t)
      (if s ≤ 0 then 0 else if 1 ≤ s then 0 else q s) s := by
  set F : ℝ → ℝ := fun t ↦ if t ≤ 0 then a else if 1 ≤ t then b else p t
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · simp only [hs0.le, ↓reduceIte]
    exact (hasDerivAt_const s a).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hs0) fun t ht ↦ by simp [F, le_of_lt ht])
  · simp only [le_refl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_left_right]
    have h0 := (hasDerivAt_iff_tendsto_slope_left_right.mp (hpq 0)).2; rw [hq0] at h0
    exact ⟨((hasDerivAt_iff_tendsto_slope_left_right.mp (hasDerivAt_const 0 a)).1).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by simp [slope, F, le_of_lt ht]),
      h0.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
        simp [slope, F, not_le.mpr ht.1, not_le.mpr ht.2, hp0])⟩
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · simp only [not_le.mpr hs0, not_le.mpr hs1, ↓reduceIte]
      exact (hpq s).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1)
        fun t ht ↦ by simp [F, not_le.mpr ht.1, not_le.mpr ht.2])
    · simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      have h1 := (hasDerivAt_iff_tendsto_slope_left_right.mp (hpq 1)).1; rw [hq1] at h1
      exact ⟨h1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ by
          simp [slope, F, not_le.mpr ht.1, not_le.mpr ht.2, show ¬ (1 : ℝ) ≤ 0 by norm_num, hp1]),
        ((hasDerivAt_iff_tendsto_slope_left_right.mp (hasDerivAt_const 1 b)).2).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
            have ht0 : ¬ t ≤ 0 := by linarith [Set.mem_Ioi.mp ht]
            simp [slope, F, ht0, le_of_lt ht, show ¬ (1 : ℝ) ≤ 0 by norm_num])⟩
    · simp only [not_le.mpr hs0, hs1.le, ↓reduceIte]
      exact (hasDerivAt_const s b).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hs1) fun t ht ↦ by
          have ht0 : ¬ t ≤ 0 := by linarith [Set.mem_Ioi.mp ht]
          simp [F, ht0, le_of_lt ht])
private lemma hasDerivAt_poly4 (a b c d : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ k - b * s ^ (k + 1) + c * s ^ (k + 2) - d * s ^ (k + 3))
      (a * (k * t ^ (k - 1)) - b * ((k + 1) * t ^ k) + c * ((k + 2) * t ^ (k + 1)) -
        d * ((k + 3) * t ^ (k + 2))) t :=
  (((((hasDerivAt_pow k t).const_mul a).sub ((hasDerivAt_pow (k + 1) t).const_mul b)).add
    ((hasDerivAt_pow (k + 2) t).const_mul c)).sub
      ((hasDerivAt_pow (k + 3) t).const_mul d)).congr_deriv (by simp)
private lemma hasDerivAt_hermiteStep (s : ℝ) : HasDerivAt hermiteStep (hermiteStep1 s) s :=
  hasDerivAt_piecewise_unit (p := hermitePoly) (q := hermitePoly1)
    (by rw [hermitePoly_def]; norm_num) (by rw [hermitePoly_def]; norm_num)
    (by unfold hermitePoly1; norm_num) (by unfold hermitePoly1; norm_num)
    (fun t ↦ (hasDerivAt_poly4 35 84 70 20 4 t).congr_deriv (by unfold hermitePoly1; ring)) s
private lemma hasDerivAt_hermiteStep1 (s : ℝ) : HasDerivAt hermiteStep1 (hermiteStep2 s) s :=
  hasDerivAt_piecewise_unit (p := hermitePoly1) (q := hermitePoly2)
    (by unfold hermitePoly1; norm_num) (by unfold hermitePoly1; norm_num)
    (by unfold hermitePoly2; norm_num) (by unfold hermitePoly2; norm_num)
    (fun t ↦ (hasDerivAt_poly4 140 420 420 140 3 t).congr_deriv (by unfold hermitePoly2; ring)) s
private lemma hasDerivAt_hermiteStep2 (s : ℝ) : HasDerivAt hermiteStep2 (hermiteStep3 s) s :=
  hasDerivAt_piecewise_unit (p := hermitePoly2) (q := hermitePoly3)
    (by unfold hermitePoly2; norm_num) (by unfold hermitePoly2; norm_num)
    (by unfold hermitePoly3; norm_num) (by unfold hermitePoly3; norm_num)
    (fun t ↦ (hasDerivAt_poly4 420 1680 2100 840 2 t).congr_deriv (by unfold hermitePoly3; ring)) s
private lemma contDiff_of_hasDerivAt {f f' : ℝ → ℝ} {n : ℕ}
    (h : ∀ s, HasDerivAt f (f' s) s) (hf' : ContDiff ℝ n f') : ContDiff ℝ (n + 1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨fun s ↦ (h s).differentiableAt, by simp,
    by rwa [show deriv f = f' from funext fun s ↦ (h s).deriv]⟩
/-- `hermiteStep` is globally $C^3$ on $\mathbb{R}$. -/
theorem contDiff_hermiteStep : ContDiff ℝ 3 hermiteStep := by
  have h3 : ContDiff ℝ (0 : ℕ) hermiteStep3 := by
    rw [Nat.cast_zero, contDiff_zero]; unfold hermiteStep3
    have hq : Continuous hermitePoly3 := by unfold hermitePoly3; fun_prop
    exact Continuous.if_le continuous_const
      (Continuous.if_le continuous_const hq continuous_const continuous_id
        fun s hs ↦ by rw [← hs]; unfold hermitePoly3; norm_num)
      continuous_id continuous_const fun s hs ↦ by rw [hs]; unfold hermitePoly3; norm_num
  exact contDiff_of_hasDerivAt hasDerivAt_hermiteStep
    (contDiff_of_hasDerivAt hasDerivAt_hermiteStep1
      (contDiff_of_hasDerivAt hasDerivAt_hermiteStep2 h3))
/-- For $M \ge 1$, the compactly supported bump `bumpM M` is globally $C^3$ on $\mathbb{R}$. -/
theorem contDiff_bumpM {M : ℝ} (_hM : 1 ≤ M) : ContDiff ℝ 3 (bumpM M) :=
  (contDiff_hermiteStep.comp ((contDiff_id.add contDiff_const).add contDiff_const)).mul
    (contDiff_hermiteStep.comp (contDiff_id.neg.div_const M))
private lemma hermiteStep1_bounds (s : ℝ) : 0 ≤ hermiteStep1 s ∧ hermiteStep1 s ≤ 35 / 16 := by
  unfold hermiteStep1; split_ifs with h0 h1
  · norm_num
  · norm_num
  · have hs0 : 0 < s := lt_of_not_ge h0; have hs1 : s < 1 := lt_of_not_ge h1
    rw [show hermitePoly1 s = 140 * (s * (1 - s)) ^ 3 by unfold hermitePoly1; ring]
    have hp : 0 ≤ s * (1 - s) ∧ s * (1 - s) ≤ 1 / 4 :=
      ⟨by nlinarith, by nlinarith [sq_nonneg (s - 1 / 2)]⟩
    exact ⟨by positivity, by nlinarith [sq_nonneg (s * (1 - s))]⟩
private lemma hermiteStep_mem_Icc (s : ℝ) : hermiteStep s ∈ Icc 0 1 := by
  have hmono : Monotone hermiteStep :=
    monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_hermiteStep t).differentiableAt)
      fun t ↦ by rw [(hasDerivAt_hermiteStep t).deriv]; exact (hermiteStep1_bounds t).1
  by_cases h0 : s ≤ 0
  · rw [hermiteStep_def]; simp [h0]
  · by_cases h1 : 1 ≤ s
    · rw [hermiteStep_def]; simp [h0, h1]
    · have hv0 : hermiteStep 0 = 0 := by rw [hermiteStep_def]; simp
      have hv1 : hermiteStep 1 = 1 := by rw [hermiteStep_def]; norm_num
      exact ⟨by linarith [hmono (le_of_not_ge h0)], by linarith [hmono (le_of_not_ge h1)]⟩
/-- For $M \ge 1$, `bumpM M ξ` takes values in $[0, 1]$ for all $\xi \in \mathbb{R}$. -/
theorem bumpM_mem_Icc {M : ℝ} (_hM : 1 ≤ M) (ξ : ℝ) : bumpM M ξ ∈ Icc 0 1 := by
  rw [bumpM_def]
  have h1 := hermiteStep_mem_Icc (ξ + M + 1); have h2 := hermiteStep_mem_Icc (-ξ / M)
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
/-- `bumpM M ξ = 0` for all $\xi \ge 0$. -/
theorem bumpM_eq_zero_of_nonneg {M : ℝ} (hM : 1 ≤ M) {ξ : ℝ} (hξ : 0 ≤ ξ) : bumpM M ξ = 0 := by
  rw [bumpM_def, hermiteStep_def (-ξ / M)]
  simp [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hξ) (by linarith : (0 : ℝ) ≤ M)]
/-- `bumpM M ξ = 0` for all $\xi \le -M - 1$. -/
theorem bumpM_eq_zero_of_le {M : ℝ} (_hM : 1 ≤ M) {ξ : ℝ} (hξ : ξ ≤ -M - 1) : bumpM M ξ = 0 := by
  rw [bumpM_def, hermiteStep_def (ξ + M + 1)]; simp [show ξ + M + 1 ≤ 0 by linarith]
private lemma hasDerivAt_bumpM {M : ℝ} (ξ : ℝ) :
    HasDerivAt (bumpM M)
      (hermiteStep1 (ξ + M + 1) * hermiteStep (-ξ / M) +
        hermiteStep (ξ + M + 1) * (hermiteStep1 (-ξ / M) * (-1 / M))) ξ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ hermiteStep (t + M + 1)) (hermiteStep1 (ξ + M + 1)) ξ := by
    simpa [Function.comp_def, mul_one] using (hasDerivAt_hermiteStep (ξ + M + 1)).comp ξ
      (by simpa using ((hasDerivAt_id ξ).add_const M).add_const 1 :
        HasDerivAt (fun t : ℝ ↦ t + M + 1) 1 ξ)
  have h2 : HasDerivAt (fun t : ℝ ↦ hermiteStep (-t / M)) (hermiteStep1 (-ξ / M) * (-1 / M)) ξ := by
    simpa [Function.comp_def] using (hasDerivAt_hermiteStep (-ξ / M)).comp ξ
      (by simpa using (hasDerivAt_id ξ).neg.div_const M :
        HasDerivAt (fun t : ℝ ↦ -t / M) (-1 / M) ξ)
  exact h1.mul h2
/-- Sharp global derivative bounds $-(35 / (16 M)) \le (\mathrm{bumpM}\,M)'(\xi) \le 35 / 16$. -/
theorem deriv_bumpM_bounds {M : ℝ} (hM : 1 ≤ M) (ξ : ℝ) :
    -(35 / (16 * M)) ≤ deriv (bumpM M) ξ ∧ deriv (bumpM M) ξ ≤ 35 / 16 := by
  rw [(hasDerivAt_bumpM ξ).deriv]
  have ha := hermiteStep_mem_Icc (ξ + M + 1); have hb := hermiteStep_mem_Icc (-ξ / M)
  have ha' := hermiteStep1_bounds (ξ + M + 1); have hb' := hermiteStep1_bounds (-ξ / M)
  have hMpos : 0 < M := by linarith
  have h1 : 0 ≤ hermiteStep1 (ξ + M + 1) * hermiteStep (-ξ / M) ∧
      hermiteStep1 (ξ + M + 1) * hermiteStep (-ξ / M) ≤ 35 / 16 :=
    ⟨mul_nonneg ha'.1 hb.1, by nlinarith [ha'.1, ha'.2, hb.1, hb.2]⟩
  have h2u : hermiteStep (ξ + M + 1) * (hermiteStep1 (-ξ / M) * (-1 / M)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.1
      (mul_nonpos_of_nonneg_of_nonpos hb'.1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hMpos.le))
  have h2l : -(35 / (16 * M)) ≤ hermiteStep (ξ + M + 1) * (hermiteStep1 (-ξ / M) * (-1 / M)) := by
    linarith [div_le_div_of_nonneg_right (by nlinarith [ha.1, ha.2, hb'.1, hb'.2] :
        hermiteStep (ξ + M + 1) * hermiteStep1 (-ξ / M) ≤ 35 / 16) hMpos.le,
      show hermiteStep (ξ + M + 1) * (hermiteStep1 (-ξ / M) * (-1 / M)) =
        -((hermiteStep (ξ + M + 1) * hermiteStep1 (-ξ / M)) / M) by ring,
      show (35 / 16 : ℝ) / M = 35 / (16 * M) by ring]
  exact ⟨by linarith, by linarith⟩
/-- At $\xi = -M - 1 / 2$, the derivative of `bumpM M` equals $35 / 16$. -/
theorem deriv_bumpM_mid {M : ℝ} (hM : 1 ≤ M) : deriv (bumpM M) (-M - 1 / 2) = 35 / 16 := by
  rw [(hasDerivAt_bumpM (-M - 1 / 2)).deriv]
  have h2 : 1 ≤ -(-M - 1 / 2) / M := (le_div_iff₀ (by linarith : (0 : ℝ) < M)).mpr (by linarith)
  have h2not : ¬ -(-M - 1 / 2) / M ≤ 0 := by linarith
  rw [show -M - 1 / 2 + M + 1 = 1 / 2 by ring, hermiteStep_def (-(-M - 1 / 2) / M)]
  unfold hermiteStep1 hermitePoly1; simp only [h2not, h2, ↓reduceIte, mul_one]; norm_num

/-! ### 4. Global Characteristic Inversion Theorem -/

/-- Implicit characteristic foot $\xi = \mathrm{charInv}\,\lambda\,x\,y$ solving
$\xi + y\,\lambda(\xi) = x$. -/
def charInv (lam : ℝ → ℝ) (x y : ℝ) : ℝ := Function.invFun (fun ξ ↦ ξ + y * lam ξ) x
theorem charInv_def (lam : ℝ → ℝ) (x y : ℝ) :
    charInv lam x y = Function.invFun (fun ξ ↦ ξ + y * lam ξ) x := by rfl
/-- If $\lambda$ is differentiable and $1 + y\,\lambda'(\xi) \ge c > 0$, then
$\xi \mapsto \xi + y\,\lambda(\xi)$ is a global bijection $\mathbb{R} \to \mathbb{R}$. -/
theorem charInv_bijective {lam : ℝ → ℝ} {y c : ℝ}
    (hlam : Differentiable ℝ lam) (hc : 0 < c) (hjac : ∀ ξ, c ≤ 1 + y * deriv lam ξ) :
    Function.Bijective (fun ξ ↦ ξ + y * lam ξ) := by
  set g : ℝ → ℝ := fun ξ ↦ ξ + y * lam ξ
  have hg_cont : Continuous g := continuous_id.add (continuous_const.mul hlam.continuous)
  have hmv : ∀ a b, a < b → c * (b - a) ≤ g b - g a := fun a b hab ↦ by
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ 1 + y * deriv lam t) hab
      hg_cont.continuousOn fun t _ ↦ (hasDerivAt_id t).add ((hlam t).hasDerivAt.const_mul y)
    rw [(div_eq_iff (sub_pos.mpr hab).ne').mp hξ.symm]
    exact mul_le_mul_of_nonneg_right (hjac ξ) (sub_pos.mpr hab).le
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · rcases lt_trichotomy a b with hlt | heq | hgt
    · linarith [hmv a b hlt, mul_pos hc (sub_pos.mpr hlt)]
    · exact heq
    · linarith [hmv b a hgt, mul_pos hc (sub_pos.mpr hgt)]
  · set b := max 0 ((x - g 0) / c) + 1; set a := min 0 ((x - g 0) / c) - 1
    have hgb : x ≤ g b := by
      have h2 := mul_le_mul_of_nonneg_left
        (by linarith [le_max_right (0 : ℝ) ((x - g 0) / c)] : (x - g 0) / c ≤ b) hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h2; linarith [hmv 0 b (by positivity)]
    have hga : g a ≤ x := by
      have h2 := mul_le_mul_of_nonneg_left
        (by linarith [min_le_right (0 : ℝ) ((x - g 0) / c)] : a ≤ (x - g 0) / c) hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h2
      linarith [hmv a 0 (by linarith [min_le_left (0 : ℝ) ((x - g 0) / c)])]
    obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc
      (by linarith [min_le_left (0 : ℝ) ((x - g 0) / c),
        le_max_left (0 : ℝ) ((x - g 0) / c)] : a ≤ b) hg_cont.continuousOn ⟨hga, hgb⟩
    exact ⟨ξ, hξ⟩
/-- Implicit equation $\mathrm{charInv}\,\lambda\,x\,y + y\,\lambda(\mathrm{charInv}\,\lambda\,x\,y)
= x$. -/
theorem charInv_spec {lam : ℝ → ℝ} {x y c : ℝ}
    (hlam : Differentiable ℝ lam) (hc : 0 < c) (hjac : ∀ ξ, c ≤ 1 + y * deriv lam ξ) :
    charInv lam x y + y * lam (charInv lam x y) = x := by
  rw [charInv_def]; exact Function.invFun_eq ((charInv_bijective hlam hc hjac).2 x)
/-- Uniqueness: if $\xi + y\,\lambda(\xi) = x$, then $\mathrm{charInv}\,\lambda\,x\,y = \xi$. -/
theorem charInv_unique {lam : ℝ → ℝ} {x y ξ c : ℝ}
    (hlam : Differentiable ℝ lam) (hc : 0 < c) (hjac : ∀ s, c ≤ 1 + y * deriv lam s)
    (hξ : ξ + y * lam ξ = x) : charInv lam x y = ξ :=
  (charInv_bijective hlam hc hjac).1 ((charInv_spec hlam hc hjac).trans hξ.symm)
/-- At $y = 0$, $\mathrm{charInv}\,\lambda\,x\,0 = x$. -/
@[simp] theorem charInv_zero (lam : ℝ → ℝ) (x : ℝ) : charInv lam x 0 = x := by
  rw [charInv_def, show (fun ξ : ℝ ↦ ξ + 0 * lam ξ) = id from funext fun ξ ↦ by simp]
  exact Function.leftInverse_invFun Function.injective_id x
private def charMap (lam : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + q.2 * lam q.1, q.2)
private def charMapDerivEquiv (a b : ℝ) (ha : a ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun v := (a * v.1 + b * v.2, v.2)
  invFun w := ((w.1 - b * w.2) / a, w.2)
  map_add' _ _ := Prod.ext (by dsimp; ring) rfl
  map_smul' _ _ := Prod.ext (by dsimp; ring) rfl
  left_inv _ := Prod.ext (by dsimp; field_simp [ha]; ring) rfl
  right_inv _ := Prod.ext (by dsimp; field_simp [ha]; ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private lemma charMapDerivEquiv_symm_apply (a b : ℝ) (ha : a ≠ 0) (w : ℝ × ℝ) :
    (charMapDerivEquiv a b ha).symm w = ((w.1 - b * w.2) / a, w.2) := rfl
private lemma hasFDerivAt_charMap {lam : ℝ → ℝ} (hlam : Differentiable ℝ lam)
    (q : ℝ × ℝ) (ha : 1 + q.2 * deriv lam q.1 ≠ 0) :
    HasFDerivAt (charMap lam)
      (charMapDerivEquiv (1 + q.2 * deriv lam q.1) (lam q.1) ha : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
  have hlam' : HasFDerivAt (fun p : ℝ × ℝ ↦ lam p.1)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv lam q.1) ∘L ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hlam q.1).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_fst
  unfold charMap
  convert (hasFDerivAt_fst.add (hasFDerivAt_snd.mul hlam')).prodMk hasFDerivAt_snd using 1
  exact ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦
    Prod.ext (by simp [charMapDerivEquiv]; ring) (by simp [charMapDerivEquiv])
private lemma charInv_local_analysis {lam : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hI : IsOpen I) (hlam : ContDiff ℝ 3 lam) (hc : 0 < c)
    (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv lam ξ) {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ charInv lam q.1 q.2) p ∧
      HasFDerivAt (fun q : ℝ × ℝ ↦ charInv lam q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((charMapDerivEquiv (1 + p.2 * deriv lam (charInv lam p.1 p.2))
            (lam (charInv lam p.1 p.2))
            (lt_of_lt_of_le hc (hjac p.2 hp (charInv lam p.1 p.2))).ne').symm :
            (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) p := by
  have hdiff : Differentiable ℝ lam := hlam.differentiable (by norm_num)
  set q₀ : ℝ × ℝ := (charInv lam p.1 p.2, p.2)
  have hF_q0 : charMap lam q₀ = p := Prod.ext (charInv_spec hdiff hc (hjac p.2 hp)) rfl
  have ha : 1 + q₀.2 * deriv lam q₀.1 ≠ 0 := (lt_of_lt_of_le hc (hjac p.2 hp q₀.1)).ne'
  set L := charMapDerivEquiv (1 + q₀.2 * deriv lam q₀.1) (lam q₀.1) ha
  have hF_cd : ContDiffAt ℝ 3 (charMap lam) q₀ :=
    ((contDiff_fst.add (contDiff_snd.mul (hlam.comp contDiff_fst))).prodMk contDiff_snd).contDiffAt
  have hF_fd : HasFDerivAt (charMap lam) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q₀ :=
    hasFDerivAt_charMap hdiff q₀ ha
  have hs := hF_cd.hasStrictFDerivAt hF_fd (by norm_num)
  set g_loc := hF_cd.localInverse hF_fd (by norm_num)
  have h_eq : g_loc =ᶠ[𝓝 p] fun r : ℝ × ℝ ↦ (charInv lam r.1 r.2, r.2) := by
    have hri : ∀ᶠ r in 𝓝 p, charMap lam (g_loc r) = r := hF_q0 ▸ hs.eventually_right_inverse
    filter_upwards [hri, continuous_snd.continuousAt.preimage_mem_nhds (hI.mem_nhds hp)]
      with r hr hrI
    have hr2 : (g_loc r).2 = r.2 := by simpa [charMap] using congr_arg Prod.snd hr
    have hr1 : (g_loc r).1 + r.2 * lam (g_loc r).1 = r.1 := by
      simpa [charMap, hr2] using congr_arg Prod.fst hr
    exact Prod.ext (charInv_unique hdiff hc (hjac r.2 hrI) hr1).symm hr2
  have hcd_G := (hF_q0 ▸ hF_cd.to_localInverse hF_fd (by norm_num)).congr_of_eventuallyEq h_eq.symm
  have hfd_G := (hF_q0 ▸ hs.to_localInverse.hasFDerivAt).congr_of_eventuallyEq h_eq.symm
  exact ⟨contDiffAt_fst.comp p hcd_G,
    by simpa [Function.comp_def] using hasFDerivAt_fst.comp p hfd_G⟩
/-- Global $C^3$ regularity of $(x, y) \mapsto \mathrm{charInv}\,\lambda\,x\,y$ on any open strip
$\mathbb{R} \times I$ where $1 + y\,\lambda'(\xi) \ge c > 0$. -/
theorem contDiffOn_charInv {lam : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hI : IsOpen I) (hlam : ContDiff ℝ 3 lam) (hc : 0 < c)
    (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv lam ξ) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ charInv lam p.1 p.2) (Set.univ ×ˢ I) := fun _ hp ↦
  (charInv_local_analysis hI hlam hc hjac hp.2).1.contDiffWithinAt
/-- Exact $x$-partial derivative $\partial_x \xi = 1 / (1 + y\,\lambda'(\xi))$ of `charInv`. -/
theorem partialX_charInv {lam : ℝ → ℝ} {I : Set ℝ} {c x y : ℝ}
    (hI : IsOpen I) (hlam : ContDiff ℝ 3 lam) (hc : 0 < c)
    (hjac : ∀ y' ∈ I, ∀ ξ, c ≤ 1 + y' * deriv lam ξ) (hy : y ∈ I) :
    partialX (fun p : ℝ × ℝ ↦ charInv lam p.1 p.2) (x, y) =
      1 / (1 + y * deriv lam (charInv lam x y)) := by
  have hd := ((charInv_local_analysis hI hlam hc hjac (p := (x, y)) hy).2.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).hasDerivAt
  rw [partialX_def]; dsimp only
  rw [show (fun t ↦ charInv lam t y) = (fun q : ℝ × ℝ ↦ charInv lam q.1 q.2) ∘ (·, y) from rfl,
    hd.deriv]; simp [charMapDerivEquiv_symm_apply]
/-- Exact $y$-partial derivative $\partial_y \xi = -\lambda(\xi)/(1 + y\,\lambda'(\xi))$. -/
theorem partialY_charInv {lam : ℝ → ℝ} {I : Set ℝ} {c x y : ℝ}
    (hI : IsOpen I) (hlam : ContDiff ℝ 3 lam) (hc : 0 < c)
    (hjac : ∀ y' ∈ I, ∀ ξ, c ≤ 1 + y' * deriv lam ξ) (hy : y ∈ I) :
    partialY (fun p : ℝ × ℝ ↦ charInv lam p.1 p.2) (x, y) =
      -lam (charInv lam x y) / (1 + y * deriv lam (charInv lam x y)) := by
  have hd := ((charInv_local_analysis hI hlam hc hjac (p := (x, y)) hy).2.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).hasDerivAt
  rw [partialY_def]; dsimp only
  rw [show (fun t ↦ charInv lam x t) = (fun q : ℝ × ℝ ↦ charInv lam q.1 q.2) ∘ (x, ·) from rfl,
    hd.deriv]; simp [charMapDerivEquiv_symm_apply]
/-- Transport PDE identity $\partial_y \xi + \lambda(\xi)\,\partial_x \xi = 0$ for `charInv`. -/
theorem charInv_transport_eq_zero {lam : ℝ → ℝ} {I : Set ℝ} {c x y : ℝ}
    (hI : IsOpen I) (hlam : ContDiff ℝ 3 lam) (hc : 0 < c)
    (hjac : ∀ y' ∈ I, ∀ ξ, c ≤ 1 + y' * deriv lam ξ) (hy : y ∈ I) :
    partialY (fun p : ℝ × ℝ ↦ charInv lam p.1 p.2) (x, y) +
      lam (charInv lam x y) * partialX (fun p : ℝ × ℝ ↦ charInv lam p.1 p.2) (x, y) = 0 := by
  rw [partialX_charInv hI hlam hc hjac hy, partialY_charInv hI hlam hc hjac hy]; ring

end Papers.arxiv_2312_17408
