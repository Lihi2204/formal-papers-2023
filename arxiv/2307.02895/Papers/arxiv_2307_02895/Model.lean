module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Loredana Camelia Culda, Eva Kaslik, and Mihaela Neamțu, "Dynamics of a discrete-time mixed
oligopoly Cournot-type model with three time delays", arXiv:2307.02895,
https://arxiv.org/abs/2307.02895. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_02895/README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.DelayLinearization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2307_02895.CharPoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Mixed Oligopoly Cournot Model with Three Delays: Economic Foundations and Equilibria

This module formalizes Section 2 (`\eqref{beneficiu}`–`\eqref{system}`, `(A.1)`–`(A.2)`) and the
public-firm-free reduction of Section 3.3 (`\eqref{system.without.public.firm}`) of
`main.tex` (`arXiv:2307.02895`):

1. **Representative consumer, inverse demand, profits, and social surplus**:
   `Papers.arxiv_2307_02895.consumerUtility`, `Papers.arxiv_2307_02895.consumerNetBenefit`
   (`\eqref{beneficiu}`), `Papers.arxiv_2307_02895.inverseDemand` (`\eqref{pi}`), Fréchet FOC and
   strict global concavity maximizer equivalence (`isGlobalMax_consumerNetBenefit_iff`),
   `Papers.arxiv_2307_02895.firmProfit` (`\eqref{profit}`),
   `Papers.arxiv_2307_02895.socialSurplus` (`\eqref{sw}`), and exact partial-derivative /
   strict-concavity best-response characterizations for `\eqref{q0}`, `\eqref{qi0}`, and
   `\eqref{qi}`.
2. **Three-delay discrete dynamical system**:
   `Papers.arxiv_2307_02895.maxDelay`, `Papers.arxiv_2307_02895.cournotDelayStep`,
   `Papers.arxiv_2307_02895.cournotMap`, `Papers.arxiv_2307_02895.IsCournotSolution`,
   `Papers.arxiv_2307_02895.cournotOrbit`, and their exact correspondence with
   `Dynamics.IsMultiDelaySolution` and iterates of `cournotMap`.
3. **Boundary and positive equilibria**:
   `Papers.arxiv_2307_02895.E0Vec`, `Papers.arxiv_2307_02895.E0State`,
   `Papers.arxiv_2307_02895.EPlusVec`, `Papers.arxiv_2307_02895.EPlusState`,
   `Papers.arxiv_2307_02895.CondA1`, `Papers.arxiv_2307_02895.CondA2`, complete fixed-point
   classification `isFixedPt_cournotMap_iff`, and coordinate positivity equivalences
   `q0Star_pos_iff`, `q1Star_pos_iff`, and `EPlusVec_pos_iff`.
4. **Private-only delay model**:
   `Papers.arxiv_2307_02895.privateDelayStep`, `Papers.arxiv_2307_02895.privateMap`,
   `Papers.arxiv_2307_02895.IsPrivateSolution`, `Papers.arxiv_2307_02895.privateEqVec`,
   `Papers.arxiv_2307_02895.privateEqState`, and equilibrium uniqueness
   `isFixedPt_privateMap_iff`.

## Main declarations

- `Papers.arxiv_2307_02895.consumerUtility`, `Papers.arxiv_2307_02895.consumerNetBenefit`,
  `Papers.arxiv_2307_02895.inverseDemand`,
  `Papers.arxiv_2307_02895.hasFDerivAt_consumerNetBenefit`,
  `Papers.arxiv_2307_02895.isGlobalMax_consumerNetBenefit_iff`.
- `Papers.arxiv_2307_02895.firmProfit`, `Papers.arxiv_2307_02895.socialSurplus`,
  `Papers.arxiv_2307_02895.cournotCosts`,
  `Papers.arxiv_2307_02895.hasDerivAt_socialSurplus_update_zero`,
  `Papers.arxiv_2307_02895.hasDerivAt_firmProfit_update_succ`.
- `Papers.arxiv_2307_02895.maxDelay`, `Papers.arxiv_2307_02895.cournotDelayStep`,
  `Papers.arxiv_2307_02895.cournotMap`, `Papers.arxiv_2307_02895.IsCournotSolution`,
  `Papers.arxiv_2307_02895.isCournotSolution_iff_isMultiDelaySolution`,
  `Papers.arxiv_2307_02895.cournotOrbit`.
- `Papers.arxiv_2307_02895.symmVec`, `Papers.arxiv_2307_02895.qPrivBoundary`,
  `Papers.arxiv_2307_02895.E0Vec`, `Papers.arxiv_2307_02895.E0State`,
  `Papers.arxiv_2307_02895.q0Star`, `Papers.arxiv_2307_02895.q1Star`,
  `Papers.arxiv_2307_02895.EPlusVec`, `Papers.arxiv_2307_02895.EPlusState`,
  `Papers.arxiv_2307_02895.CondA1`, `Papers.arxiv_2307_02895.CondA2`,
  `Papers.arxiv_2307_02895.isFixedPt_cournotMap_iff`,
  `Papers.arxiv_2307_02895.EPlusVec_pos_iff`.
- `Papers.arxiv_2307_02895.privateDelayStep`, `Papers.arxiv_2307_02895.privateMap`,
  `Papers.arxiv_2307_02895.IsPrivateSolution`, `Papers.arxiv_2307_02895.privateEqVec`,
  `Papers.arxiv_2307_02895.privateEqState`, `Papers.arxiv_2307_02895.isFixedPt_privateMap_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2307_02895

open Filter Dynamics
open scoped Topology

private lemma sum_ite_ne_const {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (x : ℝ) :
    (∑ i : ι, if i = j then (0 : ℝ) else x) = ((Fintype.card ι : ℝ) - 1) * x := by
  have hsplit : ∀ i : ι, (if i = j then (0 : ℝ) else x) = x - (if i = j then x else 0) :=
    fun i ↦ by split_ifs <;> ring
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma quadForm_eq {n : ℕ} (δ : ℝ) (h : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), h i ^ 2 +
        δ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else h i * h j) =
      (1 - δ) * ∑ i : Fin (n + 1), h i ^ 2 + δ * (∑ i : Fin (n + 1), h i) ^ 2 := by
  have hcross :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then (0 : ℝ) else h i * h j) =
        (∑ i : Fin (n + 1), h i) ^ 2 - ∑ i : Fin (n + 1), h i ^ 2 := by
    have hrow : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1), h i * h j) =
          h i ^ 2 + ∑ j : Fin (n + 1), if i = j then 0 else h i * h j := fun i ↦ by
      have hite : ∀ j : Fin (n + 1),
          h i * h j = (if i = j then h i ^ 2 else 0) + (if i = j then 0 else h i * h j) :=
        fun j ↦ by split_ifs with hij <;> simp [hij, sq]
      rw [Finset.sum_congr rfl fun j _ ↦ hite j, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsq : (∑ i : Fin (n + 1), h i) ^ 2 =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), h i * h j := by
      rw [sq, Fintype.sum_mul_sum]
    simp_rw [hrow, Finset.sum_add_distrib] at hsq
    linarith
  rw [hcross]
  ring

/-! ### 1. Representative consumer, inverse demand, profits, and social surplus -/

section Microeconomics

/-- Representative consumer utility:
`a * ∑ i, q i - (b / 2) * (∑ i, q i ^ 2 + δ * ∑ i, ∑ j ≠ i, q i * q j)`. -/
noncomputable def consumerUtility (n : ℕ) (a b δ : ℝ) (q : Fin (n + 1) → ℝ) : ℝ :=
  a * (∑ i : Fin (n + 1), q i) -
    (b / 2) * (∑ i : Fin (n + 1), q i ^ 2 +
      δ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else q i * q j)

/-- Definitional unfolding of `consumerUtility`. -/
theorem consumerUtility_def (n : ℕ) (a b δ : ℝ) (q : Fin (n + 1) → ℝ) :
    consumerUtility n a b δ q =
      a * (∑ i : Fin (n + 1), q i) -
        (b / 2) * (∑ i : Fin (n + 1), q i ^ 2 +
          δ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else q i * q j) := rfl

/-- Consumer net benefit `\eqref{beneficiu}`: `U(q) - ∑ i, p i * q i`. -/
noncomputable def consumerNetBenefit (n : ℕ) (a b δ : ℝ) (p q : Fin (n + 1) → ℝ) : ℝ :=
  consumerUtility n a b δ q - ∑ i : Fin (n + 1), p i * q i

/-- Definitional unfolding of `consumerNetBenefit`. -/
theorem consumerNetBenefit_def (n : ℕ) (a b δ : ℝ) (p q : Fin (n + 1) → ℝ) :
    consumerNetBenefit n a b δ p q = consumerUtility n a b δ q - ∑ i : Fin (n + 1), p i * q i :=
  rfl

/-- Inverse demand function `\eqref{pi}`: `p_i(q) = a - b * q_i - b * δ * ∑_{j ≠ i} q_j`. -/
noncomputable def inverseDemand (n : ℕ) (a b δ : ℝ) (q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  a - b * q i - b * δ * ∑ j : Fin (n + 1), if j = i then 0 else q j

/-- Definitional unfolding of `inverseDemand`. -/
theorem inverseDemand_def (n : ℕ) (a b δ : ℝ) (q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    inverseDemand n a b δ q i =
      a - b * q i - b * δ * ∑ j : Fin (n + 1), if j = i then 0 else q j := rfl

private lemma consumerNetBenefit_sub_eq (n : ℕ) (a b δ : ℝ) (p q h : Fin (n + 1) → ℝ) :
    consumerNetBenefit n a b δ p (q + h) - consumerNetBenefit n a b δ p q =
      (∑ i : Fin (n + 1), (inverseDemand n a b δ q i - p i) * h i) -
        (b / 2) * (∑ i : Fin (n + 1), h i ^ 2 +
          δ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else h i * h j) := by
  have h1 : (∑ i : Fin (n + 1), (q i + h i) ^ 2) - ∑ i : Fin (n + 1), q i ^ 2 =
      2 * (∑ i : Fin (n + 1), q i * h i) + ∑ i : Fin (n + 1), h i ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcross_symm :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then (0 : ℝ) else q i * h j) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else h i * q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, mul_comm]
  have h2 :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i = j then (0 : ℝ) else (q i + h i) * (q j + h j)) -
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else q i * q j) =
      2 * (∑ i : Fin (n + 1), (∑ j : Fin (n + 1), if j = i then 0 else q j) * h i) +
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else h i * h j) := by
    have hexpand :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            if i = j then (0 : ℝ) else (q i + h i) * (q j + h j)) =
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else q i * q j) +
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else q i * h j) +
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else h i * q j) +
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else h i * h j) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hfactor :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else h i * q j) =
          ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), if j = i then 0 else q j) * h i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, mul_comm]
    rw [hexpand, hcross_symm, hfactor]
    ring
  have ha :
      a * (∑ i : Fin (n + 1), (q i + h i)) - a * (∑ i : Fin (n + 1), q i) =
        ∑ i : Fin (n + 1), a * h i := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hp :
      (∑ i : Fin (n + 1), p i * (q i + h i)) - ∑ i : Fin (n + 1), p i * q i =
        ∑ i : Fin (n + 1), p i * h i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hlin :
      (∑ i : Fin (n + 1), (inverseDemand n a b δ q i - p i) * h i) =
        (∑ i : Fin (n + 1), a * h i) - b * (∑ i : Fin (n + 1), q i * h i) -
          b * δ * (∑ i : Fin (n + 1), (∑ j : Fin (n + 1), if j = i then 0 else q j) * h i) -
          (∑ i : Fin (n + 1), p i * h i) := by
    have hb1 : b * (∑ i : Fin (n + 1), q i * h i) = ∑ i : Fin (n + 1), b * q i * h i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hb2 :
        b * δ * (∑ i : Fin (n + 1), (∑ j : Fin (n + 1), if j = i then 0 else q j) * h i) =
          ∑ i : Fin (n + 1), b * δ * (∑ j : Fin (n + 1), if j = i then 0 else q j) * h i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hb1, hb2]
    simp only [inverseDemand_def, sub_mul, Finset.sum_sub_distrib]
  rw [consumerNetBenefit_def, consumerNetBenefit_def, consumerUtility_def, consumerUtility_def]
  simp only [Pi.add_apply] at *
  rw [hlin]
  linear_combination ha - hp - (b / 2) * h1 - (b / 2 * δ) * h2

/-- Continuous linear map computing the Fréchet gradient of `consumerNetBenefit` at `q`. -/
noncomputable def consumerNetBenefitGrad (n : ℕ) (a b δ : ℝ) (p q : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] ℝ where
  toFun h := ∑ i : Fin (n + 1), (inverseDemand n a b δ q i - p i) * h i
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  cont := by fun_prop

/-- Evaluation formula for `consumerNetBenefitGrad`. -/
@[simp, grind =]
theorem consumerNetBenefitGrad_apply (n : ℕ) (a b δ : ℝ) (p q h : Fin (n + 1) → ℝ) :
    consumerNetBenefitGrad n a b δ p q h =
      ∑ i : Fin (n + 1), (inverseDemand n a b δ q i - p i) * h i := rfl

/-- Exact Fréchet derivative of `consumerNetBenefit` at `q`. -/
theorem hasFDerivAt_consumerNetBenefit (n : ℕ) (a b δ : ℝ) (p q : Fin (n + 1) → ℝ) :
    HasFDerivAt (consumerNetBenefit n a b δ p) (consumerNetBenefitGrad n a b δ p q) q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let K : ℝ := (|b| / 2) * (|1 - δ| * (n + 1 : ℝ) + |δ| * (n + 1 : ℝ) ^ 2) + 1
  have hK_pos : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin (n + 1) → ℝ) (div_pos hc hK_pos)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hsub := consumerNetBenefit_sub_eq n a b δ p q h
  rw [quadForm_eq] at hsub
  have hrem : consumerNetBenefit n a b δ p (q + h) - consumerNetBenefit n a b δ p q -
      consumerNetBenefitGrad n a b δ p q h =
      -(b / 2) * ((1 - δ) * ∑ i : Fin (n + 1), h i ^ 2 + δ * (∑ i : Fin (n + 1), h i) ^ 2) := by
    rw [consumerNetBenefitGrad_apply, hsub]; ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hhi : ∀ i : Fin (n + 1), |h i| ≤ ‖h‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm h i
  have hsq_sum : ∑ i : Fin (n + 1), h i ^ 2 ≤ (n + 1 : ℝ) * ‖h‖ ^ 2 := by
    calc ∑ i : Fin (n + 1), h i ^ 2
        ≤ ∑ _i : Fin (n + 1), ‖h‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [hhi i, abs_nonneg (h i), norm_nonneg h, sq_abs (h i)]
      _ = (n + 1 : ℝ) * ‖h‖ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_abs : |∑ i : Fin (n + 1), h i| ≤ (n + 1 : ℝ) * ‖h‖ := by
    calc |∑ i : Fin (n + 1), h i|
        ≤ ∑ i : Fin (n + 1), |h i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (n + 1), ‖h‖ := Finset.sum_le_sum fun i _ ↦ hhi i
      _ = (n + 1 : ℝ) * ‖h‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_sq : (∑ i : Fin (n + 1), h i) ^ 2 ≤ (n + 1 : ℝ) ^ 2 * ‖h‖ ^ 2 := by
    calc (∑ i : Fin (n + 1), h i) ^ 2
        = |∑ i : Fin (n + 1), h i| ^ 2 := (sq_abs _).symm
      _ ≤ ((n + 1 : ℝ) * ‖h‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (∑ i, h i)]) hsum_abs
      _ = (n + 1 : ℝ) ^ 2 * ‖h‖ ^ 2 := by ring
  have hs1_nn : 0 ≤ ∑ i : Fin (n + 1), h i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2_nn : 0 ≤ (∑ i : Fin (n + 1), h i) ^ 2 := sq_nonneg _
  have hq_abs : |(1 - δ) * ∑ i : Fin (n + 1), h i ^ 2 + δ * (∑ i : Fin (n + 1), h i) ^ 2| ≤
      (|1 - δ| * (n + 1 : ℝ) + |δ| * (n + 1 : ℝ) ^ 2) * ‖h‖ ^ 2 := by
    calc |(1 - δ) * ∑ i : Fin (n + 1), h i ^ 2 + δ * (∑ i : Fin (n + 1), h i) ^ 2|
        ≤ |(1 - δ) * ∑ i : Fin (n + 1), h i ^ 2| + |δ * (∑ i : Fin (n + 1), h i) ^ 2| :=
            abs_add_le _ _
      _ = |1 - δ| * (∑ i : Fin (n + 1), h i ^ 2) + |δ| * (∑ i : Fin (n + 1), h i) ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs1_nn, abs_of_nonneg hs2_nn]
      _ ≤ |1 - δ| * ((n + 1 : ℝ) * ‖h‖ ^ 2) + |δ| * ((n + 1 : ℝ) ^ 2 * ‖h‖ ^ 2) := by
            gcongr
      _ = (|1 - δ| * (n + 1 : ℝ) + |δ| * (n + 1 : ℝ) ^ 2) * ‖h‖ ^ 2 := by ring
  have hbound : (|b| / 2) * |(1 - δ) * ∑ i : Fin (n + 1), h i ^ 2 +
      δ * (∑ i : Fin (n + 1), h i) ^ 2| ≤ K * ‖h‖ ^ 2 := by
    have hK_le : (|b| / 2) * (|1 - δ| * (n + 1 : ℝ) + |δ| * (n + 1 : ℝ) ^ 2) ≤ K := by
      dsimp [K]; linarith
    calc (|b| / 2) * |(1 - δ) * ∑ i : Fin (n + 1), h i ^ 2 + δ * (∑ i : Fin (n + 1), h i) ^ 2|
        ≤ (|b| / 2) * ((|1 - δ| * (n + 1 : ℝ) + |δ| * (n + 1 : ℝ) ^ 2) * ‖h‖ ^ 2) := by gcongr
      _ = ((|b| / 2) * (|1 - δ| * (n + 1 : ℝ) + |δ| * (n + 1 : ℝ) ^ 2)) * ‖h‖ ^ 2 := by ring
      _ ≤ K * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg ‖h‖)
  have hKnorm : K * ‖h‖ ≤ c := by
    have : ‖h‖ * K ≤ c := by
      have hh' := hh
      rw [lt_div_iff₀ hK_pos] at hh'
      exact hh'.le
    linarith
  calc (|b| / 2) * |(1 - δ) * ∑ i : Fin (n + 1), h i ^ 2 + δ * (∑ i : Fin (n + 1), h i) ^ 2|
      ≤ K * ‖h‖ ^ 2 := hbound
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hKnorm (norm_nonneg _)

/-- Fréchet FOC equivalence for `\eqref{beneficiu}`: `0` is the Fréchet derivative of
`consumerNetBenefit n a b δ p` at `q` iff `p i = inverseDemand n a b δ q i` for every `i`. -/
theorem hasFDerivAt_consumerNetBenefit_zero_iff (n : ℕ) (a b δ : ℝ) (p q : Fin (n + 1) → ℝ) :
    HasFDerivAt (consumerNetBenefit n a b δ p) (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) q ↔
      ∀ i : Fin (n + 1), p i = inverseDemand n a b δ q i := by
  constructor
  · intro hzero i
    have heq := (hasFDerivAt_consumerNetBenefit n a b δ p q).unique hzero
    have heval := DFunLike.congr_fun heq (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)
    simp only [consumerNetBenefitGrad_apply, zero_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at heval
    linarith
  · intro hp
    have hgrad : consumerNetBenefitGrad n a b δ p q = 0 := by
      ext h
      simp [consumerNetBenefitGrad_apply, hp]
    rw [← hgrad]
    exact hasFDerivAt_consumerNetBenefit n a b δ p q

/-- Strict global concavity maximizer equivalence for `\eqref{beneficiu}`: when `0 < b` and
`0 ≤ δ < 1`, `q` maximizes `consumerNetBenefit n a b δ p` globally iff `p = inverseDemand ... q`
(with strict inequality for any `q' ≠ q`). -/
theorem isGlobalMax_consumerNetBenefit_iff {n : ℕ} {a b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (p q : Fin (n + 1) → ℝ) :
    (∀ q' : Fin (n + 1) → ℝ,
        consumerNetBenefit n a b δ p q' ≤ consumerNetBenefit n a b δ p q) ↔
      ∀ i : Fin (n + 1), p i = inverseDemand n a b δ q i := by
  constructor
  · intro hmax i
    have hsub : ∀ t : ℝ,
        consumerNetBenefit n a b δ p (q + t • Pi.single i 1) - consumerNetBenefit n a b δ p q ≤
          0 := fun t ↦ sub_nonpos.mpr (hmax _)
    have hexpand : ∀ t : ℝ,
        (inverseDemand n a b δ q i - p i) * t - (b / 2) * t ^ 2 ≤ 0 := fun t ↦ by
      have h := hsub t
      rw [consumerNetBenefit_sub_eq] at h
      have hsum_lin :
          ∑ j : Fin (n + 1), (inverseDemand n a b δ q j - p j) * (t • Pi.single i (1 : ℝ)) j =
            (inverseDemand n a b δ q i - p i) * t := by
        simp [Pi.single_apply, mul_comm]
      have hqform :
          ∑ j : Fin (n + 1), ((t • Pi.single i (1 : ℝ)) j) ^ 2 +
            δ * ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              (if j = k then (0 : ℝ) else
                (t • Pi.single i (1 : ℝ)) j * (t • Pi.single i (1 : ℝ)) k) = t ^ 2 := by
        rw [quadForm_eq]
        have hs1 : ∑ j : Fin (n + 1), ((t • Pi.single i (1 : ℝ)) j) ^ 2 = t ^ 2 := by
          simp [Pi.single_apply]
        have hs2 : ∑ j : Fin (n + 1), (t • Pi.single i (1 : ℝ)) j = t := by
          simp [Pi.single_apply]
        rw [hs1, hs2]; ring
      rw [hsum_lin, hqform] at h
      exact h
    by_contra hne
    let d : ℝ := inverseDemand n a b δ q i - p i
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have htest := hexpand (d / b)
    have hd_pos : 0 < d ^ 2 / (2 * b) := div_pos (sq_pos_of_ne_zero hd_ne) (by positivity)
    have heq_pos : d * (d / b) - (b / 2) * (d / b) ^ 2 = d ^ 2 / (2 * b) := by
      field_simp [hb.ne']; ring
    dsimp [d] at heq_pos
    linarith
  · intro hp q'
    have hsub := consumerNetBenefit_sub_eq n a b δ p q (q' - q)
    rw [add_sub_cancel, quadForm_eq] at hsub
    have hlin0 : ∑ i : Fin (n + 1), (inverseDemand n a b δ q i - p i) * (q' - q) i = 0 := by
      simp [hp]
    have hqf_nn :
        0 ≤ (b / 2) * ((1 - δ) * ∑ i : Fin (n + 1), (q' - q) i ^ 2 +
          δ * (∑ i : Fin (n + 1), (q' - q) i) ^ 2) := by
      have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
      have hs1 : 0 ≤ ∑ i : Fin (n + 1), (q' - q) i ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hs2 : 0 ≤ (∑ i : Fin (n + 1), (q' - q) i) ^ 2 := sq_nonneg _
      positivity
    linarith

/-- Firm `i`'s profit `\eqref{profit}`: `(p_i(q) - c_i) * q_i`. -/
noncomputable def firmProfit (n : ℕ) (a b δ : ℝ) (c q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (inverseDemand n a b δ q i - c i) * q i

/-- Definitional unfolding of `firmProfit`. -/
theorem firmProfit_def (n : ℕ) (a b δ : ℝ) (c q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    firmProfit n a b δ c q i = (inverseDemand n a b δ q i - c i) * q i := rfl

/-- Social surplus `\eqref{sw}`: `U(q) - ∑ p_i(q) q_i + ∑ P_i(q)`. -/
noncomputable def socialSurplus (n : ℕ) (a b δ : ℝ) (c q : Fin (n + 1) → ℝ) : ℝ :=
  consumerUtility n a b δ q - (∑ i : Fin (n + 1), inverseDemand n a b δ q i * q i) +
    ∑ i : Fin (n + 1), firmProfit n a b δ c q i

/-- Definitional unfolding of `socialSurplus`. -/
theorem socialSurplus_def (n : ℕ) (a b δ : ℝ) (c q : Fin (n + 1) → ℝ) :
    socialSurplus n a b δ c q =
      consumerUtility n a b δ q - (∑ i : Fin (n + 1), inverseDemand n a b δ q i * q i) +
        ∑ i : Fin (n + 1), firmProfit n a b δ c q i := rfl

/-- Algebraic simplification of social surplus: consumer price payments cancel against revenues,
leaving `consumerUtility n a b δ q - ∑ i, c i * q i`. -/
theorem socialSurplus_eq (n : ℕ) (a b δ : ℝ) (c q : Fin (n + 1) → ℝ) :
    socialSurplus n a b δ c q = consumerUtility n a b δ q - ∑ i : Fin (n + 1), c i * q i := by
  rw [socialSurplus_def]
  have hcancel :
      (∑ i : Fin (n + 1), firmProfit n a b δ c q i) -
        (∑ i : Fin (n + 1), inverseDemand n a b δ q i * q i) =
      -(∑ i : Fin (n + 1), c i * q i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [firmProfit_def]; ring
  linarith

/-- Marginal cost vector `(c₀, cPriv, ..., cPriv)` assigning `c₀` to the public firm and
common marginal cost `cPriv` to all `n` private firms. -/
def cournotCosts (n : ℕ) (c₀ cPriv : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases c₀ (fun _ ↦ cPriv)

/-- Definitional unfolding of `cournotCosts`. -/
theorem cournotCosts_def (n : ℕ) (c₀ cPriv : ℝ) :
    cournotCosts n c₀ cPriv = Fin.cases c₀ (fun _ ↦ cPriv) := rfl

/-- Public firm marginal cost coordinate. -/
@[simp, grind =]
theorem cournotCosts_zero (n : ℕ) (c₀ cPriv : ℝ) : cournotCosts n c₀ cPriv 0 = c₀ := rfl

/-- Private firm marginal cost coordinate. -/
@[simp, grind =]
theorem cournotCosts_succ (n : ℕ) (c₀ cPriv : ℝ) (j : Fin n) :
    cournotCosts n c₀ cPriv j.succ = cPriv := rfl

private lemma socialSurplus_update_zero_eq (n : ℕ) (a b δ c₀ cPriv : ℝ)
    (q : Fin (n + 1) → ℝ) (t : ℝ) :
    socialSurplus n a b δ (cournotCosts n c₀ cPriv) (Function.update q 0 t) =
      socialSurplus n a b δ (cournotCosts n c₀ cPriv) q +
        ((a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) * (t - q 0) -
          (b / 2) * (t - q 0) ^ 2) := by
  rw [socialSurplus_eq, socialSurplus_eq]
  change consumerNetBenefit n a b δ (cournotCosts n c₀ cPriv) (Function.update q 0 t) =
    consumerNetBenefit n a b δ (cournotCosts n c₀ cPriv) q +
      ((a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) * (t - q 0) -
        (b / 2) * (t - q 0) ^ 2)
  let d : ℝ := t - q 0
  have hupd : Function.update q 0 t = q + d • Pi.single 0 (1 : ℝ) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [d]
    | succ j => simp [Function.update]
  rw [hupd]
  have hsub := consumerNetBenefit_sub_eq n a b δ (cournotCosts n c₀ cPriv) q (d • Pi.single 0 1)
  have hlin :
      ∑ i : Fin (n + 1),
          (inverseDemand n a b δ q i - cournotCosts n c₀ cPriv i) * (d • Pi.single 0 (1 : ℝ)) i =
        (a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) * d := by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inverseDemand_def, cournotCosts_zero]
    have hsum_zero :
        (∑ j : Fin (n + 1), if j = 0 then (0 : ℝ) else q j) = ∑ i : Fin n, q i.succ := by
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_ne_zero]
    rw [hsum_zero]
    ring
  have hqf :
      ∑ i : Fin (n + 1), ((d • Pi.single 0 (1 : ℝ)) i) ^ 2 +
        δ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i = j then (0 : ℝ) else
            (d • Pi.single 0 (1 : ℝ)) i * (d • Pi.single 0 (1 : ℝ)) j) = d ^ 2 := by
    rw [quadForm_eq]
    have hs1 : ∑ i : Fin (n + 1), ((d • Pi.single 0 (1 : ℝ)) i) ^ 2 = d ^ 2 := by
      simp [Pi.single_apply]
    have hs2 : ∑ i : Fin (n + 1), (d • Pi.single 0 (1 : ℝ)) i = d := by
      simp [Pi.single_apply]
    rw [hs1, hs2]; ring
  rw [hlin, hqf] at hsub
  linarith

/-- Exact partial derivative of social surplus with respect to the public firm's output `q 0`
(`\eqref{q0}`). -/
theorem hasDerivAt_socialSurplus_update_zero (n : ℕ) (a b δ c₀ cPriv : ℝ)
    (q : Fin (n + 1) → ℝ) :
    HasDerivAt
      (fun t ↦ socialSurplus n a b δ (cournotCosts n c₀ cPriv) (Function.update q 0 t))
      (a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) (q 0) := by
  have heq :
      (fun t ↦ socialSurplus n a b δ (cournotCosts n c₀ cPriv) (Function.update q 0 t)) =
        (fun t ↦ socialSurplus n a b δ (cournotCosts n c₀ cPriv) q +
          ((a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) * (t - q 0) -
            (b / 2) * (t - q 0) ^ 2)) := by
    funext t; exact socialSurplus_update_zero_eq n a b δ c₀ cPriv q t
  rw [heq]
  have ht : HasDerivAt (fun t : ℝ ↦ t - q 0) 1 (q 0) :=
    (hasDerivAt_id (q 0)).sub_const (q 0)
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - q 0) ^ 2) 0 (q 0) := by
    have hm : HasDerivAt (fun t : ℝ ↦ (t - q 0) * (t - q 0))
        (1 * (q 0 - q 0) + (q 0 - q 0) * 1) (q 0) := ht.mul ht
    simpa only [sq, sub_self, mul_zero, zero_mul, add_zero] using hm
  have hlin : HasDerivAt
      (fun t : ℝ ↦ (a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) * (t - q 0))
      (a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) (q 0) := by
    simpa only [mul_one] using ht.const_mul (a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ)
  have hquad : HasDerivAt (fun t : ℝ ↦
      socialSurplus n a b δ (cournotCosts n c₀ cPriv) q +
        ((a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ) * (t - q 0) -
          (b / 2) * (t - q 0) ^ 2))
      (0 + (a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ - (b / 2) * 0)) (q 0) :=
    (hasDerivAt_const (q 0) (socialSurplus n a b δ (cournotCosts n c₀ cPriv) q)).add
      (hlin.sub (hsq.const_mul (b / 2)))
  simpa only [zero_add, mul_zero, sub_zero] using hquad

/-- Best-response characterization `\eqref{q0}` / `\eqref{qi}`(1) for the public firm: when
`0 < b`, `q 0` globally maximizes `t ↦ socialSurplus ... (Function.update q 0 t)` iff
`a - c₀ - b * q 0 - b * δ * ∑ i, q i.succ = 0`, iff `q 0 = (a - c₀) / b - δ * ∑ i, q i.succ`. -/
theorem isGlobalMax_socialSurplus_update_zero_iff {n : ℕ} {a b δ c₀ cPriv : ℝ} (hb : 0 < b)
    (q : Fin (n + 1) → ℝ) :
    (∀ t : ℝ, socialSurplus n a b δ (cournotCosts n c₀ cPriv) (Function.update q 0 t) ≤
        socialSurplus n a b δ (cournotCosts n c₀ cPriv) q) ↔
      q 0 = (a - c₀) / b - δ * ∑ i : Fin n, q i.succ := by
  have hslope : (a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ = 0) ↔
      q 0 = (a - c₀) / b - δ * ∑ i : Fin n, q i.succ := by
    constructor <;> intro h
    · field_simp [hb.ne']; linarith
    · rw [h]; field_simp [hb.ne']; ring
  rw [← hslope]
  constructor
  · intro hmax
    by_contra hne
    let s : ℝ := a - c₀ - b * q 0 - b * δ * ∑ i : Fin n, q i.succ
    have htest := hmax (q 0 + s / b)
    rw [socialSurplus_update_zero_eq, add_sub_cancel_left] at htest
    have hval : s * (s / b) - (b / 2) * (s / b) ^ 2 = s ^ 2 / (2 * b) := by
      field_simp [hb.ne']; ring
    have hs_pos : 0 < s ^ 2 / (2 * b) := div_pos (sq_pos_of_ne_zero hne) (by positivity)
    dsimp [s] at hval
    linarith
  · intro hs t
    rw [socialSurplus_update_zero_eq, hs, zero_mul, zero_sub]
    have : 0 ≤ (b / 2) * (t - q 0) ^ 2 := by positivity
    linarith

private lemma firmProfit_update_succ_eq (n : ℕ) (a b δ c₀ cPriv : ℝ)
    (q : Fin (n + 1) → ℝ) (j : Fin n) (t : ℝ) :
    firmProfit n a b δ (cournotCosts n c₀ cPriv) (Function.update q j.succ t) j.succ =
      firmProfit n a b δ (cournotCosts n c₀ cPriv) q j.succ +
        ((inverseDemand n a b δ q j.succ - cPriv - b * q j.succ) * (t - q j.succ) -
          b * (t - q j.succ) ^ 2) := by
  rw [firmProfit_def, firmProfit_def, cournotCosts_succ, inverseDemand_def, inverseDemand_def]
  have hsum :
      (∑ k : Fin (n + 1), if k = j.succ then (0 : ℝ) else Function.update q j.succ t k) =
        ∑ k : Fin (n + 1), if k = j.succ then 0 else q k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j.succ
    · simp [hkj]
    · simp [hkj, Function.update]
  rw [hsum, Function.update_self]
  ring

/-- Exact partial derivative of private firm `j`'s profit with respect to `q j.succ`
(`\eqref{qi0}`). -/
theorem hasDerivAt_firmProfit_update_succ (n : ℕ) (a b δ c₀ cPriv : ℝ)
    (q : Fin (n + 1) → ℝ) (j : Fin n) :
    HasDerivAt
      (fun t ↦ firmProfit n a b δ (cournotCosts n c₀ cPriv) (Function.update q j.succ t) j.succ)
      (inverseDemand n a b δ q j.succ - cPriv - b * q j.succ) (q j.succ) := by
  have heq :
      (fun t ↦ firmProfit n a b δ (cournotCosts n c₀ cPriv) (Function.update q j.succ t) j.succ) =
        (fun t ↦ firmProfit n a b δ (cournotCosts n c₀ cPriv) q j.succ +
          ((inverseDemand n a b δ q j.succ - cPriv - b * q j.succ) * (t - q j.succ) -
            b * (t - q j.succ) ^ 2)) := by
    funext t; exact firmProfit_update_succ_eq n a b δ c₀ cPriv q j t
  rw [heq]
  have ht : HasDerivAt (fun t : ℝ ↦ t - q j.succ) 1 (q j.succ) :=
    (hasDerivAt_id (q j.succ)).sub_const (q j.succ)
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - q j.succ) ^ 2) 0 (q j.succ) := by
    have hm : HasDerivAt (fun t : ℝ ↦ (t - q j.succ) * (t - q j.succ))
        (1 * (q j.succ - q j.succ) + (q j.succ - q j.succ) * 1) (q j.succ) := ht.mul ht
    simpa only [sq, sub_self, mul_zero, zero_mul, add_zero] using hm
  have hlin : HasDerivAt
      (fun t : ℝ ↦ (inverseDemand n a b δ q j.succ - cPriv - b * q j.succ) * (t - q j.succ))
      (inverseDemand n a b δ q j.succ - cPriv - b * q j.succ) (q j.succ) := by
    simpa only [mul_one] using ht.const_mul (inverseDemand n a b δ q j.succ - cPriv - b * q j.succ)
  have hquad : HasDerivAt (fun t : ℝ ↦
      firmProfit n a b δ (cournotCosts n c₀ cPriv) q j.succ +
        ((inverseDemand n a b δ q j.succ - cPriv - b * q j.succ) * (t - q j.succ) -
          b * (t - q j.succ) ^ 2))
      (0 + (inverseDemand n a b δ q j.succ - cPriv - b * q j.succ - b * 0)) (q j.succ) :=
    (hasDerivAt_const (q j.succ) (firmProfit n a b δ (cournotCosts n c₀ cPriv) q j.succ)).add
      (hlin.sub (hsq.const_mul b))
  simpa only [zero_add, mul_zero, sub_zero] using hquad

/-- Best-response characterization `\eqref{qi0}` / `\eqref{qi}`(2) for private firm `j`: when
`0 < b`, `q j.succ` globally maximizes `t ↦ firmProfit ... (Function.update q j.succ t) j.succ`
iff `inverseDemand ... q j.succ - cPriv - b * q j.succ = 0`, iff
`q j.succ = (a - cPriv) / (2 * b) - (δ / 2) * ∑ k ≠ j.succ, q k`. -/
theorem isGlobalMax_firmProfit_update_succ_iff {n : ℕ} {a b δ c₀ cPriv : ℝ} (hb : 0 < b)
    (q : Fin (n + 1) → ℝ) (j : Fin n) :
    (∀ t : ℝ,
        firmProfit n a b δ (cournotCosts n c₀ cPriv) (Function.update q j.succ t) j.succ ≤
          firmProfit n a b δ (cournotCosts n c₀ cPriv) q j.succ) ↔
      q j.succ = (a - cPriv) / (2 * b) -
        (δ / 2) * ∑ k : Fin (n + 1), if k = j.succ then 0 else q k := by
  have hslope : (inverseDemand n a b δ q j.succ - cPriv - b * q j.succ = 0) ↔
      q j.succ = (a - cPriv) / (2 * b) -
        (δ / 2) * ∑ k : Fin (n + 1), if k = j.succ then 0 else q k := by
    rw [inverseDemand_def]
    constructor <;> intro h
    · field_simp [hb.ne']; linarith
    · rw [h]; field_simp [hb.ne']; ring
  rw [← hslope]
  constructor
  · intro hmax
    by_contra hne
    let s : ℝ := inverseDemand n a b δ q j.succ - cPriv - b * q j.succ
    have htest := hmax (q j.succ + s / (2 * b))
    rw [firmProfit_update_succ_eq, add_sub_cancel_left] at htest
    have hval : s * (s / (2 * b)) - b * (s / (2 * b)) ^ 2 = s ^ 2 / (4 * b) := by
      field_simp [hb.ne']; ring
    have hs_pos : 0 < s ^ 2 / (4 * b) := div_pos (sq_pos_of_ne_zero hne) (by positivity)
    dsimp [s] at hval
    linarith
  · intro hs t
    rw [firmProfit_update_succ_eq, hs, zero_mul, zero_sub]
    have : 0 ≤ b * (t - q j.succ) ^ 2 := by positivity
    linarith

end Microeconomics

/-! ### 2. Three-delay discrete dynamical system `\eqref{system}` -/

section DelaySystem

/-- Maximum lag `m = max τ₀ (max τ₁ τ₂)` of the three-delay Cournot model. -/
def maxDelay (τ₀ τ₁ τ₂ : ℕ) : ℕ := max τ₀ (max τ₁ τ₂)

/-- Definitional unfolding of `maxDelay`. -/
theorem maxDelay_def (τ₀ τ₁ τ₂ : ℕ) : maxDelay τ₀ τ₁ τ₂ = max τ₀ (max τ₁ τ₂) := rfl

/-- Zero-delay specialization of `maxDelay`. -/
@[simp, grind =]
theorem maxDelay_zero : maxDelay 0 0 0 = 0 := rfl

/-- Upper bound `τ₀ ≤ maxDelay τ₀ τ₁ τ₂`. -/
theorem le_maxDelay₀ (τ₀ τ₁ τ₂ : ℕ) : τ₀ ≤ maxDelay τ₀ τ₁ τ₂ := le_max_left _ _

/-- Upper bound `τ₁ ≤ maxDelay τ₀ τ₁ τ₂`. -/
theorem le_maxDelay₁ (τ₀ τ₁ τ₂ : ℕ) : τ₁ ≤ maxDelay τ₀ τ₁ τ₂ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Upper bound `τ₂ ≤ maxDelay τ₀ τ₁ τ₂`. -/
theorem le_maxDelay₂ (τ₀ τ₁ τ₂ : ℕ) : τ₂ ≤ maxDelay τ₀ τ₁ τ₂ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Lag index `(τ₀, maxDelay τ₀ τ₁ τ₂ + 1)` as a `Fin`. -/
def delayIdx₀ (τ₀ τ₁ τ₂ : ℕ) : Fin (maxDelay τ₀ τ₁ τ₂ + 1) :=
  ⟨τ₀, Nat.lt_succ_of_le (le_maxDelay₀ τ₀ τ₁ τ₂)⟩

/-- Lag index `(τ₁, maxDelay τ₀ τ₁ τ₂ + 1)` as a `Fin`. -/
def delayIdx₁ (τ₀ τ₁ τ₂ : ℕ) : Fin (maxDelay τ₀ τ₁ τ₂ + 1) :=
  ⟨τ₁, Nat.lt_succ_of_le (le_maxDelay₁ τ₀ τ₁ τ₂)⟩

/-- Lag index `(τ₂, maxDelay τ₀ τ₁ τ₂ + 1)` as a `Fin`. -/
def delayIdx₂ (τ₀ τ₁ τ₂ : ℕ) : Fin (maxDelay τ₀ τ₁ τ₂ + 1) :=
  ⟨τ₂, Nat.lt_succ_of_le (le_maxDelay₂ τ₀ τ₁ τ₂)⟩

/-- Underlying value of `delayIdx₀`. -/
@[simp, grind =]
theorem delayIdx₀_val (τ₀ τ₁ τ₂ : ℕ) : (delayIdx₀ τ₀ τ₁ τ₂).1 = τ₀ := rfl

/-- Underlying value of `delayIdx₁`. -/
@[simp, grind =]
theorem delayIdx₁_val (τ₀ τ₁ τ₂ : ℕ) : (delayIdx₁ τ₀ τ₁ τ₂).1 = τ₁ := rfl

/-- Underlying value of `delayIdx₂`. -/
@[simp, grind =]
theorem delayIdx₂_val (τ₀ τ₁ τ₂ : ℕ) : (delayIdx₂ τ₀ τ₁ τ₂).1 = τ₂ := rfl

/-- Multi-delay step operator for `\eqref{system}` mapping the `(m + 1)`-lag window `h` to
`q(t + 1) : Fin (n + 1) → ℝ`. -/
noncomputable def cournotDelayStep (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases
    (h 0 0 + α * h 0 0 * (a₀ - b * h 0 0 - b * δ * ∑ i : Fin n, h (delayIdx₁ τ₀ τ₁ τ₂) i.succ))
    (fun j ↦
      a₁ / (2 * b) - (δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
        (δ / 2) * ∑ i : Fin n, if i = j then 0 else h (delayIdx₂ τ₀ τ₁ τ₂) i.succ)

/-- Definitional unfolding of `cournotDelayStep`. -/
theorem cournotDelayStep_def (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) :
    cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ h =
      Fin.cases
        (h 0 0 + α * h 0 0 * (a₀ - b * h 0 0 - b * δ * ∑ i : Fin n, h (delayIdx₁ τ₀ τ₁ τ₂) i.succ))
        (fun j ↦
          a₁ / (2 * b) - (δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
            (δ / 2) * ∑ i : Fin n, if i = j then 0 else h (delayIdx₂ τ₀ τ₁ τ₂) i.succ) := rfl

/-- Public-firm output coordinate of `cournotDelayStep`. -/
@[simp, grind =]
theorem cournotDelayStep_zero (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) :
    cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ h 0 =
      h 0 0 + α * h 0 0 * (a₀ - b * h 0 0 - b * δ * ∑ i : Fin n, h (delayIdx₁ τ₀ τ₁ τ₂) i.succ) :=
  rfl

/-- Private-firm `j` output coordinate of `cournotDelayStep`. -/
@[simp, grind =]
theorem cournotDelayStep_succ (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ) (j : Fin n) :
    cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ h j.succ =
      a₁ / (2 * b) - (δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
        (δ / 2) * ∑ i : Fin n, if i = j then 0 else h (delayIdx₂ τ₀ τ₁ τ₂) i.succ := rfl

/-- Continuity of `cournotDelayStep`. -/
theorem continuous_cournotDelayStep (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    Continuous (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [cournotDelayStep_zero]; fun_prop
  | succ j =>
    have hrewrite :
        (fun h : Fin (maxDelay τ₀ τ₁ τ₂ + 1) → Fin (n + 1) → ℝ ↦
          cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ h j.succ) =
        (fun h ↦ a₁ / (2 * b) - (δ / 2) * h (delayIdx₀ τ₀ τ₁ τ₂) 0 -
          (δ / 2) * ((∑ i : Fin n, h (delayIdx₂ τ₀ τ₁ τ₂) i.succ) -
            h (delayIdx₂ τ₀ τ₁ τ₂) j.succ)) := by
      funext h
      simp only [cournotDelayStep_succ]
      have hsplit : ∀ i : Fin n,
          (if i = j then (0 : ℝ) else h (delayIdx₂ τ₀ τ₁ τ₂) i.succ) =
            h (delayIdx₂ τ₀ τ₁ τ₂) i.succ -
              if i = j then h (delayIdx₂ τ₀ τ₁ τ₂) i.succ else 0 :=
        fun i ↦ by split_ifs <;> ring
      simp [hsplit, Finset.sum_sub_distrib]
    rw [hrewrite]
    fun_prop

/-- State-space map for `\eqref{system}` on `Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ`. -/
noncomputable def cournotMap (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    (Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ) →
      (Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ) :=
  delayStateStep (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂)

/-- Definitional unfolding of `cournotMap`. -/
theorem cournotMap_def (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂ =
      delayStateStep (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂) := rfl

/-- Explicit sequence predicate characterizing solutions `q : ℕ → Fin (n + 1) → ℝ` of the
three-delay nonlinear recurrence `\eqref{system}` for all `t ≥ maxDelay τ₀ τ₁ τ₂`. -/
def IsCournotSolution (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (q : ℕ → Fin (n + 1) → ℝ) : Prop :=
  ∀ t ≥ maxDelay τ₀ τ₁ τ₂,
    q (t + 1) 0 =
      q t 0 + α * q t 0 * (a₀ - b * q t 0 - b * δ * ∑ i : Fin n, q (t - τ₁) i.succ) ∧
    ∀ j : Fin n,
      q (t + 1) j.succ =
        a₁ / (2 * b) - (δ / 2) * q (t - τ₀) 0 -
          (δ / 2) * ∑ i : Fin n, if i = j then 0 else q (t - τ₂) i.succ

/-- Definitional unfolding of `IsCournotSolution`. -/
theorem isCournotSolution_def (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (q : ℕ → Fin (n + 1) → ℝ) :
    IsCournotSolution n a₀ a₁ b δ α τ₀ τ₁ τ₂ q =
      ∀ t ≥ maxDelay τ₀ τ₁ τ₂,
        q (t + 1) 0 =
          q t 0 + α * q t 0 * (a₀ - b * q t 0 - b * δ * ∑ i : Fin n, q (t - τ₁) i.succ) ∧
        ∀ j : Fin n,
          q (t + 1) j.succ =
            a₁ / (2 * b) - (δ / 2) * q (t - τ₀) 0 -
              (δ / 2) * ∑ i : Fin n, if i = j then 0 else q (t - τ₂) i.succ := rfl

/-- Exact equivalence between `IsCournotSolution` and `Dynamics.IsMultiDelaySolution`. -/
theorem isCournotSolution_iff_isMultiDelaySolution (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (q : ℕ → Fin (n + 1) → ℝ) :
    IsCournotSolution n a₀ a₁ b δ α τ₀ τ₁ τ₂ q ↔
      IsMultiDelaySolution (maxDelay τ₀ τ₁ τ₂) (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂) q := by
  rw [isCournotSolution_def, isMultiDelaySolution_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [funext_iff, Fin.forall_fin_succ]
  simp only [cournotDelayStep_zero, cournotDelayStep_succ, Fin.val_zero, tsub_zero,
    delayIdx₁_val, delayIdx₀_val, delayIdx₂_val]

/-- Canonical solution sequence of `\eqref{system}` reconstructed from an initial history window. -/
noncomputable def cournotOrbit (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ) (t : ℕ) : Fin (n + 1) → ℝ :=
  delayHistoryOrbit (maxDelay τ₀ τ₁ τ₂) (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂) x₀ t

/-- Definitional unfolding of `cournotOrbit`. -/
theorem cournotOrbit_def (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ) (t : ℕ) :
    cournotOrbit n a₀ a₁ b δ α τ₀ τ₁ τ₂ x₀ t =
      delayHistoryOrbit (maxDelay τ₀ τ₁ τ₂) (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂) x₀ t :=
  rfl

/-- Every reconstructed `cournotOrbit` solves `\eqref{system}`. -/
theorem isCournotSolution_cournotOrbit (n : ℕ) (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ) :
    IsCournotSolution n a₀ a₁ b δ α τ₀ τ₁ τ₂ (cournotOrbit n a₀ a₁ b δ α τ₀ τ₁ τ₂ x₀) :=
  (isCournotSolution_iff_isMultiDelaySolution n a₀ a₁ b δ α τ₀ τ₁ τ₂ _).mpr
    (isMultiDelaySolution_delayHistoryOrbit (cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂) x₀)

/-- History windows of any Cournot solution evolve via `iterate (cournotMap ...) t`. -/
theorem iterate_cournotMap_delayHistoryWindow {n : ℕ} {a₀ a₁ b δ α : ℝ} {τ₀ τ₁ τ₂ : ℕ}
    {q : ℕ → Fin (n + 1) → ℝ} (hq : IsCournotSolution n a₀ a₁ b δ α τ₀ τ₁ τ₂ q) (t : ℕ) :
    (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] (delayHistoryWindow (maxDelay τ₀ τ₁ τ₂) q 0) =
      delayHistoryWindow (maxDelay τ₀ τ₁ τ₂) q t :=
  iterate_delayStateStep_delayHistoryWindow
    ((isCournotSolution_iff_isMultiDelaySolution n a₀ a₁ b δ α τ₀ τ₁ τ₂ q).mp hq) t

end DelaySystem

/-! ### 3. Equilibria `E₀`, `E_+`, positivity `(A.1)`–`(A.2)`, and fixed-point classification -/

section Equilibria

/-- Symmetric firm-output vector `(q₀, q₁, ..., q₁)` in `Fin (n + 1) → ℝ`. -/
def symmVec (n : ℕ) (q₀ q₁ : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases q₀ (fun _ ↦ q₁)

/-- Definitional unfolding of `symmVec`. -/
theorem symmVec_def (n : ℕ) (q₀ q₁ : ℝ) : symmVec n q₀ q₁ = Fin.cases q₀ (fun _ ↦ q₁) := rfl

/-- Public-firm coordinate of `symmVec`. -/
@[simp, grind =]
theorem symmVec_zero (n : ℕ) (q₀ q₁ : ℝ) : symmVec n q₀ q₁ 0 = q₀ := rfl

/-- Private-firm coordinate of `symmVec`. -/
@[simp, grind =]
theorem symmVec_succ (n : ℕ) (q₀ q₁ : ℝ) (j : Fin n) : symmVec n q₀ q₁ j.succ = q₁ := rfl

/-- Boundary private-firm equilibrium output `q^\star = a₁ / (b * (2 + (n - 1) * δ))`. -/
noncomputable def qPrivBoundary (n : ℕ) (a₁ b δ : ℝ) : ℝ :=
  a₁ / (b * (2 + ((n : ℝ) - 1) * δ))

/-- Definitional unfolding of `qPrivBoundary`. -/
theorem qPrivBoundary_def (n : ℕ) (a₁ b δ : ℝ) :
    qPrivBoundary n a₁ b δ = a₁ / (b * (2 + ((n : ℝ) - 1) * δ)) := rfl

/-- Positivity of `qPrivBoundary` when `1 ≤ n`, `0 < a₁`, `0 < b`, and `0 ≤ δ`. -/
theorem qPrivBoundary_pos {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (ha₁ : 0 < a₁) (hb : 0 < b) (hδ : 0 ≤ δ) : 0 < qPrivBoundary n a₁ b δ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 0 < b * (2 + ((n : ℝ) - 1) * δ) := by
    refine mul_pos hb ?_
    have hnonneg : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ
    linarith
  rw [qPrivBoundary_def]
  exact div_pos ha₁ hden

/-- Boundary equilibrium vector `E₀ = (0, q^\star, ..., q^\star)`. -/
noncomputable def E0Vec (n : ℕ) (a₁ b δ : ℝ) : Fin (n + 1) → ℝ :=
  symmVec n 0 (qPrivBoundary n a₁ b δ)

/-- Definitional unfolding of `E0Vec`. -/
theorem E0Vec_def (n : ℕ) (a₁ b δ : ℝ) :
    E0Vec n a₁ b δ = symmVec n 0 (qPrivBoundary n a₁ b δ) := rfl

/-- Constant delay history state associated to `E₀`. -/
noncomputable def E0State (n : ℕ) (a₁ b δ : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ :=
  constDelayState (maxDelay τ₀ τ₁ τ₂) (E0Vec n a₁ b δ)

/-- Definitional unfolding of `E0State`. -/
theorem E0State_def (n : ℕ) (a₁ b δ : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    E0State n a₁ b δ τ₀ τ₁ τ₂ = constDelayState (maxDelay τ₀ τ₁ τ₂) (E0Vec n a₁ b δ) := rfl

/-- Positive-equilibrium public output `q₀^\star`. -/
noncomputable def q0Star (n : ℕ) (a₀ a₁ b δ : ℝ) : ℝ :=
  ((2 + ((n : ℝ) - 1) * δ) * a₀ - (n : ℝ) * δ * a₁) / (b * cournotDenom n δ)

/-- Definitional unfolding of `q0Star`. -/
theorem q0Star_def (n : ℕ) (a₀ a₁ b δ : ℝ) :
    q0Star n a₀ a₁ b δ =
      ((2 + ((n : ℝ) - 1) * δ) * a₀ - (n : ℝ) * δ * a₁) / (b * cournotDenom n δ) := rfl

/-- Positive-equilibrium private output `q₁^\star`. -/
noncomputable def q1Star (n : ℕ) (a₀ a₁ b δ : ℝ) : ℝ :=
  (a₁ - δ * a₀) / (b * cournotDenom n δ)

/-- Definitional unfolding of `q1Star`. -/
theorem q1Star_def (n : ℕ) (a₀ a₁ b δ : ℝ) :
    q1Star n a₀ a₁ b δ = (a₁ - δ * a₀) / (b * cournotDenom n δ) := rfl

/-- Positive equilibrium vector `E_+ = (q₀^\star, q₁^\star, ..., q₁^\star)`. -/
noncomputable def EPlusVec (n : ℕ) (a₀ a₁ b δ : ℝ) : Fin (n + 1) → ℝ :=
  symmVec n (q0Star n a₀ a₁ b δ) (q1Star n a₀ a₁ b δ)

/-- Definitional unfolding of `EPlusVec`. -/
theorem EPlusVec_def (n : ℕ) (a₀ a₁ b δ : ℝ) :
    EPlusVec n a₀ a₁ b δ = symmVec n (q0Star n a₀ a₁ b δ) (q1Star n a₀ a₁ b δ) := rfl

/-- Constant delay history state associated to `E_+`. -/
noncomputable def EPlusState (n : ℕ) (a₀ a₁ b δ : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ :=
  constDelayState (maxDelay τ₀ τ₁ τ₂) (EPlusVec n a₀ a₁ b δ)

/-- Definitional unfolding of `EPlusState`. -/
theorem EPlusState_def (n : ℕ) (a₀ a₁ b δ : ℝ) (τ₀ τ₁ τ₂ : ℕ) :
    EPlusState n a₀ a₁ b δ τ₀ τ₁ τ₂ =
      constDelayState (maxDelay τ₀ τ₁ τ₂) (EPlusVec n a₀ a₁ b δ) := rfl

/-- Equilibrium positivity condition `(A.1)`: `(2 + (n - 1) * δ) * a₀ > n * δ * a₁`. -/
def CondA1 (n : ℕ) (a₀ a₁ δ : ℝ) : Prop :=
  (n : ℝ) * δ * a₁ < (2 + ((n : ℝ) - 1) * δ) * a₀

/-- Definitional unfolding of `CondA1`. -/
theorem condA1_def (n : ℕ) (a₀ a₁ δ : ℝ) :
    CondA1 n a₀ a₁ δ = ((n : ℝ) * δ * a₁ < (2 + ((n : ℝ) - 1) * δ) * a₀) := rfl

/-- Characterization of `CondA1`. -/
@[simp, grind =]
theorem condA1_iff {n : ℕ} {a₀ a₁ δ : ℝ} :
    CondA1 n a₀ a₁ δ ↔ (n : ℝ) * δ * a₁ < (2 + ((n : ℝ) - 1) * δ) * a₀ := Iff.rfl

/-- Equilibrium positivity condition `(A.2)`: `a₁ > δ * a₀`. -/
def CondA2 (a₀ a₁ δ : ℝ) : Prop :=
  δ * a₀ < a₁

/-- Definitional unfolding of `CondA2`. -/
theorem condA2_def (a₀ a₁ δ : ℝ) : CondA2 a₀ a₁ δ = (δ * a₀ < a₁) := rfl

/-- Characterization of `CondA2`. -/
@[simp, grind =]
theorem condA2_iff {a₀ a₁ δ : ℝ} : CondA2 a₀ a₁ δ ↔ δ * a₀ < a₁ := Iff.rfl

/-- When `cPriv ≤ c₀` (`a₀ ≤ a₁`), `0 < a₀`, and `δ < 1`, condition `(A.2)` holds automatically. -/
theorem condA2_of_cPriv_le_c0 (a c₀ cPriv δ : ℝ) (ha₀ : 0 < a - c₀) (hc : cPriv ≤ c₀)
    (hδ1 : δ < 1) : CondA2 (a - c₀) (a - cPriv) δ := by
  rw [condA2_iff]
  nlinarith

/-- Positivity equivalence `0 < q0Star n a₀ a₁ b δ ↔ CondA1 n a₀ a₁ δ`. -/
theorem q0Star_pos_iff {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < q0Star n a₀ a₁ b δ ↔ CondA1 n a₀ a₁ δ := by
  have hden : 0 < b * cournotDenom n δ := mul_pos hb (cournotDenom_pos hn hδ0 hδ1)
  rw [q0Star_def, div_pos_iff_of_pos_right hden, sub_pos, condA1_iff]

/-- Positivity equivalence `0 < q1Star n a₀ a₁ b δ ↔ CondA2 a₀ a₁ δ`. -/
theorem q1Star_pos_iff {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < q1Star n a₀ a₁ b δ ↔ CondA2 a₀ a₁ δ := by
  have hden : 0 < b * cournotDenom n δ := mul_pos hb (cournotDenom_pos hn hδ0 hδ1)
  rw [q1Star_def, div_pos_iff_of_pos_right hden, sub_pos, condA2_iff]

/-- Positivity equivalence for `EPlusVec`: every coordinate of `EPlusVec` is strictly positive if
and only if `(A.1)` and `(A.2)` both hold. -/
theorem EPlusVec_pos_iff {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ i : Fin (n + 1), 0 < EPlusVec n a₀ a₁ b δ i) ↔
      CondA1 n a₀ a₁ δ ∧ CondA2 a₀ a₁ δ := by
  rw [Fin.forall_fin_succ]
  simp only [EPlusVec_def, symmVec_zero, symmVec_succ, q0Star_pos_iff hn hb hδ0 hδ1,
    q1Star_pos_iff hn hb hδ0 hδ1]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1 ⟨0, hn⟩⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, fun _ ↦ h1⟩⟩

/-- `E0State` is a fixed point of `cournotMap`. -/
theorem isFixedPt_cournotMap_E0State {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₀ τ₁ τ₂ : ℕ) :
    Function.IsFixedPt (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂) (E0State n a₁ b δ τ₀ τ₁ τ₂) := by
  rw [Function.IsFixedPt, cournotMap_def, E0State_def, delayStateStep_constDelayState_iff]
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 2 + ((n : ℝ) - 1) * δ ≠ 0 := by
    have hnn : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ0
    linarith
  ext i
  cases i using Fin.cases with
  | zero => simp [E0Vec_def]
  | succ j =>
    simp only [cournotDelayStep_succ, E0Vec_def, symmVec_zero, symmVec_succ,
      sum_ite_ne_const, Fintype.card_fin]
    rw [qPrivBoundary_def]
    field_simp [hb.ne', hden]
    ring

/-- `EPlusState` is a fixed point of `cournotMap`. -/
theorem isFixedPt_cournotMap_EPlusState {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (τ₀ τ₁ τ₂ : ℕ) :
    Function.IsFixedPt (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)
      (EPlusState n a₀ a₁ b δ τ₀ τ₁ τ₂) := by
  rw [Function.IsFixedPt, cournotMap_def, EPlusState_def, delayStateStep_constDelayState_iff]
  have hden : cournotDenom n δ ≠ 0 := (cournotDenom_pos hn hδ0 hδ1).ne'
  ext i
  cases i using Fin.cases with
  | zero =>
    simp only [cournotDelayStep_zero, EPlusVec_def, symmVec_zero, symmVec_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbal : a₀ - b * q0Star n a₀ a₁ b δ - b * δ * ((n : ℝ) * q1Star n a₀ a₁ b δ) = 0 := by
      rw [q0Star_def, q1Star_def]
      field_simp [hb.ne', hden]
      rw [cournotDenom_def]
      ring
    rw [hbal, mul_zero, add_zero]
  | succ j =>
    simp only [cournotDelayStep_succ, EPlusVec_def, symmVec_zero, symmVec_succ,
      sum_ite_ne_const, Fintype.card_fin]
    rw [q0Star_def, q1Star_def]
    field_simp [hb.ne', hden]
    rw [cournotDenom_def]
    ring

/-- Complete fixed-point classification of `\eqref{system}`: for `1 ≤ n`, `0 < b`, `0 < δ < 1`,
and `α ≠ 0`, the only fixed points of `cournotMap` are `E0State` and `EPlusState`. -/
theorem isFixedPt_cournotMap_iff {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : α ≠ 0) (τ₀ τ₁ τ₂ : ℕ)
    (x : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ) :
    Function.IsFixedPt (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂) x ↔
      x = E0State n a₁ b δ τ₀ τ₁ τ₂ ∨ x = EPlusState n a₀ a₁ b δ τ₀ τ₁ τ₂ := by
  constructor
  · intro hfix
    have hconst : ∀ (k : Fin (maxDelay τ₀ τ₁ τ₂ + 1)) (s : Fin (n + 1)), x (k, s) = x (0, s) := by
      intro ⟨k, hk⟩ s
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < maxDelay τ₀ τ₁ τ₂ + 1 := by omega
        let kf : Fin (maxDelay τ₀ τ₁ τ₂) := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hstep : cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂ x (kf.succ, s) = x (kf.castSucc, s) := by
          rw [cournotMap_def, delayStateStep_succ]
        have heq := congr_fun hfix (kf.succ, s)
        rw [hstep] at heq
        exact heq.symm.trans (ih hk')
    let q : Fin (n + 1) → ℝ := fun s ↦ x (0, s)
    have hx_eq : x = constDelayState (maxDelay τ₀ τ₁ τ₂) q := by
      ext ⟨k, s⟩; exact hconst k s
    rw [hx_eq, Function.IsFixedPt, cournotMap_def, delayStateStep_constDelayState_iff] at hfix
    have hpriv_eq : ∀ j k : Fin n, q j.succ = q k.succ := by
      intro j k
      have hj := congr_fun hfix j.succ
      have hk := congr_fun hfix k.succ
      simp only [cournotDelayStep_succ] at hj hk
      have hsj : (∑ i : Fin n, if i = j then (0 : ℝ) else q i.succ) =
          (∑ i : Fin n, q i.succ) - q j.succ := by
        have hsplit : ∀ i : Fin n, (if i = j then (0 : ℝ) else q i.succ) =
            q i.succ - if i = j then q i.succ else 0 := fun i ↦ by split_ifs <;> ring
        simp [hsplit, Finset.sum_sub_distrib]
      have hsk : (∑ i : Fin n, if i = k then (0 : ℝ) else q i.succ) =
          (∑ i : Fin n, q i.succ) - q k.succ := by
        have hsplit : ∀ i : Fin n, (if i = k then (0 : ℝ) else q i.succ) =
            q i.succ - if i = k then q i.succ else 0 := fun i ↦ by split_ifs <;> ring
        simp [hsplit, Finset.sum_sub_distrib]
      rw [hsj] at hj
      rw [hsk] at hk
      have hdiff : (1 - δ / 2) * (q j.succ - q k.succ) = 0 := by linarith
      have h1m : 1 - δ / 2 ≠ 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1m)
    let i₀ : Fin n := ⟨0, hn⟩
    let q₀ : ℝ := q 0
    let q₁ : ℝ := q i₀.succ
    have hq_symm : q = symmVec n q₀ q₁ := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => dsimp [q₁]; exact hpriv_eq j i₀
    have heq_priv : a₁ / (2 * b) - (δ / 2) * q₀ - (δ / 2) * (((n : ℝ) - 1) * q₁) = q₁ := by
      have hk := congr_fun hfix i₀.succ
      simp only [cournotDelayStep_succ] at hk
      have hsum : (∑ i : Fin n, if i = i₀ then (0 : ℝ) else q i.succ) =
          ((n : ℝ) - 1) * q₁ := by
        have hcongr : ∀ i : Fin n, (if i = i₀ then (0 : ℝ) else q i.succ) =
            if i = i₀ then (0 : ℝ) else q₁ := fun i ↦ by
          split_ifs
          · rfl
          · dsimp [q₁]; exact hpriv_eq i i₀
        simp_rw [hcongr, sum_ite_ne_const, Fintype.card_fin]
      rw [hsum] at hk
      exact hk
    have heq_pub : α * q₀ * (a₀ - b * q₀ - b * δ * ((n : ℝ) * q₁)) = 0 := by
      have h0 := congr_fun hfix 0
      simp only [cournotDelayStep_zero] at h0
      have hsum : (∑ i : Fin n, q i.succ) = (n : ℝ) * q₁ := by
        have hcongr : ∀ i : Fin n, q i.succ = q₁ := fun i ↦ by
          dsimp [q₁]; exact hpriv_eq i i₀
        simp [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum] at h0
      dsimp [q₀]
      linarith
    rcases mul_eq_zero.mp heq_pub with hαq | hbal
    · have hq₀ : q₀ = 0 := (mul_eq_zero.mp hαq).resolve_left hα
      have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hden : 2 + ((n : ℝ) - 1) * δ ≠ 0 := by
        have : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ0.le
        linarith
      have hq₁ : q₁ = qPrivBoundary n a₁ b δ := by
        rw [qPrivBoundary_def]
        rw [hq₀, mul_zero, sub_zero] at heq_priv
        field_simp [hb.ne', hden] at heq_priv ⊢
        linarith
      left
      rw [hx_eq, hq_symm, hq₀, hq₁, E0State_def, E0Vec_def]
    · have hden : cournotDenom n δ ≠ 0 := (cournotDenom_pos hn hδ0 hδ1).ne'
      have hlin1 : (2 + ((n : ℝ) - 1) * δ) * b * q₁ + b * δ * q₀ = a₁ := by
        field_simp [hb.ne'] at heq_priv
        linarith
      have hlin0 : b * q₀ + b * δ * (n : ℝ) * q₁ = a₀ := by linarith
      have hq₀ : q₀ = q0Star n a₀ a₁ b δ := by
        rw [q0Star_def]
        field_simp [hb.ne', hden]
        rw [cournotDenom_def]
        linear_combination (2 + ((n : ℝ) - 1) * δ) * hlin0 - (n : ℝ) * δ * hlin1
      have hq₁ : q₁ = q1Star n a₀ a₁ b δ := by
        rw [q1Star_def]
        field_simp [hb.ne', hden]
        rw [cournotDenom_def]
        linear_combination hlin1 - δ * hlin0
      right
      rw [hx_eq, hq_symm, hq₀, hq₁, EPlusState_def, EPlusVec_def]
  · rintro (rfl | rfl)
    · exact isFixedPt_cournotMap_E0State hn hb hδ0.le τ₀ τ₁ τ₂
    · exact isFixedPt_cournotMap_EPlusState hn hb hδ0 hδ1 τ₀ τ₁ τ₂

end Equilibria

/-! ### 4. Private-only model without the public firm (`\eqref{system.without.public.firm}`) -/

section PrivateOnly

/-- Delay step operator for the private-only model `\eqref{system.without.public.firm}` on
`Fin n → ℝ` with lag `τ₂`. -/
noncomputable def privateDelayStep (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ)
    (h : Fin (τ₂ + 1) → Fin n → ℝ) (j : Fin n) : ℝ :=
  a₁ / (2 * b) - (δ / 2) * ∑ i : Fin n, if i = j then 0 else h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i

/-- Definitional unfolding of `privateDelayStep`. -/
theorem privateDelayStep_def (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ)
    (h : Fin (τ₂ + 1) → Fin n → ℝ) :
    privateDelayStep n a₁ b δ τ₂ h =
      fun j ↦ a₁ / (2 * b) -
        (δ / 2) * ∑ i : Fin n, if i = j then 0 else h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i := rfl

/-- Evaluation formula for `privateDelayStep`. -/
@[simp, grind =]
theorem privateDelayStep_apply (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ)
    (h : Fin (τ₂ + 1) → Fin n → ℝ) (j : Fin n) :
    privateDelayStep n a₁ b δ τ₂ h j =
      a₁ / (2 * b) - (δ / 2) * ∑ i : Fin n, if i = j then 0 else h ⟨τ₂, Nat.lt_succ_self τ₂⟩ i :=
  rfl

/-- State-space map for `\eqref{system.without.public.firm}` on `Fin (τ₂ + 1) × Fin n → ℝ`. -/
noncomputable def privateMap (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ) :
    (Fin (τ₂ + 1) × Fin n → ℝ) → (Fin (τ₂ + 1) × Fin n → ℝ) :=
  delayStateStep (privateDelayStep n a₁ b δ τ₂)

/-- Definitional unfolding of `privateMap`. -/
theorem privateMap_def (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ) :
    privateMap n a₁ b δ τ₂ = delayStateStep (privateDelayStep n a₁ b δ τ₂) := rfl

/-- Sequence predicate for solutions of `\eqref{system.without.public.firm}`. -/
def IsPrivateSolution (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ) (q : ℕ → Fin n → ℝ) : Prop :=
  ∀ t ≥ τ₂, ∀ j : Fin n,
    q (t + 1) j = a₁ / (2 * b) - (δ / 2) * ∑ i : Fin n, if i = j then 0 else q (t - τ₂) i

/-- Definitional unfolding of `IsPrivateSolution`. -/
theorem isPrivateSolution_def (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ) (q : ℕ → Fin n → ℝ) :
    IsPrivateSolution n a₁ b δ τ₂ q =
      ∀ t ≥ τ₂, ∀ j : Fin n,
        q (t + 1) j = a₁ / (2 * b) - (δ / 2) * ∑ i : Fin n, if i = j then 0 else q (t - τ₂) i :=
  rfl

/-- Equivalence between `IsPrivateSolution` and `Dynamics.IsMultiDelaySolution`. -/
theorem isPrivateSolution_iff_isMultiDelaySolution (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ)
    (q : ℕ → Fin n → ℝ) :
    IsPrivateSolution n a₁ b δ τ₂ q ↔
      IsMultiDelaySolution τ₂ (privateDelayStep n a₁ b δ τ₂) q := by
  rw [isPrivateSolution_def, isMultiDelaySolution_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [funext_iff]
  simp only [privateDelayStep_apply]

/-- Unique equilibrium vector `(q^\star, ..., q^\star)` of the private-only model
`\eqref{system.without.public.firm}`. -/
noncomputable def privateEqVec (n : ℕ) (a₁ b δ : ℝ) : Fin n → ℝ :=
  fun _ ↦ qPrivBoundary n a₁ b δ

/-- Definitional unfolding of `privateEqVec`. -/
theorem privateEqVec_def (n : ℕ) (a₁ b δ : ℝ) :
    privateEqVec n a₁ b δ = fun _ ↦ qPrivBoundary n a₁ b δ := rfl

/-- Evaluation formula for `privateEqVec`. -/
@[simp, grind =]
theorem privateEqVec_apply (n : ℕ) (a₁ b δ : ℝ) (j : Fin n) :
    privateEqVec n a₁ b δ j = qPrivBoundary n a₁ b δ := rfl

/-- Constant delay history state associated to `privateEqVec`. -/
noncomputable def privateEqState (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ) :
    Fin (τ₂ + 1) × Fin n → ℝ :=
  constDelayState τ₂ (privateEqVec n a₁ b δ)

/-- Definitional unfolding of `privateEqState`. -/
theorem privateEqState_def (n : ℕ) (a₁ b δ : ℝ) (τ₂ : ℕ) :
    privateEqState n a₁ b δ τ₂ = constDelayState τ₂ (privateEqVec n a₁ b δ) := rfl

/-- Uniqueness of equilibrium for `\eqref{system.without.public.firm}`: for `1 ≤ n`, `0 < b`,
and `0 ≤ δ < 1`, `privateEqState` is the **unique** fixed point of `privateMap`. -/
theorem isFixedPt_privateMap_iff {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (τ₂ : ℕ)
    (x : Fin (τ₂ + 1) × Fin n → ℝ) :
    Function.IsFixedPt (privateMap n a₁ b δ τ₂) x ↔ x = privateEqState n a₁ b δ τ₂ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 2 + ((n : ℝ) - 1) * δ ≠ 0 := by
    have : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ0
    linarith
  constructor
  · intro hfix
    have hconst : ∀ (k : Fin (τ₂ + 1)) (j : Fin n), x (k, j) = x (0, j) := by
      intro ⟨k, hk⟩ j
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < τ₂ + 1 := by omega
        let kf : Fin τ₂ := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hstep : privateMap n a₁ b δ τ₂ x (kf.succ, j) = x (kf.castSucc, j) := rfl
        have heq := congr_fun hfix (kf.succ, j)
        rw [hstep] at heq
        exact heq.symm.trans (ih hk')
    let q : Fin n → ℝ := fun j ↦ x (0, j)
    have hx_eq : x = constDelayState τ₂ q := by ext ⟨k, j⟩; exact hconst k j
    rw [hx_eq, Function.IsFixedPt, privateMap_def, delayStateStep_constDelayState_iff] at hfix
    have hq_eq : ∀ j k : Fin n, q j = q k := by
      intro j k
      have hj := congr_fun hfix j
      have hk := congr_fun hfix k
      simp only [privateDelayStep_apply] at hj hk
      have hsj : (∑ i : Fin n, if i = j then (0 : ℝ) else q i) = (∑ i : Fin n, q i) - q j := by
        have hsplit : ∀ i : Fin n, (if i = j then (0 : ℝ) else q i) =
            q i - if i = j then q i else 0 := fun i ↦ by split_ifs <;> ring
        simp [hsplit, Finset.sum_sub_distrib]
      have hsk : (∑ i : Fin n, if i = k then (0 : ℝ) else q i) = (∑ i : Fin n, q i) - q k := by
        have hsplit : ∀ i : Fin n, (if i = k then (0 : ℝ) else q i) =
            q i - if i = k then q i else 0 := fun i ↦ by split_ifs <;> ring
        simp [hsplit, Finset.sum_sub_distrib]
      rw [hsj] at hj
      rw [hsk] at hk
      have hdiff : (1 - δ / 2) * (q j - q k) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by linarith))
    have hval : ∀ j : Fin n, q j = qPrivBoundary n a₁ b δ := fun j ↦ by
      have hj := congr_fun hfix j
      simp only [privateDelayStep_apply] at hj
      have hsum : (∑ i : Fin n, if i = j then (0 : ℝ) else q i) = ((n : ℝ) - 1) * q j := by
        have hcongr : ∀ i : Fin n, (if i = j then (0 : ℝ) else q i) =
            if i = j then (0 : ℝ) else q j := fun i ↦ by
          split_ifs
          · rfl
          · exact hq_eq i j
        simp_rw [hcongr, sum_ite_ne_const, Fintype.card_fin]
      rw [hsum] at hj
      rw [qPrivBoundary_def]
      field_simp [hb.ne', hden] at hj ⊢
      linarith
    have hq_fun : q = privateEqVec n a₁ b δ := funext hval
    rw [hx_eq, hq_fun, privateEqState_def]
  · rintro rfl
    rw [Function.IsFixedPt, privateMap_def, privateEqState_def, delayStateStep_constDelayState_iff]
    ext j
    simp only [privateDelayStep_apply, privateEqVec_apply, sum_ite_ne_const, Fintype.card_fin,
      qPrivBoundary_def]
    field_simp [hb.ne', hden]
    ring

end PrivateOnly

end Papers.arxiv_2307_02895
