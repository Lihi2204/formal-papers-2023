module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, Ruida Zhou, P. R.
   Kumar, Shahin Shahrampour, "Provably Fast Convergence of Independent Natural Policy Gradient
   for Markov Potential Games", arXiv:2310.09727 (v1), https://arxiv.org/abs/2310.09727v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exponentially Tilted Ratio Bounds and Multiplicative Weights KL Identities

This module formalizes the self-contained analytical inequalities underlying the convergence
rate of independent natural policy gradient (multiplicative weights) in `arXiv:2310.09727v1`:

* The two-level weighted exponential ratio lower bound (`weightedExpRatio_ge_two_level`) and
  its tail-flattening step reduction (`weightedExpRatio_last_step`).
* Finite-action best-response values (`maxActionVal`), argmax sets (`argmaxActions`), optimal
  action mass (`bestActionMass`), suboptimality gaps (`actionSuboptGap`), and exponentially
  tilted probability mass functions (`expTiltPMF`).
* The single-agent multiplicative-weights improvement lower bound
  (`expTiltPMF_expectation_sub_ge`), the elementary reciprocal exponential bound
  (`inv_one_sub_inv_exp_le`), and the infinite-step limit
  (`tendsto_expTiltPMF_expectation_atTop`).
* Discrete `PMF` total variation (`pmfTvDist`) and Kullback-Leibler divergence (`pmfKlDiv`),
  Pinsker's inequality on `PMF`, the exact symmetrized KL (Jeffreys) identity for `expTiltPMF`
  (`toReal_pmfKlDiv_expTiltPMF_add_symm`), and product `PMF` KL tensorization
  (`pmfKlDiv_pi_eq_sum`).

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_09727

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Weighted Exponential Ratio Bounds -/

private lemma mul_sub_exp_mul_nonneg {α x y : ℝ} (hα : 0 ≤ α) :
    0 ≤ (x - y) * (Real.exp (α * x) - Real.exp (α * y)) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hα)))
  · exact mul_nonneg (sub_nonneg.mpr hyx)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyx hα)))

private lemma sum_weighted_exp_pos {ι : Type*} [Fintype ι] {π f : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hπ_pos : 0 < ∑ i, π i) :
    0 < ∑ i, π i * Real.exp (f i) := by
  have hex : ∃ i₀ : ι, 0 < π i₀ := by
    by_contra! hall
    have hzero : ∑ i, π i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hπ i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos hi₀ (Real.exp_pos (f i₀)))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hπ i) (Real.exp_pos (f i)).le)
      (Finset.mem_univ i₀))

private lemma two_level_partition_cross_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (q π : ι → ℝ) {M M₂ α : ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hα : 0 ≤ α)
    (hS : ∀ i ∈ S, q i = M) (hSc : ∀ i ∈ Finset.univ \ S, q i ≤ M)
    (hM₂ : ∀ i ∈ Finset.univ \ S, q i ≤ M₂) :
    ((∑ i ∈ S, M * π i * Real.exp (α * M)) +
        ∑ j ∈ Finset.univ \ S, q j * π j * Real.exp (α * M₂)) *
      ((∑ i ∈ S, π i * Real.exp (α * q i)) +
        ∑ j ∈ Finset.univ \ S, π j * Real.exp (α * q j)) ≤
    ((∑ i ∈ S, q i * π i * Real.exp (α * q i)) +
        ∑ j ∈ Finset.univ \ S, q j * π j * Real.exp (α * q j)) *
      ((∑ i ∈ S, π i * Real.exp (α * M)) +
        ∑ j ∈ Finset.univ \ S, π j * Real.exp (α * M₂)) := by
  have hS_num : ∑ i ∈ S, q i * π i * Real.exp (α * q i) =
      M * ∑ i ∈ S, π i * Real.exp (α * M) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hS i hi, mul_assoc]
  have hS_num' : ∑ i ∈ S, M * π i * Real.exp (α * M) =
      M * ∑ i ∈ S, π i * Real.exp (α * M) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hS_den : ∑ i ∈ S, π i * Real.exp (α * q i) = ∑ i ∈ S, π i * Real.exp (α * M) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hS i hi]
  rw [hS_num, hS_num', hS_den]
  set P_S := ∑ i ∈ S, π i * Real.exp (α * M)
  set T := Finset.univ \ S
  have hP_S : 0 ≤ P_S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ i) (Real.exp_pos _).le
  have hcross1 : 0 ≤ P_S * ((M * ∑ j ∈ T, π j * Real.exp (α * M₂)) -
      (M * ∑ j ∈ T, π j * Real.exp (α * q j)) +
      (∑ j ∈ T, q j * π j * Real.exp (α * q j)) -
      (∑ j ∈ T, q j * π j * Real.exp (α * M₂))) := by
    refine mul_nonneg hP_S ?_
    have heq : (M * ∑ j ∈ T, π j * Real.exp (α * M₂)) -
        (M * ∑ j ∈ T, π j * Real.exp (α * q j)) +
        (∑ j ∈ T, q j * π j * Real.exp (α * q j)) -
        (∑ j ∈ T, q j * π j * Real.exp (α * M₂)) =
        ∑ j ∈ T, (M - q j) * π j * (Real.exp (α * M₂) - Real.exp (α * q j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (hSc j hj)) (hπ j))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM₂ j hj) hα)))
  have hcheb : (∑ j ∈ T, q j * π j * Real.exp (α * M₂)) *
        (∑ b ∈ T, π b * Real.exp (α * q b)) ≤
      (∑ b ∈ T, q b * π b * Real.exp (α * q b)) *
        (∑ j ∈ T, π j * Real.exp (α * M₂)) := by
    have hdiff : 2 * ((∑ b ∈ T, q b * π b * Real.exp (α * q b)) *
          (∑ j ∈ T, π j * Real.exp (α * M₂)) -
        (∑ j ∈ T, q j * π j * Real.exp (α * M₂)) *
          (∑ b ∈ T, π b * Real.exp (α * q b))) =
        Real.exp (α * M₂) * ∑ b ∈ T, ∑ j ∈ T,
          (q b - q j) * (Real.exp (α * q b) - Real.exp (α * q j)) * (π b * π j) := by
      have h1 : (∑ b ∈ T, q b * π b * Real.exp (α * q b)) *
            (∑ j ∈ T, π j * Real.exp (α * M₂)) =
          Real.exp (α * M₂) * ∑ b ∈ T, ∑ j ∈ T, q b * Real.exp (α * q b) * (π b * π j) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ j ∈ T, q j * π j * Real.exp (α * M₂)) *
            (∑ b ∈ T, π b * Real.exp (α * q b)) =
          Real.exp (α * M₂) * ∑ b ∈ T, ∑ j ∈ T, q j * Real.exp (α * q b) * (π b * π j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h3 : (∑ b ∈ T, ∑ j ∈ T, q b * Real.exp (α * q j) * (π b * π j)) =
          ∑ b ∈ T, ∑ j ∈ T, q j * Real.exp (α * q b) * (π b * π j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h4 : (∑ b ∈ T, ∑ j ∈ T,
          (q b - q j) * (Real.exp (α * q b) - Real.exp (α * q j)) * (π b * π j)) =
          (∑ b ∈ T, ∑ j ∈ T, q b * Real.exp (α * q b) * (π b * π j)) -
          (∑ b ∈ T, ∑ j ∈ T, q j * Real.exp (α * q b) * (π b * π j)) -
          (∑ b ∈ T, ∑ j ∈ T, q b * Real.exp (α * q j) * (π b * π j)) +
          (∑ b ∈ T, ∑ j ∈ T, q j * Real.exp (α * q j) * (π b * π j)) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h5 : (∑ b ∈ T, ∑ j ∈ T, q j * Real.exp (α * q j) * (π b * π j)) =
          ∑ b ∈ T, ∑ j ∈ T, q b * Real.exp (α * q b) * (π b * π j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2, h4, h3, h5]; ring
    have hnn : 0 ≤ Real.exp (α * M₂) * ∑ b ∈ T, ∑ j ∈ T,
        (q b - q j) * (Real.exp (α * q b) - Real.exp (α * q j)) * (π b * π j) :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun b _ ↦
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_sub_exp_mul_nonneg hα) (mul_nonneg (hπ b) (hπ j)))
    linarith
  nlinarith

/-- Single-step last-coordinate exponential ratio reduction: replacing the smallest
exponential weight `exp (α * r (last))` with the preceding weight `exp (α * r (last - 1))`
for an antitone reward vector `r` does not increase the weighted average. -/
theorem weightedExpRatio_last_step {m : ℕ} (r π : Fin (m + 2) → ℝ) {α : ℝ}
    (hr : Antitone r) (hπ : ∀ i, 0 ≤ π i) (hπ_pos : 0 < ∑ i, π i) (hα : 0 ≤ α) :
    ((∑ i : Fin (m + 1), r i.castSucc * π i.castSucc * Real.exp (α * r i.castSucc)) +
        r (Fin.last (m + 1)) * π (Fin.last (m + 1)) *
          Real.exp (α * r (Fin.last m).castSucc)) /
      ((∑ i : Fin (m + 1), π i.castSucc * Real.exp (α * r i.castSucc)) +
        π (Fin.last (m + 1)) * Real.exp (α * r (Fin.last m).castSucc)) ≤
      (∑ i : Fin (m + 2), r i * π i * Real.exp (α * r i)) /
        (∑ i : Fin (m + 2), π i * Real.exp (α * r i)) := by
  let g : Fin (m + 2) → ℝ := fun i ↦
    if i = Fin.last (m + 1) then α * r (Fin.last m).castSucc else α * r i
  have hden_rhs : 0 < ∑ i : Fin (m + 2), π i * Real.exp (α * r i) :=
    sum_weighted_exp_pos hπ hπ_pos
  have hden_lhs : 0 < (∑ i : Fin (m + 1), π i.castSucc * Real.exp (α * r i.castSucc)) +
      π (Fin.last (m + 1)) * Real.exp (α * r (Fin.last m).castSucc) := by
    have heq : ∑ i : Fin (m + 2), π i * Real.exp (g i) =
        (∑ i : Fin (m + 1), π i.castSucc * Real.exp (α * r i.castSucc)) +
          π (Fin.last (m + 1)) * Real.exp (α * r (Fin.last m).castSucc) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [g, Fin.castSucc_ne_last]
      · simp [g]
    rw [← heq]; exact sum_weighted_exp_pos hπ hπ_pos
  rw [div_le_div_iff₀ hden_lhs hden_rhs]
  set A := ∑ i : Fin (m + 1), r i.castSucc * π i.castSucc * Real.exp (α * r i.castSucc)
  set B := ∑ i : Fin (m + 1), π i.castSucc * Real.exp (α * r i.castSucc)
  set rl := r (Fin.last (m + 1))
  set πl := π (Fin.last (m + 1))
  set x := Real.exp (α * rl)
  set y := Real.exp (α * r (Fin.last m).castSucc)
  have hrhs_num : ∑ i : Fin (m + 2), r i * π i * Real.exp (α * r i) = A + rl * πl * x :=
    Fin.sum_univ_castSucc _
  have hrhs_den : ∑ i : Fin (m + 2), π i * Real.exp (α * r i) = B + πl * x :=
    Fin.sum_univ_castSucc _
  rw [hrhs_num, hrhs_den]
  have hyx : 0 ≤ y - x := sub_nonneg.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hr (Fin.le_last _)) hα))
  have hAB : 0 ≤ A - rl * B := by
    have heq : A - rl * B = ∑ i : Fin (m + 1),
        (r i.castSucc - rl) * π i.castSucc * Real.exp (α * r i.castSucc) := by
      simp only [A, B, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (hr (Fin.le_last _))) (hπ i.castSucc)) (Real.exp_pos _).le
  have hπl : 0 ≤ πl := hπ (Fin.last (m + 1))
  have hid : (A + rl * πl * x) * (B + πl * y) - (A + rl * πl * y) * (B + πl * x) =
      πl * (y - x) * (A - rl * B) := by ring
  linarith [mul_nonneg (mul_nonneg hπl hyx) hAB, hid]

/-- Two-level weighted exponential ratio lower bound for any antitone reward vector `r`
(allowing ties among coordinates). -/
theorem weightedExpRatio_ge_two_level_of_antitone {m : ℕ} (r π : Fin (m + 2) → ℝ) {α : ℝ}
    (hr : Antitone r) (hπ : ∀ i, 0 ≤ π i) (hπ_pos : 0 < ∑ i, π i) (hα : 0 ≤ α) :
    (r 0 * π 0 * Real.exp (α * r 0) +
        ∑ i : Fin (m + 1), r i.succ * π i.succ * Real.exp (α * r 1)) /
      (π 0 * Real.exp (α * r 0) +
        ∑ i : Fin (m + 1), π i.succ * Real.exp (α * r 1)) ≤
      (∑ i : Fin (m + 2), r i * π i * Real.exp (α * r i)) /
        (∑ i : Fin (m + 2), π i * Real.exp (α * r i)) := by
  let g : Fin (m + 2) → ℝ := Fin.cases (α * r 0) (fun _ ↦ α * r 1)
  have hden_rhs : 0 < ∑ i : Fin (m + 2), π i * Real.exp (α * r i) :=
    sum_weighted_exp_pos hπ hπ_pos
  have hden_lhs : 0 < π 0 * Real.exp (α * r 0) +
      ∑ i : Fin (m + 1), π i.succ * Real.exp (α * r 1) := by
    have heq : ∑ i : Fin (m + 2), π i * Real.exp (g i) =
        π 0 * Real.exp (α * r 0) + ∑ i : Fin (m + 1), π i.succ * Real.exp (α * r 1) := by
      rw [Fin.sum_univ_succ]; simp [g]
    rw [← heq]; exact sum_weighted_exp_pos hπ hπ_pos
  rw [div_le_div_iff₀ hden_lhs hden_rhs]
  let S : Finset (Fin (m + 2)) := {0}
  have hcompl : ∀ f : Fin (m + 2) → ℝ,
      ∑ j ∈ Finset.univ \ S, f j = ∑ i : Fin (m + 1), f i.succ := by
    intro f
    have hsplit := (Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := f)
      (Finset.subset_univ S)).symm
    rw [Fin.sum_univ_succ, Finset.sum_singleton] at hsplit; linarith
  have hstep := two_level_partition_cross_nonneg S r π (M := r 0) (M₂ := r 1) hπ hα
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi])
    (fun i _ ↦ hr (Fin.zero_le i))
    (fun i hi ↦ by
      have hne : i ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr h0)
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hne
      exact hr (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)))
  have hsum_num : (∑ i ∈ S, r i * π i * Real.exp (α * r i)) +
      ∑ j ∈ Finset.univ \ S, r j * π j * Real.exp (α * r j) =
      ∑ i : Fin (m + 2), r i * π i * Real.exp (α * r i) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hsum_den : (∑ i ∈ S, π i * Real.exp (α * r i)) +
      ∑ j ∈ Finset.univ \ S, π j * Real.exp (α * r j) =
      ∑ i : Fin (m + 2), π i * Real.exp (α * r i) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  rw [hsum_num, hsum_den,
    hcompl (fun j ↦ r j * π j * Real.exp (α * r 1)),
    hcompl (fun j ↦ π j * Real.exp (α * r 1))] at hstep
  simpa only [S, Finset.sum_singleton] using hstep

/-- Two-level weighted exponential ratio lower bound for a strictly decreasing reward
vector `r`. -/
theorem weightedExpRatio_ge_two_level {m : ℕ} (r π : Fin (m + 2) → ℝ) {α : ℝ}
    (hr : StrictAnti r) (hπ : ∀ i, 0 ≤ π i) (hπ_pos : 0 < ∑ i, π i) (hα : 0 ≤ α) :
    (r 0 * π 0 * Real.exp (α * r 0) +
        ∑ i : Fin (m + 1), r i.succ * π i.succ * Real.exp (α * r 1)) /
      (π 0 * Real.exp (α * r 0) +
        ∑ i : Fin (m + 1), π i.succ * Real.exp (α * r 1)) ≤
      (∑ i : Fin (m + 2), r i * π i * Real.exp (α * r i)) /
        (∑ i : Fin (m + 2), π i * Real.exp (α * r i)) :=
  weightedExpRatio_ge_two_level_of_antitone r π hr.antitone hπ hπ_pos hα

/-! ### Section 2: Finite-Action Argmax, Suboptimality Gap, and Exponential Tilt -/

section ActionArgmax

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Maximum action value $\max_{a \in A} q(a)$ over a finite nonempty action space. -/
noncomputable def maxActionVal (q : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty q

/-- Definitional unfolding of `maxActionVal`. -/
theorem maxActionVal_def (q : A → ℝ) :
    maxActionVal q = Finset.univ.sup' Finset.univ_nonempty q := by rfl

/-- Every action value is bounded above by `maxActionVal q`. -/
theorem le_maxActionVal (q : A → ℝ) (a : A) : q a ≤ maxActionVal q :=
  Finset.le_sup' q (Finset.mem_univ a)

/-- `maxActionVal q` is bounded above by `c` if and only if every action value is bounded
above by `c`. -/
theorem maxActionVal_le_iff {q : A → ℝ} {c : ℝ} :
    maxActionVal q ≤ c ↔ ∀ a : A, q a ≤ c := by simp [maxActionVal]

/-- There exists at least one action attaining `maxActionVal q`. -/
theorem exists_eq_maxActionVal (q : A → ℝ) : ∃ a : A, q a = maxActionVal q := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  exact ⟨a, ha.symm⟩

/-- Expected value under any probability mass function is at most `maxActionVal q`. -/
theorem sum_pmf_mul_le_maxActionVal (p : PMF A) (q : A → ℝ) :
    ∑ a : A, (p a).toReal * q a ≤ maxActionVal q := by
  calc ∑ a : A, (p a).toReal * q a
      ≤ ∑ a : A, (p a).toReal * maxActionVal q :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (le_maxActionVal q a) ENNReal.toReal_nonneg
    _ = (∑ a : A, (p a).toReal) * maxActionVal q := (Finset.sum_mul _ _ _).symm
    _ = maxActionVal q := by rw [PMF.sum_toReal_eq_one, one_mul]

/-- The single-agent optimality gap `maxActionVal q - ∑ a, (p a).toReal * q a` is
nonnegative. -/
theorem maxActionVal_sub_expectation_nonneg (p : PMF A) (q : A → ℝ) :
    0 ≤ maxActionVal q - ∑ a : A, (p a).toReal * q a :=
  sub_nonneg.mpr (sum_pmf_mul_le_maxActionVal p q)

/-- Set of optimal actions attaining `maxActionVal q`. -/
noncomputable def argmaxActions (q : A → ℝ) : Finset A := by
  classical exact Finset.univ.filter (fun a ↦ q a = maxActionVal q)

/-- Definitional unfolding of `argmaxActions`. -/
theorem argmaxActions_def (q : A → ℝ) :
    argmaxActions q = by
      classical exact Finset.univ.filter (fun a ↦ q a = maxActionVal q) := by rfl

/-- Membership in `argmaxActions q` characterizes maximizers of `q`. -/
@[simp, grind =]
theorem mem_argmaxActions_iff {q : A → ℝ} {a : A} :
    a ∈ argmaxActions q ↔ q a = maxActionVal q := by classical simp [argmaxActions]

/-- `argmaxActions q` is nonempty on any finite nonempty action space. -/
theorem argmaxActions_nonempty (q : A → ℝ) : (argmaxActions q).Nonempty := by
  obtain ⟨a, ha⟩ := exists_eq_maxActionVal q
  exact ⟨a, mem_argmaxActions_iff.mpr ha⟩

private lemma lt_maxActionVal_of_notMem {q : A → ℝ} {a : A} (ha : a ∉ argmaxActions q) :
    q a < maxActionVal q :=
  lt_of_le_of_ne (le_maxActionVal q a) (mt mem_argmaxActions_iff.mpr ha)

/-- Total probability mass assigned by `p` to optimal actions in `argmaxActions q`. -/
noncomputable def bestActionMass (p : PMF A) (q : A → ℝ) : ℝ :=
  ∑ a ∈ argmaxActions q, (p a).toReal

/-- Definitional unfolding of `bestActionMass`. -/
theorem bestActionMass_def (p : PMF A) (q : A → ℝ) :
    bestActionMass p q = ∑ a ∈ argmaxActions q, (p a).toReal := by rfl

/-- `bestActionMass p q` is nonnegative. -/
theorem bestActionMass_nonneg (p : PMF A) (q : A → ℝ) : 0 ≤ bestActionMass p q :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `bestActionMass p q` is at most `1`. -/
theorem bestActionMass_le_one (p : PMF A) (q : A → ℝ) : bestActionMass p q ≤ 1 := by
  calc ∑ a ∈ argmaxActions q, (p a).toReal
      ≤ ∑ a : A, (p a).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := PMF.sum_toReal_eq_one p

/-- If `p` places strictly positive mass on every action, then `bestActionMass p q > 0`. -/
theorem bestActionMass_pos_of_forall_pos {p : PMF A} (hp : ∀ a, 0 < (p a).toReal)
    (q : A → ℝ) : 0 < bestActionMass p q :=
  Finset.sum_pos (fun a _ ↦ hp a) (argmaxActions_nonempty q)

/-- Action suboptimality gap between the best action value and the best suboptimal action
value (equal to `0` when all actions are optimal). -/
noncomputable def actionSuboptGap (q : A → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ \ argmaxActions q).Nonempty then
    maxActionVal q - (Finset.univ \ argmaxActions q).sup' h q
  else 0

/-- Definitional unfolding of `actionSuboptGap`. -/
theorem actionSuboptGap_def (q : A → ℝ) :
    actionSuboptGap q = by
      classical
      exact if h : (Finset.univ \ argmaxActions q).Nonempty then
        maxActionVal q - (Finset.univ \ argmaxActions q).sup' h q
      else 0 := by rfl

/-- `actionSuboptGap q` is always nonnegative. -/
theorem actionSuboptGap_nonneg (q : A → ℝ) : 0 ≤ actionSuboptGap q := by
  classical
  rw [actionSuboptGap_def]
  split_ifs with h
  · exact sub_nonneg.mpr (((Finset.sup'_lt_iff h).mpr fun b hb ↦
      lt_maxActionVal_of_notMem (Finset.mem_sdiff.mp hb).2).le)
  · exact le_rfl

/-- `actionSuboptGap q` is strictly positive if and only if there exists at least one
suboptimal action. -/
theorem actionSuboptGap_pos_iff [DecidableEq A] {q : A → ℝ} :
    0 < actionSuboptGap q ↔ (Finset.univ \ argmaxActions q).Nonempty := by
  have hcongr : (let _ := Classical.decEq A; (Finset.univ \ argmaxActions q).Nonempty) ↔
      (Finset.univ \ argmaxActions q).Nonempty := by simp [Finset.Nonempty, Finset.mem_sdiff]
  rw [← hcongr, actionSuboptGap_def]
  let _ := Classical.decEq A
  split_ifs with h
  · exact iff_of_true (sub_pos.mpr ((Finset.sup'_lt_iff h).mpr fun b hb ↦
      lt_maxActionVal_of_notMem (Finset.mem_sdiff.mp hb).2)) h
  · exact iff_of_false (lt_irrefl 0) h

/-- Every suboptimal action `a ∉ argmaxActions q` has value at least `actionSuboptGap q`
below `maxActionVal q`. -/
theorem actionSuboptGap_le_sub_of_notMem {q : A → ℝ} {a : A} (ha : a ∉ argmaxActions q) :
    actionSuboptGap q ≤ maxActionVal q - q a := by
  classical
  have hmem : a ∈ Finset.univ \ argmaxActions q :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
  rw [actionSuboptGap_def]
  split_ifs with hne
  · exact sub_le_sub_left (Finset.le_sup' q hmem) (maxActionVal q)
  · exact absurd ⟨a, hmem⟩ hne

end ActionArgmax

section ExpTilt

variable {A : Type*} [Fintype A]

/-- Partition function `∑ a, (p a).toReal * exp (α * q a)` of the exponentially tilted
distribution. -/
noncomputable def expTiltNorm (p : PMF A) (q : A → ℝ) (α : ℝ) : ℝ :=
  ∑ a : A, (p a).toReal * Real.exp (α * q a)

/-- Definitional unfolding of `expTiltNorm`. -/
theorem expTiltNorm_def (p : PMF A) (q : A → ℝ) (α : ℝ) :
    expTiltNorm p q α = ∑ a : A, (p a).toReal * Real.exp (α * q a) := by rfl

/-- The partition function `expTiltNorm p q α` is strictly positive for every `PMF`. -/
theorem expTiltNorm_pos (p : PMF A) (q : A → ℝ) (α : ℝ) : 0 < expTiltNorm p q α := by
  refine sum_weighted_exp_pos (fun _ ↦ ENNReal.toReal_nonneg) ?_
  rw [PMF.sum_toReal_eq_one]
  exact zero_lt_one

/-- At zero step size `α = 0`, `expTiltNorm p q 0 = 1`. -/
@[simp, grind =]
theorem expTiltNorm_zero (p : PMF A) (q : A → ℝ) : expTiltNorm p q 0 = 1 := by
  simp [expTiltNorm, PMF.sum_toReal_eq_one]

/-- Normalized probability weight `(p a).toReal * exp (α * q a) / expTiltNorm p q α` of the
multiplicative-weights update. -/
noncomputable def expTiltWeight (p : PMF A) (q : A → ℝ) (α : ℝ) (a : A) : ℝ :=
  (p a).toReal * Real.exp (α * q a) / expTiltNorm p q α

/-- Definitional unfolding of `expTiltWeight`. -/
theorem expTiltWeight_def (p : PMF A) (q : A → ℝ) (α : ℝ) (a : A) :
    expTiltWeight p q α a = (p a).toReal * Real.exp (α * q a) / expTiltNorm p q α := by rfl

/-- At zero step size `α = 0`, `expTiltWeight p q 0 a = (p a).toReal`. -/
@[simp, grind =]
theorem expTiltWeight_zero (p : PMF A) (q : A → ℝ) (a : A) :
    expTiltWeight p q 0 a = (p a).toReal := by simp [expTiltWeight]

/-- Every exponentially tilted weight is nonnegative. -/
theorem expTiltWeight_nonneg (p : PMF A) (q : A → ℝ) (α : ℝ) (a : A) :
    0 ≤ expTiltWeight p q α a :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (expTiltNorm_pos p q α).le

/-- Exponentially tilted weights sum to `1`. -/
theorem sum_expTiltWeight_eq_one (p : PMF A) (q : A → ℝ) (α : ℝ) :
    ∑ a : A, expTiltWeight p q α a = 1 := by
  simp only [expTiltWeight, ← Finset.sum_div, ← expTiltNorm_def,
    div_self (expTiltNorm_pos p q α).ne']

/-- `expTiltWeight p q α a` is strictly positive if and only if `(p a).toReal` is strictly
positive. -/
theorem expTiltWeight_pos_iff {p : PMF A} {q : A → ℝ} {α : ℝ} {a : A} :
    0 < expTiltWeight p q α a ↔ 0 < (p a).toReal := by
  rw [expTiltWeight_def, div_pos_iff_of_pos_right (expTiltNorm_pos p q α),
    mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- Exponentially tilted probability mass function (`PMF` multiplicative-weights update). -/
noncomputable def expTiltPMF (p : PMF A) (q : A → ℝ) (α : ℝ) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (expTiltWeight p q α a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ expTiltWeight_nonneg p q α a,
      sum_expTiltWeight_eq_one, ENNReal.ofReal_one])

/-- Definitional unfolding of `expTiltPMF`. -/
theorem expTiltPMF_def (p : PMF A) (q : A → ℝ) (α : ℝ) :
    expTiltPMF p q α =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (expTiltWeight p q α a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ expTiltWeight_nonneg p q α a,
          sum_expTiltWeight_eq_one, ENNReal.ofReal_one]) := by rfl

/-- Evaluation formula for `expTiltPMF` at an action `a`. -/
theorem expTiltPMF_apply (p : PMF A) (q : A → ℝ) (α : ℝ) (a : A) :
    expTiltPMF p q α a = ENNReal.ofReal (expTiltWeight p q α a) := by
  rw [expTiltPMF_def, PMF.ofFintype_apply]

/-- Converting `expTiltPMF p q α a` to `ℝ` recovers `expTiltWeight p q α a`. -/
@[simp, grind =]
theorem toReal_expTiltPMF_apply (p : PMF A) (q : A → ℝ) (α : ℝ) (a : A) :
    (expTiltPMF p q α a).toReal = expTiltWeight p q α a := by
  rw [expTiltPMF_def, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (expTiltWeight_nonneg p q α a)]

/-- At zero step size `α = 0`, `expTiltPMF p q 0 = p`. -/
@[simp, grind =]
theorem expTiltPMF_zero (p : PMF A) (q : A → ℝ) : expTiltPMF p q 0 = p := by
  ext a
  rw [expTiltPMF_def, PMF.ofFintype_apply, expTiltWeight_zero,
    ENNReal.ofReal_toReal (p.apply_ne_top a)]

/-- `expTiltPMF` preserves exact zeros of `p`: `expTiltPMF p q α a = 0 ↔ p a = 0`. -/
theorem expTiltPMF_apply_eq_zero_iff {p : PMF A} {q : A → ℝ} {α : ℝ} {a : A} :
    expTiltPMF p q α a = 0 ↔ p a = 0 := by
  rw [expTiltPMF_def, PMF.ofFintype_apply, ENNReal.ofReal_eq_zero]
  have hle : expTiltWeight p q α a ≤ 0 ↔ expTiltWeight p q α a = 0 :=
    ⟨fun h ↦ le_antisymm h (expTiltWeight_nonneg p q α a), fun h ↦ h.le⟩
  rw [hle, expTiltWeight_def, div_eq_zero_iff,
    or_iff_left (expTiltNorm_pos p q α).ne', mul_eq_zero,
    or_iff_left (Real.exp_pos _).ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left (p.apply_ne_top a)]

/-- `(expTiltPMF p q α a).toReal` is strictly positive iff `(p a).toReal` is strictly
positive. -/
theorem toReal_expTiltPMF_pos_iff {p : PMF A} {q : A → ℝ} {α : ℝ} {a : A} :
    0 < (expTiltPMF p q α a).toReal ↔ 0 < (p a).toReal := by
  rw [toReal_expTiltPMF_apply, expTiltWeight_pos_iff]

/-- Exponential tilting of a unit-temperature Gibbs policy corresponds to additive parameter
update `θ ↦ θ + α • q` (natural policy gradient mirror-ascent equivalence). -/
theorem expTiltPMF_gibbsPMF [Nonempty A] (θ q : A → ℝ) (α : ℝ) :
    expTiltPMF (ProbabilityTheory.gibbsPMF 1 θ) q α =
      ProbabilityTheory.gibbsPMF 1 (fun a ↦ θ a + α * q a) := by
  ext a
  rw [expTiltPMF_def, PMF.ofFintype_apply, ProbabilityTheory.gibbsPMF_apply]
  congr 1
  have hZθ : 0 < ∑ b : A, Real.exp (θ b) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hnorm : expTiltNorm (ProbabilityTheory.gibbsPMF 1 θ) q α =
      (∑ b : A, Real.exp (θ b + α * q b)) / ∑ b : A, Real.exp (θ b) := by
    rw [expTiltNorm_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ProbabilityTheory.toReal_gibbsPMF_apply, ProbabilityTheory.gibbsWeight_def]
    simp only [div_one, Real.exp_add]; ring
  rw [expTiltWeight_def, hnorm, ProbabilityTheory.toReal_gibbsPMF_apply,
    ProbabilityTheory.gibbsWeight_def, ProbabilityTheory.gibbsWeight_def]
  simp only [div_one, Real.exp_add]
  have hZ' : 0 < ∑ b : A, Real.exp (θ b) * Real.exp (α * q b) :=
    Finset.sum_pos (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  field_simp [hZθ.ne', hZ'.ne']

/-- For any nonzero step size `α ≠ 0`, `expTiltPMF p q α = p` if and only if `q` is equal to
its `p`-expectation on the support of `p`. -/
theorem expTiltPMF_eq_self_iff {p : PMF A} {q : A → ℝ} {α : ℝ} (hα : α ≠ 0) :
    expTiltPMF p q α = p ↔
      ∀ a : A, (p a).toReal * (q a - ∑ b : A, (p b).toReal * q b) = 0 := by
  set qbar := ∑ b : A, (p b).toReal * q b
  constructor
  · intro heq
    have hZpos := expTiltNorm_pos p q α
    let c := Real.log (expTiltNorm p q α) / α
    have hpt : ∀ a : A, (p a).toReal ≠ 0 → q a = c := by
      intro a hpa
      have ha : (expTiltPMF p q α a).toReal = (p a).toReal := by rw [heq]
      rw [toReal_expTiltPMF_apply, expTiltWeight_def, div_eq_iff hZpos.ne'] at ha
      have hexp : Real.exp (α * q a) = expTiltNorm p q α := mul_left_cancel₀ hpa ha
      have hlog : α * q a = Real.log (expTiltNorm p q α) := by rw [← hexp, Real.log_exp]
      exact eq_div_of_mul_eq hα (by linarith)
    have hqbar : qbar = c := by
      calc ∑ b : A, (p b).toReal * q b
          = ∑ b : A, (p b).toReal * c := Finset.sum_congr rfl fun b _ ↦ by
              by_cases hpb : (p b).toReal = 0 <;> simp [hpb, hpt b]
        _ = (∑ b : A, (p b).toReal) * c := (Finset.sum_mul _ _ _).symm
        _ = c := by rw [PMF.sum_toReal_eq_one, one_mul]
    intro a
    by_cases hpa : (p a).toReal = 0
    · simp [hpa]
    · rw [hqbar, hpt a hpa, sub_self, mul_zero]
  · intro hgrad
    have hterm : ∀ a : A, (p a).toReal * Real.exp (α * q a) =
        (p a).toReal * Real.exp (α * qbar) := fun a ↦ by
      rcases mul_eq_zero.mp (hgrad a) with hpa | hqa
      · simp [hpa]
      · rw [sub_eq_zero.mp hqa]
    have hZ : expTiltNorm p q α = Real.exp (α * qbar) := by
      rw [expTiltNorm_def]
      calc ∑ a : A, (p a).toReal * Real.exp (α * q a)
          = ∑ a : A, (p a).toReal * Real.exp (α * qbar) :=
            Finset.sum_congr rfl fun a _ ↦ hterm a
        _ = (∑ a : A, (p a).toReal) * Real.exp (α * qbar) := (Finset.sum_mul _ _ _).symm
        _ = Real.exp (α * qbar) := by rw [PMF.sum_toReal_eq_one, one_mul]
    ext a
    rw [expTiltPMF_def, PMF.ofFintype_apply, expTiltWeight_def, hterm a, hZ,
      mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one,
      ENNReal.ofReal_toReal (p.apply_ne_top a)]

end ExpTilt

/-! ### Section 3: Single-Agent Multiplicative-Weights Improvement and Asymptotics -/

section SingleAgentImprovement

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Single-agent multiplicative-weights lower bound in terms of optimal action mass `c` and
action suboptimality gap `δ`. -/
theorem expTiltPMF_expectation_sub_ge (p : PMF A) (q : A → ℝ) {α c δ : ℝ}
    (hα : 0 ≤ α) (hc0 : 0 ≤ c) (hc : c ≤ bestActionMass p q)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ actionSuboptGap q) :
    (maxActionVal q - ∑ a : A, (p a).toReal * q a) *
        (1 - 1 / (c * (Real.exp (α * δ) - 1) + 1)) ≤
      ∑ a : A, ((expTiltPMF p q α a).toReal - (p a).toReal) * q a := by
  classical
  set M := maxActionVal q
  set S := argmaxActions q
  set T := Finset.univ \ S
  have hexp_split : ∑ a : A, ((expTiltPMF p q α a).toReal - (p a).toReal) * q a =
      (∑ a : A, (expTiltPMF p q α a).toReal * q a) - ∑ a : A, (p a).toReal * q a := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  by_cases hT : T.Nonempty
  · set M₂ := T.sup' hT q
    set Δ := actionSuboptGap q
    have hΔ_eq : Δ = M - M₂ := by
      dsimp only [Δ]
      rw [actionSuboptGap_def]
      split_ifs with h
      · rfl
      · exact absurd hT h
    have hZ : 0 < expTiltNorm p q α := expTiltNorm_pos p q α
    have htilted_eq : ∑ a : A, (expTiltPMF p q α a).toReal * q a =
        (∑ a : A, q a * (p a).toReal * Real.exp (α * q a)) / expTiltNorm p q α := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [toReal_expTiltPMF_apply, expTiltWeight_def]; ring
    set P₁ := bestActionMass p q
    set P₂ := ∑ b ∈ T, (p b).toReal
    have hP₁_nonneg : 0 ≤ P₁ := bestActionMass_nonneg p q
    have hP₂_nonneg : 0 ≤ P₂ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hP_sum : P₁ + P₂ = 1 := by
      have hs := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
        (f := fun a ↦ (p a).toReal) (Finset.subset_univ S)
      rw [PMF.sum_toReal_eq_one] at hs
      linarith [bestActionMass_def p q]
    have hden_flat : 0 < (∑ a ∈ S, (p a).toReal * Real.exp (α * M)) +
        ∑ b ∈ T, (p b).toReal * Real.exp (α * M₂) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      rcases lt_or_eq_of_le hP₁_nonneg with hP₁_pos | hP₁_zero
      · exact add_pos_of_pos_of_nonneg (mul_pos hP₁_pos (Real.exp_pos _))
          (mul_nonneg hP₂_nonneg (Real.exp_pos _).le)
      · have hP₂_pos : 0 < P₂ := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg hP₁_nonneg (Real.exp_pos _).le)
          (mul_pos hP₂_pos (Real.exp_pos _))
    have hratio : ((∑ a ∈ S, M * (p a).toReal * Real.exp (α * M)) +
          ∑ b ∈ T, q b * (p b).toReal * Real.exp (α * M₂)) /
        ((∑ a ∈ S, (p a).toReal * Real.exp (α * M)) +
          ∑ b ∈ T, (p b).toReal * Real.exp (α * M₂)) ≤
        ∑ a : A, (expTiltPMF p q α a).toReal * q a := by
      rw [htilted_eq, div_le_div_iff₀ hden_flat hZ]
      have hcross := two_level_partition_cross_nonneg S q (fun a ↦ (p a).toReal)
        (M := M) (M₂ := M₂) (fun _ ↦ ENNReal.toReal_nonneg) hα
        (fun a ha ↦ mem_argmaxActions_iff.mp ha)
        (fun a _ ↦ le_maxActionVal q a)
        (fun a ha ↦ Finset.le_sup' q ha)
      have hnum_split : (∑ a ∈ S, q a * (p a).toReal * Real.exp (α * q a)) +
          ∑ b ∈ T, q b * (p b).toReal * Real.exp (α * q b) =
          ∑ a : A, q a * (p a).toReal * Real.exp (α * q a) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      have hden_split : (∑ a ∈ S, (p a).toReal * Real.exp (α * q a)) +
          ∑ b ∈ T, (p b).toReal * Real.exp (α * q b) = expTiltNorm p q α := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), expTiltNorm_def]
      rwa [hnum_split, hden_split] at hcross
    have hflat_simp : ((∑ a ∈ S, M * (p a).toReal * Real.exp (α * M)) +
          ∑ b ∈ T, q b * (p b).toReal * Real.exp (α * M₂)) /
        ((∑ a ∈ S, (p a).toReal * Real.exp (α * M)) +
          ∑ b ∈ T, (p b).toReal * Real.exp (α * M₂)) - ∑ a : A, (p a).toReal * q a =
        (M - ∑ a : A, (p a).toReal * q a) *
          (1 - 1 / (P₁ * (Real.exp (α * Δ) - 1) + 1)) := by
      have hexpM : Real.exp (α * M) = Real.exp (α * Δ) * Real.exp (α * M₂) := by
        rw [← Real.exp_add, hΔ_eq]; congr 1; ring
      have hS1 : ∑ a ∈ S, M * (p a).toReal * Real.exp (α * M) =
          (M * P₁ * Real.exp (α * Δ)) * Real.exp (α * M₂) := by
        have h1 : ∑ a ∈ S, M * (p a).toReal * Real.exp (α * M) =
            M * (∑ a ∈ S, (p a).toReal) * Real.exp (α * M) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1, hexpM]; dsimp [P₁]; rw [bestActionMass_def]; ring
      have hT1 : ∑ b ∈ T, q b * (p b).toReal * Real.exp (α * M₂) =
          (∑ b ∈ T, (p b).toReal * q b) * Real.exp (α * M₂) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hS2 : ∑ a ∈ S, (p a).toReal * Real.exp (α * M) =
          (P₁ * Real.exp (α * Δ)) * Real.exp (α * M₂) := by
        rw [← Finset.sum_mul, hexpM]; dsimp [P₁]; rw [bestActionMass_def]; ring
      have hT2 : ∑ b ∈ T, (p b).toReal * Real.exp (α * M₂) = P₂ * Real.exp (α * M₂) :=
        (Finset.sum_mul _ _ _).symm
      have hexp_eq : ∑ a : A, (p a).toReal * q a = M * P₁ + ∑ b ∈ T, (p b).toReal * q b := by
        have hs := (Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
          (f := fun a ↦ (p a).toReal * q a) (Finset.subset_univ S)).symm
        have hSq : ∑ a ∈ S, (p a).toReal * q a = M * P₁ := by
          dsimp [P₁]; rw [bestActionMass_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a ha ↦ by rw [mem_argmaxActions_iff.mp ha, mul_comm]
        linarith
      have hden_Δ_pos : 0 < P₁ * (Real.exp (α * Δ) - 1) + 1 := by
        have hexp_ge : 1 ≤ Real.exp (α * Δ) :=
          Real.one_le_exp (mul_nonneg hα (le_trans hδ0 hδ))
        nlinarith
      have hden_eq : P₁ * Real.exp (α * Δ) + P₂ = P₁ * (Real.exp (α * Δ) - 1) + 1 := by
        linarith
      rw [hS1, hT1, hS2, hT2, ← add_mul, ← add_mul,
        mul_div_mul_right _ _ (Real.exp_pos _).ne', hden_eq, hexp_eq]
      field_simp [hden_Δ_pos.ne']; ring
    have hmono : 1 - 1 / (c * (Real.exp (α * δ) - 1) + 1) ≤
        1 - 1 / (P₁ * (Real.exp (α * Δ) - 1) + 1) := by
      have hexp_δ : 0 ≤ Real.exp (α * δ) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα hδ0))
      have hexp_le : Real.exp (α * δ) - 1 ≤ Real.exp (α * Δ) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hδ hα)) 1
      have hden_c_pos : 0 < c * (Real.exp (α * δ) - 1) + 1 := by nlinarith
      have hden_le : c * (Real.exp (α * δ) - 1) + 1 ≤ P₁ * (Real.exp (α * Δ) - 1) + 1 := by
        linarith [mul_le_mul hc hexp_le hexp_δ hP₁_nonneg]
      exact sub_le_sub_left (one_div_le_one_div_of_le hden_c_pos hden_le) 1
    calc (M - ∑ a : A, (p a).toReal * q a) * (1 - 1 / (c * (Real.exp (α * δ) - 1) + 1))
        ≤ (M - ∑ a : A, (p a).toReal * q a) * (1 - 1 / (P₁ * (Real.exp (α * Δ) - 1) + 1)) :=
          mul_le_mul_of_nonneg_left hmono (maxActionVal_sub_expectation_nonneg p q)
      _ = ((∑ a ∈ S, M * (p a).toReal * Real.exp (α * M)) +
            ∑ b ∈ T, q b * (p b).toReal * Real.exp (α * M₂)) /
          ((∑ a ∈ S, (p a).toReal * Real.exp (α * M)) +
            ∑ b ∈ T, (p b).toReal * Real.exp (α * M₂)) - ∑ a : A, (p a).toReal * q a :=
          hflat_simp.symm
      _ ≤ (∑ a : A, (expTiltPMF p q α a).toReal * q a) - ∑ a : A, (p a).toReal * q a :=
          sub_le_sub_right hratio _
      _ = ∑ a : A, ((expTiltPMF p q α a).toReal - (p a).toReal) * q a := hexp_split.symm
  · have hall : ∀ a : A, q a = M := fun a ↦ by
      by_contra hne
      exact hT ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, mt mem_argmaxActions_iff.mp hne⟩⟩
    have hp_eq : ∑ a : A, (p a).toReal * q a = M := by
      calc ∑ a : A, (p a).toReal * q a
          = ∑ a : A, (p a).toReal * M := Finset.sum_congr rfl fun a _ ↦ by rw [hall a]
        _ = (∑ a : A, (p a).toReal) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [PMF.sum_toReal_eq_one, one_mul]
    have htilted_eq : ∑ a : A, (expTiltPMF p q α a).toReal * q a = M := by
      calc ∑ a : A, (expTiltPMF p q α a).toReal * q a
          = ∑ a : A, (expTiltPMF p q α a).toReal * M :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hall a]
        _ = (∑ a : A, (expTiltPMF p q α a).toReal) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [PMF.sum_toReal_eq_one, one_mul]
    rw [hexp_split, hp_eq, htilted_eq, sub_self, zero_mul]

/-- Exponential tilting with nonnegative step size `α ≥ 0` never decreases expected reward. -/
theorem expTiltPMF_expectation_sub_nonneg {p : PMF A} {q : A → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ ∑ a : A, ((expTiltPMF p q α a).toReal - (p a).toReal) * q a := by
  have h := expTiltPMF_expectation_sub_ge p q hα (c := 0) (δ := 0)
    le_rfl (bestActionMass_nonneg p q) le_rfl (actionSuboptGap_nonneg q)
  simpa using h

/-- As `α → +∞`, the expected value under `expTiltPMF p q α` converges to `maxActionVal q`
whenever `p` places strictly positive mass on `argmaxActions q`. -/
theorem tendsto_expTiltPMF_expectation_atTop {p : PMF A} {q : A → ℝ}
    (hc : 0 < bestActionMass p q) :
    Filter.Tendsto (fun α : ℝ ↦ ∑ a : A, (expTiltPMF p q α a).toReal * q a)
      Filter.atTop (nhds (maxActionVal q)) := by
  classical
  by_cases hT : (Finset.univ \ argmaxActions q).Nonempty
  · set c := bestActionMass p q
    set δ := actionSuboptGap q
    have hδ : 0 < δ := (actionSuboptGap_pos_iff (A := A)).mpr hT
    set q₀ := ∑ a : A, (p a).toReal * q a
    let lb : ℝ → ℝ := fun α ↦
      q₀ + (maxActionVal q - q₀) * (1 - 1 / (c * (Real.exp (α * δ) - 1) + 1))
    have hlb_le : ∀ᶠ α : ℝ in Filter.atTop,
        lb α ≤ ∑ a : A, (expTiltPMF p q α a).toReal * q a := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with α hα
      have hge := expTiltPMF_expectation_sub_ge p q hα hc.le le_rfl hδ.le le_rfl
      have hsplit : ∑ a : A, ((expTiltPMF p q α a).toReal - (p a).toReal) * q a =
          (∑ a : A, (expTiltPMF p q α a).toReal * q a) - q₀ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
      linarith
    have hub_le : ∀ᶠ α : ℝ in Filter.atTop,
        ∑ a : A, (expTiltPMF p q α a).toReal * q a ≤ maxActionVal q :=
      Filter.Eventually.of_forall fun α ↦ sum_pmf_mul_le_maxActionVal (expTiltPMF p q α) q
    have htend_exp : Filter.Tendsto (fun α : ℝ ↦ Real.exp (α * δ)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.atTop_mul_const hδ Filter.tendsto_id)
    have htend_den : Filter.Tendsto (fun α : ℝ ↦ c * (Real.exp (α * δ) - 1) + 1)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop hc
          (Filter.Tendsto.atTop_add htend_exp tendsto_const_nhds))
        tendsto_const_nhds
    have htend_inv : Filter.Tendsto (fun α : ℝ ↦ 1 / (c * (Real.exp (α * δ) - 1) + 1))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop htend_den
    have htend_lb : Filter.Tendsto lb Filter.atTop (nhds (maxActionVal q)) := by
      have h1 : Filter.Tendsto (fun α : ℝ ↦
          q₀ + (maxActionVal q - q₀) * (1 - 1 / (c * (Real.exp (α * δ) - 1) + 1)))
          Filter.atTop (nhds (q₀ + (maxActionVal q - q₀) * (1 - 0))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub htend_inv))
      have heq : q₀ + (maxActionVal q - q₀) * (1 - 0) = maxActionVal q := by ring
      rwa [heq] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lb tendsto_const_nhds hlb_le hub_le
  · have hall : ∀ a : A, q a = maxActionVal q := fun a ↦ by
      by_contra hne
      exact hT ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, mt mem_argmaxActions_iff.mp hne⟩⟩
    have hconst : (fun α : ℝ ↦ ∑ a : A, (expTiltPMF p q α a).toReal * q a) =
        fun _ ↦ maxActionVal q := by
      ext α
      calc ∑ a : A, (expTiltPMF p q α a).toReal * q a
          = ∑ a : A, (expTiltPMF p q α a).toReal * maxActionVal q :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hall a]
        _ = (∑ a : A, (expTiltPMF p q α a).toReal) * maxActionVal q :=
            (Finset.sum_mul _ _ _).symm
        _ = maxActionVal q := by rw [PMF.sum_toReal_eq_one, one_mul]
    rw [hconst]; exact tendsto_const_nhds

/-- Positivity of the multiplicative-weights contraction factor `1 - 1 / (c * (exp x - 1) + 1)`
for `c > 0` and `x > 0`. -/
theorem one_sub_inv_exp_pos {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < 1 - 1 / (c * (Real.exp x - 1) + 1) := by
  have hexp : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hden : 1 < c * (Real.exp x - 1) + 1 := by linarith [mul_pos hc hexp]
  linarith [(div_lt_one (by linarith)).mpr hden]

/-- Elementary upper bound `1 / (1 - 1 / (c * (exp x - 1) + 1)) ≤ 1 + 1 / (c * x)` for
`c > 0` and `x > 0`, obtained from `1 + x ≤ exp x`. -/
theorem inv_one_sub_inv_exp_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    1 / (1 - 1 / (c * (Real.exp x - 1) + 1)) ≤ 1 + 1 / (c * x) := by
  have hexp : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hu : 0 < c * (Real.exp x - 1) := mul_pos hc hexp
  have hden : 0 < c * (Real.exp x - 1) + 1 := by linarith
  have hid : 1 / (1 - 1 / (c * (Real.exp x - 1) + 1)) = 1 + 1 / (c * (Real.exp x - 1)) := by
    field_simp [hu.ne', hden.ne']; ring
  rw [hid]
  have hx_le : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hcx_le : c * x ≤ c * (Real.exp x - 1) := mul_le_mul_of_nonneg_left hx_le hc.le
  linarith [one_div_le_one_div_of_le (mul_pos hc hx) hcx_le]

end SingleAgentImprovement

/-! ### Section 4: Discrete `PMF` Total Variation, KL Divergence, Jeffreys & Tensorization -/

section PMFDivergences

/-- Discrete $\ell_1$ distance `∑ a, |(p a).toReal - (q a).toReal|` between two finite `PMF`s. -/
noncomputable def pmfL1Dist {A : Type*} [Fintype A] (p q : PMF A) : ℝ :=
  ∑ a : A, |(p a).toReal - (q a).toReal|

/-- Definitional unfolding of `pmfL1Dist`. -/
theorem pmfL1Dist_def {A : Type*} [Fintype A] (p q : PMF A) :
    pmfL1Dist p q = ∑ a : A, |(p a).toReal - (q a).toReal| := by rfl

/-- Symmetry of `pmfL1Dist`. -/
theorem pmfL1Dist_comm {A : Type*} [Fintype A] (p q : PMF A) :
    pmfL1Dist p q = pmfL1Dist q p :=
  Finset.sum_congr rfl fun a _ ↦ abs_sub_comm (p a).toReal (q a).toReal

/-- Nonnegativity of `pmfL1Dist`. -/
theorem pmfL1Dist_nonneg {A : Type*} [Fintype A] (p q : PMF A) : 0 ≤ pmfL1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Normalized total variation distance between two `PMF`s equipped with the discrete
measurable space `⊤`. -/
noncomputable def pmfTvDist {A : Type*} (p q : PMF A) : ℝ :=
  @ProbabilityTheory.probTvDist A ⊤ (@PMF.toMeasure A ⊤ p) (@PMF.toMeasure A ⊤ q)

/-- Definitional unfolding of `pmfTvDist`. -/
theorem pmfTvDist_def {A : Type*} (p q : PMF A) :
    pmfTvDist p q =
      @ProbabilityTheory.probTvDist A ⊤ (@PMF.toMeasure A ⊤ p) (@PMF.toMeasure A ⊤ q) := by rfl

/-- Symmetry of `pmfTvDist`. -/
theorem pmfTvDist_comm {A : Type*} (p q : PMF A) :
    pmfTvDist p q = pmfTvDist q p := by
  let _ : MeasurableSpace A := ⊤
  exact ProbabilityTheory.probTvDist_comm p.toMeasure q.toMeasure

/-- Nonnegativity of `pmfTvDist`. -/
theorem pmfTvDist_nonneg {A : Type*} (p q : PMF A) : 0 ≤ pmfTvDist p q := by
  let _ : MeasurableSpace A := ⊤
  exact ProbabilityTheory.probTvDist_nonneg p.toMeasure q.toMeasure

private lemma toMeasure_top_singleton {A : Type*} (p : PMF A) (a : A) :
    (@PMF.toMeasure A ⊤ p) {a} = p a :=
  @PMF.toMeasure_apply_singleton A ⊤ p a trivial

private lemma toMeasure_top_real_singleton {A : Type*} (p : PMF A) (a : A) :
    (@PMF.toMeasure A ⊤ p).real {a} = (p a).toReal := by
  rw [Measure.real, toMeasure_top_singleton]

/-- Total variation distance on finite `PMF`s equals half the $\ell_1$ distance. -/
theorem pmfTvDist_eq_half_pmfL1Dist {A : Type*} [Fintype A] (p q : PMF A) :
    pmfTvDist p q = (1 / 2 : ℝ) * pmfL1Dist p q := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  rw [pmfTvDist_def, InformationTheory.probTvDist_eq_half_sum_abs, pmfL1Dist_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [toMeasure_top_real_singleton, toMeasure_top_real_singleton]

/-- The $\ell_1$ distance on finite `PMF`s equals twice the normalized total variation
distance. -/
theorem pmfL1Dist_eq_two_mul_pmfTvDist {A : Type*} [Fintype A] (p q : PMF A) :
    pmfL1Dist p q = 2 * pmfTvDist p q := by
  rw [pmfTvDist_eq_half_pmfL1Dist]; ring

/-- Kullback-Leibler divergence between two `PMF`s equipped with the discrete measurable
space `⊤`. -/
noncomputable def pmfKlDiv {A : Type*} (p q : PMF A) : ℝ≥0∞ :=
  @InformationTheory.klDiv A ⊤ (@PMF.toMeasure A ⊤ p) (@PMF.toMeasure A ⊤ q)

/-- Definitional unfolding of `pmfKlDiv`. -/
theorem pmfKlDiv_def {A : Type*} (p q : PMF A) :
    pmfKlDiv p q =
      @InformationTheory.klDiv A ⊤ (@PMF.toMeasure A ⊤ p) (@PMF.toMeasure A ⊤ q) := by rfl

/-- Zero self-divergence `pmfKlDiv p p = 0`. -/
@[simp, grind =]
theorem pmfKlDiv_self {A : Type*} (p : PMF A) : pmfKlDiv p p = 0 := by
  let _ : MeasurableSpace A := ⊤
  exact InformationTheory.klDiv_self p.toMeasure

/-- **Pinsker's inequality** for `PMF`s in squared total variation form:
`pmfTvDist p q ^ 2 ≤ (pmfKlDiv p q).toReal / 2`. -/
theorem pmfTvDist_sq_le_half_pmfKlDiv {A : Type*} {p q : PMF A}
    (hfin : pmfKlDiv p q ≠ ∞) :
    pmfTvDist p q ^ 2 ≤ (pmfKlDiv p q).toReal / 2 := by
  let _ : MeasurableSpace A := ⊤
  have hle := InformationTheory.probTvDist_le_sqrt_half_klDiv (μ := p.toMeasure)
    (ν := q.toMeasure) hfin
  have hnn_rhs : 0 ≤ (pmfKlDiv p q).toReal / 2 := div_nonneg ENNReal.toReal_nonneg zero_le_two
  calc pmfTvDist p q ^ 2
      ≤ Real.sqrt ((pmfKlDiv p q).toReal / 2) ^ 2 :=
        pow_le_pow_left₀ (pmfTvDist_nonneg p q) hle 2
    _ = (pmfKlDiv p q).toReal / 2 := Real.sq_sqrt hnn_rhs

/-- **Pinsker's inequality** for finite `PMF`s in squared $\ell_1$ form:
`pmfL1Dist p q ^ 2 ≤ 2 * (pmfKlDiv p q).toReal`. -/
theorem pmfL1Dist_sq_le_two_mul_pmfKlDiv {A : Type*} [Fintype A] {p q : PMF A}
    (hfin : pmfKlDiv p q ≠ ∞) :
    pmfL1Dist p q ^ 2 ≤ 2 * (pmfKlDiv p q).toReal := by
  have h := pmfTvDist_sq_le_half_pmfKlDiv hfin
  rw [pmfL1Dist_eq_two_mul_pmfTvDist]; nlinarith

private lemma pmfKlDiv_eq_ofReal_sum {A : Type*} [Fintype A] {p q : PMF A}
    (hpq : ∀ a : A, q a = 0 → p a = 0) :
    pmfKlDiv p q =
      ENNReal.ofReal (∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  set μ : Measure A := p.toMeasure
  set ν : Measure A := q.toMeasure
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a ∈ s
    · have hνa : ν {a} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr ha) hs
      rw [toMeasure_top_singleton] at hνa
      simp [Set.indicator_of_mem ha, hpq a hνa]
    · simp [Set.indicator_of_notMem ha]
  rw [pmfKlDiv_def]
  change klDiv μ ν = _
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  have huniv : ν.real Set.univ - μ.real Set.univ = 0 := by simp
  have hsum : (∑ a : A, μ.real {a} • llr μ ν a) =
      ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [smul_eq_mul]
    by_cases hqa : q a = 0
    · have hpa := hpq a hqa
      have hμa : μ.real {a} = 0 := by rw [toMeasure_top_real_singleton, hpa, ENNReal.toReal_zero]
      rw [hμa, hpa, ENNReal.toReal_zero]; ring
    · have hνa : ν {a} ≠ 0 := by rwa [toMeasure_top_singleton]
      rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton μ ν a hνa
        (measure_ne_top ν _), toMeasure_top_real_singleton, toMeasure_top_real_singleton]
  rw [hsum]; congr 1; linarith

private lemma sum_toReal_mul_log_div_nonneg {A : Type*} [Fintype A] {p q : PMF A}
    (hpq : ∀ a : A, q a = 0 → p a = 0) :
    0 ≤ ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  have hterm : ∀ a : A, (p a).toReal - (q a).toReal ≤
      (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := fun a ↦ by
    by_cases hpa : p a = 0
    · simp [hpa, ENNReal.toReal_nonneg]
    · have hqa : q a ≠ 0 := mt (hpq a) hpa
      have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
      have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hinv : Real.log ((q a).toReal / (p a).toReal) =
          -Real.log ((p a).toReal / (q a).toReal) := by rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlog) hp_pos.le
      have hrhs : (p a).toReal * -((q a).toReal / (p a).toReal - 1) =
          (p a).toReal - (q a).toReal := by field_simp [hp_pos.ne']; ring
      linarith
  calc (0 : ℝ) = (∑ a : A, (p a).toReal) - ∑ a : A, (q a).toReal := by
        rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
    _ = ∑ a : A, ((p a).toReal - (q a).toReal) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) :=
        Finset.sum_le_sum fun a _ ↦ hterm a

private lemma toReal_pmfKlDiv_of_imp_eq_zero {A : Type*} [Fintype A] {p q : PMF A}
    (hpq : ∀ a : A, q a = 0 → p a = 0) :
    (pmfKlDiv p q).toReal =
      ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  rw [pmfKlDiv_eq_ofReal_sum hpq, ENNReal.toReal_ofReal (sum_toReal_mul_log_div_nonneg hpq)]

/-- Forward KL divergence `pmfKlDiv (expTiltPMF p q α) p` is always finite. -/
theorem pmfKlDiv_expTiltPMF_ne_top {A : Type*} [Fintype A]
    (p : PMF A) (q : A → ℝ) (α : ℝ) :
    pmfKlDiv (expTiltPMF p q α) p ≠ ∞ := by
  rw [pmfKlDiv_eq_ofReal_sum fun _ ha ↦ expTiltPMF_apply_eq_zero_iff.mpr ha]
  exact ENNReal.ofReal_ne_top

/-- Reverse KL divergence `pmfKlDiv p (expTiltPMF p q α)` is always finite. -/
theorem pmfKlDiv_expTiltPMF_symm_ne_top {A : Type*} [Fintype A]
    (p : PMF A) (q : A → ℝ) (α : ℝ) :
    pmfKlDiv p (expTiltPMF p q α) ≠ ∞ := by
  rw [pmfKlDiv_eq_ofReal_sum fun _ ha ↦ expTiltPMF_apply_eq_zero_iff.mp ha]
  exact ENNReal.ofReal_ne_top

/-- Exact symmetrized KL (Jeffreys) identity for multiplicative weights:
`KL(p' ‖ p) + KL(p ‖ p') = α * ∑ a, (p'(a) - p(a)) * q(a)`. -/
theorem toReal_pmfKlDiv_expTiltPMF_add_symm {A : Type*} [Fintype A]
    (p : PMF A) (q : A → ℝ) (α : ℝ) :
    (pmfKlDiv (expTiltPMF p q α) p).toReal + (pmfKlDiv p (expTiltPMF p q α)).toReal =
      α * ∑ a : A, ((expTiltPMF p q α a).toReal - (p a).toReal) * q a := by
  set p' := expTiltPMF p q α
  rw [toReal_pmfKlDiv_of_imp_eq_zero (p := p') (q := p)
      (fun _ ha ↦ expTiltPMF_apply_eq_zero_iff.mpr ha),
    toReal_pmfKlDiv_of_imp_eq_zero (p := p) (q := p')
      (fun _ ha ↦ expTiltPMF_apply_eq_zero_iff.mp ha),
    ← Finset.sum_add_distrib]
  have hZ := expTiltNorm_pos p q α
  have hpt : ∀ a : A,
      (p' a).toReal * Real.log ((p' a).toReal / (p a).toReal) +
        (p a).toReal * Real.log ((p a).toReal / (p' a).toReal) =
      α * (((p' a).toReal - (p a).toReal) * q a) -
        Real.log (expTiltNorm p q α) * ((p' a).toReal - (p a).toReal) := fun a ↦ by
    by_cases hpa : p a = 0
    · have hp'a : p' a = 0 := expTiltPMF_apply_eq_zero_iff.mpr hpa
      simp [hpa, hp'a]
    · have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
      have hp'_eq : (p' a).toReal = (p a).toReal * Real.exp (α * q a) / expTiltNorm p q α := by
        rw [toReal_expTiltPMF_apply, expTiltWeight_def]
      have hrat1 : (p' a).toReal / (p a).toReal = Real.exp (α * q a) / expTiltNorm p q α := by
        rw [hp'_eq]; field_simp [hp_pos.ne', hZ.ne']
      have hrat2 : (p a).toReal / (p' a).toReal = expTiltNorm p q α / Real.exp (α * q a) := by
        rw [hp'_eq]; field_simp [hp_pos.ne', hZ.ne', (Real.exp_pos (α * q a)).ne']
      rw [hrat1, hrat2, Real.log_div (Real.exp_pos _).ne' hZ.ne',
        Real.log_div hZ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  calc ∑ a : A, ((p' a).toReal * Real.log ((p' a).toReal / (p a).toReal) +
          (p a).toReal * Real.log ((p a).toReal / (p' a).toReal))
      = ∑ a : A, (α * (((p' a).toReal - (p a).toReal) * q a) -
          Real.log (expTiltNorm p q α) * ((p' a).toReal - (p a).toReal)) :=
        Finset.sum_congr rfl fun a _ ↦ hpt a
    _ = α * (∑ a : A, ((p' a).toReal - (p a).toReal) * q a) -
          Real.log (expTiltNorm p q α) * ∑ a : A, ((p' a).toReal - (p a).toReal) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = α * ∑ a : A, ((p' a).toReal - (p a).toReal) * q a := by
        rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one,
          sub_self, mul_zero, sub_zero]

/-- Squared $\ell_1$ step bound for `expTiltPMF`, obtained by averaging Pinsker's inequality
in both directions with the Jeffreys identity. -/
theorem pmfL1Dist_expTiltPMF_sq_le {A : Type*} [Fintype A]
    (p : PMF A) (q : A → ℝ) (α : ℝ) :
    pmfL1Dist (expTiltPMF p q α) p ^ 2 ≤
      α * ∑ a : A, ((expTiltPMF p q α a).toReal - (p a).toReal) * q a := by
  have h1 := pmfL1Dist_sq_le_two_mul_pmfKlDiv (pmfKlDiv_expTiltPMF_ne_top p q α)
  have h2 := pmfL1Dist_sq_le_two_mul_pmfKlDiv (pmfKlDiv_expTiltPMF_symm_ne_top p q α)
  rw [pmfL1Dist_comm p (expTiltPMF p q α)] at h2
  linarith [toReal_pmfKlDiv_expTiltPMF_add_symm p q α]

private lemma measurableSpace_pi_top_eq_top {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, Finite (A i)] :
    @MeasurableSpace.pi ι A (fun _ ↦ ⊤) = (⊤ : MeasurableSpace (∀ i, A i)) := by
  let _ : ∀ i, MeasurableSpace (A i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (A i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  refine le_antisymm le_top fun s _ ↦ ?_
  exact @Set.Finite.measurableSet (∀ i, A i) MeasurableSpace.pi
    Pi.instMeasurableSingletonClass s (Set.toFinite s)

private lemma klDiv_toMeasure_congr_ms {X : Type*} (m₁ m₂ : MeasurableSpace X) (hm : m₁ = m₂)
    (P Q : PMF X) :
    @InformationTheory.klDiv X m₁ (@PMF.toMeasure X m₁ P) (@PMF.toMeasure X m₁ Q) =
      @InformationTheory.klDiv X m₂ (@PMF.toMeasure X m₂ P) (@PMF.toMeasure X m₂ Q) := by
  subst hm; rfl

/-- Product tensorization of Kullback-Leibler divergence for independent finite `PMF`s:
`pmfKlDiv (PMF.pi p) (PMF.pi q) = ∑ i, pmfKlDiv (p i) (q i)`. -/
theorem pmfKlDiv_pi_eq_sum {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Finite (A i)]
    (p q : ∀ i, PMF (A i)) :
    pmfKlDiv (PMF.pi p) (PMF.pi q) = ∑ i : ι, pmfKlDiv (p i) (q i) := by
  rw [pmfKlDiv_def,
    klDiv_toMeasure_congr_ms ⊤ (@MeasurableSpace.pi ι A (fun _ ↦ ⊤))
      measurableSpace_pi_top_eq_top.symm]
  let _ : ∀ i, MeasurableSpace (A i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (A i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hpi : ∀ r : ∀ i, PMF (A i),
      @PMF.toMeasure (∀ i, A i) MeasurableSpace.pi (PMF.pi r) =
        Measure.pi (fun i ↦ (r i).toMeasure) := fun r ↦ by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hs : @MeasurableSet (∀ i, A i) MeasurableSpace.pi ({f} : Set (∀ i, A i)) :=
      @MeasurableSingletonClass.measurableSet_singleton (∀ i, A i) MeasurableSpace.pi
        Pi.instMeasurableSingletonClass f
    rw [@PMF.toMeasure_apply_singleton (∀ i, A i) MeasurableSpace.pi (PMF.pi r) f hs,
      PMF.pi_apply, Measure.pi_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ (toMeasure_top_singleton (r i) (f i)).symm
  rw [hpi p, hpi q]
  exact InformationTheory.klDiv_pi_eq_sum (fun i ↦ (p i).toMeasure) (fun i ↦ (q i).toMeasure)

/-- If each coordinate of `r` agrees with either `p i` or `q i`, then the product KL
divergence `pmfKlDiv (PMF.pi p) (PMF.pi r)` is finite and bounded above in `ℝ` by
`∑ i, (pmfKlDiv (p i) (q i)).toReal`. -/
theorem toReal_pmfKlDiv_pi_subset_le {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Finite (A i)] (p q r : ∀ i, PMF (A i))
    (hr : ∀ i, r i = p i ∨ r i = q i) (hfin : ∀ i, pmfKlDiv (p i) (q i) ≠ ∞) :
    pmfKlDiv (PMF.pi p) (PMF.pi r) ≠ ∞ ∧
      (pmfKlDiv (PMF.pi p) (PMF.pi r)).toReal ≤ ∑ i : ι, (pmfKlDiv (p i) (q i)).toReal := by
  have hcoord_fin : ∀ i : ι, pmfKlDiv (p i) (r i) ≠ ∞ := fun i ↦ by
    rcases hr i with hrip | hriq
    · rw [hrip, pmfKlDiv_self]; exact ENNReal.zero_ne_top
    · rw [hriq]; exact hfin i
  have hcoord_le : ∀ i : ι, (pmfKlDiv (p i) (r i)).toReal ≤ (pmfKlDiv (p i) (q i)).toReal :=
    fun i ↦ by
      rcases hr i with hrip | hriq
      · rw [hrip, pmfKlDiv_self, ENNReal.toReal_zero]; exact ENNReal.toReal_nonneg
      · rw [hriq]
  rw [pmfKlDiv_pi_eq_sum]
  refine ⟨ENNReal.sum_ne_top.mpr fun i _ ↦ hcoord_fin i, ?_⟩
  rw [ENNReal.toReal_sum fun i _ ↦ hcoord_fin i]
  exact Finset.sum_le_sum fun i _ ↦ hcoord_le i

end PMFDivergences

end Papers.arxiv_2310_09727
