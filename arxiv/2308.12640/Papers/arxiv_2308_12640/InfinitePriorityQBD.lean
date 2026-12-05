module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaaben Kouki, Melvin Drent, Collin Drent,
   Mohamed Zied Babai, "Dedicated maintenance and repair shop control for spare parts networks",
   arXiv:2308.12640v1, https://arxiv.org/abs/2308.12640. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.QuasiBirthDeath
public import Papers.arxiv_2308_12640.PriorityGenerator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Exact Infinite-Class-1 Preemptive-Resume Priority QBD Solution (`S₁ = ∞`)

This module formalizes the infinite-Class-1 (`S₁ = ∞`) preemptive-resume `M/M_n/1`
quasi-birth-death (QBD) repair queue invoked in Section 4.2 (`Paper.tex:695`) of
`arXiv:2308.12640v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **QBD Generator (`infPriorityQBDGen`)**: boundary and interior transition blocks `B`, `A₀`,
   `A₁`, `A₂` on `ℕ × Fin (S₂ + 1)` with off-diagonal nonnegativity and row-sum conservativity
   (`hasSum_infPriorityQBDGen_right`).
2. **Neuts Rate Matrix (`infPriorityRateMat`)**: explicit upper-triangular solution `R` to
   `A₀ + R * A₁ + R ^ 2 * A₂ = 0` (`isRateMatrix_infPriorityRateMat`).
3. **Fundamental Matrix (`infPriorityFundMat`)**: explicit upper-triangular inverse
   `U = (1 - R)⁻¹` and spectral-sum identities `R *ᵥ 1 = (λ₁ / μ_r) • 1` and
   `U *ᵥ 1 = (1 - λ₁ / μ_r)⁻¹ • 1`.
4. **Stationary Distribution & Marginals (`infPriorityJointProb`, `infPriorityClass2Prob`)**:
   normalized positive boundary vector `infPriorityBoundVec` (`α₀`), exact CTMC global balance
   (`hasSum_infPriorityJointProb_mul_gen`), unit total mass (`hasSum_infPriorityJointProb`),
   exact $M/M/1$ Class-1 marginal (`sum_infPriorityJointProb_snd_eq_class1`), and Class-2
   marginal (`hasSum_infPriorityJointProb_fst_eq_class2`, `sum_infPriorityClass2Prob`).
-/

public section

namespace Papers.arxiv_2308_12640

open scoped Matrix BigOperators

/-! ### 1. Infinite-Class-1 Preemptive Priority QBD Generator (`Paper.tex:695`) -/

/-- Upward QBD transition block `A₀ = λ₁ I` on `Fin (S₂ + 1)` for the `S₁ = ∞` preemptive
priority queue (`Paper.tex:695`). -/
def infPriorityQBDUp (S₂ : ℕ) (lam₁ : ℝ) : Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ :=
  lam₁ • (1 : Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ)

theorem infPriorityQBDUp_def (S₂ : ℕ) (lam₁ : ℝ) :
    infPriorityQBDUp S₂ lam₁ = lam₁ • (1 : Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ) := by
  unfold infPriorityQBDUp; rfl

@[simp, grind =]
theorem infPriorityQBDUp_apply (S₂ : ℕ) (lam₁ : ℝ) (i j : Fin (S₂ + 1)) :
    infPriorityQBDUp S₂ lam₁ i j = if i = j then lam₁ else 0 := by
  simp [infPriorityQBDUp_def, Matrix.one_apply]

/-- Downward QBD transition block `A₂ = μ_r I` on `Fin (S₂ + 1)` when Class 1 is nonempty. -/
def infPriorityQBDDown (S₂ : ℕ) (μr : ℝ) : Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ :=
  μr • (1 : Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ)

theorem infPriorityQBDDown_def (S₂ : ℕ) (μr : ℝ) :
    infPriorityQBDDown S₂ μr = μr • (1 : Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ) := by
  unfold infPriorityQBDDown; rfl

@[simp, grind =]
theorem infPriorityQBDDown_apply (S₂ : ℕ) (μr : ℝ) (i j : Fin (S₂ + 1)) :
    infPriorityQBDDown S₂ μr i j = if i = j then μr else 0 := by
  simp [infPriorityQBDDown_def, Matrix.one_apply]

/-- Interior level-preserving QBD block `A₁` on `Fin (S₂ + 1)` when Class 1 is nonempty. -/
def infPriorityQBDIntra (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + μr)
    else if j.1 = i.1 + 1 then lam₂ i.1
    else 0

theorem infPriorityQBDIntra_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    infPriorityQBDIntra S₂ lam₁ lam₂ μr =
      Matrix.of fun i j ↦
        if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + μr)
        else if j.1 = i.1 + 1 then lam₂ i.1
        else 0 := by
  unfold infPriorityQBDIntra; rfl

@[simp, grind =]
theorem infPriorityQBDIntra_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (i j : Fin (S₂ + 1)) :
    infPriorityQBDIntra S₂ lam₁ lam₂ μr i j =
      if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + μr)
      else if j.1 = i.1 + 1 then lam₂ i.1
      else 0 := by
  rw [infPriorityQBDIntra_def, Matrix.of_apply]

/-- Boundary level-0 QBD block `B` on `Fin (S₂ + 1)` when Class 1 is empty (`n = 0`). -/
def infPriorityQBDBound (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + (if 0 < i.1 then μr else 0))
    else if j.1 = i.1 + 1 then lam₂ i.1
    else if i.1 = j.1 + 1 then μr
    else 0

theorem infPriorityQBDBound_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    infPriorityQBDBound S₂ lam₁ lam₂ μr =
      Matrix.of fun i j ↦
        if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + (if 0 < i.1 then μr else 0))
        else if j.1 = i.1 + 1 then lam₂ i.1
        else if i.1 = j.1 + 1 then μr
        else 0 := by
  unfold infPriorityQBDBound; rfl

@[simp, grind =]
theorem infPriorityQBDBound_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (i j : Fin (S₂ + 1)) :
    infPriorityQBDBound S₂ lam₁ lam₂ μr i j =
      if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + (if 0 < i.1 then μr else 0))
      else if j.1 = i.1 + 1 then lam₂ i.1
      else if i.1 = j.1 + 1 then μr
      else 0 := by
  rw [infPriorityQBDBound_def, Matrix.of_apply]

/-- Continuous-time QBD generator on `ℕ × Fin (S₂ + 1)` for the two-class preemptive-resume
`M/M_n/1` queue with infinite Class-1 buffer (`S₁ = ∞`) and constant Class-1 Poisson arrival
rate `lam₁` (`Paper.tex:695`). -/
def infPriorityQBDGen (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    ℕ × Fin (S₂ + 1) → ℕ × Fin (S₂ + 1) → ℝ :=
  ProbabilityTheory.qbdGen (infPriorityQBDBound S₂ lam₁ lam₂ μr) (infPriorityQBDUp S₂ lam₁)
    (infPriorityQBDIntra S₂ lam₁ lam₂ μr) (infPriorityQBDDown S₂ μr)

theorem infPriorityQBDGen_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    infPriorityQBDGen S₂ lam₁ lam₂ μr =
      ProbabilityTheory.qbdGen (infPriorityQBDBound S₂ lam₁ lam₂ μr) (infPriorityQBDUp S₂ lam₁)
        (infPriorityQBDIntra S₂ lam₁ lam₂ μr) (infPriorityQBDDown S₂ μr) := by
  unfold infPriorityQBDGen; rfl

/-- Off-diagonal transition rates of `infPriorityQBDGen` are nonnegative. -/
theorem infPriorityQBDGen_nonneg_of_ne (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) (hμ : 0 ≤ μr)
    {x y : ℕ × Fin (S₂ + 1)} (hxy : x ≠ y) :
    0 ≤ infPriorityQBDGen S₂ lam₁ lam₂ μr x y := by
  rw [infPriorityQBDGen_def]
  refine ProbabilityTheory.qbdGen_nonneg_of_ne ?_ ?_ ?_ ?_ hxy
  · intro i j hij
    rw [infPriorityQBDBound_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    split_ifs with h1 h2
    · exact hlam₂ i.1 (by have := j.2; omega)
    · exact hμ
    · exact le_rfl
  · intro i j
    rw [infPriorityQBDUp_apply]
    split_ifs <;> [exact hlam₁; exact le_rfl]
  · intro i j hij
    rw [infPriorityQBDIntra_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    split_ifs with h1
    · exact hlam₂ i.1 (by have := j.2; omega)
    · exact le_rfl
  · intro i j
    rw [infPriorityQBDDown_apply]
    split_ifs <;> [exact hμ; exact le_rfl]

private lemma infPriorityQBD_bound_conservative (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    (infPriorityQBDBound S₂ lam₁ lam₂ μr + infPriorityQBDUp S₂ lam₁) *ᵥ (1 : Fin (S₂ + 1) → ℝ) =
      0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, infPriorityQBDBound_apply,
    infPriorityQBDUp_apply, Pi.one_apply, mul_one, Pi.zero_apply]
  have hsplit : ∀ j : Fin (S₂ + 1),
      ((if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + if 0 < i.1 then μr else 0)
        else if j.1 = i.1 + 1 then lam₂ i.1 else if i.1 = j.1 + 1 then μr else 0) +
       if i = j then lam₁ else 0) =
      (if j = i then -(effRate S₂ lam₂ i.1 + if 0 < i.1 then μr else 0) else 0) +
      (if j.1 = i.1 + 1 then lam₂ i.1 else 0) +
      (if i.1 = j.1 + 1 then μr else 0) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp; ring
    · have hij : i ≠ j := Ne.symm hji
      have hne1 : j.1 ≠ i.1 + 1 ∨ i.1 ≠ j.1 + 1 := by omega
      simp only [hij, hji, ↓reduceIte, zero_add]
      rcases hne1 with h1 | h2
      · simp [h1]
      · simp [h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i (fun _ ↦ -(effRate S₂ lam₂ i.1 + if 0 < i.1 then μr else 0))]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hup : ∑ j : Fin (S₂ + 1), (if j.1 = i.1 + 1 then lam₂ i.1 else 0) =
      effRate S₂ lam₂ i.1 := by
    by_cases hi : i.1 < S₂
    · rw [effRate_of_lt hi, Finset.sum_eq_single ⟨i.1 + 1, Nat.succ_lt_succ hi⟩]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [effRate_of_ge (Nat.not_lt.mp hi)]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ by have := j.2; omega
  have hdown : ∑ j : Fin (S₂ + 1), (if i.1 = j.1 + 1 then μr else 0) =
      if 0 < i.1 then μr else 0 := by
    by_cases hi : 0 < i.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp only [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.1 = i.1 - 1 + 1) h]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega : j.1 = i.1 - 1)) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega : 0 < i.1) hi
  rw [hup, hdown]; ring

private lemma infPriorityQBD_intra_conservative (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    (infPriorityQBDUp S₂ lam₁ + infPriorityQBDIntra S₂ lam₁ lam₂ μr + infPriorityQBDDown S₂ μr) *ᵥ
      (1 : Fin (S₂ + 1) → ℝ) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, infPriorityQBDUp_apply,
    infPriorityQBDIntra_apply, infPriorityQBDDown_apply, Pi.one_apply, mul_one, Pi.zero_apply]
  have hsplit : ∀ j : Fin (S₂ + 1),
      ((if i = j then lam₁ else 0) +
       (if i = j then -(lam₁ + effRate S₂ lam₂ i.1 + μr)
        else if j.1 = i.1 + 1 then lam₂ i.1 else 0) +
       if i = j then μr else 0) =
      (if j = i then -effRate S₂ lam₂ i.1 else 0) +
      (if j.1 = i.1 + 1 then lam₂ i.1 else 0) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp; ring
    · simp [Ne.symm hji, hji]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i (fun _ ↦ -effRate S₂ lam₂ i.1)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hup : ∑ j : Fin (S₂ + 1), (if j.1 = i.1 + 1 then lam₂ i.1 else 0) =
      effRate S₂ lam₂ i.1 := by
    by_cases hi : i.1 < S₂
    · rw [effRate_of_lt hi, Finset.sum_eq_single ⟨i.1 + 1, Nat.succ_lt_succ hi⟩]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [effRate_of_ge (Nat.not_lt.mp hi)]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (by have := j.2; omega : i.1 < S₂) hi
  rw [hup]; ring

/-- Row-sum conservativity of `infPriorityQBDGen` at every state `x : ℕ × Fin (S₂ + 1)`. -/
theorem hasSum_infPriorityQBDGen_right (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (x : ℕ × Fin (S₂ + 1)) :
    HasSum (infPriorityQBDGen S₂ lam₁ lam₂ μr x) 0 :=
  ProbabilityTheory.hasSum_qbdGen_right_of_conservative
    (infPriorityQBD_bound_conservative S₂ lam₁ lam₂ μr)
    (infPriorityQBD_intra_conservative S₂ lam₁ lam₂ μr) x

/-! ### 2. Upper-Triangular Neuts Rate Matrix `R` (`infPriorityRateMat`) -/

private noncomputable def infPriorityDiagR (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : ℕ) : ℝ :=
  let ell := effRate S₂ lam₂ k
  ((lam₁ + μr + ell) - Real.sqrt ((lam₁ + μr + ell) ^ 2 - 4 * lam₁ * μr)) / (2 * μr)

private lemma infPriorityDiagR_quad (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) (k : ℕ) :
    μr * (infPriorityDiagR S₂ lam₁ lam₂ μr k) ^ 2 -
      (lam₁ + μr + effRate S₂ lam₂ k) * infPriorityDiagR S₂ lam₁ lam₂ μr k + lam₁ = 0 := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hell : 0 ≤ effRate S₂ lam₂ k := effRate_nonneg hlam₂ k
  have hdisc : 0 ≤ (lam₁ + μr + effRate S₂ lam₂ k) ^ 2 - 4 * lam₁ * μr := by nlinarith
  dsimp only [infPriorityDiagR]
  generalize hs : Real.sqrt ((lam₁ + μr + effRate S₂ lam₂ k) ^ 2 - 4 * lam₁ * μr) = s
  have hsq : s ^ 2 = (lam₁ + μr + effRate S₂ lam₂ k) ^ 2 - 4 * lam₁ * μr := hs ▸ Real.sq_sqrt hdisc
  field_simp [hμ.ne']
  linear_combination hsq

private lemma infPriorityDiagR_nonneg (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) (k : ℕ) :
    0 ≤ infPriorityDiagR S₂ lam₁ lam₂ μr k := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hell : 0 ≤ effRate S₂ lam₂ k := effRate_nonneg hlam₂ k
  set ell := effRate S₂ lam₂ k
  have hle : Real.sqrt ((lam₁ + μr + ell) ^ 2 - 4 * lam₁ * μr) ≤ lam₁ + μr + ell :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  dsimp only [infPriorityDiagR]
  exact div_nonneg (by linarith) (by positivity)

private lemma infPriorityDiagR_le_ratio (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) (k : ℕ) :
    infPriorityDiagR S₂ lam₁ lam₂ μr k ≤ lam₁ / μr := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hell : 0 ≤ effRate S₂ lam₂ k := effRate_nonneg hlam₂ k
  have hge : μr - lam₁ + effRate S₂ lam₂ k ≤
      Real.sqrt ((lam₁ + μr + effRate S₂ lam₂ k) ^ 2 - 4 * lam₁ * μr) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  dsimp only [infPriorityDiagR]
  rw [div_le_div_iff₀ (by positivity) hμ]
  nlinarith

private lemma one_sub_infPriorityDiagR_pos (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) (k : ℕ) :
    0 < 1 - infPriorityDiagR S₂ lam₁ lam₂ μr k := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hle := infPriorityDiagR_le_ratio S₂ hlam₁ hstab hlam₂ k
  have hlt : lam₁ / μr < 1 := (div_lt_one hμ).mpr hstab
  linarith

private lemma infPriorityRateDenom_pos (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) (i j : ℕ) :
    0 < (lam₁ + μr + effRate S₂ lam₂ j) -
      μr * (infPriorityDiagR S₂ lam₁ lam₂ μr i + infPriorityDiagR S₂ lam₁ lam₂ μr j) := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hi_le : μr * infPriorityDiagR S₂ lam₁ lam₂ μr i ≤ lam₁ := by
    have := (le_div_iff₀ hμ).mp (infPriorityDiagR_le_ratio S₂ hlam₁ hstab hlam₂ i)
    linarith
  have hj_le : μr * infPriorityDiagR S₂ lam₁ lam₂ μr j ≤ lam₁ := by
    have := (le_div_iff₀ hμ).mp (infPriorityDiagR_le_ratio S₂ hlam₁ hstab hlam₂ j)
    linarith
  have hell : 0 ≤ effRate S₂ lam₂ j := effRate_nonneg hlam₂ j
  linarith

private noncomputable def infPriorityRateEntry (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    ℕ → ℕ → ℝ
  | 0, i => if i ≤ S₂ then infPriorityDiagR S₂ lam₁ lam₂ μr i else 0
  | gap + 1, i =>
    let j := i + gap + 1
    if j ≤ S₂ then
      (infPriorityRateEntry S₂ lam₁ lam₂ μr gap i * lam₂ (j - 1) +
        μr * ∑ m ∈ Finset.Icc 1 gap,
          if _hm : 1 ≤ m ∧ m ≤ gap then
            infPriorityRateEntry S₂ lam₁ lam₂ μr m i *
              infPriorityRateEntry S₂ lam₁ lam₂ μr (gap + 1 - m) (i + m)
          else 0) /
        ((lam₁ + μr + effRate S₂ lam₂ j) -
          μr * (infPriorityDiagR S₂ lam₁ lam₂ μr i + infPriorityDiagR S₂ lam₁ lam₂ μr j))
    else 0
termination_by gap _ => gap
decreasing_by all_goals (rw [Nat.succ_eq_add_one]; omega)

private lemma infPriorityRateEntry_nonneg (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    ∀ gap i : ℕ, 0 ≤ infPriorityRateEntry S₂ lam₁ lam₂ μr gap i := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  intro gap
  induction gap using Nat.strong_induction_on with
  | ind gap ih =>
    intro i
    cases gap with
    | zero =>
      rw [infPriorityRateEntry]
      split_ifs
      · exact infPriorityDiagR_nonneg S₂ hlam₁ hstab hlam₂ i
      · exact le_rfl
    | succ gap =>
      rw [infPriorityRateEntry]
      split_ifs with hj
      · refine div_nonneg (add_nonneg (mul_nonneg (ih gap (Nat.lt_succ_self gap) i)
          (hlam₂ (i + gap + 1 - 1) (by omega)))
          (mul_nonneg hμ.le (Finset.sum_nonneg fun m hm ↦ ?_)))
          (infPriorityRateDenom_pos S₂ hlam₁ hstab hlam₂ i (i + gap + 1)).le
        split_ifs with hm'
        · exact mul_nonneg (ih m (by omega) i) (ih (gap + 1 - m) (by omega) (i + m))
        · exact le_rfl
      · exact le_rfl

/-- Upper-triangular Neuts rate matrix `R` on `Fin (S₂ + 1)` solving
`A₀ + R * A₁ + R ^ 2 * A₂ = 0` for the `S₁ = ∞` preemptive priority QBD (`Paper.tex:695`). -/
noncomputable def infPriorityRateMat (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1) i.1 else 0

private lemma infPriorityRateMat_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    infPriorityRateMat S₂ lam₁ lam₂ μr =
      Matrix.of fun i j ↦
        if i.1 ≤ j.1 then infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1) i.1 else 0 := by
  unfold infPriorityRateMat; rfl

private lemma infPriorityRateMat_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (i j : Fin (S₂ + 1)) :
    infPriorityRateMat S₂ lam₁ lam₂ μr i j =
      if i.1 ≤ j.1 then infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1) i.1 else 0 := by
  rw [infPriorityRateMat_def, Matrix.of_apply]

private lemma infPriorityRateMat_nonneg (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k)
    (i j : Fin (S₂ + 1)) :
    0 ≤ infPriorityRateMat S₂ lam₁ lam₂ μr i j := by
  rw [infPriorityRateMat_apply]
  split_ifs
  · exact infPriorityRateEntry_nonneg S₂ hlam₁ hstab hlam₂ _ _
  · exact le_rfl

private lemma infPriorityRateMat_diag (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (i : Fin (S₂ + 1)) :
    infPriorityRateMat S₂ lam₁ lam₂ μr i i = infPriorityDiagR S₂ lam₁ lam₂ μr i.1 := by
  have hiS : i.1 ≤ S₂ := Nat.lt_succ_iff.mp i.2
  rw [infPriorityRateMat_apply]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, infPriorityRateEntry, hiS]

private lemma infPriorityRateMat_of_gt (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    {i j : Fin (S₂ + 1)} (hij : j.1 < i.1) :
    infPriorityRateMat S₂ lam₁ lam₂ μr i j = 0 := by
  rw [infPriorityRateMat_apply]
  simp only [not_le.mpr hij, ↓reduceIte]

/-- `infPriorityRateMat` satisfies the Neuts matrix-quadratic equation
`A₀ + R * A₁ + R ^ 2 * A₂ = 0`. -/
theorem isRateMatrix_infPriorityRateMat (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    ProbabilityTheory.IsRateMatrix (infPriorityQBDUp S₂ lam₁)
      (infPriorityQBDIntra S₂ lam₁ lam₂ μr) (infPriorityQBDDown S₂ μr)
      (infPriorityRateMat S₂ lam₁ lam₂ μr) := by
  rw [ProbabilityTheory.isRateMatrix_iff]
  set R := infPriorityRateMat S₂ lam₁ lam₂ μr
  have hR_gt : ∀ {a b : Fin (S₂ + 1)}, b.1 < a.1 → R a b = 0 := fun h ↦
    infPriorityRateMat_of_gt S₂ lam₁ lam₂ μr h
  have hR_diag : ∀ a : Fin (S₂ + 1), R a a = infPriorityDiagR S₂ lam₁ lam₂ μr a.1 :=
    infPriorityRateMat_diag S₂ lam₁ lam₂ μr
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, sq, infPriorityQBDUp_apply,
    infPriorityQBDIntra_apply, infPriorityQBDDown_apply, Matrix.zero_apply]
  rcases lt_trichotomy j.1 i.1 with hij | hij | hij
  · have h0 : (if i = j then lam₁ else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ by subst h; omega
    have h1 : ∑ m : Fin (S₂ + 1), R i m *
        (if m = j then -(lam₁ + effRate S₂ lam₂ m.1 + μr)
         else if j.1 = m.1 + 1 then lam₂ m.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases him : m.1 < i.1
      · rw [hR_gt him, zero_mul]
      · have hne1 : m ≠ j := fun h ↦ by subst h; omega
        have hne2 : j.1 ≠ m.1 + 1 := by omega
        simp [hne1, hne2]
    have h2 : ∑ m : Fin (S₂ + 1), (∑ k : Fin (S₂ + 1), R i k * R k m) *
        (if m = j then μr else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmj : m = j
      · subst hmj
        have hsum0 : ∑ k : Fin (S₂ + 1), R i k * R k m = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hik : k.1 < i.1
          · rw [hR_gt hik, zero_mul]
          · rw [hR_gt (by omega : m.1 < k.1), mul_zero]
        rw [hsum0, zero_mul]
      · simp [hmj]
    rw [h0, h1, h2]; ring
  · have heq : i = j := Fin.ext hij.symm
    subst heq
    have h1 : ∑ m : Fin (S₂ + 1), R i m *
        (if m = i then -(lam₁ + effRate S₂ lam₂ m.1 + μr)
         else if i.1 = m.1 + 1 then lam₂ m.1 else 0) =
        R i i * -(lam₁ + effRate S₂ lam₂ i.1 + μr) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm
        by_cases him : m.1 < i.1
        · rw [hR_gt him, zero_mul]
        · have hne : i.1 ≠ m.1 + 1 := by omega
          simp [hm, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ m : Fin (S₂ + 1), (∑ k : Fin (S₂ + 1), R i k * R k m) *
        (if m = i then μr else 0) = R i i * R i i * μr := by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; congr 1
        rw [Finset.sum_eq_single i]
        · intro k _ hk
          by_cases hik : k.1 < i.1
          · rw [hR_gt hik, zero_mul]
          · rw [hR_gt (by omega : i.1 < k.1), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hRii : R i i = infPriorityDiagR S₂ lam₁ lam₂ μr i.1 := hR_diag i
    simp only [↓reduceIte]
    rw [h1, h2, hRii]
    have hq := infPriorityDiagR_quad S₂ hlam₁ hstab hlam₂ i.1
    linear_combination hq
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte, zero_add]
    let jm1 : Fin (S₂ + 1) := ⟨j.1 - 1, by omega⟩
    have hjm1_ne : jm1 ≠ j := fun h ↦ by have := congr_arg Fin.val h; dsimp [jm1] at this; omega
    have h1 : ∑ m : Fin (S₂ + 1), R i m *
        (if m = j then -(lam₁ + effRate S₂ lam₂ m.1 + μr)
         else if j.1 = m.1 + 1 then lam₂ m.1 else 0) =
        R i jm1 * lam₂ (j.1 - 1) - R i j * (lam₁ + effRate S₂ lam₂ j.1 + μr) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) _
          (Finset.mem_erase.mpr ⟨hjm1_ne, Finset.mem_univ jm1⟩)]
      have hrest : ∑ m ∈ (Finset.univ.erase j).erase jm1, R i m *
          (if m = j then -(lam₁ + effRate S₂ lam₂ m.1 + μr)
           else if j.1 = m.1 + 1 then lam₂ m.1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hmjm1 : m ≠ jm1 := (Finset.mem_erase.mp hm).1
        have hne2 : j.1 ≠ m.1 + 1 := fun h ↦ hmjm1 (Fin.ext (by dsimp [jm1]; omega))
        simp [hmj, hne2]
      rw [hrest, add_zero]
      have hj_jm1 : j.1 = jm1.1 + 1 := by dsimp [jm1]; omega
      simp only [↓reduceIte, hjm1_ne]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_jm1 h]
      dsimp only [jm1]
      ring
    have h2 : ∑ m : Fin (S₂ + 1), (∑ k : Fin (S₂ + 1), R i k * R k m) *
        (if m = j then μr else 0) =
        μr * (R i i * R i j + R i j * R j j +
          ∑ m ∈ Finset.Icc 1 (j.1 - i.1 - 1),
            infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
              infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - m) (i.1 + m)) := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
        have hmid : ∑ k ∈ (Finset.univ.erase i).erase j, R i k * R k j =
            ∑ m ∈ Finset.Icc 1 (j.1 - i.1 - 1),
              infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
                infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - m) (i.1 + m) := by
          rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ.erase i).erase j)
            (fun k ↦ i.1 < k.1 ∧ k.1 < j.1)]
          have hzero_out : ∑ k ∈ ((Finset.univ.erase i).erase j).filter
              (fun k ↦ ¬ (i.1 < k.1 ∧ k.1 < j.1)), R i k * R k j = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_mem := Finset.mem_filter.mp hk
            have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem.1).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem.1).2).1
            have hki_ne : k.1 ≠ i.1 := Fin.val_ne_of_ne hki
            have hkj_ne : k.1 ≠ j.1 := Fin.val_ne_of_ne hkj
            by_cases h1 : k.1 < i.1
            · rw [hR_gt h1, zero_mul]
            · rw [hR_gt (by omega : j.1 < k.1), mul_zero]
          rw [hzero_out, add_zero]
          symm
          refine Finset.sum_bij
            (fun m hm ↦ ⟨i.1 + m, by have := (Finset.mem_Icc.mp hm).2; have := j.2; omega⟩)
            (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
          · have hm_b := Finset.mem_Icc.mp hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ ?_,
              Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩, by dsimp; omega⟩
            · have := congr_arg Fin.val h; dsimp at this; omega
            · have := congr_arg Fin.val h; dsimp at this; omega
          · have := congr_arg Fin.val h; dsimp at this; omega
          · rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hkj⟩
            refine ⟨k.1 - i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · have hm_b := Finset.mem_Icc.mp hm
            have hle1 : i.1 ≤ i.1 + m := by omega
            have hle2 : i.1 + m ≤ j.1 := by omega
            simp only [R, infPriorityRateMat_apply, hle1, hle2, ↓reduceIte]
            rw [show i.1 + m - i.1 = m by omega, show j.1 - (i.1 + m) = j.1 - i.1 - m by omega]
        rw [hmid]; ring
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, h2]
    have hgap : j.1 - i.1 = (j.1 - i.1 - 1) + 1 := by omega
    have hRij : R i j = infPriorityRateEntry S₂ lam₁ lam₂ μr ((j.1 - i.1 - 1) + 1) i.1 := by
      have hle : i.1 ≤ j.1 := hij.le
      simp only [R, infPriorityRateMat_apply, hle, ↓reduceIte]
      conv_lhs => rw [hgap]
    have hRijm1 : R i jm1 = infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - 1) i.1 := by
      have hle_jm1 : i.1 ≤ jm1.1 := by dsimp [jm1]; omega
      simp only [R, infPriorityRateMat_apply, hle_jm1, ↓reduceIte]
      rw [show jm1.1 - i.1 = j.1 - i.1 - 1 by dsimp [jm1]; omega]
    have hRii : R i i = infPriorityDiagR S₂ lam₁ lam₂ μr i.1 := hR_diag i
    have hRjj : R j j = infPriorityDiagR S₂ lam₁ lam₂ μr j.1 := hR_diag j
    have hden_pos := infPriorityRateDenom_pos S₂ hlam₁ hstab hlam₂ i.1 j.1
    have hj_eq : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
    have hsum_eq : ∑ m ∈ Finset.Icc 1 (j.1 - i.1 - 1),
        (if _hm : 1 ≤ m ∧ m ≤ j.1 - i.1 - 1 then
          infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
            infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - 1 + 1 - m) (i.1 + m)
        else 0) =
        ∑ m ∈ Finset.Icc 1 (j.1 - i.1 - 1),
          infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
            infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - m) (i.1 + m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_b := Finset.mem_Icc.mp hm
      simp only [hm_b.1, hm_b.2, and_self, ↓reduceDIte]
      congr 2; omega
    have hjS : j.1 ≤ S₂ := Nat.lt_succ_iff.mp j.2
    have hRij_eval : R i j =
        (infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - 1) i.1 * lam₂ (j.1 - 1) +
          μr * ∑ m ∈ Finset.Icc 1 (j.1 - i.1 - 1),
            infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
              infPriorityRateEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - m) (i.1 + m)) /
          ((lam₁ + μr + effRate S₂ lam₂ j.1) -
            μr * (infPriorityDiagR S₂ lam₁ lam₂ μr i.1 +
              infPriorityDiagR S₂ lam₁ lam₂ μr j.1)) := by
      rw [hRij, infPriorityRateEntry]
      rw [hj_eq]
      simp only [hjS, ↓reduceIte, hsum_eq]
    rw [hRijm1, hRii, hRjj, hRij_eval]
    field_simp [hden_pos.ne']
    ring

/-! ### 3. Fundamental Matrix `U = (1 - R)⁻¹` and Spectral-Sum Identities -/

private noncomputable def infPriorityFundEntry (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    ℕ → ℕ → ℝ
  | 0, i => if i ≤ S₂ then (1 - infPriorityDiagR S₂ lam₁ lam₂ μr i)⁻¹ else 0
  | gap + 1, i =>
    let j := i + gap + 1
    if j ≤ S₂ then
      (∑ m ∈ Finset.Icc 1 (gap + 1),
        if _hm : 1 ≤ m ∧ m ≤ gap + 1 then
          infPriorityRateEntry S₂ lam₁ lam₂ μr m i *
            infPriorityFundEntry S₂ lam₁ lam₂ μr (gap + 1 - m) (i + m)
        else 0) /
        (1 - infPriorityDiagR S₂ lam₁ lam₂ μr i)
    else 0
termination_by gap _ => gap
decreasing_by rw [Nat.succ_eq_add_one]; omega

private lemma infPriorityFundEntry_nonneg (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    ∀ gap i : ℕ, 0 ≤ infPriorityFundEntry S₂ lam₁ lam₂ μr gap i := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | ind gap ih =>
    intro i
    cases gap with
    | zero =>
      rw [infPriorityFundEntry]
      split_ifs
      · exact inv_nonneg.mpr (one_sub_infPriorityDiagR_pos S₂ hlam₁ hstab hlam₂ i).le
      · exact le_rfl
    | succ gap =>
      rw [infPriorityFundEntry]
      split_ifs
      · refine div_nonneg (Finset.sum_nonneg fun m hm ↦ ?_)
          (one_sub_infPriorityDiagR_pos S₂ hlam₁ hstab hlam₂ i).le
        split_ifs with hm'
        · exact mul_nonneg (infPriorityRateEntry_nonneg S₂ hlam₁ hstab hlam₂ m i)
            (ih (gap + 1 - m) (by omega) (i + m))
        · exact le_rfl
      · exact le_rfl

/-- Upper-triangular fundamental matrix `U = (1 - R)⁻¹` on `Fin (S₂ + 1)`. -/
noncomputable def infPriorityFundMat (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then infPriorityFundEntry S₂ lam₁ lam₂ μr (j.1 - i.1) i.1 else 0

private lemma infPriorityFundMat_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    infPriorityFundMat S₂ lam₁ lam₂ μr =
      Matrix.of fun i j ↦
        if i.1 ≤ j.1 then infPriorityFundEntry S₂ lam₁ lam₂ μr (j.1 - i.1) i.1 else 0 := by
  unfold infPriorityFundMat; rfl

private lemma infPriorityFundMat_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (i j : Fin (S₂ + 1)) :
    infPriorityFundMat S₂ lam₁ lam₂ μr i j =
      if i.1 ≤ j.1 then infPriorityFundEntry S₂ lam₁ lam₂ μr (j.1 - i.1) i.1 else 0 := by
  rw [infPriorityFundMat_def, Matrix.of_apply]

private lemma infPriorityFundMat_nonneg (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k)
    (i j : Fin (S₂ + 1)) :
    0 ≤ infPriorityFundMat S₂ lam₁ lam₂ μr i j := by
  rw [infPriorityFundMat_apply]
  split_ifs
  · exact infPriorityFundEntry_nonneg S₂ hlam₁ hstab hlam₂ _ _
  · exact le_rfl

private lemma infPriorityFundMat_diag (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (i : Fin (S₂ + 1)) :
    infPriorityFundMat S₂ lam₁ lam₂ μr i i = (1 - infPriorityDiagR S₂ lam₁ lam₂ μr i.1)⁻¹ := by
  have hiS : i.1 ≤ S₂ := Nat.lt_succ_iff.mp i.2
  rw [infPriorityFundMat_apply]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, infPriorityFundEntry, hiS]

private lemma infPriorityFundMat_of_gt (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    {i j : Fin (S₂ + 1)} (hij : j.1 < i.1) :
    infPriorityFundMat S₂ lam₁ lam₂ μr i j = 0 := by
  rw [infPriorityFundMat_apply]
  simp only [not_le.mpr hij, ↓reduceIte]

private lemma one_sub_rateMat_mul_fundMat (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    (1 - infPriorityRateMat S₂ lam₁ lam₂ μr) * infPriorityFundMat S₂ lam₁ lam₂ μr = 1 := by
  set R := infPriorityRateMat S₂ lam₁ lam₂ μr
  set U := infPriorityFundMat S₂ lam₁ lam₂ μr
  have hR_gt : ∀ {a b : Fin (S₂ + 1)}, b.1 < a.1 → R a b = 0 := fun h ↦
    infPriorityRateMat_of_gt S₂ lam₁ lam₂ μr h
  have hU_gt : ∀ {a b : Fin (S₂ + 1)}, b.1 < a.1 → U a b = 0 := fun h ↦
    infPriorityFundMat_of_gt S₂ lam₁ lam₂ μr h
  have hR_diag : ∀ a : Fin (S₂ + 1), R a a = infPriorityDiagR S₂ lam₁ lam₂ μr a.1 :=
    infPriorityRateMat_diag S₂ lam₁ lam₂ μr
  have hU_diag : ∀ a : Fin (S₂ + 1), U a a = (1 - infPriorityDiagR S₂ lam₁ lam₂ μr a.1)⁻¹ :=
    infPriorityFundMat_diag S₂ lam₁ lam₂ μr
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply]
  rcases lt_trichotomy j.1 i.1 with hij | hij | hij
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : k.1 < i.1
    · have hki : i ≠ k := fun h ↦ by subst h; omega
      simp only [hki, ↓reduceIte, zero_sub, hR_gt hik, neg_zero, zero_mul]
    · rw [hU_gt (by omega : j.1 < k.1), mul_zero]
  · have heq : i = j := Fin.ext hij.symm
    subst heq
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, hR_diag i, hU_diag i]
      exact mul_inv_cancel₀ (one_sub_infPriorityDiagR_pos S₂ hlam₁ hstab hlam₂ i.1).ne'
    · intro k _ hk
      by_cases hik : k.1 < i.1
      · simp only [hk.symm, ↓reduceIte, zero_sub, hR_gt hik, neg_zero, zero_mul]
      · rw [hU_gt (by omega : i.1 < k.1), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : ((if i = i then (1 : ℝ) else 0) - R i i) * U i j =
        (1 - infPriorityDiagR S₂ lam₁ lam₂ μr i.1) * U i j := by
      simp [hR_diag i]
    rw [hdiag, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
      (fun k ↦ i.1 < k.1 ∧ k.1 ≤ j.1)]
    have hzero_out : ∑ k ∈ (Finset.univ.erase i).filter
        (fun k ↦ ¬ (i.1 < k.1 ∧ k.1 ≤ j.1)),
        ((if i = k then (1 : ℝ) else 0) - R i k) * U k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_mem := Finset.mem_filter.mp hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk_mem.1).1
      have hki_ne : k.1 ≠ i.1 := Fin.val_ne_of_ne hki
      by_cases h1 : k.1 < i.1
      · simp only [hki.symm, ↓reduceIte, zero_sub, hR_gt h1, neg_zero, zero_mul]
      · rw [hU_gt (by omega : j.1 < k.1), mul_zero]
    rw [hzero_out, add_zero]
    have hmid : ∑ k ∈ (Finset.univ.erase i).filter (fun k ↦ i.1 < k.1 ∧ k.1 ≤ j.1),
        ((if i = k then (1 : ℝ) else 0) - R i k) * U k j =
        - ∑ m ∈ Finset.Icc 1 (j.1 - i.1),
          infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
            infPriorityFundEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - m) (i.1 + m) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij
        (fun m hm ↦ ⟨i.1 + m, by have := (Finset.mem_Icc.mp hm).2; have := j.2; omega⟩)
        (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
      · have hm_b := Finset.mem_Icc.mp hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩,
          by dsimp; omega⟩
        have := congr_arg Fin.val h; dsimp at this; omega
      · have := congr_arg Fin.val h; dsimp at this; omega
      · rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hkj⟩
        refine ⟨k.1 - i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · have hm_b := Finset.mem_Icc.mp hm
        have hik_ne : i ≠ ⟨i.1 + m, by have := j.2; omega⟩ := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        have hle1 : i.1 ≤ i.1 + m := by omega
        have hle2 : i.1 + m ≤ j.1 := by omega
        simp only [hik_ne, ↓reduceIte, zero_sub, neg_mul,
          R, U, infPriorityRateMat_apply, infPriorityFundMat_apply, hle1, hle2]
        rw [show i.1 + m - i.1 = m by omega, show j.1 - (i.1 + m) = j.1 - i.1 - m by omega]
    rw [hmid]
    have hgap : j.1 - i.1 = (j.1 - i.1 - 1) + 1 := by omega
    have hUij : U i j = infPriorityFundEntry S₂ lam₁ lam₂ μr ((j.1 - i.1 - 1) + 1) i.1 := by
      have hle : i.1 ≤ j.1 := hij.le
      simp only [U, infPriorityFundMat_apply, hle, ↓reduceIte]
      conv_lhs => rw [hgap]
    have hj_eq : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
    have hsum_eq : ∑ m ∈ Finset.Icc 1 (j.1 - i.1 - 1 + 1),
        (if _hm : 1 ≤ m ∧ m ≤ j.1 - i.1 - 1 + 1 then
          infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
            infPriorityFundEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - 1 + 1 - m) (i.1 + m)
        else 0) =
        ∑ m ∈ Finset.Icc 1 (j.1 - i.1),
          infPriorityRateEntry S₂ lam₁ lam₂ μr m i.1 *
            infPriorityFundEntry S₂ lam₁ lam₂ μr (j.1 - i.1 - m) (i.1 + m) := by
      rw [← hgap]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_b := Finset.mem_Icc.mp hm
      simp only [hm_b.1, hm_b.2, and_self, ↓reduceDIte]
    have hden_pos := one_sub_infPriorityDiagR_pos S₂ hlam₁ hstab hlam₂ i.1
    have hjS : j.1 ≤ S₂ := Nat.lt_succ_iff.mp j.2
    rw [hUij, infPriorityFundEntry]
    rw [hj_eq]
    simp only [hjS, ↓reduceIte, hsum_eq]
    rw [mul_div_cancel₀ _ hden_pos.ne', add_neg_cancel]

private lemma fundMat_mul_one_sub_rateMat (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    infPriorityFundMat S₂ lam₁ lam₂ μr * (1 - infPriorityRateMat S₂ lam₁ lam₂ μr) = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (S₂ + 1)))).mp
    (one_sub_rateMat_mul_fundMat S₂ hlam₁ hstab hlam₂)

/-- The all-ones vector is a right eigenvector of `infPriorityRateMat` with eigenvalue
`λ₁ / μ_r`. -/
theorem infPriorityRateMat_mulVec_one (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    infPriorityRateMat S₂ lam₁ lam₂ μr *ᵥ (1 : Fin (S₂ + 1) → ℝ) =
      (lam₁ / μr) • (1 : Fin (S₂ + 1) → ℝ) := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  set R := infPriorityRateMat S₂ lam₁ lam₂ μr
  set U := infPriorityFundMat S₂ lam₁ lam₂ μr
  set A₀ := infPriorityQBDUp S₂ lam₁
  set A₁ := infPriorityQBDIntra S₂ lam₁ lam₂ μr
  set A₂ := infPriorityQBDDown S₂ μr
  let e : Fin (S₂ + 1) → ℝ := 1
  have hA₀e : A₀ *ᵥ e = lam₁ • e := by
    ext i; simp [A₀, e, infPriorityQBDUp, Matrix.smul_mulVec]
  have hA₂e : A₂ *ᵥ e = μr • e := by
    ext i; simp [A₂, e, infPriorityQBDDown, Matrix.smul_mulVec]
  have hcons := infPriorityQBD_intra_conservative S₂ lam₁ lam₂ μr
  have hA₁e : A₁ *ᵥ e = -(lam₁ • e + μr • e) := by
    have hsum : A₀ *ᵥ e + A₁ *ᵥ e + A₂ *ᵥ e = 0 := by
      simpa [Matrix.add_mulVec, e] using hcons
    rw [hA₀e, hA₂e] at hsum
    ext i
    have hi := congr_fun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    simp only [Pi.neg_apply, Pi.add_apply]
    linarith
  have hR := ProbabilityTheory.isRateMatrix_iff.mp
    (isRateMatrix_infPriorityRateMat S₂ hlam₁ hstab hlam₂)
  have h1 : (A₀ + R * A₁ + R ^ 2 * A₂) *ᵥ e =
      A₀ *ᵥ e + R *ᵥ (A₁ *ᵥ e) + R *ᵥ (R *ᵥ (A₂ *ᵥ e)) := by
    simp only [Matrix.add_mulVec, sq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hA₀e, hA₁e, hA₂e, Matrix.mulVec_neg, Matrix.mulVec_add] at h1
  have h2 : (1 - R) *ᵥ (lam₁ • e - R *ᵥ (μr • e)) =
      lam₁ • e + -(R *ᵥ (lam₁ • e) + R *ᵥ (μr • e)) + R *ᵥ (R *ᵥ (μr • e)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    abel
  have hfac : (1 - R) *ᵥ (lam₁ • e - R *ᵥ (μr • e)) = 0 := by
    rw [h2, ← h1, hR, Matrix.zero_mulVec]
  have hU := fundMat_mul_one_sub_rateMat S₂ hlam₁ hstab hlam₂
  have hcancel : lam₁ • e - R *ᵥ (μr • e) = 0 := by
    have := congr_arg (U *ᵥ ·) hfac
    rwa [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have hμR : μr • (R *ᵥ e) = lam₁ • e := by
    ext i
    have hi := congr_fun hcancel i
    have hsm : (R *ᵥ (μr • e)) i = (μr • (R *ᵥ e)) i := by
      rw [Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.zero_apply, hsm] at hi
    linarith
  ext i
  have hi := congr_fun hμR i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, e] at hi ⊢
  exact (eq_div_iff hμ.ne').mpr (by linarith)

/-- Row sums of `infPriorityFundMat` equal `(1 - λ₁ / μ_r)⁻¹`. -/
theorem infPriorityFundMat_mulVec_one (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    infPriorityFundMat S₂ lam₁ lam₂ μr *ᵥ (1 : Fin (S₂ + 1) → ℝ) =
      (1 - lam₁ / μr)⁻¹ • (1 : Fin (S₂ + 1) → ℝ) := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hρ : 1 - lam₁ / μr ≠ 0 := sub_ne_zero.mpr ((div_lt_one hμ).mpr hstab).ne'
  set R := infPriorityRateMat S₂ lam₁ lam₂ μr
  set U := infPriorityFundMat S₂ lam₁ lam₂ μr
  let e : Fin (S₂ + 1) → ℝ := 1
  have h1 : (1 - R) *ᵥ e = (1 - lam₁ / μr) • e := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, infPriorityRateMat_mulVec_one S₂ hlam₁ hstab hlam₂]
    ext i; simp [e]
  have hU := fundMat_mul_one_sub_rateMat S₂ hlam₁ hstab hlam₂
  have h2 : e = (1 - lam₁ / μr) • (U *ᵥ e) := by
    have := congr_arg (U *ᵥ ·) h1
    rwa [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_smul] at this
  have h3 := congr_arg ((1 - lam₁ / μr)⁻¹ • ·) h2
  rw [smul_smul, inv_mul_cancel₀ hρ, one_smul] at h3
  exact h3.symm

/-! ### 4. Boundary Vector `α₀`, Joint Stationary Distribution, and Marginals -/

private noncomputable def infPriorityBoundMat (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    Matrix (Fin (S₂ + 1)) (Fin (S₂ + 1)) ℝ :=
  infPriorityQBDBound S₂ lam₁ lam₂ μr +
    infPriorityRateMat S₂ lam₁ lam₂ μr * infPriorityQBDDown S₂ μr

private lemma infPriorityBoundMat_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (i j : Fin (S₂ + 1)) :
    infPriorityBoundMat S₂ lam₁ lam₂ μr i j =
      infPriorityQBDBound S₂ lam₁ lam₂ μr i j +
        μr * infPriorityRateMat S₂ lam₁ lam₂ μr i j := by
  rw [infPriorityBoundMat, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [infPriorityQBDDown_apply, mul_comm]
  · intro k _ hk; simp [infPriorityQBDDown_apply, hk]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma infPriorityBoundMat_mulVec_one (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    infPriorityBoundMat S₂ lam₁ lam₂ μr *ᵥ (1 : Fin (S₂ + 1) → ℝ) = 0 := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  let e : Fin (S₂ + 1) → ℝ := 1
  have hB : infPriorityQBDBound S₂ lam₁ lam₂ μr *ᵥ e = -(lam₁ • e) := by
    have hcons := infPriorityQBD_bound_conservative S₂ lam₁ lam₂ μr
    have hsum : infPriorityQBDBound S₂ lam₁ lam₂ μr *ᵥ e +
        infPriorityQBDUp S₂ lam₁ *ᵥ e = 0 := by
      simpa [Matrix.add_mulVec, e] using hcons
    have hA₀ : infPriorityQBDUp S₂ lam₁ *ᵥ e = lam₁ • e := by
      ext i; simp [e, infPriorityQBDUp, Matrix.smul_mulVec]
    rw [hA₀] at hsum
    ext i
    have hi := congr_fun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    simp only [Pi.neg_apply]
    linarith
  have hRA₂ : (infPriorityRateMat S₂ lam₁ lam₂ μr * infPriorityQBDDown S₂ μr) *ᵥ e = lam₁ • e := by
    have hA₂ : infPriorityQBDDown S₂ μr *ᵥ e = μr • e := by
      ext i; simp [e, infPriorityQBDDown, Matrix.smul_mulVec]
    rw [← Matrix.mulVec_mulVec, hA₂, Matrix.mulVec_smul,
      infPriorityRateMat_mulVec_one S₂ hlam₁ hstab hlam₂, smul_smul,
      mul_div_cancel₀ _ hμ.ne']
  rw [infPriorityBoundMat, Matrix.add_mulVec, hB, hRA₂, neg_add_cancel]

private lemma infPriorityBoundMat_nonneg_of_ne (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k)
    {i j : Fin (S₂ + 1)} (hij : i ≠ j) :
    0 ≤ infPriorityBoundMat S₂ lam₁ lam₂ μr i j := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  rw [infPriorityBoundMat_apply, infPriorityQBDBound_apply]
  simp only [hij, ↓reduceIte]
  refine add_nonneg ?_ (mul_nonneg hμ.le (infPriorityRateMat_nonneg S₂ hlam₁ hstab hlam₂ i j))
  split_ifs with h1 h2
  · exact hlam₂ i.1 (by have := j.2; omega)
  · exact hμ.le
  · exact le_rfl

private noncomputable def infPriorityBoundWeight (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    (1 / μr) * ∑ i : Fin (S₂ + 1),
      if i.1 ≤ k then
        infPriorityBoundWeight S₂ lam₁ lam₂ μr i.1 *
          ∑ j : Fin (S₂ + 1), if k < j.1 then infPriorityBoundMat S₂ lam₁ lam₂ μr i j else 0
      else 0

private lemma infPriorityBoundWeight_pos (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k) :
    ∀ k ≤ S₂, 0 < infPriorityBoundWeight S₂ lam₁ lam₂ μr k := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hlam₂_le : ∀ k < S₂, 0 ≤ lam₂ k := fun k hk ↦ (hlam₂ k hk).le
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro _; rw [infPriorityBoundWeight]; exact one_pos
    | succ k =>
      intro hkS
      have hk_lt : k < S₂ := Nat.lt_of_succ_le hkS
      rw [infPriorityBoundWeight]
      refine mul_pos (one_div_pos.mpr hμ) ?_
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (S₂ + 1))),
          0 ≤ if i.1 ≤ k then
            infPriorityBoundWeight S₂ lam₁ lam₂ μr i.1 *
              ∑ j : Fin (S₂ + 1), if k < j.1 then infPriorityBoundMat S₂ lam₁ lam₂ μr i j else 0
          else 0 := by
        intro i _
        split_ifs with hik
        · refine mul_nonneg (ih i.1 (Nat.lt_succ_of_le hik) (by omega)).le
            (Finset.sum_nonneg fun j _ ↦ ?_)
          split_ifs with hkj
          · exact infPriorityBoundMat_nonneg_of_ne S₂ hlam₁ hstab hlam₂_le
              (fun h ↦ by subst h; omega)
          · exact le_rfl
        · exact le_rfl
      let ik : Fin (S₂ + 1) := ⟨k, by omega⟩
      let ik1 : Fin (S₂ + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
      have hik_pos : 0 < if ik.1 ≤ k then
          infPriorityBoundWeight S₂ lam₁ lam₂ μr ik.1 *
            ∑ j : Fin (S₂ + 1), if k < j.1 then infPriorityBoundMat S₂ lam₁ lam₂ μr ik j else 0
        else 0 := by
        simp only [ik, le_refl, ↓reduceIte]
        refine mul_pos (ih k (Nat.lt_succ_self k) hk_lt.le) ?_
        have hterm_pos : 0 <
            if k < ik1.1 then infPriorityBoundMat S₂ lam₁ lam₂ μr ik ik1 else 0 := by
          have hne : ik ≠ ik1 := fun h ↦ by
            have := congr_arg Fin.val h; change k = k + 1 at this; omega
          simp only [ik1, Nat.lt_succ_self k, ↓reduceIte, infPriorityBoundMat_apply,
            infPriorityQBDBound_apply, hne]
          simp only [ik, ↓reduceIte]
          exact add_pos_of_pos_of_nonneg (hlam₂ k hk_lt)
            (mul_nonneg hμ.le (infPriorityRateMat_nonneg S₂ hlam₁ hstab hlam₂_le ik ik1))
        have hle_sum := Finset.single_le_sum
          (f := fun j : Fin (S₂ + 1) ↦
            if k < j.1 then infPriorityBoundMat S₂ lam₁ lam₂ μr ik j else 0)
          (fun j _ ↦ by
            split_ifs with hkj
            · exact infPriorityBoundMat_nonneg_of_ne S₂ hlam₁ hstab hlam₂_le
                (fun h ↦ by subst h; change k < k at hkj; omega)
            · exact le_rfl)
          (Finset.mem_univ ik1)
        exact lt_of_lt_of_le hterm_pos hle_sum
      exact lt_of_lt_of_le hik_pos (Finset.single_le_sum hnonneg (Finset.mem_univ ik))

private lemma infPriorityBoundWeight_vecMul (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 ≤ lam₂ k) :
    (fun i : Fin (S₂ + 1) ↦ infPriorityBoundWeight S₂ lam₁ lam₂ μr i.1) ᵥ*
      infPriorityBoundMat S₂ lam₁ lam₂ μr = 0 := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  set M := infPriorityBoundMat S₂ lam₁ lam₂ μr
  let w : Fin (S₂ + 1) → ℝ := fun i ↦ infPriorityBoundWeight S₂ lam₁ lam₂ μr i.1
  have hM1 := infPriorityBoundMat_mulVec_one S₂ hlam₁ hstab hlam₂
  have hcut : ∀ k ≤ S₂, ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then (w ᵥ* M) j else 0) = 0 := by
    intro k hkS
    by_cases hk_eq : k = S₂
    · rw [hk_eq]
      have hall : ∀ j : Fin (S₂ + 1), j.1 ≤ S₂ := fun j ↦ Nat.lt_succ_iff.mp j.2
      simp only [hall, ↓reduceIte]
      have hdot : ∑ j : Fin (S₂ + 1), (w ᵥ* M) j = (w ᵥ* M) ⬝ᵥ (1 : Fin (S₂ + 1) → ℝ) := by
        simp [dotProduct]
      rw [hdot, ← Matrix.dotProduct_mulVec, hM1, dotProduct_zero]
    · have hk_lt : k < S₂ := lt_of_le_of_ne hkS hk_eq
      have hswap : ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then (w ᵥ* M) j else 0) =
          ∑ i : Fin (S₂ + 1), w i * ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then M i j else 0) := by
        calc ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then (w ᵥ* M) j else 0)
            = ∑ j : Fin (S₂ + 1), ∑ i : Fin (S₂ + 1),
                (if j.1 ≤ k then w i * M i j else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> simp [Matrix.vecMul, dotProduct]
          _ = ∑ i : Fin (S₂ + 1), ∑ j : Fin (S₂ + 1),
                (if j.1 ≤ k then w i * M i j else 0) := Finset.sum_comm
          _ = ∑ i : Fin (S₂ + 1), w i * ∑ j : Fin (S₂ + 1),
                (if j.1 ≤ k then M i j else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
      rw [hswap]
      let ik1 : Fin (S₂ + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
      have hrow_le : ∀ i : Fin (S₂ + 1), i.1 ≤ k →
          ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then M i j else 0) =
            - ∑ j : Fin (S₂ + 1), (if k < j.1 then M i j else 0) := by
        intro i _
        have hsum_all : ∑ j : Fin (S₂ + 1), M i j = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congr_fun hM1 i
        have hpart : ∑ j : Fin (S₂ + 1), M i j =
            (∑ j : Fin (S₂ + 1), if j.1 ≤ k then M i j else 0) +
              (∑ j : Fin (S₂ + 1), if k < j.1 then M i j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjk : j.1 ≤ k
          · have hnj : ¬ k < j.1 := by omega
            simp [hjk, hnj]
          · have hkj : k < j.1 := by omega
            simp [hjk, hkj]
        linarith
      have hrow_eq : ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then M ik1 j else 0) = μr := by
        rw [Finset.sum_eq_single ⟨k, by omega⟩]
        · have hne : ik1 ≠ ⟨k, by omega⟩ := fun h ↦ by
            have := congr_arg Fin.val h; change k + 1 = k at this; omega
          have heq3 : ik1.1 = (⟨k, by omega⟩ : Fin (S₂ + 1)).1 + 1 := rfl
          have hgt : (⟨k, by omega⟩ : Fin (S₂ + 1)).1 < ik1.1 := Nat.lt_succ_self k
          dsimp only [M]
          rw [infPriorityBoundMat_apply, infPriorityQBDBound_apply]
          simp only [le_refl, hne, heq3, ↓reduceIte,
            infPriorityRateMat_of_gt S₂ lam₁ lam₂ μr hgt, mul_zero, add_zero]
          exact ite_eq_right_iff.mpr fun h ↦ by change k = k + 1 + 1 at h; omega
        · intro j _ hj
          split_ifs with hjk
          · have hjk_lt : j.1 < k := lt_of_le_of_ne hjk (fun h ↦ hj (Fin.ext h))
            have hne1 : ik1 ≠ j := fun h ↦ by subst h; change k + 1 < k at hjk_lt; omega
            have hne2 : j.1 ≠ ik1.1 + 1 := by change j.1 ≠ (k + 1) + 1; omega
            have hne3 : ik1.1 ≠ j.1 + 1 := by change k + 1 ≠ j.1 + 1; omega
            have hgt : j.1 < ik1.1 := by change j.1 < k + 1; omega
            dsimp only [M]
            rw [infPriorityBoundMat_apply, infPriorityQBDBound_apply]
            simp only [hne1, hne2, hne3, ↓reduceIte,
              infPriorityRateMat_of_gt S₂ lam₁ lam₂ μr hgt, mul_zero, add_zero]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrow_gt : ∀ i : Fin (S₂ + 1), k + 1 < i.1 →
          ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then M i j else 0) = 0 := by
        intro i hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hjk
        · have hne1 : i ≠ j := fun h ↦ by subst h; omega
          have hne2 : j.1 ≠ i.1 + 1 := by omega
          have hne3 : i.1 ≠ j.1 + 1 := by omega
          dsimp only [M]
          rw [infPriorityBoundMat_apply, infPriorityQBDBound_apply]
          simp only [hne1, hne2, hne3, ↓reduceIte,
            infPriorityRateMat_of_gt S₂ lam₁ lam₂ μr (by omega : j.1 < i.1), mul_zero, add_zero]
        · rfl
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ik1)]
      have hrest : ∑ i ∈ Finset.univ.erase ik1,
          w i * ∑ j : Fin (S₂ + 1), (if j.1 ≤ k then M i j else 0) =
          - ∑ i : Fin (S₂ + 1), (if i.1 ≤ k then
            w i * ∑ j : Fin (S₂ + 1), (if k < j.1 then M i j else 0) else 0) := by
        rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ik1)]
        have hnot : ¬ (ik1.1 ≤ k) := by dsimp [ik1]; omega
        simp only [hnot, ↓reduceIte, neg_zero, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.1 ≠ k + 1 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
        by_cases hik : i.1 ≤ k
        · simp only [hik, ↓reduceIte, hrow_le i hik]; ring
        · simp only [hik, ↓reduceIte, hrow_gt i (by omega), mul_zero, neg_zero]
      rw [hrow_eq, hrest]
      have hwk1 : w ik1 = (1 / μr) * ∑ i : Fin (S₂ + 1),
          if i.1 ≤ k then w i * ∑ j : Fin (S₂ + 1), (if k < j.1 then M i j else 0) else 0 := by
        simp [w, ik1, infPriorityBoundWeight, M]
      rw [hwk1]
      field_simp [hμ.ne']
      ring
  ext m
  rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
  · have hm_eq : m = 0 := Fin.ext hm0
    subst hm_eq
    have h0 := hcut 0 (Nat.zero_le S₂)
    rw [Finset.sum_eq_single 0] at h0
    · simpa using h0
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega : j.1 = 0)) hj
    · intro h; exact absurd (Finset.mem_univ 0) h
  · obtain ⟨r, hr⟩ : ∃ r, m.1 = r + 1 := ⟨m.1 - 1, by omega⟩
    have hrS : r < S₂ := by have := m.2; omega
    have hdiff := sub_eq_zero.mpr
      ((hcut (r + 1) (Nat.succ_le_of_lt hrS)).trans (hcut r hrS.le).symm)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m] at hdiff
    · have hm1 : m.1 ≤ r + 1 := by omega
      have hm2 : ¬ (m.1 ≤ r) := by omega
      simpa [hm1, hm2] using hdiff
    · intro j _ hj
      have hj_ne : j.1 ≠ r + 1 := fun h ↦ hj (Fin.ext (by omega))
      by_cases hjr : j.1 ≤ r
      · have hjr1 : j.1 ≤ r + 1 := by omega
        simp [hjr, hjr1]
      · have hjr1 : ¬ (j.1 ≤ r + 1) := by omega
        simp [hjr, hjr1]
    · intro h; exact absurd (Finset.mem_univ m) h

/-- Normalized positive boundary vector `α₀ : Fin (S₂ + 1) → ℝ` satisfying
`α₀ ᵥ* (B + R * A₂) = 0` and `∑ k, α₀ k = 1 - λ₁ / μ_r`. -/
noncomputable def infPriorityBoundVec (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : Fin (S₂ + 1)) : ℝ :=
  ((1 - lam₁ / μr) / ∑ m : Fin (S₂ + 1), infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1) *
    infPriorityBoundWeight S₂ lam₁ lam₂ μr k.1

private lemma infPriorityBoundVec_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : Fin (S₂ + 1)) :
    infPriorityBoundVec S₂ lam₁ lam₂ μr k =
      ((1 - lam₁ / μr) / ∑ m : Fin (S₂ + 1), infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1) *
        infPriorityBoundWeight S₂ lam₁ lam₂ μr k.1 := by
  unfold infPriorityBoundVec; rfl

private lemma infPriorityBoundVec_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : Fin (S₂ + 1)) :
    infPriorityBoundVec S₂ lam₁ lam₂ μr k =
      ((1 - lam₁ / μr) / ∑ m : Fin (S₂ + 1), infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1) *
        infPriorityBoundWeight S₂ lam₁ lam₂ μr k.1 :=
  infPriorityBoundVec_def S₂ lam₁ lam₂ μr k

private lemma infPriorityBoundVec_pos (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k)
    (k : Fin (S₂ + 1)) :
    0 < infPriorityBoundVec S₂ lam₁ lam₂ μr k := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hρ : 0 < 1 - lam₁ / μr := sub_pos.mpr ((div_lt_one hμ).mpr hstab)
  have hw_pos : ∀ m : Fin (S₂ + 1), 0 < infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1 := fun m ↦
    infPriorityBoundWeight_pos S₂ hlam₁ hstab hlam₂ m.1 (Nat.lt_succ_iff.mp m.2)
  have hsum_pos : 0 < ∑ m : Fin (S₂ + 1), infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1 :=
    Finset.sum_pos (fun m _ ↦ hw_pos m) ⟨0, Finset.mem_univ 0⟩
  rw [infPriorityBoundVec_apply]
  exact mul_pos (div_pos hρ hsum_pos) (hw_pos k)

private lemma sum_infPriorityBoundVec (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k) :
    ∑ k : Fin (S₂ + 1), infPriorityBoundVec S₂ lam₁ lam₂ μr k = 1 - lam₁ / μr := by
  have hw_pos : ∀ m : Fin (S₂ + 1), 0 < infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1 := fun m ↦
    infPriorityBoundWeight_pos S₂ hlam₁ hstab hlam₂ m.1 (Nat.lt_succ_iff.mp m.2)
  have hsum_pos : 0 < ∑ m : Fin (S₂ + 1), infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1 :=
    Finset.sum_pos (fun m _ ↦ hw_pos m) ⟨0, Finset.mem_univ 0⟩
  simp_rw [infPriorityBoundVec_apply, ← Finset.mul_sum]
  exact div_mul_cancel₀ _ hsum_pos.ne'

private lemma infPriorityBoundVec_vecMul (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k) :
    infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ*
      (infPriorityQBDBound S₂ lam₁ lam₂ μr +
        infPriorityRateMat S₂ lam₁ lam₂ μr * infPriorityQBDDown S₂ μr) = 0 := by
  change infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* infPriorityBoundMat S₂ lam₁ lam₂ μr = 0
  have hvec : infPriorityBoundVec S₂ lam₁ lam₂ μr =
      ((1 - lam₁ / μr) / ∑ m : Fin (S₂ + 1), infPriorityBoundWeight S₂ lam₁ lam₂ μr m.1) •
        (fun i : Fin (S₂ + 1) ↦ infPriorityBoundWeight S₂ lam₁ lam₂ μr i.1) := by
    ext k; simp [infPriorityBoundVec_apply]
  rw [hvec, Matrix.smul_vecMul,
    infPriorityBoundWeight_vecMul S₂ hlam₁ hstab (fun k hk ↦ (hlam₂ k hk).le), smul_zero]

/-- Exact matrix-geometric joint stationary distribution on `ℕ × Fin (S₂ + 1)` for the
`S₁ = ∞` preemptive-resume priority queue (`Paper.tex:695`). -/
noncomputable def infPriorityJointProb (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) :
    ℕ × Fin (S₂ + 1) → ℝ :=
  ProbabilityTheory.qbdMatrixGeomVec (infPriorityBoundVec S₂ lam₁ lam₂ μr)
    (infPriorityRateMat S₂ lam₁ lam₂ μr)

theorem infPriorityJointProb_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (x : ℕ × Fin (S₂ + 1)) :
    infPriorityJointProb S₂ lam₁ lam₂ μr x =
      ProbabilityTheory.qbdMatrixGeomVec (infPriorityBoundVec S₂ lam₁ lam₂ μr)
        (infPriorityRateMat S₂ lam₁ lam₂ μr) x := by
  unfold infPriorityJointProb; rfl

@[simp, grind =]
theorem infPriorityJointProb_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (x : ℕ × Fin (S₂ + 1)) :
    infPriorityJointProb S₂ lam₁ lam₂ μr x =
      (infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* (infPriorityRateMat S₂ lam₁ lam₂ μr) ^ x.1) x.2 := by
  rw [infPriorityJointProb_def, ProbabilityTheory.qbdMatrixGeomVec_def]

/-- Exact Class-2 marginal steady-state probability `P₂(k)` (`0 ≤ k ≤ S₂`) when `S₁ = ∞`. -/
noncomputable def infPriorityClass2Prob (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ)
    (k : ℕ) : ℝ :=
  if hk : k ≤ S₂ then
    (infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* infPriorityFundMat S₂ lam₁ lam₂ μr)
      ⟨k, Nat.lt_succ_of_le hk⟩
  else 0

theorem infPriorityClass2Prob_def (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    infPriorityClass2Prob S₂ lam₁ lam₂ μr k =
      if hk : k ≤ S₂ then
        (infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* infPriorityFundMat S₂ lam₁ lam₂ μr)
          ⟨k, Nat.lt_succ_of_le hk⟩
      else 0 := by
  unfold infPriorityClass2Prob; rfl

@[simp, grind =]
theorem infPriorityClass2Prob_apply (S₂ : ℕ) (lam₁ : ℝ) (lam₂ : ℕ → ℝ) (μr : ℝ) (k : ℕ) :
    infPriorityClass2Prob S₂ lam₁ lam₂ μr k =
      if hk : k ≤ S₂ then
        (infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* infPriorityFundMat S₂ lam₁ lam₂ μr)
          ⟨k, Nat.lt_succ_of_le hk⟩
      else 0 :=
  infPriorityClass2Prob_def S₂ lam₁ lam₂ μr k

/-- Nonnegativity of `infPriorityJointProb` at every state `x : ℕ × Fin (S₂ + 1)`. -/
theorem infPriorityJointProb_nonneg (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k)
    (x : ℕ × Fin (S₂ + 1)) :
    0 ≤ infPriorityJointProb S₂ lam₁ lam₂ μr x := by
  have hlam₂_le : ∀ k < S₂, 0 ≤ lam₂ k := fun k hk ↦ (hlam₂ k hk).le
  have hpow : ∀ n : ℕ, ∀ i j : Fin (S₂ + 1),
      0 ≤ ((infPriorityRateMat S₂ lam₁ lam₂ μr) ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> [exact zero_le_one; exact le_rfl]
    | succ n ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (ih i k) (infPriorityRateMat_nonneg S₂ hlam₁ hstab hlam₂_le k j)
  rw [infPriorityJointProb_apply, Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (infPriorityBoundVec_pos S₂ hlam₁ hstab hlam₂ i).le (hpow x.1 i x.2)

/-- Exact CTMC global balance (`π ᵥ* Q = 0`) for `infPriorityJointProb` against
`infPriorityQBDGen`. -/
theorem hasSum_infPriorityJointProb_mul_gen (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k)
    (y : ℕ × Fin (S₂ + 1)) :
    HasSum (fun x : ℕ × Fin (S₂ + 1) ↦
      infPriorityJointProb S₂ lam₁ lam₂ μr x * infPriorityQBDGen S₂ lam₁ lam₂ μr x y) 0 := by
  simp_rw [infPriorityJointProb_def, infPriorityQBDGen_def]
  exact ProbabilityTheory.hasSum_qbdMatrixGeomVec_mul_qbdGen
    (isRateMatrix_infPriorityRateMat S₂ hlam₁ hstab (fun k hk ↦ (hlam₂ k hk).le))
    (infPriorityBoundVec_vecMul S₂ hlam₁ hstab hlam₂) y

/-- Summing `infPriorityJointProb (n, k)` over `n : ℕ` yields `infPriorityClass2Prob ... k.1`. -/
theorem hasSum_infPriorityJointProb_fst_eq_class2 (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k)
    (k : Fin (S₂ + 1)) :
    HasSum (fun n : ℕ ↦ infPriorityJointProb S₂ lam₁ lam₂ μr (n, k))
      (infPriorityClass2Prob S₂ lam₁ lam₂ μr k.1) := by
  have hlam₂_le : ∀ m < S₂, 0 ≤ lam₂ m := fun m hm ↦ (hlam₂ m hm).le
  have hsum := ProbabilityTheory.hasSum_qbdMatrixGeomVec_dotProduct_of_nonneg
    (infPriorityRateMat_nonneg S₂ hlam₁ hstab hlam₂_le)
    (one_sub_rateMat_mul_fundMat S₂ hlam₁ hstab hlam₂_le)
    (infPriorityFundMat_nonneg S₂ hlam₁ hstab hlam₂_le)
    (infPriorityBoundVec S₂ lam₁ lam₂ μr) (Pi.single k 1)
  have hfun : (fun n : ℕ ↦
      (infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* (infPriorityRateMat S₂ lam₁ lam₂ μr) ^ n) ⬝ᵥ
        Pi.single k 1) =
      fun n : ℕ ↦ infPriorityJointProb S₂ lam₁ lam₂ μr (n, k) := by
    ext n; simp [infPriorityJointProb_apply]
  have hkS : k.1 ≤ S₂ := Nat.lt_succ_iff.mp k.2
  have hval : ((infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* infPriorityFundMat S₂ lam₁ lam₂ μr) ⬝ᵥ
      Pi.single k 1) = infPriorityClass2Prob S₂ lam₁ lam₂ μr k.1 := by
    rw [dotProduct_single, mul_one, infPriorityClass2Prob_apply]
    simp only [hkS, ↓reduceDIte]
  rwa [hfun, hval] at hsum

/-- Exact $M/M/1$ Class-1 marginal `(1 - λ₁ / μ_r) * (λ₁ / μ_r) ^ n` of `infPriorityJointProb`. -/
theorem sum_infPriorityJointProb_snd_eq_class1 (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k) (n : ℕ) :
    ∑ k : Fin (S₂ + 1), infPriorityJointProb S₂ lam₁ lam₂ μr (n, k) =
      (1 - lam₁ / μr) * (lam₁ / μr) ^ n := by
  have hlam₂_le : ∀ m < S₂, 0 ≤ lam₂ m := fun m hm ↦ (hlam₂ m hm).le
  set R := infPriorityRateMat S₂ lam₁ lam₂ μr
  set α₀ := infPriorityBoundVec S₂ lam₁ lam₂ μr
  have hpow_one : ∀ m : ℕ, R ^ m *ᵥ (1 : Fin (S₂ + 1) → ℝ) =
      (lam₁ / μr) ^ m • (1 : Fin (S₂ + 1) → ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec,
        infPriorityRateMat_mulVec_one S₂ hlam₁ hstab hlam₂_le,
        Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
  have hdot : ∑ k : Fin (S₂ + 1), infPriorityJointProb S₂ lam₁ lam₂ μr (n, k) =
      (α₀ ᵥ* R ^ n) ⬝ᵥ (1 : Fin (S₂ + 1) → ℝ) := by
    simp only [infPriorityJointProb_apply, dotProduct, Pi.one_apply, mul_one]
    rfl
  rw [hdot, ← Matrix.dotProduct_mulVec, hpow_one n, dotProduct_smul, smul_eq_mul,
    show α₀ ⬝ᵥ (1 : Fin (S₂ + 1) → ℝ) = ∑ k : Fin (S₂ + 1), α₀ k by simp [dotProduct],
    sum_infPriorityBoundVec S₂ hlam₁ hstab hlam₂, mul_comm]

/-- Normalization of `infPriorityClass2Prob` over `Finset.range (S₂ + 1)`. -/
theorem sum_infPriorityClass2Prob (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k) :
    ∑ k ∈ Finset.range (S₂ + 1), infPriorityClass2Prob S₂ lam₁ lam₂ μr k = 1 := by
  have hμ : 0 < μr := lt_of_le_of_lt hlam₁ hstab
  have hρ : 1 - lam₁ / μr ≠ 0 := sub_ne_zero.mpr ((div_lt_one hμ).mpr hstab).ne'
  have hlam₂_le : ∀ m < S₂, 0 ≤ lam₂ m := fun m hm ↦ (hlam₂ m hm).le
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ infPriorityClass2Prob S₂ lam₁ lam₂ μr k)]
  have hcongr : ∑ k : Fin (S₂ + 1), infPriorityClass2Prob S₂ lam₁ lam₂ μr k.1 =
      (infPriorityBoundVec S₂ lam₁ lam₂ μr ᵥ* infPriorityFundMat S₂ lam₁ lam₂ μr) ⬝ᵥ
        (1 : Fin (S₂ + 1) → ℝ) := by
    simp only [dotProduct, Pi.one_apply, mul_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkS : k.1 ≤ S₂ := Nat.lt_succ_iff.mp k.2
    simp only [infPriorityClass2Prob_apply, hkS, ↓reduceDIte]
  rw [hcongr, ← Matrix.dotProduct_mulVec, infPriorityFundMat_mulVec_one S₂ hlam₁ hstab hlam₂_le,
    dotProduct_smul, smul_eq_mul,
    show infPriorityBoundVec S₂ lam₁ lam₂ μr ⬝ᵥ (1 : Fin (S₂ + 1) → ℝ) =
      ∑ k : Fin (S₂ + 1), infPriorityBoundVec S₂ lam₁ lam₂ μr k by simp [dotProduct],
    sum_infPriorityBoundVec S₂ hlam₁ hstab hlam₂, inv_mul_cancel₀ hρ]

/-- Nonnegativity of `infPriorityClass2Prob` for all `k : ℕ`. -/
theorem infPriorityClass2Prob_nonneg (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k) (k : ℕ) :
    0 ≤ infPriorityClass2Prob S₂ lam₁ lam₂ μr k := by
  have hlam₂_le : ∀ m < S₂, 0 ≤ lam₂ m := fun m hm ↦ (hlam₂ m hm).le
  rw [infPriorityClass2Prob_apply]
  split_ifs with hk
  · rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (infPriorityBoundVec_pos S₂ hlam₁ hstab hlam₂ i).le
      (infPriorityFundMat_nonneg S₂ hlam₁ hstab hlam₂_le i ⟨k, Nat.lt_succ_of_le hk⟩)
  · exact le_rfl

/-- Strict positivity of `infPriorityClass2Prob` for `k ≤ S₂`. -/
theorem infPriorityClass2Prob_pos (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k)
    {k : ℕ} (hk : k ≤ S₂) :
    0 < infPriorityClass2Prob S₂ lam₁ lam₂ μr k := by
  have hlam₂_le : ∀ m < S₂, 0 ≤ lam₂ m := fun m hm ↦ (hlam₂ m hm).le
  let kf : Fin (S₂ + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  simp only [infPriorityClass2Prob_apply, hk, ↓reduceDIte, Matrix.vecMul, dotProduct]
  have hdiag : 0 < infPriorityBoundVec S₂ lam₁ lam₂ μr kf *
      infPriorityFundMat S₂ lam₁ lam₂ μr kf kf := by
    rw [infPriorityFundMat_diag]
    exact mul_pos (infPriorityBoundVec_pos S₂ hlam₁ hstab hlam₂ kf)
      (inv_pos.mpr (one_sub_infPriorityDiagR_pos S₂ hlam₁ hstab hlam₂_le kf.1))
  exact lt_of_lt_of_le hdiag (Finset.single_le_sum
    (f := fun i : Fin (S₂ + 1) ↦
      infPriorityBoundVec S₂ lam₁ lam₂ μr i * infPriorityFundMat S₂ lam₁ lam₂ μr i kf)
    (fun i _ ↦ mul_nonneg
      (infPriorityBoundVec_pos S₂ hlam₁ hstab hlam₂ i).le
      (infPriorityFundMat_nonneg S₂ hlam₁ hstab hlam₂_le i kf))
    (Finset.mem_univ kf))

/-- Unit total probability mass `HasSum infPriorityJointProb 1` over `ℕ × Fin (S₂ + 1)`. -/
theorem hasSum_infPriorityJointProb (S₂ : ℕ) {lam₁ : ℝ} {lam₂ : ℕ → ℝ} {μr : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hstab : lam₁ < μr) (hlam₂ : ∀ k < S₂, 0 < lam₂ k) :
    HasSum (infPriorityJointProb S₂ lam₁ lam₂ μr) 1 := by
  set p := infPriorityJointProb S₂ lam₁ lam₂ μr
  have hp_nonneg : ∀ x, 0 ≤ p x := infPriorityJointProb_nonneg S₂ hlam₁ hstab hlam₂
  have hcol : ∀ k : Fin (S₂ + 1), HasSum (fun n : ℕ ↦ p (n, k))
      (infPriorityClass2Prob S₂ lam₁ lam₂ μr k.1) :=
    hasSum_infPriorityJointProb_fst_eq_class2 S₂ hlam₁ hstab hlam₂
  have hrow_sum : HasSum (fun n : ℕ ↦ ∑ k : Fin (S₂ + 1), p (n, k)) 1 := by
    have h1 := hasSum_sum (s := Finset.univ) (fun k _ ↦ hcol k)
    have h2 : ∑ k : Fin (S₂ + 1), infPriorityClass2Prob S₂ lam₁ lam₂ μr k.1 = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ infPriorityClass2Prob S₂ lam₁ lam₂ μr k)]
      exact sum_infPriorityClass2Prob S₂ hlam₁ hstab hlam₂
    rwa [h2] at h1
  have hsummable : Summable p := by
    rw [summable_prod_of_nonneg hp_nonneg]
    refine ⟨fun n ↦ Summable.of_finite, ?_⟩
    simpa only [tsum_fintype] using hrow_sum.summable
  have htsum : ∑' x, p x = 1 := by
    rw [hsummable.tsum_prod]
    simpa only [tsum_fintype] using hrow_sum.tsum_eq
  exact htsum ▸ hsummable.hasSum

end Papers.arxiv_2308_12640

end
