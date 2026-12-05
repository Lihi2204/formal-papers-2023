module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Guo, Shanhui Fan, "Winding number
   criterion for the origin to belong to the numerical range of a matrix on a loop of matrices",
   arXiv:2311.00849, https://arxiv.org/abs/2311.00849. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00849.CaseOneAndSharpness
public import Papers.arxiv_2311_00849.SchurAndUnitaryExp

import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Homotopy Bridge Loop `A'` and Cycle-Decomposition Winding Proof

This module formalizes Parts 1 and 2 of Case II (`α(A) ≠ id`) in Section 3 (Eqs. (471)–(477) and
Eqs. (503)–(735)) of Cheng Guo and Shanhui Fan,
*Winding number criterion for the origin to belong to the numerical range of a matrix on a loop
of matrices* (`arXiv:2311.00849v1`):

1. `bridgePath`: the 5-stage continuous matrix loop `A' : [0, 1] → M_n(ℂ)` connecting
   `A(1) = V Λ' Vᴴ → Λ' → D' → D → Λ → U Λ Uᴴ = A(0)` along the partition
   `0 = t₁ < 1/5 = t₂ < 2/5 = t₃ < 3/5 = t₄ < 4/5 = t₅ < 1 = t₆` (Eqs. (532)–(556)).
2. `bridgeEig`: the continuous eigenvalue branches `λ'_j(t)` of `A'(t)` connecting `λ_{α_j}(0)`
   to `λ_j(0)` linearly on `[2/5, 3/5]` (Eq. (576)).
3. **Properties 1–4** (Eqs. (472)–(475)): boundary matching `A'(0) = A'(1) = A₀`, eigenvalue
   permutation `λ'_j(0) = λ_{α_j}(0)` and `λ'_j(1) = λ_j(0)`, convex-hull inclusion
   `conv λ(A'(t)) ⊆ conv λ(A₀)`, and invertibility `IsUnit (A'(t))` on `[0, 1]`.
4. **Property 5** (Eq. (476) & Eqs. (626)–(735)): `wn(A') = 0` via the disjoint cycle
   decomposition `α = β₁ ⋯ β_q`, showing `μ_k = 0` for fixed points (`l_k = 1`), 2-cycles
   (`l_k = 2`), and general closed eigenvalue polygons (`l_k ≥ 3`) inside `conv λ(A₀)`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2311_00849

section PathWindingHelpers

/-- Any continuous nonvanishing loop on `[0, 1]` symmetric under time-reversal `γ(1 - t) = γ(t)`
has winding number `0` (Section 3, Eqs. (679)–(697)). -/
theorem loopWinding_eq_zero_of_symm {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0)
    (hsymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ (1 - t) = γ t) :
    loopWinding γ 0 1 = 0 := by
  have hclosed : γ 0 = γ 1 := by
    have h0 := hsymm 0 (Set.left_mem_Icc.mpr zero_le_one)
    simpa using h0.symm
  obtain ⟨s, hs⟩ := exists_isPolarLift zero_le_one hcont hne
  let s' : ℝ → ℝ := fun t ↦ s (1 - t)
  have hs'_cont : ContinuousOn s' (Set.Icc (0 : ℝ) 1) :=
    hs.1.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hs'_polar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ t = (‖γ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s' t : ℂ)) := by
    intro t ht
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc
      γ t = γ (1 - t) := (hsymm t ht).symm
      _ = (‖γ (1 - t)‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s (1 - t) : ℂ)) :=
          hs.2 (1 - t) ht'
      _ = (‖γ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s' t : ℂ)) := by
          rw [hsymm t ht]
  have hs' : IsPolarLift γ 0 1 s' := ⟨hs'_cont, hs'_polar⟩
  have hsub1 := hs.sub_eq_loopWinding zero_le_one hclosed hcont hne
  have hsub2 := hs'.sub_eq_loopWinding zero_le_one hclosed hcont hne
  have hcast : ((loopWinding γ 0 1 : ℤ) : ℝ) = 0 := by
    dsimp [s'] at hsub2
    simp only [sub_zero, sub_self] at hsub2
    linarith
  exact Int.cast_injective (hcast.trans Int.cast_zero.symm)

private theorem exists_polarLift_loopConcat_path {γ₁ γ₂ : ℝ → ℂ} {s₁ s₂ : ℝ → ℝ}
    (hjoin : γ₁ 1 = γ₂ 0)
    (hne₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t ≠ 0)
    (hs₁ : IsPolarLift γ₁ 0 1 s₁) (hs₂ : IsPolarLift γ₂ 0 1 s₂) :
    ∃ s : ℝ → ℝ,
      IsPolarLift (loopConcat γ₁ γ₂) 0 1 s ∧
      s 1 - s 0 = (s₁ 1 - s₁ 0) + (s₂ 1 - s₂ 0) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hnorm_ne : (‖γ₁ 1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne₁ 1 h1_mem))
  have hexp_eq :
      Complex.exp (2 * Real.pi * Complex.I * (s₁ 1 : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (s₂ 0 : ℂ)) := by
    apply mul_left_cancel₀ hnorm_ne
    rw [← hs₁.2 1 h1_mem, hjoin, ← hs₂.2 0 h0_mem]
  have hexp_diff :
      Complex.exp (2 * Real.pi * Complex.I * ((s₁ 1 - s₂ 0 : ℝ) : ℂ)) = 1 := by
    have hsub : 2 * Real.pi * Complex.I * ((s₁ 1 - s₂ 0 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (s₁ 1 : ℂ) - 2 * Real.pi * Complex.I * (s₂ 0 : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at hexp_diff
  obtain ⟨k, hk⟩ := hexp_diff
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hk_real : s₁ 1 - s₂ 0 = (k : ℝ) := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ h2piI_ne
    calc
      2 * Real.pi * Complex.I * ((s₁ 1 - s₂ 0 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) := by push_cast; ring
  let s : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then s₁ (2 * t) else s₂ (2 * t - 1) + (k : ℝ)
  have hs_cont : ContinuousOn s (Set.Icc (0 : ℝ) 1) := by
    have hleft : ContinuousOn (fun t : ℝ ↦ s₁ (2 * t)) (Set.Icc (0 : ℝ) (1 / 2)) :=
      hs₁.1.comp (continuous_const.mul continuous_id).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hright : ContinuousOn (fun t : ℝ ↦ s₂ (2 * t - 1) + (k : ℝ))
        (Set.Icc (1 / 2 : ℝ) 1) :=
      (hs₂.1.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        fun t ht ↦ by dsimp; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).add continuousOn_const
    have hagree : s₁ (2 * (1 / 2)) = s₂ (2 * (1 / 2) - 1) + (k : ℝ) := by
      norm_num
      linarith
    have hleft' : ContinuousOn s (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine hleft.congr fun t ht ↦ ?_
      have hle : t ≤ 1 / 2 := ht.2
      simp only [s, hle, ↓reduceIte]
    have hright' : ContinuousOn s (Set.Icc (1 / 2 : ℝ) 1) := by
      refine hright.congr fun t ht ↦ ?_
      by_cases hle : t ≤ 1 / 2
      · have ht_half : t = 1 / 2 := le_antisymm hle ht.1
        subst ht_half
        simp only [s, le_refl, ↓reduceIte]
        exact hagree
      · simp only [s, hle, ↓reduceIte]
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    exact ContinuousOn.union_of_isClosed hleft' hright' isClosed_Icc isClosed_Icc
  have hs_polar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      loopConcat γ₁ γ₂ t =
        (‖loopConcat γ₁ γ₂ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s t : ℂ)) := by
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · have ht1 : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [hle]⟩
      rw [loopConcat_apply_le hle]
      simp only [s, hle, ↓reduceIte]
      exact hs₁.2 (2 * t) ht1
    · push Not at hle
      have ht2 : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hle], by linarith [ht.2]⟩
      rw [loopConcat_apply_gt (not_le_of_gt hle)]
      simp only [s, not_le_of_gt hle, ↓reduceIte]
      have hper : Complex.exp (2 * Real.pi * Complex.I * ((s₂ (2 * t - 1) + (k : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (s₂ (2 * t - 1) : ℂ)) := by
        have harg : 2 * Real.pi * Complex.I * ((s₂ (2 * t - 1) + (k : ℝ) : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (s₂ (2 * t - 1) : ℂ) +
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper]
      exact hs₂.2 (2 * t - 1) ht2
  refine ⟨s, ⟨hs_cont, hs_polar⟩, ?_⟩
  have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1_not_le : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [s, h0_le, h1_not_le, ↓reduceIte, mul_zero, mul_one]
  norm_num
  linarith

end PathWindingHelpers

section BridgeDefinitionAndProperties

variable {n : ℕ}

/-- The 5-stage continuous bridge loop `A' : [0, 1] → M_n(ℂ)` connecting `A(1) = V Λ' Vᴴ` to
`A(0) = U Λ Uᴴ` along the partition `0 = t₁ < 1/5 = t₂ < 2/5 = t₃ < 3/5 = t₄ < 4/5 = t₅ < 1 = t₆`
(Section 3, Eqs. (532)–(556) of `arXiv:2311.00849v1`). -/
def bridgePath (K J Λ' Λ : Matrix (Fin n) (Fin n) ℂ) (lam0 : Fin n → ℂ)
    (α : Equiv.Perm (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal lam0
  let D' : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j ↦ lam0 (α j)
  if t ≤ 1 / 5 then
    NormedSpace.exp ((1 - 5 * t) • K) * Λ' * NormedSpace.exp (-(1 - 5 * t) • K)
  else if t ≤ 2 / 5 then
    (2 - 5 * t : ℂ) • Λ' + (5 * t - 1 : ℂ) • D'
  else if t ≤ 3 / 5 then
    (3 - 5 * t : ℂ) • D' + (5 * t - 2 : ℂ) • D
  else if t ≤ 4 / 5 then
    (4 - 5 * t : ℂ) • D + (5 * t - 3 : ℂ) • Λ
  else
    NormedSpace.exp ((5 * t - 4) • J) * Λ * NormedSpace.exp (-(5 * t - 4) • J)

/-- The continuous eigenvalue branches `λ'_j(t)` of `bridgePath` on `[0, 1]`
(Section 3, Eq. (576) of `arXiv:2311.00849v1`). -/
def bridgeEig (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) : ℂ :=
  if t ≤ 2 / 5 then
    lam0 (α j)
  else if t ≤ 3 / 5 then
    (3 - 5 * t : ℂ) * lam0 (α j) + (5 * t - 2 : ℂ) * lam0 j
  else
    lam0 j

open scoped Matrix.Norms.Operator in
private theorem exp_neg_eq_conjTranspose_of_isSkewAdjoint {M U : Matrix (Fin n) (Fin n) ℂ}
    (hskew : Mᴴ = -M) (hexp : NormedSpace.exp M = U) :
    NormedSpace.exp (-M) = Uᴴ := by
  have hmul : NormedSpace.exp (-M) * U = 1 := by
    calc NormedSpace.exp (-M) * U
        = NormedSpace.exp (-M) * NormedSpace.exp M := by rw [← hexp]
      _ = NormedSpace.exp (-M + M) :=
          (NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl M))).symm
      _ = NormedSpace.exp 0 := by rw [neg_add_cancel]
      _ = 1 := NormedSpace.exp_zero
  have hunitU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [← hexp]
    simpa using Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hskew 1
  have hUUH : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hunitU)
  calc
    NormedSpace.exp (-M) = NormedSpace.exp (-M) * 1 := by simp
    _ = NormedSpace.exp (-M) * (U * Uᴴ) := by rw [hUUH]
    _ = (NormedSpace.exp (-M) * U) * Uᴴ := by simp [Matrix.mul_assoc]
    _ = Uᴴ := by rw [hmul, one_mul]

/-- **Property 1 of `A'`** (Section 3, Eq. (472)): `A'(0) = V Λ' Vᴴ = A₀`. -/
theorem bridgePath_zero {A₀ K J Λ' Λ V : Matrix (Fin n) (Fin n) ℂ}
    {lam0 : Fin n → ℂ} {α : Equiv.Perm (Fin n)}
    (hK_skew : Kᴴ = -K) (hK_exp : NormedSpace.exp K = V)
    (hA₀_V : A₀ = V * Λ' * Vᴴ) :
    bridgePath K J Λ' Λ lam0 α 0 = A₀ := by
  have h0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  simp only [bridgePath, h0, ↓reduceIte, mul_zero, sub_zero, one_smul, neg_one_smul]
  rw [hK_exp, exp_neg_eq_conjTranspose_of_isSkewAdjoint hK_skew hK_exp, ← hA₀_V]

/-- **Property 1 of `A'`** (Section 3, Eq. (472)): `A'(1) = U Λ Uᴴ = A₀`. -/
theorem bridgePath_one {A₀ K J Λ' Λ U : Matrix (Fin n) (Fin n) ℂ}
    {lam0 : Fin n → ℂ} {α : Equiv.Perm (Fin n)}
    (hJ_skew : Jᴴ = -J) (hJ_exp : NormedSpace.exp J = U)
    (hA₀_U : A₀ = U * Λ * Uᴴ) :
    bridgePath K J Λ' Λ lam0 α 1 = A₀ := by
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 5) := by norm_num
  have h2 : ¬ ((1 : ℝ) ≤ 2 / 5) := by norm_num
  have h3 : ¬ ((1 : ℝ) ≤ 3 / 5) := by norm_num
  have h4 : ¬ ((1 : ℝ) ≤ 4 / 5) := by norm_num
  simp only [bridgePath, h1, h2, h3, h4, ↓reduceIte]
  have hw : (5 * (1 : ℝ) - 4) = 1 := by norm_num
  rw [hw, one_smul, neg_one_smul, hJ_exp,
    exp_neg_eq_conjTranspose_of_isSkewAdjoint hJ_skew hJ_exp, ← hA₀_U]

/-- Global continuity of `bridgePath` on `ℝ` (Section 3, Line 563). -/
theorem continuous_bridgePath (K J Λ' Λ : Matrix (Fin n) (Fin n) ℂ)
    (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) :
    Continuous (bridgePath K J Λ' Λ lam0 α) := by
  open scoped Matrix.Norms.Operator in
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal lam0
  let D' : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j ↦ lam0 (α j)
  let f₁ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦
    NormedSpace.exp ((1 - 5 * t) • K) * Λ' * NormedSpace.exp (-(1 - 5 * t) • K)
  let f₂ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ (2 - 5 * t : ℂ) • Λ' + (5 * t - 1 : ℂ) • D'
  let f₃ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ (3 - 5 * t : ℂ) • D' + (5 * t - 2 : ℂ) • D
  let f₄ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ (4 - 5 * t : ℂ) • D + (5 * t - 3 : ℂ) • Λ
  let f₅ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦
    NormedSpace.exp ((5 * t - 4) • J) * Λ * NormedSpace.exp (-(5 * t - 4) • J)
  have hf₁ : Continuous f₁ := by
    dsimp [f₁]
    fun_prop
  have hf₂ : Continuous f₂ := by
    dsimp [f₂]
    fun_prop
  have hf₃ : Continuous f₃ := by
    dsimp [f₃]
    fun_prop
  have hf₄ : Continuous f₄ := by
    dsimp [f₄]
    fun_prop
  have hf₅ : Continuous f₅ := by
    dsimp [f₅]
    fun_prop
  have h45 : Continuous fun t : ℝ ↦ if t ≤ 4 / 5 then f₄ t else f₅ t := by
    refine Continuous.if_le hf₄ hf₅ continuous_id continuous_const fun t ht ↦ ?_
    have ht' : t = 4 / 5 := ht
    subst ht'
    dsimp [f₄, f₅]
    norm_num [NormedSpace.exp_zero]
  have h345 : Continuous fun t : ℝ ↦
      if t ≤ 3 / 5 then f₃ t else if t ≤ 4 / 5 then f₄ t else f₅ t := by
    refine Continuous.if_le hf₃ h45 continuous_id continuous_const fun t ht ↦ ?_
    have ht' : t = 3 / 5 := ht
    subst ht'
    have hle : (3 / 5 : ℝ) ≤ 4 / 5 := by norm_num
    simp only [hle, ↓reduceIte]
    dsimp [f₃, f₄]
    norm_num
  have h2345 : Continuous fun t : ℝ ↦
      if t ≤ 2 / 5 then f₂ t else if t ≤ 3 / 5 then f₃ t else if t ≤ 4 / 5 then f₄ t else f₅ t := by
    refine Continuous.if_le hf₂ h345 continuous_id continuous_const fun t ht ↦ ?_
    have ht' : t = 2 / 5 := ht
    subst ht'
    have hle : (2 / 5 : ℝ) ≤ 3 / 5 := by norm_num
    simp only [hle, ↓reduceIte]
    dsimp [f₂, f₃]
    norm_num
  have h12345 : Continuous fun t : ℝ ↦
      if t ≤ 1 / 5 then f₁ t
      else if t ≤ 2 / 5 then f₂ t
      else if t ≤ 3 / 5 then f₃ t
      else if t ≤ 4 / 5 then f₄ t
      else f₅ t := by
    refine Continuous.if_le hf₁ h2345 continuous_id continuous_const fun t ht ↦ ?_
    have ht' : t = 1 / 5 := ht
    subst ht'
    have hle : (1 / 5 : ℝ) ≤ 2 / 5 := by norm_num
    simp only [hle, ↓reduceIte]
    dsimp [f₁, f₂]
    norm_num [NormedSpace.exp_zero]
  exact h12345

/-- Global continuity of each `bridgeEig` branch on `ℝ` (Section 3, Line 571). -/
theorem continuous_bridgeEig (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) (j : Fin n) :
    Continuous (bridgeEig lam0 α j) := by
  let g₁ : ℝ → ℂ := fun _ ↦ lam0 (α j)
  let g₂ : ℝ → ℂ := fun t ↦ (3 - 5 * t : ℂ) * lam0 (α j) + (5 * t - 2 : ℂ) * lam0 j
  let g₃ : ℝ → ℂ := fun _ ↦ lam0 j
  have hg₁ : Continuous g₁ := continuous_const
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hg₃ : Continuous g₃ := continuous_const
  have h23 : Continuous fun t : ℝ ↦ if t ≤ 3 / 5 then g₂ t else g₃ t := by
    refine Continuous.if_le hg₂ hg₃ continuous_id continuous_const fun t ht ↦ ?_
    have ht' : t = 3 / 5 := ht
    subst ht'
    dsimp [g₂, g₃]
    norm_num
  refine Continuous.if_le hg₁ h23 continuous_id continuous_const fun t ht ↦ ?_
  have ht' : t = 2 / 5 := ht
  subst ht'
  have hle : (2 / 5 : ℝ) ≤ 3 / 5 := by norm_num
  simp only [hle, ↓reduceIte]
  norm_num

/-- **Property 2 of `A'`** (Section 3, Eq. (473)): `λ'_j(0) = λ_{α_j}(0)`. -/
theorem bridgeEig_zero (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) (j : Fin n) :
    bridgeEig lam0 α j 0 = lam0 (α j) := by
  have h0 : (0 : ℝ) ≤ 2 / 5 := by norm_num
  simp [bridgeEig, h0]

/-- **Property 2 of `A'`** (Section 3, Eq. (473)): `λ'_j(1) = λ_j(0)`. -/
theorem bridgeEig_one (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) (j : Fin n) :
    bridgeEig lam0 α j 1 = lam0 j := by
  have h1 : ¬ ((1 : ℝ) ≤ 2 / 5) := by norm_num
  have h2 : ¬ ((1 : ℝ) ≤ 3 / 5) := by norm_num
  simp [bridgeEig, h1, h2]

open scoped Matrix.Norms.Operator in
private theorem charpoly_exp_conj_aux (X0 M : Matrix (Fin n) (Fin n) ℂ) :
    (NormedSpace.exp X0 * M * NormedSpace.exp (-X0)).charpoly = M.charpoly := by
  have h1 : NormedSpace.exp X0 * NormedSpace.exp (-X0) = 1 := by
    calc NormedSpace.exp X0 * NormedSpace.exp (-X0)
        = NormedSpace.exp (X0 + -X0) :=
          (NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X0))).symm
      _ = NormedSpace.exp 0 := by rw [add_neg_cancel]
      _ = 1 := NormedSpace.exp_zero
  have h2 : NormedSpace.exp (-X0) * NormedSpace.exp X0 = 1 := by
    calc NormedSpace.exp (-X0) * NormedSpace.exp X0
        = NormedSpace.exp (-X0 + X0) :=
          (NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X0))).symm
      _ = NormedSpace.exp 0 := by rw [neg_add_cancel]
      _ = 1 := NormedSpace.exp_zero
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨NormedSpace.exp X0, NormedSpace.exp (-X0), h1, h2⟩
  have hinv : (u : Matrix _ _ ℂ)⁻¹ = NormedSpace.exp (-X0) := Matrix.inv_eq_right_inv h1
  have hconj : (u : Matrix _ _ ℂ) * M * ((u : Matrix _ _ ℂ)⁻¹) =
      NormedSpace.exp X0 * M * NormedSpace.exp (-X0) := by
    rw [hinv]
  rw [← hconj]
  exact Matrix.charpoly_units_conj u M

/-- Characteristic polynomial factorization of `bridgePath t` along `bridgeEig`
(Section 3, Eq. (576)). -/
theorem bridgePath_charpoly {K J Λ' Λ : Matrix (Fin n) (Fin n) ℂ}
    {lam0 : Fin n → ℂ} {α : Equiv.Perm (Fin n)}
    (hΛ'_tri : Λ'.IsUpperTriangular) (hΛ'_diag : ∀ j : Fin n, Λ' j j = lam0 (α j))
    (hΛ_tri : Λ.IsUpperTriangular) (hΛ_diag : ∀ j : Fin n, Λ j j = lam0 j)
    (t : ℝ) :
    (bridgePath K J Λ' Λ lam0 α t).charpoly =
      ∏ j : Fin n, (X - C (bridgeEig lam0 α j t)) := by
  by_cases h1 : t ≤ 1 / 5
  · have h2 : t ≤ 2 / 5 := by linarith
    simp only [bridgePath, bridgeEig, h1, h2, ↓reduceIte]
    have hneg : (-(1 - 5 * t)) • K = -((1 - 5 * t) • K) := neg_smul _ _
    rw [hneg, charpoly_exp_conj_aux ((1 - 5 * t) • K) Λ',
      Matrix.charpoly_of_isUpperTriangular Λ' hΛ'_tri]
    refine Finset.prod_congr rfl fun j _ ↦ by rw [hΛ'_diag j]
  · push Not at h1
    by_cases h2 : t ≤ 2 / 5
    · simp only [bridgePath, bridgeEig, not_le_of_gt h1, h2, ↓reduceIte]
      have htri : ((2 - 5 * t : ℂ) • Λ' + (5 * t - 1 : ℂ) •
          Matrix.diagonal fun j ↦ lam0 (α j)).IsUpperTriangular := by
        intro i j hij
        have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
        simp [hΛ'_tri hij, Matrix.diagonal_apply_ne _ hne]
      rw [Matrix.charpoly_of_isUpperTriangular _ htri]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        hΛ'_diag j]
      congr 2
      ring
    · push Not at h2
      by_cases h3 : t ≤ 3 / 5
      · simp only [bridgePath, bridgeEig, not_le_of_gt h1, not_le_of_gt h2, h3, ↓reduceIte]
        have htri : ((3 - 5 * t : ℂ) • (Matrix.diagonal fun j ↦ lam0 (α j)) +
            (5 * t - 2 : ℂ) • Matrix.diagonal lam0).IsUpperTriangular := by
          intro i j hij
          have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
          simp [Matrix.diagonal_apply_ne _ hne]
        rw [Matrix.charpoly_of_isUpperTriangular _ htri]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      · push Not at h3
        by_cases h4 : t ≤ 4 / 5
        · simp only [bridgePath, bridgeEig, not_le_of_gt h1, not_le_of_gt h2,
            not_le_of_gt h3, h4, ↓reduceIte]
          have htri : ((4 - 5 * t : ℂ) • Matrix.diagonal lam0 +
              (5 * t - 3 : ℂ) • Λ).IsUpperTriangular := by
            intro i j hij
            have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
            simp [hΛ_tri hij, Matrix.diagonal_apply_ne _ hne]
          rw [Matrix.charpoly_of_isUpperTriangular _ htri]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
            hΛ_diag j]
          congr 2
          ring
        · push Not at h4
          simp only [bridgePath, bridgeEig, not_le_of_gt h1, not_le_of_gt h2,
            not_le_of_gt h3, not_le_of_gt h4, ↓reduceIte]
          have hneg : (-(5 * t - 4)) • J = -((5 * t - 4) • J) := neg_smul _ _
          rw [hneg, charpoly_exp_conj_aux ((5 * t - 4) • J) Λ,
            Matrix.charpoly_of_isUpperTriangular Λ hΛ_tri]
          refine Finset.prod_congr rfl fun j _ ↦ by rw [hΛ_diag j]

/-- **Property 3 of `A'`** (Section 3, Eq. (474)):
`conv λ(A'(t)) ⊆ conv λ(A₀)` for all `t ∈ [0, 1]`. -/
theorem bridgeEig_convexHull_subset (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) (t : ℝ) :
    convexHull ℝ (Set.range fun j ↦ bridgeEig lam0 α j t) ⊆
      convexHull ℝ (Set.range lam0) := by
  refine convexHull_min ?_ (convex_convexHull ℝ (Set.range lam0))
  rintro _ ⟨j, rfl⟩
  by_cases h2 : t ≤ 2 / 5
  · simp only [bridgeEig, h2, ↓reduceIte]
    exact subset_convexHull ℝ (Set.range lam0) (Set.mem_range_self (α j))
  · push Not at h2
    by_cases h3 : t ≤ 3 / 5
    · simp only [bridgeEig, not_le_of_gt h2, h3, ↓reduceIte]
      have ha : 0 ≤ 3 - 5 * t := by linarith
      have hb : 0 ≤ 5 * t - 2 := by linarith
      have hab : (3 - 5 * t) + (5 * t - 2) = 1 := by ring
      have hconv := (convex_convexHull ℝ (Set.range lam0))
        (subset_convexHull ℝ (Set.range lam0) (Set.mem_range_self (α j)))
        (subset_convexHull ℝ (Set.range lam0) (Set.mem_range_self j)) ha hb hab
      simpa [Complex.real_smul] using hconv
    · push Not at h3
      simp only [bridgeEig, not_le_of_gt h2, not_le_of_gt h3, ↓reduceIte]
      exact subset_convexHull ℝ (Set.range lam0) (Set.mem_range_self j)

/-- **Property 4 of `A'`** (Section 3, Eq. (475)): if `0 ∉ conv λ(A₀)`, then `A'(t)` is
invertible (`IsUnit (A'(t))`) for all `t ∈ [0, 1]`. -/
theorem bridgePath_isUnit {K J Λ' Λ : Matrix (Fin n) (Fin n) ℂ}
    {lam0 : Fin n → ℂ} {α : Equiv.Perm (Fin n)}
    (hΛ'_tri : Λ'.IsUpperTriangular) (hΛ'_diag : ∀ j : Fin n, Λ' j j = lam0 (α j))
    (hΛ_tri : Λ.IsUpperTriangular) (hΛ_diag : ∀ j : Fin n, Λ j j = lam0 j)
    (havoid : (0 : ℂ) ∉ convexHull ℝ (Set.range lam0)) (t : ℝ) :
    IsUnit (bridgePath K J Λ' Λ lam0 α t) := by
  have hchar := bridgePath_charpoly (K := K) (J := J) hΛ'_tri hΛ'_diag hΛ_tri hΛ_diag t
  have hdet : (bridgePath K J Λ' Λ lam0 α t).det =
      ∏ j : Fin n, bridgeEig lam0 α j t :=
    det_eq_prod_of_charpoly_eq_prod _ _ hchar
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]
  refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ havoid ?_
  have hmem : bridgeEig lam0 α j t ∈ convexHull ℝ (Set.range fun i ↦ bridgeEig lam0 α i t) :=
    subset_convexHull ℝ _ (Set.mem_range_self j)
  rw [h0] at hmem
  exact bridgeEig_convexHull_subset lam0 α t hmem

end BridgeDefinitionAndProperties

section CycleDecompositionWinding

variable {n : ℕ}

/-- **Cycle Case `l_k = 1` (fixed point)** (Section 3, Eq. (668)): if `α j = j`, then `λ'_j(t)`
is constant equal to `λ_j(0)` on `ℝ`, so `wn(λ'_j) = 0`. -/
theorem bridgeEig_fixed_point (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) {j : Fin n}
    (hfix : α j = j) (t : ℝ) :
    bridgeEig lam0 α j t = lam0 j := by
  by_cases h2 : t ≤ 2 / 5
  · simp [bridgeEig, h2, hfix]
  · push Not at h2
    by_cases h3 : t ≤ 3 / 5
    · simp only [bridgeEig, not_le_of_gt h2, h3, hfix, ↓reduceIte]
      ring
    · push Not at h3
      simp [bridgeEig, not_le_of_gt h2, not_le_of_gt h3]

/-- **Cycle Case `l_k = 2` (2-cycle reflection symmetry)** (Section 3, Eqs. (674)–(697)): if
`α j = k` and `α k = j`, then `λ'_j(1 - t) * λ'_k(1 - t) = λ'_j(t) * λ'_k(t)` for all `t`, so
the 2-cycle product has winding number `0`. -/
theorem bridgeEig_two_cycle_symm (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n)) {j k : Fin n}
    (hjk : α j = k) (hkj : α k = j) (t : ℝ) :
    bridgeEig lam0 α j (1 - t) * bridgeEig lam0 α k (1 - t) =
      bridgeEig lam0 α j t * bridgeEig lam0 α k t := by
  have hswap : ∀ u : ℝ, bridgeEig lam0 α j (1 - u) = bridgeEig lam0 α k u := by
    intro u
    by_cases h2 : u < 2 / 5
    · have hu_le : u ≤ 2 / 5 := h2.le
      have h1u_gt2 : ¬ (1 - u ≤ 2 / 5) := by linarith
      have h1u_gt3 : ¬ (1 - u ≤ 3 / 5) := by linarith
      simp [bridgeEig, hu_le, h1u_gt2, h1u_gt3, hkj]
    · push Not at h2
      by_cases h3 : u ≤ 3 / 5
      · by_cases hu_eq2 : u = 2 / 5
        · subst hu_eq2
          norm_num [bridgeEig, hjk, hkj]
        · by_cases hu_eq3 : u = 3 / 5
          · subst hu_eq3
            norm_num [bridgeEig, hjk, hkj]
          · have hu_gt2 : ¬ (u ≤ 2 / 5) := fun h ↦ hu_eq2 (le_antisymm h h2)
            have hu_gt2_strict : 2 / 5 < u := lt_of_le_of_ne h2 (Ne.symm hu_eq2)
            have hu_lt3_strict : u < 3 / 5 := lt_of_le_of_ne h3 hu_eq3
            have h1u_gt2 : ¬ (1 - u ≤ 2 / 5) := by linarith
            have h1u_le3 : 1 - u ≤ 3 / 5 := by linarith
            simp only [bridgeEig, hu_gt2, h3, h1u_gt2, h1u_le3, hjk, hkj, ↓reduceIte]
            push_cast
            ring
      · push Not at h3
        have hu_gt2 : ¬ (u ≤ 2 / 5) := by linarith
        have hu_gt3 : ¬ (u ≤ 3 / 5) := by linarith
        have h1u_le2 : 1 - u ≤ 2 / 5 := by linarith
        simp [bridgeEig, hu_gt2, hu_gt3, h1u_le2, hjk]
  have hswap' : bridgeEig lam0 α k (1 - t) = bridgeEig lam0 α j t := by
    have h := hswap (1 - t)
    simpa [sub_sub_cancel] using h.symm
  rw [hswap t, hswap', mul_comm]

private theorem continuousOn_finset_prod_aux {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    {s : Set ℝ} (hf : ∀ j ∈ S, ContinuousOn (f j) s) :
    ContinuousOn (fun t ↦ ∏ j ∈ S, f j t) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    have hfun : (fun t ↦ ∏ j ∈ insert a S, f j t) = fun t ↦ f a t * ∏ j ∈ S, f j t := by
      ext t
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem exists_minimal_orbit_period (α : Equiv.Perm (Fin n)) (j₀ : Fin n) :
    ∃ m : ℕ, 0 < m ∧ (α ^ m) j₀ = j₀ ∧
      ∀ k : ℕ, 0 < k → k < m → (α ^ k) j₀ ≠ j₀ := by
  have hex : ∃ m : ℕ, 0 < m ∧ (α ^ m) j₀ = j₀ := by
    have hnotinj : ¬ Set.InjOn (fun k : ℕ ↦ (α ^ k) j₀) (Finset.range (n + 1)) := by
      intro hinj
      have hcard := Finset.card_image_of_injOn hinj
      rw [Finset.card_range] at hcard
      have hle : ((Finset.range (n + 1)).image fun k : ℕ ↦ (α ^ k) j₀).card ≤
          Fintype.card (Fin n) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hle
      omega
    simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hnotinj
    obtain ⟨a, ha, b, hb, hab_eq, hab_ne⟩ := hnotinj
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine ⟨b - a, by omega, ?_⟩
      have hpow : (α ^ a) ((α ^ (b - a)) j₀) = (α ^ a) j₀ := by
        calc (α ^ a) ((α ^ (b - a)) j₀)
            = (α ^ (a + (b - a))) j₀ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (α ^ b) j₀ := by rw [Nat.add_sub_cancel' hlt.le]
          _ = (α ^ a) j₀ := hab_eq.symm
      exact (α ^ a).injective hpow
    · refine ⟨a - b, by omega, ?_⟩
      have hpow : (α ^ b) ((α ^ (a - b)) j₀) = (α ^ b) j₀ := by
        calc (α ^ b) ((α ^ (a - b)) j₀)
            = (α ^ (b + (a - b))) j₀ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (α ^ a) j₀ := by rw [Nat.add_sub_cancel' hgt.le]
          _ = (α ^ b) j₀ := hab_eq
      exact (α ^ b).injective hpow
  classical
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, fun k hk0 hkm hkeq ↦ ?_⟩
  exact Nat.find_min hex hkm ⟨hk0, hkeq⟩

private theorem perm_pow_mod_eq (α : Equiv.Perm (Fin n)) (j₀ : Fin n) {m : ℕ}
    (hm_pos : 0 < m) (hm_eq : (α ^ m) j₀ = j₀) :
    ∀ z : ℤ, ∃ s < m, (α ^ z) j₀ = (α ^ s) j₀ := by
  have hnat : ∀ k : ℕ, (α ^ (k * m)) j₀ = j₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hm_eq, ih]
  have hzpow_nat : ∀ k : ℕ, (α ^ (k : ℤ)) j₀ = (α ^ k) j₀ := fun _ ↦ by simp
  have hint_mul : ∀ q : ℤ, (α ^ (q * (m : ℤ))) j₀ = j₀ := by
    intro q
    rcases Int.eq_nat_or_neg q with ⟨k, rfl | rfl⟩
    · exact_mod_cast hnat k
    · have h1 : (α ^ (-(k : ℤ) * (m : ℤ))) ((α ^ ((k : ℤ) * (m : ℤ))) j₀) = j₀ := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_mul, neg_add_cancel, zpow_zero,
          Equiv.Perm.one_apply]
      have hpos_q : (α ^ ((k : ℤ) * (m : ℤ))) j₀ = j₀ := by exact_mod_cast hnat k
      rw [hpos_q] at h1
      exact h1
  intro z
  have hm_z : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
  have hmod_nonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_z.ne'
  have hmod_lt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_z
  let r : ℕ := (z % (m : ℤ)).toNat
  have hr_cast : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hr_lt : r < m := by omega
  have hdiv : z = (z / (m : ℤ)) * (m : ℤ) + (r : ℤ) := by
    linarith [Int.mul_ediv_add_emod z (m : ℤ)]
  refine ⟨r, hr_lt, ?_⟩
  conv_lhs => rw [hdiv, add_comm]
  rw [zpow_add, Equiv.Perm.mul_apply, hint_mul, hzpow_nat]

private theorem cycle_product_eq_range_prod (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n))
    (j₀ : Fin n) {m : ℕ} (hm_pos : 0 < m) (hm_eq : (α ^ m) j₀ = j₀)
    (hm_min : ∀ k : ℕ, 0 < k → k < m → (α ^ k) j₀ ≠ j₀) (t : ℝ) :
    (∏ j ∈ Finset.univ.filter (Equiv.Perm.SameCycle α j₀), bridgeEig lam0 α j t) =
      ∏ s ∈ Finset.range m, bridgeEig lam0 α ((α ^ s) j₀) t := by
  let C : Finset (Fin n) := Finset.univ.filter (Equiv.Perm.SameCycle α j₀)
  have hmaps : ∀ s ∈ Finset.range m, (α ^ s) j₀ ∈ C := by
    intro s _
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(s : ℤ), by simp⟩
  have hinj : ∀ s₁ ∈ Finset.range m, ∀ s₂ ∈ Finset.range m,
      (α ^ s₁) j₀ = (α ^ s₂) j₀ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_range] at hs₁ hs₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (α ^ s₁) ((α ^ (s₂ - s₁)) j₀) = (α ^ s₁) j₀ := by
        calc (α ^ s₁) ((α ^ (s₂ - s₁)) j₀)
            = (α ^ (s₁ + (s₂ - s₁))) j₀ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (α ^ s₂) j₀ := by rw [Nat.add_sub_cancel' hlt.le]
          _ = (α ^ s₁) j₀ := heq.symm
      exact hm_min (s₂ - s₁) (by omega) (by omega) ((α ^ s₁).injective hpow)
    · have hpow : (α ^ s₂) ((α ^ (s₁ - s₂)) j₀) = (α ^ s₂) j₀ := by
        calc (α ^ s₂) ((α ^ (s₁ - s₂)) j₀)
            = (α ^ (s₂ + (s₁ - s₂))) j₀ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (α ^ s₁) j₀ := by rw [Nat.add_sub_cancel' hgt.le]
          _ = (α ^ s₂) j₀ := heq
      exact hm_min (s₁ - s₂) (by omega) (by omega) ((α ^ s₂).injective hpow)
  symm
  refine Finset.prod_bij (fun s _ ↦ (α ^ s) j₀) hmaps hinj ?_ (fun _ _ ↦ rfl)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨z, rfl⟩ := hj
  obtain ⟨s, hs_lt, hs_eq⟩ := perm_pow_mod_eq α j₀ hm_pos hm_eq z
  exact ⟨s, Finset.mem_range.mpr hs_lt, hs_eq.symm⟩

/-- **Vanishing of Cycle Winding `μ_k = 0`** (Section 3, Eqs. (652)–(733) of `arXiv:2311.00849v1`):
for every orbit/cycle `C` of `α`, the cycle eigenvalue product `∏_{j ∈ C} λ'_j(t)` is a closed loop
on `[0, 1]` whose winding number around `0` is `0`. -/
theorem loopWinding_cycle_prod_eq_zero (lam0 : Fin n → ℂ) (α : Equiv.Perm (Fin n))
    (havoid : (0 : ℂ) ∉ convexHull ℝ (Set.range lam0)) (j₀ : Fin n) :
    loopWinding
      (fun t ↦ ∏ j ∈ Finset.univ.filter (Equiv.Perm.SameCycle α j₀), bridgeEig lam0 α j t)
      0 1 = 0 := by
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_minimal_orbit_period α j₀
  let P : ℝ → ℂ := fun t ↦
    ∏ j ∈ Finset.univ.filter (Equiv.Perm.SameCycle α j₀), bridgeEig lam0 α j t
  let Q : ℝ → ℂ := fun t ↦ ∏ s ∈ Finset.range m, bridgeEig lam0 α ((α ^ s) j₀) t
  have hPQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t = Q t := fun t _ ↦
    cycle_product_eq_range_prod lam0 α j₀ hm_pos hm_eq hm_min t
  rw [loopWinding_congr zero_le_one hPQ]
  let seg : ℕ → ℝ → ℂ := fun s u ↦
    (1 - u : ℂ) * lam0 ((α ^ (s + 1)) j₀) + (u : ℂ) * lam0 ((α ^ s) j₀)
  have hseg_conv : ∀ (s : ℕ) {u : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 →
      seg s u ∈ convexHull ℝ (Set.range lam0) := by
    intro s u hu
    dsimp [seg]
    have hconv := (convex_convexHull ℝ (Set.range lam0))
      (subset_convexHull ℝ (Set.range lam0) (Set.mem_range_self ((α ^ (s + 1)) j₀)))
      (subset_convexHull ℝ (Set.range lam0) (Set.mem_range_self ((α ^ s) j₀)))
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    simpa [Complex.real_smul] using hconv
  have hseg_ne : ∀ (s : ℕ) {u : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → seg s u ≠ 0 := by
    intro s u hu h0
    have hm := hseg_conv s hu
    rw [h0] at hm
    exact havoid hm
  have hseg_cont : ∀ s : ℕ, ContinuousOn (seg s) (Set.Icc (0 : ℝ) 1) := by
    intro s
    dsimp [seg]
    fun_prop
  have hexists_lift : ∀ s : ℕ, ∃ L : ℝ → ℝ,
      IsPolarLift (seg s) 0 1 L ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        bridgeEig lam0 α ((α ^ s) j₀) t =
          (‖bridgeEig lam0 α ((α ^ s) j₀) t‖ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((if t ≤ 2 / 5 then L 0 else if t ≤ 3 / 5 then L (5 * t - 2) else L 1 : ℝ) : ℂ)) := by
    intro s
    obtain ⟨L, hL⟩ := exists_isPolarLift zero_le_one (hseg_cont s) (fun u hu ↦ hseg_ne s hu)
    refine ⟨L, hL, fun t ht ↦ ?_⟩
    by_cases h2 : t ≤ 2 / 5
    · have hseg0 : seg s 0 = lam0 ((α ^ (s + 1)) j₀) := by dsimp [seg]; simp
      have hpow : α ((α ^ s) j₀) = (α ^ (s + 1)) j₀ := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      simp only [bridgeEig, h2, ↓reduceIte, hpow]
      rw [← hseg0]
      exact hL.2 0 (Set.left_mem_Icc.mpr zero_le_one)
    · push Not at h2
      by_cases h3 : t ≤ 3 / 5
      · have hu_mem : 5 * t - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hseg_u : seg s (5 * t - 2) =
            (3 - 5 * t : ℂ) * lam0 ((α ^ (s + 1)) j₀) + (5 * t - 2 : ℂ) * lam0 ((α ^ s) j₀) := by
          dsimp [seg]
          push_cast
          ring
        have hpow : α ((α ^ s) j₀) = (α ^ (s + 1)) j₀ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        simp only [bridgeEig, not_le_of_gt h2, h3, ↓reduceIte, hpow]
        rw [← hseg_u]
        exact hL.2 (5 * t - 2) hu_mem
      · push Not at h3
        have hseg1 : seg s 1 = lam0 ((α ^ s) j₀) := by dsimp [seg]; simp
        simp only [bridgeEig, not_le_of_gt h2, not_le_of_gt h3, ↓reduceIte]
        rw [← hseg1]
        exact hL.2 1 (Set.right_mem_Icc.mpr zero_le_one)
  choose L hL hL_eig using hexists_lift
  let L' : ℕ → ℝ → ℝ := fun s t ↦
    if t ≤ 2 / 5 then L s 0 else if t ≤ 3 / 5 then L s (5 * t - 2) else L s 1
  have hL'_cont : ∀ s : ℕ, ContinuousOn (L' s) (Set.Icc (0 : ℝ) 1) := by
    intro s
    have h1 : ContinuousOn (L' s) (Set.Icc (0 : ℝ) (2 / 5)) := by
      refine (continuousOn_const (c := L s 0)).congr fun t ht ↦ ?_
      simp [L', ht.2]
    have h2 : ContinuousOn (L' s) (Set.Icc (2 / 5 : ℝ) (3 / 5)) := by
      have hm : ContinuousOn (fun t : ℝ ↦ L s (5 * t - 2)) (Set.Icc (2 / 5 : ℝ) (3 / 5)) :=
        (hL s).1.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine hm.congr fun t ht ↦ ?_
      by_cases hle2 : t ≤ 2 / 5
      · have ht_eq : t = 2 / 5 := le_antisymm hle2 ht.1
        subst ht_eq
        norm_num [L']
      · simp [L', hle2, ht.2]
    have h3 : ContinuousOn (L' s) (Set.Icc (3 / 5 : ℝ) 1) := by
      refine (continuousOn_const (c := L s 1)).congr fun t ht ↦ ?_
      by_cases hle3 : t ≤ 3 / 5
      · have ht_eq : t = 3 / 5 := le_antisymm hle3 ht.1
        subst ht_eq
        norm_num [L']
      · have hgt2 : ¬ (t ≤ 2 / 5) := by linarith
        simp [L', hgt2, hle3]
    have h12 : ContinuousOn (L' s) (Set.Icc (0 : ℝ) (3 / 5)) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)]
      exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)]
    exact ContinuousOn.union_of_isClosed h12 h3 isClosed_Icc isClosed_Icc
  have hQ_closed : Q 0 = Q 1 := by
    dsimp [Q]
    have h0_le : (0 : ℝ) ≤ 2 / 5 := by norm_num
    have h1_gt2 : ¬ ((1 : ℝ) ≤ 2 / 5) := by norm_num
    have h1_gt3 : ¬ ((1 : ℝ) ≤ 3 / 5) := by norm_num
    simp only [bridgeEig, h0_le, h1_gt2, h1_gt3, ↓reduceIte]
    have hpow_succ : ∀ s : ℕ, α ((α ^ s) j₀) = (α ^ (s + 1)) j₀ := fun s ↦ by
      rw [pow_succ', Equiv.Perm.mul_apply]
    simp only [hpow_succ]
    induction m with
    | zero => omega
    | succ k _ =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ', hm_eq]
      simp [mul_comm]
  have hQ_cont : ContinuousOn Q (Set.Icc (0 : ℝ) 1) :=
    continuousOn_finset_prod_aux (Finset.range m)
      (fun s ↦ bridgeEig lam0 α ((α ^ s) j₀))
      fun s _ ↦ (continuous_bridgeEig lam0 α ((α ^ s) j₀)).continuousOn
  have hQ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q t ≠ 0 := by
    intro t _ h0
    dsimp [Q] at h0
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, _, hs0⟩ := h0
    have hmem : bridgeEig lam0 α ((α ^ s) j₀) t ∈
        convexHull ℝ (Set.range fun j ↦ bridgeEig lam0 α j t) :=
      subset_convexHull ℝ _ (Set.mem_range_self ((α ^ s) j₀))
    rw [hs0] at hmem
    exact havoid (bridgeEig_convexHull_subset lam0 α t hmem)
  have hQ_lift : IsPolarLift Q 0 1 (fun t ↦ ∑ s ∈ Finset.range m, L' s t) := by
    have hsum_cont : ∀ k : ℕ,
        ContinuousOn (fun t ↦ ∑ s ∈ Finset.range k, L' s t) (Set.Icc 0 1) := by
      intro k
      induction k with
      | zero => simpa using continuousOn_const
      | succ k ih =>
        have hfun : (fun t ↦ ∑ s ∈ Finset.range (k + 1), L' s t) =
            fun t ↦ (∑ s ∈ Finset.range k, L' s t) + L' k t := by
          ext t
          exact Finset.sum_range_succ _ k
        rw [hfun]
        exact ih.add (hL'_cont k)
    have hprod_polar : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∏ s ∈ Finset.range k, bridgeEig lam0 α ((α ^ s) j₀) t) =
          (‖∏ s ∈ Finset.range k, bridgeEig lam0 α ((α ^ s) j₀) t‖ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ s ∈ Finset.range k, L' s t : ℝ) : ℂ)) := by
      intro k t ht
      induction k with
      | zero => simp
      | succ k ih =>
        conv_lhs => rw [Finset.prod_range_succ, ih, hL_eig k t ht]
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hexp : 2 * Real.pi * Complex.I *
            (((∑ s ∈ Finset.range k, L' s t) + L' k t : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * ((∑ s ∈ Finset.range k, L' s t : ℝ) : ℂ) +
              2 * Real.pi * Complex.I * (L' k t : ℂ) := by
          push_cast
          ring
        rw [norm_mul, Complex.ofReal_mul, hexp, Complex.exp_add]
        ring
    exact ⟨hsum_cont m, hprod_polar m⟩
  have hQ_wn := hQ_lift.sub_eq_loopWinding zero_le_one hQ_closed hQ_cont hQ_ne
  have hL'_diff : ∀ s : ℕ, L' s 1 - L' s 0 = L s 1 - L s 0 := by
    intro s
    have h0_le : (0 : ℝ) ≤ 2 / 5 := by norm_num
    have h1_gt2 : ¬ ((1 : ℝ) ≤ 2 / 5) := by norm_num
    have h1_gt3 : ¬ ((1 : ℝ) ≤ 3 / 5) := by norm_num
    simp [L', h0_le, h1_gt2, h1_gt3]
  have hpoly : ∀ r : ℕ, 1 ≤ r →
      ∃ (poly : ℝ → ℂ) (Lpoly : ℝ → ℝ),
        poly 0 = lam0 ((α ^ r) j₀) ∧
        poly 1 = lam0 j₀ ∧
        ContinuousOn poly (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, poly t ∈ convexHull ℝ (Set.range lam0)) ∧
        IsPolarLift poly 0 1 Lpoly ∧
        Lpoly 1 - Lpoly 0 = ∑ s ∈ Finset.range r, (L s 1 - L s 0) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨seg 0, L 0, ?_, ?_, hseg_cont 0, fun t ht ↦ hseg_conv 0 ht, hL 0, ?_⟩
        · dsimp [seg]; simp
        · dsimp [seg]; simp
        · simp
      · obtain ⟨poly_r, Lpoly_r, h0_r, h1_r, hcont_r, hconv_r, hlift_r, hdiff_r⟩ :=
          ih (by omega)
        let poly : ℝ → ℂ := loopConcat (seg r) poly_r
        have hjoin : seg r 1 = poly_r 0 := by
          dsimp [seg]
          simp [h0_r]
        have hpoly_cont : ContinuousOn poly (Set.Icc (0 : ℝ) 1) := by
          have hleft : ContinuousOn poly (Set.Icc (0 : ℝ) (1 / 2)) := by
            have hm : ContinuousOn (fun t : ℝ ↦ seg r (2 * t)) (Set.Icc (0 : ℝ) (1 / 2)) :=
              (hseg_cont r).comp (continuous_const.mul continuous_id).continuousOn
                fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
            refine hm.congr fun t ht ↦ ?_
            have hle : t ≤ 1 / 2 := ht.2
            dsimp only [poly]
            rw [loopConcat_apply_le hle]
          have hright : ContinuousOn poly (Set.Icc (1 / 2 : ℝ) 1) := by
            have hm : ContinuousOn (fun t : ℝ ↦ poly_r (2 * t - 1)) (Set.Icc (1 / 2 : ℝ) 1) :=
              hcont_r.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
                fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
            refine hm.congr fun t ht ↦ ?_
            by_cases hle : t ≤ 1 / 2
            · have ht_half : t = 1 / 2 := le_antisymm hle ht.1
              subst ht_half
              dsimp only [poly]
              rw [loopConcat_apply_le le_rfl]
              norm_num
              exact hjoin
            · dsimp only [poly]
              rw [loopConcat_apply_gt hle]
          rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
          exact ContinuousOn.union_of_isClosed hleft hright isClosed_Icc isClosed_Icc
        have hpoly_conv : ∀ t ∈ Set.Icc (0 : ℝ) 1, poly t ∈ convexHull ℝ (Set.range lam0) := by
          intro t ht
          by_cases hle : t ≤ 1 / 2
          · dsimp only [poly]
            rw [loopConcat_apply_le hle]
            exact hseg_conv r ⟨by linarith [ht.1], by linarith [hle]⟩
          · push Not at hle
            dsimp only [poly]
            rw [loopConcat_apply_gt (not_le_of_gt hle)]
            exact hconv_r (2 * t - 1) ⟨by linarith [hle], by linarith [ht.2]⟩
        obtain ⟨Lpoly, hlift_poly, hdiff_poly⟩ :=
          exists_polarLift_loopConcat_path hjoin (fun u hu ↦ hseg_ne r hu) (hL r) hlift_r
        refine ⟨poly, Lpoly, ?_, ?_, hpoly_cont, hpoly_conv, hlift_poly, ?_⟩
        · dsimp only [poly]
          rw [loopConcat_apply_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          simp [seg]
        · have h1_not_le : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
          dsimp only [poly]
          rw [loopConcat_apply_gt h1_not_le]
          norm_num
          exact h1_r
        · rw [hdiff_poly, hdiff_r, Finset.sum_range_succ, add_comm]
  obtain ⟨poly, Lpoly, hpoly0, hpoly1, hpoly_cont, hpoly_conv, hlift_poly, hdiff_poly⟩ :=
    hpoly m hm_pos
  have hpoly_closed : poly 0 = poly 1 := by rw [hpoly0, hm_eq, hpoly1]
  have hpoly_avoid : (0 : ℂ) ∉ convexHull ℝ (poly '' Set.Icc (0 : ℝ) 1) := by
    intro h0
    have hsub : convexHull ℝ (poly '' Set.Icc (0 : ℝ) 1) ⊆ convexHull ℝ (Set.range lam0) :=
      convexHull_min (Set.image_subset_iff.mpr hpoly_conv) (convex_convexHull ℝ (Set.range lam0))
    exact havoid (hsub h0)
  have hpoly_wn0 : loopWinding poly 0 1 = 0 :=
    loopWinding_eq_zero_of_convex_avoid zero_le_one hpoly_closed hpoly_cont hpoly_avoid
  have hLpoly_sub := hlift_poly.sub_eq_loopWinding zero_le_one hpoly_closed hpoly_cont
    (fun t ht h0 ↦ havoid (by rw [← h0]; exact hpoly_conv t ht))
  have hsum_zero : ∑ s ∈ Finset.range m, (L s 1 - L s 0) = 0 := by
    rw [← hdiff_poly, ← hLpoly_sub, hpoly_wn0, Int.cast_zero]
  have hQ_wn_real : ((loopWinding Q 0 1 : ℤ) : ℝ) = (0 : ℤ) := by
    rw [hQ_wn, ← Finset.sum_sub_distrib]
    simp only [hL'_diff, hsum_zero, Int.cast_zero]
  exact Int.cast_injective hQ_wn_real

/-- **Property 5 of `A'`** (Section 3, Eq. (476) & Eqs. (626)–(735) of `arXiv:2311.00849v1`):
for the homotopy bridge loop `A'`, `wn(A') = 0`. -/
theorem matrixLoopWinding_bridgePath_eq_zero
    {K J Λ' Λ : Matrix (Fin n) (Fin n) ℂ}
    {lam0 : Fin n → ℂ} {α : Equiv.Perm (Fin n)}
    (hΛ'_tri : Λ'.IsUpperTriangular) (hΛ'_diag : ∀ j : Fin n, Λ' j j = lam0 (α j))
    (hΛ_tri : Λ.IsUpperTriangular) (hΛ_diag : ∀ j : Fin n, Λ j j = lam0 j)
    (havoid : (0 : ℂ) ∉ convexHull ℝ (Set.range lam0)) :
    matrixLoopWinding (bridgePath K J Λ' Λ lam0 α) 0 1 = 0 := by
  let orb : Fin n → Finset (Fin n) := fun j ↦ Finset.univ.filter (Equiv.Perm.SameCycle α j)
  let classes : Finset (Finset (Fin n)) := Finset.univ.image orb
  have hpart : classes.biUnion id = Finset.univ := by
    ext j
    simp only [classes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      iff_true]
    refine ⟨orb j, ⟨j, rfl⟩, ?_⟩
    simp [orb, Equiv.Perm.SameCycle.refl]
  have hdisj : Set.PairwiseDisjoint (classes : Set (Finset (Fin n))) id := by
    rintro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
    obtain ⟨j₁, _, rfl⟩ := hC₁
    obtain ⟨j₂, _, rfl⟩ := hC₂
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [orb, id_eq] at hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    apply hne
    ext y
    dsimp only [orb]
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun ⟨hy0, hy⟩ ↦ ⟨hy0, hx₂.2.trans (hx₁.2.symm.trans hy)⟩,
      fun ⟨hy0, hy⟩ ↦ ⟨hy0, hx₁.2.trans (hx₂.2.symm.trans hy)⟩⟩
  have hdet_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (bridgePath K J Λ' Λ lam0 α t).det =
        ∏ C ∈ classes, ∏ j ∈ C, bridgeEig lam0 α j t := by
    intro t _
    rw [det_eq_prod_of_charpoly_eq_prod _ _
      (bridgePath_charpoly (K := K) (J := J) hΛ'_tri hΛ'_diag hΛ_tri hΛ_diag t)]
    conv_lhs => rw [← hpart]
    exact Finset.prod_biUnion hdisj
  have hC_closed : ∀ C ∈ classes,
      (∏ j ∈ C, bridgeEig lam0 α j 0) = (∏ j ∈ C, bridgeEig lam0 α j 1) := by
    intro C hC
    rw [Finset.mem_image] at hC
    obtain ⟨j₀, _, rfl⟩ := hC
    simp only [bridgeEig_zero, bridgeEig_one]
    refine Finset.prod_bij (fun j _ ↦ α j) ?_ (fun _ _ _ _ h ↦ α.injective h) ?_ (fun _ _ ↦ rfl)
    · intro j hj
      dsimp only [orb] at hj ⊢
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2.trans ⟨1, by simp⟩⟩
    · intro j hj
      dsimp only [orb] at hj
      rw [Finset.mem_filter] at hj
      refine ⟨α.symm j, ?_, α.apply_symm_apply j⟩
      dsimp only [orb]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hj.2.trans ⟨-1, by simp⟩⟩
  have hC_cont : ∀ C ∈ classes,
      ContinuousOn (fun t ↦ ∏ j ∈ C, bridgeEig lam0 α j t) (Set.Icc (0 : ℝ) 1) := fun C _ ↦
    continuousOn_finset_prod_aux C (fun j ↦ bridgeEig lam0 α j)
      fun j _ ↦ (continuous_bridgeEig lam0 α j).continuousOn
  have hC_ne : ∀ C ∈ classes, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∏ j ∈ C, bridgeEig lam0 α j t) ≠ 0 := by
    intro C _ t _ h0
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, _, hj0⟩ := h0
    have hmem : bridgeEig lam0 α j t ∈
        convexHull ℝ (Set.range fun i ↦ bridgeEig lam0 α i t) :=
      subset_convexHull ℝ _ (Set.mem_range_self j)
    rw [hj0] at hmem
    exact havoid (bridgeEig_convexHull_subset lam0 α t hmem)
  rw [matrixLoopWinding_def, loopWinding_congr zero_le_one hdet_eq,
    loopWinding_finset_prod classes _ zero_le_one hC_closed hC_cont hC_ne]
  refine Finset.sum_eq_zero fun C hC ↦ ?_
  rw [Finset.mem_image] at hC
  obtain ⟨j₀, _, rfl⟩ := hC
  exact loopWinding_cycle_prod_eq_zero lam0 α havoid j₀

end CycleDecompositionWinding

end Papers.arxiv_2311_00849
