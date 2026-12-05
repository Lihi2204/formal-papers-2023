module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro C. S. Costa, Dong An, Ryan Babbush,
   Dominic Berry, "The discrete adiabatic quantum linear system solver has lower constant
   factors than the randomized adiabatic solver", arXiv:2312.07690,
   https://arxiv.org/abs/2312.07690, DOI: https://doi.org/10.22331/q-2025-10-20-1887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07690.Defs
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import TauCeti.Analysis.Normed.Ring.StableSequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HHL Clock Unitary, Neumann Series, and Plateau Probability (Appendix A of arXiv:2312.07690)

Formalization of the history-state linear system used in the `Ω(κ log(1 / ε))` quantum query
complexity lower bound in Appendix A (`app:lower`, L795–807) of Costa, An, Babbush, and Berry,
`arXiv:2312.07690`:

* **HHL clock unitary** `clockUnitary` (HHL Eq. 4, L799): unitarity, forward evolution, plateau
  action `U^k |0, ψ⟩ = |k⟩ ⊗ U_{T-1} ⋯ U_0 |ψ⟩` for `T ≤ k ≤ 2 T`, uncomputation, and
  periodicity `U^{3T} |0, ψ⟩ = |0, ψ⟩`.
* **Neumann series and condition number bounds** (L800–804): for `A = I - r U` (`0 ≤ r < 1`) and
  normalized `A_norm = (1 + r)⁻¹ (I - r U)`, proves `‖A_norm‖ ≤ 1`,
  `A⁻¹ = ∑' k, (r • U)^k`, `TauCeti.conditionNumber A_norm ≤ (1 + r) / (1 - r)`, and the
  quantitative `O(T / log(1 / ε))` bounds for `r = ε^{1/T}` and `r = ε^{1/(2T)}`.
* **Exact closed-form solution and plateau probability** (L804–807): proves the exact plateau
  probability `r^{2T} / (1 + r^{2T} + r^{4T})`, its specializations for `r = ε^{1/T}` (`Θ(ε²)`)
  and `r = ε^{1/(2T)}` (`Θ(ε)`), and the formalization-note counterexample
  `l806_zero_plateau_error_lt_eps` showing that literal `r = ε^{1/T}` permits a zero-plateau unit
  state with 2-norm error `< ε`.
-/

public section

namespace Papers.arxiv_2312_07690

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

/-! ### HHL Clock Unitary (HHL Eq. 4, L799) -/

/-- Cyclic clock successor `t ↦ (t + 1) mod (3 T)` on `Fin (3 * T)`. -/
def clockNext {T : ℕ} (hT : 0 < T) (t : Fin (3 * T)) : Fin (3 * T) :=
  ⟨(t.val + 1) % (3 * T), Nat.mod_lt _ (by omega)⟩

/-- Cyclic clock predecessor `t ↦ (t + 3 T - 1) mod (3 T)` on `Fin (3 * T)`. -/
def clockPrev {T : ℕ} (hT : 0 < T) (t : Fin (3 * T)) : Fin (3 * T) :=
  ⟨(t.val + (3 * T - 1)) % (3 * T), Nat.mod_lt _ (by omega)⟩

/-- `clockNext` as a permutation of `Fin (3 * T)`. -/
def clockNextEquiv {T : ℕ} (hT : 0 < T) : Equiv.Perm (Fin (3 * T)) where
  toFun := clockNext hT
  invFun := clockPrev hT
  left_inv t := by
    ext
    simp only [clockNext, clockPrev]
    have ht := t.isLt
    by_cases h : t.val + 1 < 3 * T
    · rw [Nat.mod_eq_of_lt h]
      have : t.val + 1 + (3 * T - 1) = t.val + 3 * T := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hval : t.val = 3 * T - 1 := by omega
      rw [hval]
      have h1 : (3 * T - 1 + 1) % (3 * T) = 0 := by
        have : 3 * T - 1 + 1 = 3 * T := by omega
        rw [this, Nat.mod_self]
      rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
  right_inv t := by
    ext
    simp only [clockNext, clockPrev]
    have ht := t.isLt
    by_cases h : t.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : 3 * T - 1 < 3 * T)]
      have hsum : 3 * T - 1 + 1 = 3 * T := by omega
      rw [hsum, Nat.mod_self]
    · have h1 : (t.val + (3 * T - 1)) % (3 * T) = t.val - 1 := by
        have : t.val + (3 * T - 1) = (t.val - 1) + 3 * T := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : t.val - 1 + 1 = t.val := by omega
      rw [this, Nat.mod_eq_of_lt ht]

/-- Forward action of `clockNextEquiv` equals `clockNext`. -/
theorem clockNextEquiv_apply {T : ℕ} (hT : 0 < T) (t : Fin (3 * T)) :
    clockNextEquiv hT t = clockNext hT t := by rfl

/-- Step unitary applied at clock time `t ∈ Fin (3 * T)`: forward `u_t` for `t < T`, identity for
`T ≤ t < 2 T`, and uncomputing adjoint `u_{3T - 1 - t}†` for `2 T ≤ t < 3 T`. -/
def clockStep {T : ℕ} {ι : Type*} [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) (t : Fin (3 * T)) : Matrix ι ι ℂ :=
  if h1 : t.val < T then u ⟨t.val, h1⟩
  else if h2 : t.val < 2 * T then 1
  else (u ⟨3 * T - 1 - t.val, by have := t.isLt; omega⟩)ᴴ

/-- Forward branch of `clockStep`: `clockStep u t = u ⟨t, h1⟩` for `t < T`. -/
theorem clockStep_of_lt {T : ℕ} {ι : Type*} [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) (t : Fin (3 * T)) (h1 : t.val < T) :
    clockStep u t = u ⟨t.val, h1⟩ := by
  simp [clockStep, h1]

/-- Plateau branch of `clockStep`: `clockStep u t = 1` for `T ≤ t < 2 T`. -/
theorem clockStep_of_plateau {T : ℕ} {ι : Type*} [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) (t : Fin (3 * T)) (h1 : T ≤ t.val) (h2 : t.val < 2 * T) :
    clockStep u t = 1 := by
  have h1' : ¬ t.val < T := by omega
  simp [clockStep, h1', h2]

/-- Uncomputation branch of `clockStep`: `clockStep u t = (u ⟨3T - 1 - t, _⟩)ᴴ` for `2 T ≤ t`. -/
theorem clockStep_of_ge {T : ℕ} {ι : Type*} [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) (t : Fin (3 * T)) (h2 : 2 * T ≤ t.val) :
    clockStep u t = (u ⟨3 * T - 1 - t.val, by omega⟩)ᴴ := by
  have h1' : ¬ t.val < T := by omega
  have h2' : ¬ t.val < 2 * T := by omega
  simp [clockStep, h1', h2']

/-- HHL clock unitary `U = ∑_t |t + 1 mod 3T⟩⟨t| ⊗ clockStep u t` (HHL Eq. 4, L799). -/
def clockUnitary {T : ℕ} (hT : 0 < T) {ι : Type*} [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) : Matrix (Fin (3 * T) × ι) (Fin (3 * T) × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = clockNext hT q.1 then clockStep u q.1 p.2 q.2 else 0

/-- Entrywise formula for `clockUnitary`. -/
theorem clockUnitary_apply {T : ℕ} (hT : 0 < T) {ι : Type*} [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) (p q : Fin (3 * T) × ι) :
    clockUnitary hT u p q = if p.1 = clockNext hT q.1 then clockStep u q.1 p.2 q.2 else 0 := by
  rfl

/-- `clockUnitary` is unitary whenever every step `u j` is unitary. -/
theorem clockUnitary_mem_unitaryGroup {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ) :
    clockUnitary hT u ∈ Matrix.unitaryGroup (Fin (3 * T) × ι) ℂ := by
  have hstep_unit : ∀ t : Fin (3 * T), clockStep u t ∈ Matrix.unitaryGroup ι ℂ := by
    intro t
    unfold clockStep
    split_ifs with h1 h2
    · exact hu ⟨t.val, h1⟩
    · exact one_mem _
    · exact Unitary.star_mem (hu ⟨3 * T - 1 - t.val, by omega⟩)
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨t₁, i⟩ ⟨t₂, j⟩
  simp only [clockUnitary, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((clockNextEquiv hT).symm t₁)]
  · have hleft : clockNext hT ((clockNextEquiv hT).symm t₁) = t₁ :=
      (clockNextEquiv hT).apply_symm_apply t₁
    simp only [hleft, ↓reduceIte]
    by_cases ht : t₁ = t₂
    · subst ht
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
        (hstep_unit ((clockNextEquiv hT).symm t₁))) i) j
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] using h1
    · simp [ht, Ne.symm ht]
  · intro t _ ht
    have hne : t₁ ≠ clockNext hT t := fun heq ↦ by
      have h' : clockNextEquiv hT t = t₁ := heq.symm
      exact ht ((clockNextEquiv hT).eq_symm_apply.mpr h')
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Prefix product `u_{k-1} ⋯ u_0` of the first `min k T` unitaries. -/
def prefixProd {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | k + 1 => if hk : k < T then u ⟨k, hk⟩ * prefixProd u k else prefixProd u k

/-- Base case `prefixProd u 0 = 1`. -/
theorem prefixProd_zero {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) :
    prefixProd u 0 = 1 := by rfl

/-- Step recurrence for `prefixProd` when `k < T`. -/
theorem prefixProd_succ_of_lt {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) {k : ℕ} (hk : k < T) :
    prefixProd u (k + 1) = u ⟨k, hk⟩ * prefixProd u k := by
  simp [prefixProd, hk]

/-- State `|t⟩ ⊗ |v⟩` concentrated on clock slice `t`. -/
def clockState {T : ℕ} {ι : Type*} (t : Fin (3 * T)) (v : ι → ℂ) : Fin (3 * T) × ι → ℂ :=
  fun p ↦ if p.1 = t then v p.2 else 0

/-- Single-step action `U |t, v⟩ = |clockNext t, clockStep u t *ᵥ v⟩`. -/
theorem clockUnitary_mulVec_clockState {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u : Fin T → Matrix ι ι ℂ) (t : Fin (3 * T)) (v : ι → ℂ) :
    clockUnitary hT u *ᵥ clockState t v = clockState (clockNext hT t) (clockStep u t *ᵥ v) := by
  ext ⟨t', i⟩
  simp only [clockUnitary, clockState, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · by_cases h : t' = clockNext hT t <;> simp [h]
  · intro s _ hs; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hs]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- Number of forward gates accumulated at clock step `k ∈ [0, 3 T]`: ramps up to `T`, holds
constant on `[T, 2 T]`, and uncomputes back to `0` at `3 T`. -/
def clockPrefixIndex (T k : ℕ) : ℕ :=
  if k ≤ T then k
  else if k ≤ 2 * T then T
  else 3 * T - k

/-- Complete trajectory of `U^k |0, ψ⟩` for `0 ≤ k ≤ 3 T`: forward computation (`k ≤ T`),
constant plateau (`T ≤ k ≤ 2 T`, HHL Eq. 4, L799), and uncomputation back to `|0, ψ⟩` at
`k = 3 T`. -/
theorem clockUnitary_pow_mulVec_zero {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    (ψ : ι → ℂ) (k : ℕ) (hk : k ≤ 3 * T) :
    (clockUnitary hT u ^ k) *ᵥ clockState ⟨0, by omega⟩ ψ =
      clockState ⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩
        (prefixProd u (clockPrefixIndex T k) *ᵥ ψ) := by
  induction k with
  | zero =>
    simp [clockPrefixIndex, prefixProd]
  | succ k ih =>
    have hk_lt : k < 3 * T := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih hk_lt.le, clockUnitary_mulVec_clockState]
    have hnext : clockNext hT ⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ =
        ⟨(k + 1) % (3 * T), Nat.mod_lt _ (by omega)⟩ := by
      ext
      simp only [clockNext, Nat.mod_eq_of_lt hk_lt]
    rw [hnext]
    congr 1
    rw [Matrix.mulVec_mulVec]
    congr 1
    have hmod : (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)).val = k :=
      Nat.mod_eq_of_lt hk_lt
    unfold clockStep
    by_cases h1 : k < T
    · have h1' : (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)).val < T := by
        rw [hmod]; exact h1
      simp only [h1', ↓reduceDIte]
      have hpi1 : clockPrefixIndex T k = k := by simp only [clockPrefixIndex]; split_ifs <;> omega
      have hpi2 : clockPrefixIndex T (k + 1) = k + 1 := by
        simp only [clockPrefixIndex]; split_ifs <;> omega
      rw [hpi1, hpi2, prefixProd]
      simp only [h1, ↓reduceDIte]
      congr 2; ext; exact hmod
    · by_cases h2 : k < 2 * T
      · have h1' : ¬ (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)).val < T := by
          rw [hmod]; exact h1
        have h2' : (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)).val < 2 * T := by
          rw [hmod]; exact h2
        simp only [h1', h2', ↓reduceDIte, one_mul]
        have hpi1 : clockPrefixIndex T k = T := by
          simp only [clockPrefixIndex]; split_ifs <;> omega
        have hpi2 : clockPrefixIndex T (k + 1) = T := by
          simp only [clockPrefixIndex]; split_ifs <;> omega
        rw [hpi1, hpi2]
      · have h1' : ¬ (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)).val < T := by
          rw [hmod]; exact h1
        have h2' : ¬ (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)).val < 2 * T := by
          rw [hmod]; exact h2
        simp only [h1', h2', ↓reduceDIte]
        have hidx : 3 * T - 1 - k < T := by omega
        have hpi1 : clockPrefixIndex T k = (3 * T - 1 - k) + 1 := by
          simp only [clockPrefixIndex]; split_ifs <;> omega
        have hpi2 : clockPrefixIndex T (k + 1) = 3 * T - 1 - k := by
          simp only [clockPrefixIndex]; split_ifs <;> omega
        rw [hpi1, hpi2, prefixProd]
        simp only [hidx, ↓reduceDIte, ← Matrix.mul_assoc]
        have hfin : (⟨3 * T - 1 - (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)).val,
            by omega⟩ : Fin T) = ⟨3 * T - 1 - k, hidx⟩ := by
          ext; exact congrArg (fun m ↦ 3 * T - 1 - m) (Nat.mod_eq_of_lt hk_lt)
        have hu' : (u ⟨3 * T - 1 - k, hidx⟩)ᴴ * u ⟨3 * T - 1 - k, hidx⟩ = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp (hu ⟨3 * T - 1 - k, hidx⟩)
        rw [hfin, hu', Matrix.one_mul]

/-- **Plateau identity (HHL Eq. 4, L799)**: for `T ≤ t ≤ 2 T`, applying `U^t` to `|0, ψ⟩` yields
`|t⟩ ⊗ (U_{T-1} ⋯ U_0 |ψ⟩)`. -/
theorem clockUnitary_pow_plateau {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ)
    {k : ℕ} (hk1 : T ≤ k) (hk2 : k ≤ 2 * T) :
    (clockUnitary hT u ^ k) *ᵥ clockState ⟨0, by omega⟩ ψ =
      clockState ⟨k, by omega⟩ (prefixProd u T *ᵥ ψ) := by
  have h := clockUnitary_pow_mulVec_zero hT hu ψ k (by omega)
  have hpi : clockPrefixIndex T k = T := by simp only [clockPrefixIndex]; split_ifs <;> omega
  have hmod : (⟨k % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)) = ⟨k, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hpi, hmod] at h
  exact h

/-- **Periodicity**: `U^{3T} |0, ψ⟩ = |0, ψ⟩`. -/
theorem clockUnitary_pow_three_mul_mulVec_zero {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    (ψ : ι → ℂ) :
    (clockUnitary hT u ^ (3 * T)) *ᵥ clockState ⟨0, by omega⟩ ψ =
      clockState ⟨0, by omega⟩ ψ := by
  have h := clockUnitary_pow_mulVec_zero hT hu ψ (3 * T) le_rfl
  have hpi : clockPrefixIndex T (3 * T) = 0 := by simp only [clockPrefixIndex]; split_ifs <;> omega
  have hmod : (⟨(3 * T) % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)) = ⟨0, by omega⟩ := by
    ext; exact Nat.mod_self _
  rw [hpi, hmod, prefixProd, Matrix.one_mulVec] at h
  exact h

/-! ### Linear System Matrix `A = I - r U`, Neumann Series, and Condition Number (L800–807) -/

/-- The unnormalized HHL linear-system matrix `A = I - r U` (Appendix A, L801). -/
noncomputable def hhlMatrix {σ : Type*} [DecidableEq σ] (U : Matrix σ σ ℂ) (r : ℝ) :
    Matrix σ σ ℂ :=
  1 - (r : ℂ) • U

/-- Spectral-norm-normalized matrix `A_norm = (1 + r)⁻¹ (I - r U)` with `‖A_norm‖ ≤ 1`. -/
noncomputable def hhlNormMatrix {σ : Type*} [DecidableEq σ] (U : Matrix σ σ ℂ) (r : ℝ) :
    Matrix σ σ ℂ :=
  (((1 + r)⁻¹ : ℝ) : ℂ) • hhlMatrix U r

/-- Entrywise formula for `hhlNormMatrix`. -/
theorem hhlNormMatrix_apply {σ : Type*} [DecidableEq σ] (U : Matrix σ σ ℂ) (r : ℝ) (p q : σ) :
    hhlNormMatrix U r p q =
      (((1 + r)⁻¹ : ℝ) : ℂ) * ((1 : Matrix σ σ ℂ) p q - (r : ℂ) * U p q) := by
  simp [hhlNormMatrix, hhlMatrix]

private lemma norm_toEuclideanCLM_of_unitary {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ) (v : EuclideanSpace ℂ σ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq_c : ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sum_star_mul_self_eq_norm_sq, ← sum_star_mul_self_eq_norm_sq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    have h1 : ∑ i : σ, star ((U *ᵥ v.ofLp) i) * (U *ᵥ v.ofLp) i =
        star (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) := rfl
    have h2 : ∑ i : σ, star (v.ofLp i) * v.ofLp i = star v.ofLp ⬝ᵥ v.ofLp := rfl
    rw [h1, h2, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU',
      Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hsq_c)

/-- Every unitary matrix on a nonempty finite index type has `l²`-operator norm `1`. -/
theorem l2_opNorm_unitary_eq_one {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ) :
    ‖U‖ = 1 := by
  have hnorm_vec : ∀ v : EuclideanSpace ℂ σ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ :=
    norm_toEuclideanCLM_of_unitary hU
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) U]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [hnorm_vec v, one_mul]
  · obtain ⟨s₀⟩ := ‹Nonempty σ›
    have hk : ‖Cslib.Quantum.ket s₀‖ = 1 := Cslib.Quantum.norm_ket s₀
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) U)
      (Cslib.Quantum.ket s₀)
    rw [hnorm_vec, hk, mul_one] at hle
    exact hle

/-- **Neumann series expansion** (Appendix A, L804): for unitary `U` and `0 ≤ r < 1`,
`A = I - r U` is invertible and `∑' k, (r • U)^k = A⁻¹`. -/
theorem hasSum_hhlMatrix_inv {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsUnit (hhlMatrix U r) ∧
      HasSum (fun k : ℕ ↦ ((r : ℂ) • U) ^ k) (hhlMatrix U r)⁻¹ := by
  have hnorm_rU : ‖(r : ℂ) • U‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, l2_opNorm_unitary_eq_one hU,
      mul_one]
    exact hr1
  have hmul_left : hhlMatrix U r * (∑' k : ℕ, ((r : ℂ) • U) ^ k) = 1 := by
    rw [hhlMatrix]
    exact mul_neg_geom_series ((r : ℂ) • U) hnorm_rU
  have hmul_right : (∑' k : ℕ, ((r : ℂ) • U) ^ k) * hhlMatrix U r = 1 := by
    rw [hhlMatrix]
    exact geom_series_mul_neg ((r : ℂ) • U) hnorm_rU
  have hisUnit : IsUnit (hhlMatrix U r) :=
    ⟨⟨hhlMatrix U r, ∑' k : ℕ, ((r : ℂ) • U) ^ k, hmul_left, hmul_right⟩, rfl⟩
  have hinv_eq : (hhlMatrix U r)⁻¹ = ∑' k : ℕ, ((r : ℂ) • U) ^ k := by
    have hdet : IsUnit (hhlMatrix U r).det :=
      (Matrix.isUnit_iff_isUnit_det (hhlMatrix U r)).mp hisUnit
    calc
      (hhlMatrix U r)⁻¹ = (hhlMatrix U r)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (hhlMatrix U r)⁻¹ * (hhlMatrix U r * ∑' k : ℕ, ((r : ℂ) • U) ^ k) := by rw [hmul_left]
      _ = ((hhlMatrix U r)⁻¹ * hhlMatrix U r) * ∑' k : ℕ, ((r : ℂ) • U) ^ k := by
        rw [Matrix.mul_assoc]
      _ = ∑' k : ℕ, ((r : ℂ) • U) ^ k := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine ⟨hisUnit, ?_⟩
  rw [hinv_eq]
  have hsum := hasSum_geom_series_inverse ((r : ℂ) • U) hnorm_rU
  rwa [geom_series_eq_inverse ((r : ℂ) • U) hnorm_rU]

/-- Spectral norm bound `‖hhlNormMatrix U r‖ ≤ 1` for unitary `U` and `0 ≤ r`. -/
theorem norm_hhlNormMatrix_le_one {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ) {r : ℝ} (hr0 : 0 ≤ r) :
    ‖hhlNormMatrix U r‖ ≤ 1 := by
  have hpos : 0 < 1 + r := by linarith
  rw [hhlNormMatrix, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hnorm_A : ‖hhlMatrix U r‖ ≤ 1 + r := by
    rw [hhlMatrix]
    calc
      ‖(1 : Matrix σ σ ℂ) - (r : ℂ) • U‖ ≤ ‖(1 : Matrix σ σ ℂ)‖ + ‖(r : ℂ) • U‖ := norm_sub_le _ _
      _ ≤ 1 + r := by
        have h1 : ‖(1 : Matrix σ σ ℂ)‖ ≤ 1 := by
          have := l2_opNorm_unitary_eq_one (one_mem (Matrix.unitaryGroup σ ℂ))
          linarith
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, l2_opNorm_unitary_eq_one hU,
          mul_one]
        linarith
  calc
    (1 + r)⁻¹ * ‖hhlMatrix U r‖ ≤ (1 + r)⁻¹ * (1 + r) :=
      mul_le_mul_of_nonneg_left hnorm_A (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Condition number bound `TauCeti.conditionNumber (hhlMatrix U r) ≤ (1 + r) / (1 - r)`
(Appendix A, L802). -/
theorem conditionNumber_hhlMatrix_le {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TauCeti.conditionNumber (hhlMatrix U r) ≤ (1 + r) / (1 - r) := by
  obtain ⟨hisUnit, hsum⟩ := hasSum_hhlMatrix_inv hU hr0 hr1
  have hnorm_A : ‖hhlMatrix U r‖ ≤ 1 + r := by
    rw [hhlMatrix]
    calc
      ‖(1 : Matrix σ σ ℂ) - (r : ℂ) • U‖ ≤ ‖(1 : Matrix σ σ ℂ)‖ + ‖(r : ℂ) • U‖ := norm_sub_le _ _
      _ ≤ 1 + r := by
        rw [l2_opNorm_unitary_eq_one (one_mem (Matrix.unitaryGroup σ ℂ)), norm_smul,
          Complex.norm_real, Real.norm_of_nonneg hr0, l2_opNorm_unitary_eq_one hU, mul_one]
  have hnorm_inv : ‖Ring.inverse (hhlMatrix U r)‖ ≤ (1 - r)⁻¹ := by
    have hring_inv : Ring.inverse (hhlMatrix U r) = (hhlMatrix U r)⁻¹ := by
      have hdet : IsUnit (hhlMatrix U r).det :=
        (Matrix.isUnit_iff_isUnit_det (hhlMatrix U r)).mp hisUnit
      calc
        Ring.inverse (hhlMatrix U r)
          = Ring.inverse (hhlMatrix U r) * (hhlMatrix U r * (hhlMatrix U r)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = (hhlMatrix U r)⁻¹ := Ring.inverse_mul_cancel_left _ _ hisUnit
    rw [hring_inv, ← hsum.tsum_eq]
    have hterm_le : ∀ k : ℕ, ‖((r : ℂ) • U) ^ k‖ ≤ r ^ k := by
      intro k
      calc
        ‖((r : ℂ) • U) ^ k‖ ≤ ‖(r : ℂ) • U‖ ^ k := by
          induction k with
          | zero => simp [l2_opNorm_unitary_eq_one (one_mem (Matrix.unitaryGroup σ ℂ))]
          | succ k ih =>
            rw [pow_succ, pow_succ]
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
        _ = r ^ k := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, l2_opNorm_unitary_eq_one hU,
            mul_one]
    have hgeom : Summable (fun k : ℕ ↦ r ^ k) :=
      summable_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr0]; exact hr1)
    have hnorm_summ : Summable (fun k : ℕ ↦ ‖((r : ℂ) • U) ^ k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    calc
      ‖∑' k : ℕ, ((r : ℂ) • U) ^ k‖ ≤ ∑' k : ℕ, ‖((r : ℂ) • U) ^ k‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' k : ℕ, r ^ k := hnorm_summ.tsum_le_tsum hterm_le hgeom
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  rw [TauCeti.conditionNumber_def, div_eq_mul_inv]
  exact mul_le_mul hnorm_A hnorm_inv (norm_nonneg _) (by linarith)

/-- Scaling by a nonzero positive scalar preserves the condition number, so
`TauCeti.conditionNumber (hhlNormMatrix U r) ≤ (1 + r) / (1 - r)`. -/
theorem conditionNumber_hhlNormMatrix_le {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TauCeti.conditionNumber (hhlNormMatrix U r) ≤ (1 + r) / (1 - r) := by
  obtain ⟨hisUnit, _⟩ := hasSum_hhlMatrix_inv hU hr0 hr1
  have hpos : 0 < 1 + r := by linarith
  have hmul1 : (((1 + r)⁻¹ : ℝ) : ℂ) * ((1 + r : ℝ) : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ hpos.ne'
  have hmul2 : ((1 + r : ℝ) : ℂ) * (((1 + r)⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hpos.ne'
  have hinv_smul :
      Ring.inverse (hhlNormMatrix U r) = ((1 + r : ℝ) : ℂ) • Ring.inverse (hhlMatrix U r) := by
    let uNorm : (Matrix σ σ ℂ)ˣ :=
      { val := hhlNormMatrix U r
        inv := ((1 + r : ℝ) : ℂ) • Ring.inverse (hhlMatrix U r)
        val_inv := by
          rw [hhlNormMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul1, one_smul,
            Ring.mul_inverse_cancel _ hisUnit]
        inv_val := by
          rw [hhlNormMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul2, one_smul,
            Ring.inverse_mul_cancel _ hisUnit] }
    exact Ring.inverse_unit uNorm
  have heq : TauCeti.conditionNumber (hhlNormMatrix U r) =
      TauCeti.conditionNumber (hhlMatrix U r) := by
    rw [TauCeti.conditionNumber_def, TauCeti.conditionNumber_def, hinv_smul, hhlNormMatrix,
      norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), Real.norm_of_nonneg hpos.le]
    have : (1 + r)⁻¹ * ‖hhlMatrix U r‖ * ((1 + r) * ‖Ring.inverse (hhlMatrix U r)‖) =
        ((1 + r)⁻¹ * (1 + r)) * (‖hhlMatrix U r‖ * ‖Ring.inverse (hhlMatrix U r)‖) := by ring
    rw [this, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [heq]
  exact conditionNumber_hhlMatrix_le hU hr0 hr1

private lemma one_sub_exp_neg_inv_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos1 : 0 < 1 + x := by linarith
  have hexp_neg_le : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos1 hexp_ge
  have hsub_ge : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos1.ne']; ring
    linarith
  have hfrac_pos : 0 < x / (1 + x) := div_pos hx hpos1
  calc
    (1 - Real.exp (-x))⁻¹ ≤ (x / (1 + x))⁻¹ := inv_anti₀ hfrac_pos hsub_ge
    _ = 1 + x⁻¹ := by field_simp [hx.ne', hpos1.ne']; ring

/-- Quantitative `O(T / log(1 / ε))` condition number bound for `r = ε^{1/T}` (L802). -/
theorem conditionNumber_hhlNormMatrix_rpow_le {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ)
    {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    TauCeti.conditionNumber (hhlNormMatrix U (ε ^ (1 / (T : ℝ)))) ≤
      2 * (1 + (T : ℝ) / Real.log ε⁻¹) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hr_eq : ε ^ (1 / (T : ℝ)) = Real.exp (-(Real.log ε⁻¹ / (T : ℝ))) := by
    rw [Real.rpow_def_of_pos hε0]
    congr 1
    rw [Real.log_inv]
    ring
  have hr0 : 0 ≤ ε ^ (1 / (T : ℝ)) := (Real.rpow_pos_of_pos hε0 _).le
  have hr1 : ε ^ (1 / (T : ℝ)) < 1 := by
    rw [hr_eq, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (div_pos hlog_pos hTpos)
  have hcond := conditionNumber_hhlNormMatrix_le hU hr0 hr1
  have hinv := one_sub_exp_neg_inv_le (div_pos hlog_pos hTpos)
  rw [← hr_eq] at hinv
  have hdiv : (Real.log ε⁻¹ / (T : ℝ))⁻¹ = (T : ℝ) / Real.log ε⁻¹ := by
    rw [inv_div]
  rw [hdiv] at hinv
  calc
    TauCeti.conditionNumber (hhlNormMatrix U (ε ^ (1 / (T : ℝ))))
      ≤ (1 + ε ^ (1 / (T : ℝ))) * (1 - ε ^ (1 / (T : ℝ)))⁻¹ := by
        simpa [div_eq_mul_inv] using hcond
    _ ≤ 2 * (1 + (T : ℝ) / Real.log ε⁻¹) := by
        refine mul_le_mul (by linarith) hinv (inv_nonneg.mpr (by linarith)) (by norm_num)

/-- Quantitative `O(T / log(1 / ε))` condition number bound for `r = ε^{1/(2T)}`. -/
theorem conditionNumber_hhlNormMatrix_rpow_two_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {U : Matrix σ σ ℂ} (hU : U ∈ Matrix.unitaryGroup σ ℂ)
    {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    TauCeti.conditionNumber (hhlNormMatrix U (ε ^ (1 / (2 * (T : ℝ))))) ≤
      2 * (1 + 2 * (T : ℝ) / Real.log ε⁻¹) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hr_eq : ε ^ (1 / (2 * (T : ℝ))) = Real.exp (-(Real.log ε⁻¹ / (2 * (T : ℝ)))) := by
    rw [Real.rpow_def_of_pos hε0]
    congr 1
    rw [Real.log_inv]
    ring
  have hr0 : 0 ≤ ε ^ (1 / (2 * (T : ℝ))) := (Real.rpow_pos_of_pos hε0 _).le
  have hr1 : ε ^ (1 / (2 * (T : ℝ))) < 1 := by
    rw [hr_eq, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (div_pos hlog_pos (by positivity))
  have hcond := conditionNumber_hhlNormMatrix_le hU hr0 hr1
  have hinv := one_sub_exp_neg_inv_le (div_pos hlog_pos (by positivity : 0 < 2 * (T : ℝ)))
  rw [← hr_eq] at hinv
  have hdiv : (Real.log ε⁻¹ / (2 * (T : ℝ)))⁻¹ = 2 * (T : ℝ) / Real.log ε⁻¹ := by
    rw [inv_div]
  rw [hdiv] at hinv
  calc
    TauCeti.conditionNumber (hhlNormMatrix U (ε ^ (1 / (2 * (T : ℝ)))))
      ≤ (1 + ε ^ (1 / (2 * (T : ℝ)))) * (1 - ε ^ (1 / (2 * (T : ℝ))))⁻¹ := by
        simpa [div_eq_mul_inv] using hcond
    _ ≤ 2 * (1 + 2 * (T : ℝ) / Real.log ε⁻¹) := by
        refine mul_le_mul (by linarith) hinv (inv_nonneg.mpr (by linarith)) (by norm_num)

/-! ### Exact Closed-Form Solution and Plateau Measurement Probability (L804–807) -/

/-- Unnormalized closed-form solution vector `w = ∑_{t=0}^{3T-1} r^t U^t |0, ψ⟩`. -/
noncomputable def hhlUnnormSol {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) (r : ℝ) (ψ : ι → ℂ) : EuclideanSpace ℂ (Fin (3 * T) × ι) :=
  WithLp.toLp 2 fun p ↦ ((r : ℂ) ^ p.1.val) * (prefixProd u (clockPrefixIndex T p.1.val) *ᵥ ψ) p.2

/-- Exact telescoping verification: `(I - r U) w = (1 - r^{3T}) |0, ψ⟩`. -/
theorem hhlMatrix_mulVec_hhlUnnormSol {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    (r : ℝ) (ψ : ι → ℂ) :
    hhlMatrix (clockUnitary hT u) r *ᵥ (hhlUnnormSol u r ψ).ofLp =
      ((1 - r ^ (3 * T) : ℝ) : ℂ) • clockState ⟨0, by omega⟩ ψ := by
  have hw_eq : (hhlUnnormSol u r ψ).ofLp =
      ∑ t : Fin (3 * T),
        ((r : ℂ) ^ t.val) • ((clockUnitary hT u ^ t.val) *ᵥ clockState ⟨0, by omega⟩ ψ) := by
    ext ⟨t₀, i⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single t₀]
    · rw [clockUnitary_pow_mulVec_zero hT hu ψ t₀.val t₀.isLt.le]
      have hmod : (⟨t₀.val % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)) = t₀ := by
        ext; exact Nat.mod_eq_of_lt t₀.isLt
      simp [hhlUnnormSol, clockState, hmod]
    · intro t _ ht
      rw [clockUnitary_pow_mulVec_zero hT hu ψ t.val t.isLt.le]
      have hmod : (⟨t.val % (3 * T), Nat.mod_lt _ (by omega)⟩ : Fin (3 * T)) = t := by
        ext; exact Nat.mod_eq_of_lt t.isLt
      simp [clockState, hmod, Ne.symm ht]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  rw [hhlMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hw_eq]
  have hUsum :
      clockUnitary hT u *ᵥ
        (∑ t : Fin (3 * T), ((r : ℂ) ^ t.val) •
          ((clockUnitary hT u ^ t.val) *ᵥ clockState ⟨0, by omega⟩ ψ)) =
      ∑ t : Fin (3 * T), ((r : ℂ) ^ t.val) •
        ((clockUnitary hT u ^ (t.val + 1)) *ᵥ clockState ⟨0, by omega⟩ ψ) := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
  rw [hUsum, Finset.smul_sum]
  have hshift :
      (∑ t : Fin (3 * T), (r : ℂ) • (((r : ℂ) ^ t.val) •
        ((clockUnitary hT u ^ (t.val + 1)) *ᵥ clockState ⟨0, by omega⟩ ψ))) =
      ∑ k ∈ Finset.range (3 * T), ((r : ℂ) ^ (k + 1)) •
        ((clockUnitary hT u ^ (k + 1)) *ᵥ clockState ⟨0, by omega⟩ ψ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul, ← pow_succ']
  have horig :
      (∑ t : Fin (3 * T), ((r : ℂ) ^ t.val) •
        ((clockUnitary hT u ^ t.val) *ᵥ clockState ⟨0, by omega⟩ ψ)) =
      ∑ k ∈ Finset.range (3 * T), ((r : ℂ) ^ k) •
        ((clockUnitary hT u ^ k) *ᵥ clockState ⟨0, by omega⟩ ψ) :=
    Fin.sum_univ_eq_sum_range
      (fun k ↦ ((r : ℂ) ^ k) • ((clockUnitary hT u ^ k) *ᵥ clockState ⟨0, by omega⟩ ψ)) (3 * T)
  rw [horig, hshift]
  have htele :
      (∑ k ∈ Finset.range (3 * T), ((r : ℂ) ^ k) •
          ((clockUnitary hT u ^ k) *ᵥ clockState ⟨0, by omega⟩ ψ)) -
        (∑ k ∈ Finset.range (3 * T), ((r : ℂ) ^ (k + 1)) •
          ((clockUnitary hT u ^ (k + 1)) *ᵥ clockState ⟨0, by omega⟩ ψ)) =
      ((r : ℂ) ^ 0) • ((clockUnitary hT u ^ 0) *ᵥ clockState ⟨0, by omega⟩ ψ) -
        ((r : ℂ) ^ (3 * T)) • ((clockUnitary hT u ^ (3 * T)) *ᵥ clockState ⟨0, by omega⟩ ψ) := by
    have h := Finset.sum_range_sub'
      (fun k ↦ ((r : ℂ) ^ k) • ((clockUnitary hT u ^ k) *ᵥ clockState ⟨0, by omega⟩ ψ)) (3 * T)
    simpa [Finset.sum_sub_distrib] using h
  rw [htele, pow_zero, pow_zero, Matrix.one_mulVec,
    clockUnitary_pow_three_mul_mulVec_zero hT hu ψ, ← sub_smul]
  push_cast
  rfl

/-- Squared norm of `hhlUnnormSol` equals `∑_{t=0}^{3T-1} r^{2t}` when `‖ψ‖ = 1`. -/
theorem norm_sq_hhlUnnormSol {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖hhlUnnormSol u r ψ.ofLp‖ ^ 2 = ∑ t : Fin (3 * T), (r ^ 2) ^ t.val := by
  have hprefix_unit : ∀ k : ℕ, prefixProd u k ∈ Matrix.unitaryGroup ι ℂ := by
    intro k
    induction k with
    | zero => exact one_mem _
    | succ k ih =>
      rw [prefixProd]
      split_ifs with hk
      · exact mul_mem (hu ⟨k, hk⟩) ih
      · exact ih
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hnorm_slice : ‖WithLp.toLp 2 (prefixProd u (clockPrefixIndex T t.val) *ᵥ ψ.ofLp)‖ = 1 := by
    have h := norm_toEuclideanCLM_of_unitary (hprefix_unit (clockPrefixIndex T t.val))
      (WithLp.toLp 2 ψ.ofLp)
    rw [Matrix.toEuclideanCLM_toLp] at h
    simpa [hψ] using h
  have hsum_slice :
      ∑ i : ι, ‖(prefixProd u (clockPrefixIndex T t.val) *ᵥ ψ.ofLp) i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) hnorm_slice
    rwa [EuclideanSpace.norm_sq_eq, one_pow] at this
  calc
    ∑ i : ι, ‖(hhlUnnormSol u r ψ.ofLp).ofLp (t, i)‖ ^ 2
      = ∑ i : ι, (r ^ 2) ^ t.val *
          ‖(prefixProd u (clockPrefixIndex T t.val) *ᵥ ψ.ofLp) i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hhlUnnormSol, PiLp.toLp_apply, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm t.val 2]
    _ = (r ^ 2) ^ t.val *
          ∑ i : ι, ‖(prefixProd u (clockPrefixIndex T t.val) *ᵥ ψ.ofLp) i‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (r ^ 2) ^ t.val := by rw [hsum_slice, mul_one]

/-- Normalized ideal solution state `|x⟩ = A⁻¹ |0, ψ⟩ / ‖A⁻¹ |0, ψ⟩‖` (proportional to
`hhlUnnormSol`). -/
noncomputable def hhlSolutionState {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Fin T → Matrix ι ι ℂ) (r : ℝ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin (3 * T) × ι) :=
  (((‖hhlUnnormSol u r ψ.ofLp‖)⁻¹ : ℝ) : ℂ) • hhlUnnormSol u r ψ.ofLp

/-- Coordinate formula for `hhlSolutionState` on the plateau `T ≤ t < 2 T`. -/
theorem hhlSolutionState_plateau_apply {T : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u : Fin T → Matrix ι ι ℂ) (r : ℝ) (ψ : EuclideanSpace ℂ ι)
    {t : Fin (3 * T)} (ht1 : T ≤ t.val) (ht2 : t.val < 2 * T) (i : ι) :
    (hhlSolutionState u r ψ).ofLp (t, i) =
      (((‖hhlUnnormSol u r ψ.ofLp‖)⁻¹ : ℝ) : ℂ) *
        (((r : ℂ) ^ t.val) * (prefixProd u T *ᵥ ψ.ofLp) i) := by
  have hpi : clockPrefixIndex T t.val = T := by simp only [clockPrefixIndex]; split_ifs <;> omega
  simp [hhlSolutionState, hhlUnnormSol, hpi]

/-- `hhlSolutionState` is a unit vector for `0 ≤ r` and unit `ψ`. -/
theorem norm_hhlSolutionState {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖hhlSolutionState u r ψ‖ = 1 := by
  have hpos : 0 < ‖hhlUnnormSol u r ψ.ofLp‖ := by
    have hsq := norm_sq_hhlUnnormSol hu hr0 hψ
    have hge1 : (1 : ℝ) ≤ ‖hhlUnnormSol u r ψ.ofLp‖ ^ 2 := by
      rw [hsq]
      have h0 : (⟨0, by omega⟩ : Fin (3 * T)) ∈ (Finset.univ : Finset (Fin (3 * T))) :=
        Finset.mem_univ _
      calc
        (1 : ℝ) = (r ^ 2) ^ (⟨0, by omega⟩ : Fin (3 * T)).val := by simp
        _ ≤ ∑ t : Fin (3 * T), (r ^ 2) ^ t.val :=
          Finset.single_le_sum (f := fun t : Fin (3 * T) ↦ (r ^ 2) ^ t.val)
            (fun _ _ ↦ by positivity) h0
    nlinarith [norm_nonneg (hhlUnnormSol u r ψ.ofLp)]
  rw [hhlSolutionState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- `hhlSolutionState` solves the linear system `A_norm |x⟩ ∝ |0, ψ⟩`. -/
theorem hhlNormMatrix_mulVec_hhlSolutionState {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    (r : ℝ) (ψ : EuclideanSpace ℂ ι) :
    hhlNormMatrix (clockUnitary hT u) r *ᵥ (hhlSolutionState u r ψ).ofLp =
      (((1 - r ^ (3 * T)) / ((1 + r) * ‖hhlUnnormSol u r ψ.ofLp‖) : ℝ) : ℂ) •
        clockState ⟨0, by omega⟩ ψ.ofLp := by
  rw [hhlNormMatrix, hhlSolutionState, Matrix.smul_mulVec]
  change (((1 + r)⁻¹ : ℝ) : ℂ) • (hhlMatrix (clockUnitary hT u) r *ᵥ
      ((((‖hhlUnnormSol u r ψ.ofLp‖)⁻¹ : ℝ) : ℂ) • (hhlUnnormSol u r ψ.ofLp).ofLp)) = _
  rw [Matrix.mulVec_smul, hhlMatrix_mulVec_hhlUnnormSol hT hu r ψ.ofLp, smul_smul, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv]
  push_cast
  ring

/-- Set of basis outcomes whose clock lies in the plateau `[T, 2T)`. -/
def plateauOutcomes (T : ℕ) (ι : Type*) [Fintype ι] : Finset (Fin (3 * T) × ι) :=
  Finset.univ.filter fun p ↦ T ≤ p.1.val ∧ p.1.val < 2 * T

/-- Membership characterization for `plateauOutcomes`. -/
theorem mem_plateauOutcomes {T : ℕ} {ι : Type*} [Fintype ι] (p : Fin (3 * T) × ι) :
    p ∈ plateauOutcomes T ι ↔ T ≤ p.1.val ∧ p.1.val < 2 * T := by
  simp [plateauOutcomes]

/-- **Exact plateau probability**: measuring the clock register of `hhlSolutionState` yields a
time in `[T, 2T)` with probability exactly `r^{2T} / (1 + r^{2T} + r^{4T})`. -/
theorem measureProb_hhlSolutionState_plateau {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.measureProb (hhlSolutionState u r ψ) (plateauOutcomes T ι) =
      r ^ (2 * T) / (1 + r ^ (2 * T) + r ^ (4 * T)) := by
  have hprefix_unit : ∀ k : ℕ, prefixProd u k ∈ Matrix.unitaryGroup ι ℂ := by
    intro k
    induction k with
    | zero => exact one_mem _
    | succ k ih =>
      rw [prefixProd]; split_ifs with hk
      · exact mul_mem (hu ⟨k, hk⟩) ih
      · exact ih
  have hslice_sum : ∀ t : Fin (3 * T),
      ∑ i : ι, ‖(hhlUnnormSol u r ψ.ofLp).ofLp (t, i)‖ ^ 2 = (r ^ 2) ^ t.val := by
    intro t
    have hnorm_slice : ‖WithLp.toLp 2 (prefixProd u (clockPrefixIndex T t.val) *ᵥ ψ.ofLp)‖ = 1 := by
      have h := norm_toEuclideanCLM_of_unitary (hprefix_unit (clockPrefixIndex T t.val))
        (WithLp.toLp 2 ψ.ofLp)
      rw [Matrix.toEuclideanCLM_toLp] at h
      simpa [hψ] using h
    have hsum_slice :
        ∑ i : ι, ‖(prefixProd u (clockPrefixIndex T t.val) *ᵥ ψ.ofLp) i‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hnorm_slice
      rwa [EuclideanSpace.norm_sq_eq, one_pow] at this
    calc
      ∑ i : ι, ‖(hhlUnnormSol u r ψ.ofLp).ofLp (t, i)‖ ^ 2
        = (r ^ 2) ^ t.val *
            ∑ i : ι, ‖(prefixProd u (clockPrefixIndex T t.val) *ᵥ ψ.ofLp) i‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [hhlUnnormSol, PiLp.toLp_apply, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm t.val 2]
      _ = (r ^ 2) ^ t.val := by rw [hsum_slice, mul_one]
  rw [hhlSolutionState, Cslib.Quantum.measureProb_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow]
  have hnum : Cslib.Quantum.measureProb (hhlUnnormSol u r ψ.ofLp) (plateauOutcomes T ι) =
      r ^ (2 * T) * ∑ j : Fin T, (r ^ 2) ^ j.val := by
    rw [Cslib.Quantum.measureProb, plateauOutcomes, Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ t : Fin (3 * T),
        (∑ i : ι, if T ≤ t.val ∧ t.val < 2 * T then
          ‖(hhlUnnormSol u r ψ.ofLp).ofLp (t, i)‖ ^ 2 else 0) =
        if T ≤ t.val ∧ t.val < 2 * T then (r ^ 2) ^ t.val else 0 := by
      intro t
      split_ifs with h
      · exact hslice_sum t
      · exact Finset.sum_const_zero
    simp only [hinner]
    rw [← Finset.sum_filter]
    have hbij :
        ∑ j : Fin T, (r ^ 2) ^ (T + j.val) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (3 * T) ↦ T ≤ t.val ∧ t.val < 2 * T),
          (r ^ 2) ^ t.val := by
      refine Finset.sum_nbij (fun j : Fin T ↦ (⟨T + j.val, by omega⟩ : Fin (3 * T))) ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro a _ b _ hab
        have hval := congrArg Fin.val hab
        dsimp only at hval
        ext; omega
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨⟨t.val - T, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; omega
      · intro j _; rfl
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, ← pow_mul]
  have hden : ‖hhlUnnormSol u r ψ.ofLp‖ ^ 2 =
      (1 + r ^ (2 * T) + r ^ (4 * T)) * ∑ j : Fin T, (r ^ 2) ^ j.val := by
    rw [norm_sq_hhlUnnormSol hu hr0 hψ]
    have hsplit : ∑ t : Fin (3 * T), (r ^ 2) ^ t.val =
        ∑ j : Fin T, ((r ^ 2) ^ j.val + (r ^ 2) ^ (T + j.val) + (r ^ 2) ^ (2 * T + j.val)) := by
      rw [Fin.sum_univ_eq_sum_range,
        show 3 * T = 2 * T + T by omega, Finset.sum_range_add,
        show 2 * T = T + T by omega, Finset.sum_range_add,
        ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (r ^ 2) ^ (T + j.val) = r ^ (2 * T) * (r ^ 2) ^ j.val := by rw [pow_add, ← pow_mul]
    have h2 : (r ^ 2) ^ (2 * T + j.val) = r ^ (4 * T) * (r ^ 2) ^ j.val := by
      rw [pow_add, ← pow_mul]; ring
    rw [h1, h2]
    ring
  have hsum_pos : 0 < ∑ j : Fin T, (r ^ 2) ^ j.val := by
    have h0 : (⟨0, hT⟩ : Fin T) ∈ (Finset.univ : Finset (Fin T)) := Finset.mem_univ _
    calc
      (0 : ℝ) < 1 := zero_lt_one
      _ = (r ^ 2) ^ (⟨0, hT⟩ : Fin T).val := by simp
      _ ≤ ∑ j : Fin T, (r ^ 2) ^ j.val :=
        Finset.single_le_sum (f := fun j : Fin T ↦ (r ^ 2) ^ j.val) (fun _ _ ↦ by positivity) h0
  rw [hnum, hden]
  have hpoly_pos : 0 < 1 + r ^ (2 * T) + r ^ (4 * T) := by positivity
  field_simp [hsum_pos.ne', hpoly_pos.ne']

/-- Exact plateau probability for `r = ε^{1/T}` (literal L801): `ε² / (1 + ε² + ε⁴)` (`Θ(ε²)`). -/
theorem measureProb_hhlSolutionState_plateau_literal {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    {ε : ℝ} (hε0 : 0 < ε) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.measureProb (hhlSolutionState u (ε ^ (1 / (T : ℝ))) ψ)
        (plateauOutcomes T ι) =
      ε ^ 2 / (1 + ε ^ 2 + ε ^ 4) := by
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [measureProb_hhlSolutionState_plateau hT hu (Real.rpow_pos_of_pos hε0 _).le hψ]
  have hr2 : (ε ^ (1 / (T : ℝ))) ^ (2 * T) = ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    have hexp : 1 / (T : ℝ) * ((2 * T : ℕ) : ℝ) = 2 := by push_cast; field_simp [hTne]
    rw [hexp, Real.rpow_two]
  have hr4 : (ε ^ (1 / (T : ℝ))) ^ (4 * T) = ε ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    have hexp : 1 / (T : ℝ) * ((4 * T : ℕ) : ℝ) = 4 := by push_cast; field_simp [hTne]
    rw [hexp]; norm_cast
  rw [hr2, hr4]

/-- Exact plateau probability for `r = ε^{1/(2T)}`: `ε / (1 + ε + ε²)` (`Θ(ε)`). -/
theorem measureProb_hhlSolutionState_plateau_half {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    {ε : ℝ} (hε0 : 0 < ε) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.measureProb (hhlSolutionState u (ε ^ (1 / (2 * (T : ℝ)))) ψ)
        (plateauOutcomes T ι) =
      ε / (1 + ε + ε ^ 2) := by
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [measureProb_hhlSolutionState_plateau hT hu (Real.rpow_pos_of_pos hε0 _).le hψ]
  have hr2 : (ε ^ (1 / (2 * (T : ℝ)))) ^ (2 * T) = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    have hexp : 1 / (2 * (T : ℝ)) * ((2 * T : ℕ) : ℝ) = 1 := by push_cast; field_simp [hTne]
    rw [hexp, Real.rpow_one]
  have hr4 : (ε ^ (1 / (2 * (T : ℝ)))) ^ (4 * T) = ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    have hexp : 1 / (2 * (T : ℝ)) * ((4 * T : ℕ) : ℝ) = 2 := by push_cast; field_simp [hTne]; ring
    rw [hexp, Real.rpow_two]
  rw [hr2, hr4]

/-- **Formalization-note witness (Appendix A, L801–807)**: with literal `r = ε^{1/T}` (L801),
the plateau probability is `ε² / (1 + ε² + ε⁴)` (`Θ(ε²)` rather than `Θ(ε)`), so zeroing out the
plateau and renormalizing produces a unit state `φ` with zero weight on `[T, 2T)` that still
approximates `|x⟩` to 2-norm error strictly less than `ε` for every `0 < ε ≤ 1`. -/
theorem l806_zero_plateau_error_lt_eps {T : ℕ} (hT : 0 < T) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : Fin T → Matrix ι ι ℂ} (hu : ∀ j, u j ∈ Matrix.unitaryGroup ι ℂ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ∃ φ : EuclideanSpace ℂ (Fin (3 * T) × ι),
      ‖φ‖ = 1 ∧
      Cslib.Quantum.measureProb φ (plateauOutcomes T ι) = 0 ∧
      ‖φ - hhlSolutionState u (ε ^ (1 / (T : ℝ))) ψ‖ < ε := by
  set x := hhlSolutionState u (ε ^ (1 / (T : ℝ))) ψ
  set S := plateauOutcomes T ι
  have hx : ‖x‖ = 1 := norm_hhlSolutionState hT hu (Real.rpow_pos_of_pos hε0 _).le hψ
  have hprob : Cslib.Quantum.measureProb x S = ε ^ 2 / (1 + ε ^ 2 + ε ^ 4) :=
    measureProb_hhlSolutionState_plateau_literal hT hu hε0 hψ
  have hcomp : Cslib.Quantum.measureProb x Sᶜ = (1 + ε ^ 4) / (1 + ε ^ 2 + ε ^ 4) := by
    rw [Cslib.Quantum.measureProb_compl, hx, one_pow, hprob]
    have hden : (1 + ε ^ 2 + ε ^ 4 : ℝ) ≠ 0 := by positivity
    field_simp [hden]; ring
  let y : EuclideanSpace ℂ (Fin (3 * T) × ι) :=
    WithLp.toLp 2 fun p ↦ if p ∈ Sᶜ then x.ofLp p else 0
  have hy_sq : ‖y‖ ^ 2 = (1 + ε ^ 4) / (1 + ε ^ 2 + ε ^ 4) := by
    rw [EuclideanSpace.norm_sq_eq, ← hcomp, Cslib.Quantum.measureProb]
    have hfil : Sᶜ = Finset.univ.filter (fun p ↦ p ∈ Sᶜ) := by ext p; simp
    rw [hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [y]
    split_ifs <;> simp
  have hy_pos : 0 < ‖y‖ := by
    have : 0 < ‖y‖ ^ 2 := by rw [hy_sq]; positivity
    nlinarith [norm_nonneg y]
  let φ : EuclideanSpace ℂ (Fin (3 * T) × ι) := (((‖y‖)⁻¹ : ℝ) : ℂ) • y
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  · rw [Cslib.Quantum.measureProb]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp [φ, y, hp]
  · have hinner_eq : (@inner ℂ _ _ x φ).re = ‖y‖ := by
      have hinner : @inner ℂ _ _ x φ = ((‖y‖ : ℝ) : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, φ, PiLp.smul_apply, Pi.star_apply, smul_eq_mul]
        have hsum :
            (∑ p : Fin (3 * T) × ι,
              ((‖y‖⁻¹ : ℝ) : ℂ) * y.ofLp p * star (x.ofLp p)) =
            ((‖y‖⁻¹ : ℝ) : ℂ) * ∑ p : Fin (3 * T) × ι,
              if p ∈ Sᶜ then star (x.ofLp p) * x.ofLp p else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [y]
          split_ifs <;> ring
        rw [hsum]
        have hsum2 :
            (∑ p : Fin (3 * T) × ι, if p ∈ Sᶜ then star (x.ofLp p) * x.ofLp p else 0) =
            ((‖y‖ ^ 2 : ℝ) : ℂ) := by
          rw [← sum_star_mul_self_eq_norm_sq y]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [y]
          split_ifs <;> simp
        rw [hsum2]
        have hreal : (‖y‖⁻¹ : ℝ) * ‖y‖ ^ 2 = ‖y‖ := by field_simp [hy_pos.ne']
        exact_mod_cast hreal
      rw [hinner, Complex.ofReal_re]
    have hdist_sq : ‖φ - x‖ ^ 2 = 2 - 2 * ‖y‖ := by
      have hφ : ‖φ‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      rw [norm_sub_sq (𝕜 := ℂ) φ x, hφ, hx]
      have hre : RCLike.re (@inner ℂ _ _ φ x) = (@inner ℂ _ _ x φ).re := by
        rw [← inner_conj_symm]; exact Complex.conj_re _
      rw [hre, hinner_eq]; ring
    refine (sq_lt_sq₀ (norm_nonneg _) hε0.le).mp ?_
    rw [hdist_sq]
    have hhalf : 0 < 1 - ε ^ 2 / 2 := by nlinarith
    have hlt : (1 - ε ^ 2 / 2) ^ 2 < ‖y‖ ^ 2 := by
      rw [hy_sq, lt_div_iff₀ (by positivity : 0 < 1 + ε ^ 2 + ε ^ 4)]
      have hdiff :
          (1 + ε ^ 4) - (1 - ε ^ 2 / 2) ^ 2 * (1 + ε ^ 2 + ε ^ 4) =
          ε ^ 4 * (3 / 4 + 3 / 4 * ε ^ 2 - 1 / 4 * ε ^ 4) := by ring
      have hpos_rhs : 0 < ε ^ 4 * (3 / 4 + 3 / 4 * ε ^ 2 - 1 / 4 * ε ^ 4) := by
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have hε4 : ε ^ 4 ≤ ε ^ 2 := by nlinarith
        have : 0 < 3 / 4 + 3 / 4 * ε ^ 2 - 1 / 4 * ε ^ 4 := by nlinarith
        positivity
      linarith
    have hy_gt : 1 - ε ^ 2 / 2 < ‖y‖ :=
      (sq_lt_sq₀ hhalf.le (norm_nonneg y)).mp hlt
    linarith

end Papers.arxiv_2312_07690
